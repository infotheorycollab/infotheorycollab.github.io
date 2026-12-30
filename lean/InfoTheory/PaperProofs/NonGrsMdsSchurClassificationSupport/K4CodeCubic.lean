import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.K4CodeSetup
import InfoTheory.PaperProofs.NonGrsMdsSchurClassificationSupport.ClassificationTheorems

/-!
# Ternary Cubics, Conic Helpers, and Case 1 of the Dimension-4 MDS Classification

Provides:
- `Cubic3 F`: explicit 10-coefficient ternary cubic forms with `eval`, partial derivatives
  `d0, d1, d2`, `euler_identity`, `map`, `IsSingularAt`, and `pencilCubic`.
- Arc-invariance and RNC-elimination lemmas (`IsArc.map_linearEquiv`, `IsArc.rescale`,
  `elim_rnc3_subset`, `elim_lifted_rnc4`, `projFromE0_ne_zero_of_mem_erase`).
- Smooth conic helpers (`conicParam`, `quadric_eq_smul_conic_of_card_ge_five`, `liftEquiv3to4`,
  `exists_conic_aut_L2_ne_zero`, `pullbackQuadric3`, `exists_nonzero_quadric_of_ext_vanish`).
- Case 1 elimination (`elim_case1_cubic_zero`).
-/

open scoped BigOperators
open Polynomial

namespace InfoTheory.PaperProofs.NonGrsMdsSchurClassification

universe u

/-- A nonzero polynomial of degree `≤ d` over a field has at most `d` roots in any `Finset`. -/
theorem card_finset_roots_le_deg {F : Type*} [Field F] [DecidableEq F]
    {p : F[X]} (hp : p ≠ 0) {d : ℕ} (hdeg : p.natDegree ≤ d)
    (S : Finset F) (hS : ∀ x ∈ S, p.eval x = 0) : S.card ≤ d := by
  have hsub : S.val ≤ p.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro x hx
    rw [Polynomial.mem_roots hp]
    exact hS x hx
  calc S.card = S.val.card := rfl
    _ ≤ p.roots.card := Multiset.card_le_card hsub
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ ≤ d := hdeg

/-! ### Explicit Ternary Cubics -/

/-- A homogeneous ternary cubic form `∑_{i+j+k=3} c_{ijk} x^i y^j z^k` over `F`. -/
@[ext]
structure Cubic3 (F : Type*) where
  c300 : F
  c210 : F
  c201 : F
  c120 : F
  c111 : F
  c102 : F
  c030 : F
  c021 : F
  c012 : F
  c003 : F

namespace Cubic3

section CommRing

variable {F K : Type*} [CommRing F] [CommRing K]

/-- Evaluation of a ternary cubic at `u : Fin 3 → F`. -/
def eval (C : Cubic3 F) (u : Fin 3 → F) : F :=
  C.c300 * u 0 ^ 3 + C.c210 * u 0 ^ 2 * u 1 + C.c201 * u 0 ^ 2 * u 2 +
  C.c120 * u 0 * u 1 ^ 2 + C.c111 * u 0 * u 1 * u 2 + C.c102 * u 0 * u 2 ^ 2 +
  C.c030 * u 1 ^ 3 + C.c021 * u 1 ^ 2 * u 2 + C.c012 * u 1 * u 2 ^ 2 + C.c003 * u 2 ^ 3

/-- Formal partial derivative `∂C/∂u₀`. -/
def d0 (C : Cubic3 F) (u : Fin 3 → F) : F :=
  3 * C.c300 * u 0 ^ 2 + 2 * C.c210 * u 0 * u 1 + 2 * C.c201 * u 0 * u 2 +
  C.c120 * u 1 ^ 2 + C.c111 * u 1 * u 2 + C.c102 * u 2 ^ 2

/-- Formal partial derivative `∂C/∂u₁`. -/
def d1 (C : Cubic3 F) (u : Fin 3 → F) : F :=
  C.c210 * u 0 ^ 2 + 2 * C.c120 * u 0 * u 1 + C.c111 * u 0 * u 2 +
  3 * C.c030 * u 1 ^ 2 + 2 * C.c021 * u 1 * u 2 + C.c012 * u 2 ^ 2

/-- Formal partial derivative `∂C/∂u₂`. -/
def d2 (C : Cubic3 F) (u : Fin 3 → F) : F :=
  C.c201 * u 0 ^ 2 + C.c111 * u 0 * u 1 + 2 * C.c102 * u 0 * u 2 +
  C.c021 * u 1 ^ 2 + 2 * C.c012 * u 1 * u 2 + 3 * C.c003 * u 2 ^ 2

theorem euler_identity (C : Cubic3 F) (u : Fin 3 → F) :
    u 0 * C.d0 u + u 1 * C.d1 u + u 2 * C.d2 u = 3 * C.eval u := by
  simp only [eval, d0, d1, d2]; ring

theorem eval_smul (C : Cubic3 F) (a : F) (u : Fin 3 → F) :
    C.eval (a • u) = a ^ 3 * C.eval u := by
  simp only [eval, Pi.smul_apply, smul_eq_mul]; ring

theorem d0_smul (C : Cubic3 F) (a : F) (u : Fin 3 → F) :
    C.d0 (a • u) = a ^ 2 * C.d0 u := by
  simp only [d0, Pi.smul_apply, smul_eq_mul]; ring

theorem d1_smul (C : Cubic3 F) (a : F) (u : Fin 3 → F) :
    C.d1 (a • u) = a ^ 2 * C.d1 u := by
  simp only [d1, Pi.smul_apply, smul_eq_mul]; ring

theorem d2_smul (C : Cubic3 F) (a : F) (u : Fin 3 → F) :
    C.d2 (a • u) = a ^ 2 * C.d2 u := by
  simp only [d2, Pi.smul_apply, smul_eq_mul]; ring

/-- Base change of a ternary cubic along a ring homomorphism `f : F →+* K`. -/
def map (f : F →+* K) (C : Cubic3 F) : Cubic3 K where
  c300 := f C.c300
  c210 := f C.c210
  c201 := f C.c201
  c120 := f C.c120
  c111 := f C.c111
  c102 := f C.c102
  c030 := f C.c030
  c021 := f C.c021
  c012 := f C.c012
  c003 := f C.c003

theorem eval_map (f : F →+* K) (C : Cubic3 F) (u : Fin 3 → F) :
    (C.map f).eval (fun i => f (u i)) = f (C.eval u) := by
  simp only [eval, map, map_add, map_mul, map_pow]

theorem d0_map (f : F →+* K) (C : Cubic3 F) (u : Fin 3 → F) :
    (C.map f).d0 (fun i => f (u i)) = f (C.d0 u) := by
  simp only [d0, map, map_add, map_mul, map_pow, map_ofNat]

theorem d1_map (f : F →+* K) (C : Cubic3 F) (u : Fin 3 → F) :
    (C.map f).d1 (fun i => f (u i)) = f (C.d1 u) := by
  simp only [d1, map, map_add, map_mul, map_pow, map_ofNat]

theorem d2_map (f : F →+* K) (C : Cubic3 F) (u : Fin 3 → F) :
    (C.map f).d2 (fun i => f (u i)) = f (C.d2 u) := by
  simp only [d2, map, map_add, map_mul, map_pow, map_ofNat]

/-- `C` is singular at the projective point `[u]` (`u ≠ 0`) if `C` and all three first
partial derivatives vanish at `u`. -/
def IsSingularAt (C : Cubic3 F) (u : Fin 3 → F) : Prop :=
  u ≠ 0 ∧ C.eval u = 0 ∧ C.d0 u = 0 ∧ C.d1 u = 0 ∧ C.d2 u = 0

/-- The zero ternary cubic. -/
def zero : Cubic3 F := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

end CommRing

section Field

variable {F : Type*} [Field F]

theorem isSingularAt_smul {C : Cubic3 F} {u : Fin 3 → F}
    {a : F} (ha : a ≠ 0) (h : C.IsSingularAt u) : C.IsSingularAt (a • u) := by
  refine ⟨smul_ne_zero ha h.1, ?_, ?_, ?_, ?_⟩
  · rw [eval_smul, h.2.1, mul_zero]
  · rw [d0_smul, h.2.2.1, mul_zero]
  · rw [d1_smul, h.2.2.2.1, mul_zero]
  · rw [d2_smul, h.2.2.2.2, mul_zero]

/-- The ternary cubic `L₁(u) * B₂(u) - L₂(u) * B₁(u)` associated to a quadric pencil
`Qᵢ(x₀, u) = x₀ Lᵢ(u) + Bᵢ(u)`. -/
def pencilCubic (L₁ L₂ : Fin 3 → F) (B₁ B₂ : Quadric F 3) : Cubic3 F where
  c300 := L₁ 0 * B₂ ⟨(0, 0), by decide⟩ - L₂ 0 * B₁ ⟨(0, 0), by decide⟩
  c210 := L₁ 0 * B₂ ⟨(0, 1), by decide⟩ + L₁ 1 * B₂ ⟨(0, 0), by decide⟩ -
          (L₂ 0 * B₁ ⟨(0, 1), by decide⟩ + L₂ 1 * B₁ ⟨(0, 0), by decide⟩)
  c201 := L₁ 0 * B₂ ⟨(0, 2), by decide⟩ + L₁ 2 * B₂ ⟨(0, 0), by decide⟩ -
          (L₂ 0 * B₁ ⟨(0, 2), by decide⟩ + L₂ 2 * B₁ ⟨(0, 0), by decide⟩)
  c120 := L₁ 0 * B₂ ⟨(1, 1), by decide⟩ + L₁ 1 * B₂ ⟨(0, 1), by decide⟩ -
          (L₂ 0 * B₁ ⟨(1, 1), by decide⟩ + L₂ 1 * B₁ ⟨(0, 1), by decide⟩)
  c111 := L₁ 0 * B₂ ⟨(1, 2), by decide⟩ + L₁ 1 * B₂ ⟨(0, 2), by decide⟩ + L₁ 2 * B₂ ⟨(0, 1), by decide⟩ -
          (L₂ 0 * B₁ ⟨(1, 2), by decide⟩ + L₂ 1 * B₁ ⟨(0, 2), by decide⟩ + L₂ 2 * B₁ ⟨(0, 1), by decide⟩)
  c102 := L₁ 0 * B₂ ⟨(2, 2), by decide⟩ + L₁ 2 * B₂ ⟨(0, 2), by decide⟩ -
          (L₂ 0 * B₁ ⟨(2, 2), by decide⟩ + L₂ 2 * B₁ ⟨(0, 2), by decide⟩)
  c030 := L₁ 1 * B₂ ⟨(1, 1), by decide⟩ - L₂ 1 * B₁ ⟨(1, 1), by decide⟩
  c021 := L₁ 1 * B₂ ⟨(1, 2), by decide⟩ + L₁ 2 * B₂ ⟨(1, 1), by decide⟩ -
          (L₂ 1 * B₁ ⟨(1, 2), by decide⟩ + L₂ 2 * B₁ ⟨(1, 1), by decide⟩)
  c012 := L₁ 1 * B₂ ⟨(2, 2), by decide⟩ + L₁ 2 * B₂ ⟨(1, 2), by decide⟩ -
          (L₂ 1 * B₁ ⟨(2, 2), by decide⟩ + L₂ 2 * B₁ ⟨(1, 2), by decide⟩)
  c003 := L₁ 2 * B₂ ⟨(2, 2), by decide⟩ - L₂ 2 * B₁ ⟨(2, 2), by decide⟩

theorem evalQuadric_three_expand (B : Quadric F 3) (u : Fin 3 → F) :
    evalQuadric B u =
      B ⟨(0, 0), by decide⟩ * u 0 ^ 2 + B ⟨(0, 1), by decide⟩ * u 0 * u 1 +
      B ⟨(0, 2), by decide⟩ * u 0 * u 2 + B ⟨(1, 1), by decide⟩ * u 1 ^ 2 +
      B ⟨(1, 2), by decide⟩ * u 1 * u 2 + B ⟨(2, 2), by decide⟩ * u 2 ^ 2 := by
  let L : List (QuadraticMonomial 3) :=
    [⟨(0, 0), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩,
     ⟨(1, 1), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(2, 2), by decide⟩]
  have hnodup : L.Nodup := by decide
  have huniv : (Finset.univ : Finset (QuadraticMonomial 3)) = L.toFinset := by
    ext ⟨⟨a, b⟩, hab⟩; fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simp [L]
  rw [evalQuadric, huniv, List.sum_toFinset _ hnodup]
  simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ring

theorem pencilCubic_eval (L₁ L₂ : Fin 3 → F) (B₁ B₂ : Quadric F 3) (u : Fin 3 → F) :
    (pencilCubic L₁ L₂ B₁ B₂).eval u =
      (∑ i : Fin 3, L₁ i * u i) * evalQuadric B₂ u -
      (∑ i : Fin 3, L₂ i * u i) * evalQuadric B₁ u := by
  rw [evalQuadric_three_expand B₁, evalQuadric_three_expand B₂]
  simp only [eval, pencilCubic, Fin.sum_univ_three]
  ring

/-- If `L₁(u) = L₂(u) = B₁(u) = B₂(u) = 0` at `u ≠ 0`, then `pencilCubic L₁ L₂ B₁ B₂` is
singular at `u`. -/
theorem pencilCubic_singular_of_common_zero (L₁ L₂ : Fin 3 → F) (B₁ B₂ : Quadric F 3)
    {u : Fin 3 → F} (hu : u ≠ 0)
    (hL1 : ∑ i : Fin 3, L₁ i * u i = 0) (hL2 : ∑ i : Fin 3, L₂ i * u i = 0)
    (hB1 : evalQuadric B₁ u = 0) (hB2 : evalQuadric B₂ u = 0) :
    (pencilCubic L₁ L₂ B₁ B₂).IsSingularAt u := by
  rw [evalQuadric_three_expand] at hB1 hB2
  simp only [Fin.sum_univ_three] at hL1 hL2
  refine ⟨hu, ?_, ?_, ?_, ?_⟩
  · simp only [eval, pencilCubic]
    linear_combination (B₂ ⟨(0, 0), by decide⟩ * u 0 ^ 2 + B₂ ⟨(0, 1), by decide⟩ * u 0 * u 1 +
      B₂ ⟨(0, 2), by decide⟩ * u 0 * u 2 + B₂ ⟨(1, 1), by decide⟩ * u 1 ^ 2 +
      B₂ ⟨(1, 2), by decide⟩ * u 1 * u 2 + B₂ ⟨(2, 2), by decide⟩ * u 2 ^ 2) * hL1 -
      (B₁ ⟨(0, 0), by decide⟩ * u 0 ^ 2 + B₁ ⟨(0, 1), by decide⟩ * u 0 * u 1 +
      B₁ ⟨(0, 2), by decide⟩ * u 0 * u 2 + B₁ ⟨(1, 1), by decide⟩ * u 1 ^ 2 +
      B₁ ⟨(1, 2), by decide⟩ * u 1 * u 2 + B₁ ⟨(2, 2), by decide⟩ * u 2 ^ 2) * hL2
  · simp only [d0, pencilCubic]
    linear_combination (2 * B₂ ⟨(0, 0), by decide⟩ * u 0 + B₂ ⟨(0, 1), by decide⟩ * u 1 +
      B₂ ⟨(0, 2), by decide⟩ * u 2) * hL1 + L₁ 0 * hB2 -
      (2 * B₁ ⟨(0, 0), by decide⟩ * u 0 + B₁ ⟨(0, 1), by decide⟩ * u 1 +
      B₁ ⟨(0, 2), by decide⟩ * u 2) * hL2 - L₂ 0 * hB1
  · simp only [d1, pencilCubic]
    linear_combination (B₂ ⟨(0, 1), by decide⟩ * u 0 + 2 * B₂ ⟨(1, 1), by decide⟩ * u 1 +
      B₂ ⟨(1, 2), by decide⟩ * u 2) * hL1 + L₁ 1 * hB2 -
      (B₁ ⟨(0, 1), by decide⟩ * u 0 + 2 * B₁ ⟨(1, 1), by decide⟩ * u 1 +
      B₁ ⟨(1, 2), by decide⟩ * u 2) * hL2 - L₂ 1 * hB1
  · simp only [d2, pencilCubic]
    linear_combination (B₂ ⟨(0, 2), by decide⟩ * u 0 + B₂ ⟨(1, 2), by decide⟩ * u 1 +
      2 * B₂ ⟨(2, 2), by decide⟩ * u 2) * hL1 + L₁ 2 * hB2 -
      (B₁ ⟨(0, 2), by decide⟩ * u 0 + B₁ ⟨(1, 2), by decide⟩ * u 1 +
      2 * B₁ ⟨(2, 2), by decide⟩ * u 2) * hL2 - L₂ 2 * hB1

end Field

end Cubic3

/-! ### Arc Invariance and RNC Elimination Helpers -/

section ArcHelpers

variable {F : Type*} [Field F] [DecidableEq F]

/-- Applying an invertible linear map preserves `IsArc`. -/
theorem IsArc.map_linearEquiv {r : ℕ} {S : Finset (Fin r → F)} (harc : IsArc F S)
    (M : (Fin r → F) ≃ₗ[F] (Fin r → F)) :
    IsArc F (S.image M) := by
  intro U hU hUcard
  let V : Finset (Fin r → F) := U.image M.symm
  have hVsub : V ⊆ S := by
    intro v hv
    obtain ⟨u, huU, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp (hU huU)
    simpa using hwS
  have hVcard : V.card = U.card := Finset.card_image_of_injective U M.symm.injective
  have hVli := harc V hVsub (hVcard.le.trans hUcard)
  let e : U ≃ V := Equiv.ofBijective (fun u => ⟨M.symm u.1, Finset.mem_image_of_mem M.symm u.2⟩)
    ⟨fun a b h => Subtype.ext (M.symm.injective (congrArg Subtype.val h)),
     fun v => by obtain ⟨u, hu, hu_eq⟩ := Finset.mem_image.mp v.2; exact ⟨⟨u, hu⟩, Subtype.ext hu_eq⟩⟩
  have hli' : LinearIndependent F (fun u : U => M.symm u.1) := hVli.comp e e.injective
  have heq : (fun u : U => u.1) = M ∘ (fun u : U => M.symm u.1) := by
    funext u; simp
  rw [heq]
  exact hli'.map' M.toLinearMap M.ker

/-- Nonzero rescaling of each vector in an arc preserves `IsArc` (for `r ≥ 2`). -/
theorem IsArc.rescale {r : ℕ} (hr : 2 ≤ r) {S : Finset (Fin r → F)} (harc : IsArc F S)
    (f : (Fin r → F) → F) (hf : ∀ v ∈ S, f v ≠ 0) :
    Set.InjOn (fun v => f v • v) (S : Set (Fin r → F)) ∧
    IsArc F (S.image (fun v => f v • v)) := by
  have hinj : Set.InjOn (fun v => f v • v) (S : Set (Fin r → F)) := by
    intro v hv w hw hvw
    by_contra hne
    have hpair : ({v, w} : Finset (Fin r → F)) ⊆ S := by
      intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hli := harc {v, w} hpair (by rw [Finset.card_pair hne]; exact hr)
    let xv : ({v, w} : Finset (Fin r → F)) := ⟨v, by simp⟩
    let xw : ({v, w} : Finset (Fin r → F)) := ⟨w, by simp⟩
    have hxne : xv ≠ xw := fun h => hne (congrArg Subtype.val h)
    have huniv : (Finset.univ : Finset ({v, w} : Finset (Fin r → F))) = {xv, xw} := by
      ext ⟨x, hx⟩; simp [xv, xw] at hx ⊢; tauto
    have h0 := Fintype.linearIndependent_iff.mp hli (fun x => if x = xv then f v else -f w) (by
      rw [huniv, Finset.sum_pair hxne]; simp [hxne.symm, xv, xw, hvw]) xv
    simp only [ite_true] at h0
    exact hf v hv h0
  refine ⟨hinj, fun U hU hUcard => ?_⟩
  let V : Finset (Fin r → F) := S.filter (fun v => f v • v ∈ U)
  have hVU : V.image (fun v => f v • v) = U := by
    ext u; simp only [Finset.mem_image, Finset.mem_filter, V]
    constructor
    · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv
    · intro hu; obtain ⟨v, hvS, rfl⟩ := Finset.mem_image.mp (hU hu); exact ⟨v, ⟨hvS, hu⟩, rfl⟩
  have hVcard : V.card = U.card := by
    rw [← hVU, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset _ _))]
  have hVli := harc V (Finset.filter_subset _ _) (hVcard.le.trans hUcard)
  let e : V ≃ U := Equiv.ofBijective (fun v => ⟨f v.1 • v.1, (Finset.mem_filter.mp v.2).2⟩)
    ⟨fun a b h => Subtype.ext (hinj (Finset.mem_filter.mp a.2).1 (Finset.mem_filter.mp b.2).1
        (congrArg Subtype.val h)),
     fun u => by
       have hu : u.1 ∈ V.image (fun v => f v • v) := hVU.symm ▸ u.2
       obtain ⟨v, hv, hvu⟩ := Finset.mem_image.mp hu
       exact ⟨⟨v, hv⟩, Subtype.ext hvu⟩⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc u
  have hrel : ∑ v : V, (c (e v) * f v.1) • v.1 = 0 := by
    rw [← Equiv.sum_comp e] at hc
    rw [← hc]
    refine Finset.sum_congr rfl fun v _ => by
      change (c (e v) * f v.1) • v.1 = c (e v) • (f v.1 • v.1)
      rw [mul_smul]
  have h0 := Fintype.linearIndependent_iff.mp hVli _ hrel (e.symm u)
  have hfv : f (e.symm u).1 ≠ 0 := hf _ (Finset.mem_filter.mp (e.symm u).2).1
  simpa using (mul_eq_zero.mp h0).resolve_right hfv

/-- In an arc `S ⊂ F⁴` containing `P = ![1, 0, 0, 0]`, every `v ∈ S.erase P` has `projFromE0 v ≠ 0`. -/
theorem projFromE0_ne_zero_of_mem_erase {S : Finset (Fin 4 → F)}
    (harc : IsArc F S) (hP : (![1, 0, 0, 0] : Fin 4 → F) ∈ S)
    {v : Fin 4 → F} (hv : v ∈ S.erase ![1, 0, 0, 0]) : projFromE0 v ≠ 0 := by
  intro h0
  have hvP := (Finset.mem_erase.mp hv).1
  have hvS := (Finset.mem_erase.mp hv).2
  have hv_sc : v = v 0 • ![1, 0, 0, 0] := by
    funext i; fin_cases i
    · simp
    · simpa [projFromE0] using congrFun h0 0
    · simpa [projFromE0] using congrFun h0 1
    · simpa [projFromE0] using congrFun h0 2
  have hpair : ({![1, 0, 0, 0], v} : Finset (Fin 4 → F)) ⊆ S := by
    intro x hx; rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hli := harc _ hpair (by rw [Finset.card_pair (Ne.symm hvP)]; decide)
  let xP : ({![1, 0, 0, 0], v} : Finset (Fin 4 → F)) := ⟨![1, 0, 0, 0], by simp⟩
  let xv : ({![1, 0, 0, 0], v} : Finset (Fin 4 → F)) := ⟨v, by simp⟩
  have hxne : xP ≠ xv := fun h => hvP (congrArg Subtype.val h).symm
  have huniv : (Finset.univ : Finset ({![1, 0, 0, 0], v} : Finset (Fin 4 → F))) = {xP, xv} := by
    ext ⟨x, hx⟩; simp [xP, xv] at hx ⊢; tauto
  have h0' := Fintype.linearIndependent_iff.mp hli (fun x => if x = xP then v 0 else -1) (by
    rw [huniv, Finset.sum_pair hxne]
    simp only [ite_true, ite_false, hxne.symm, neg_smul, one_smul]
    change v 0 • ![1, 0, 0, 0] + -v = 0
    rw [← sub_eq_add_neg, sub_eq_zero]; exact hv_sc.symm) xv
  simp [hxne.symm] at h0'

/-- Applying an invertible linear map `M` to a set `S ⊂ F^4` preserves the rank of
`quadraticEvaluation`. -/
theorem quadraticEvaluation_finrank_map_linearEquiv {S : Finset (Fin 4 → F)}
    (M : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F)) :
    Module.finrank F (quadraticEvaluation (fun x : S.image M => x.1)).range =
      Module.finrank F (quadraticEvaluation (fun x : S => x.1)).range := by
  let e : S ≃ S.image M := Equiv.ofBijective (fun x => ⟨M x.1, Finset.mem_image_of_mem M x.2⟩)
    ⟨fun a b h => Subtype.ext (M.injective (congrArg Subtype.val h)),
     fun y => by obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.2; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  have h1 : Module.finrank F (quadraticEvaluation (fun x : S.image M => x.1)).range =
      Module.finrank F (quadraticEvaluation (fun x : S => M x.1)).range := by
    let ψ : (S.image M → F) ≃ₗ[F] (S → F) := LinearEquiv.funCongrLeft F F e
    have hmap : Submodule.map ψ.toLinearMap (quadraticEvaluation (fun x : S.image M => x.1)).range =
        (quadraticEvaluation (fun x : S => M x.1)).range := by
      ext g; simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨_, ⟨Q, rfl⟩, rfl⟩; exact ⟨Q, by funext x; rfl⟩
      · rintro ⟨Q, rfl⟩; exact ⟨_, ⟨Q, rfl⟩, by funext x; rfl⟩
    rw [← hmap]; exact (LinearEquiv.finrank_map_eq ψ _).symm
  rw [h1]
  have hgen : generatedCode (fun x : S => M x.1) = generatedCode (fun x : S => x.1) := by
    have hle : ∀ (N : (Fin 4 → F) →ₗ[F] (Fin 4 → F)) (w : S → Fin 4 → F),
        generatedCode (fun x => N (w x)) ≤ generatedCode w := by
      intro N w
      rw [generatedCode, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have hrep : (fun x : S => N (w x) i) = ∑ j : Fin 4, N (Pi.single j 1) i • (fun x : S => w x j) := by
        funext x
        have hwx : w x = ∑ j : Fin 4, w x j • Pi.single j (1 : F) := by
          funext k; simp [Pi.single_apply]
        conv_lhs => rw [hwx, map_sum]
        simp [map_smul, Finset.sum_apply, mul_comm]
      change (fun x : S => N (w x) i) ∈ generatedCode w
      rw [hrep]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    refine le_antisymm (hle M.toLinearMap _) ?_
    have h2 := hle M.symm.toLinearMap (fun x : S => M x.1)
    simpa only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] using h2
  rw [quadraticEvaluation_range_eq_schurSquare, quadraticEvaluation_range_eq_schurSquare, hgen]

/-- Any subset `S ⊆ rationalNormalCone 3` has at least `3` linearly independent quadrics
vanishing on it (the three `2 × 2` minors of the catalecticant matrix), hence `h(S) ≤ 7`. -/
theorem quadric_nullity_ge_three_of_subset_rnc3 {S : Finset (Fin 4 → F)}
    (hsub : ∀ v ∈ S, v ∈ rationalNormalCone 3) :
    3 ≤ Module.finrank F (quadraticEvaluation (fun x : S => x.1)).ker := by
  let M0 : Quadric F 4 := fun m =>
    if m.1 = (0, 2) then 1 else if m.1 = (1, 1) then -1 else 0
  let M1 : Quadric F 4 := fun m =>
    if m.1 = (0, 3) then 1 else if m.1 = (1, 2) then -1 else 0
  let M2 : Quadric F 4 := fun m =>
    if m.1 = (1, 3) then 1 else if m.1 = (2, 2) then -1 else 0
  have hli : LinearIndependent F ![M0, M1, M2] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h02 := congrFun hc ⟨(0, 2), by decide⟩
    have h03 := congrFun hc ⟨(0, 3), by decide⟩
    have h13 := congrFun hc ⟨(1, 3), by decide⟩
    simp [Fin.sum_univ_three, M0, M1, M2] at h02 h03 h13
    fin_cases i <;> assumption
  have hvan : ∀ (Q : Quadric F 4), Q ∈ ({M0, M1, M2} : Set (Quadric F 4)) →
      Q ∈ (quadraticEvaluation (fun x : S => x.1)).ker := by
    intro Q hQ
    rw [LinearMap.mem_ker]
    funext ⟨v, hv⟩
    rcases hsub v hv with ⟨a, t, hv_eq⟩ | hv_inf
    · let L4 : List (QuadraticMonomial 4) :=
        [⟨(0, 0), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
         ⟨(1, 1), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 2), by decide⟩,
         ⟨(2, 3), by decide⟩, ⟨(3, 3), by decide⟩]
      have hnodup : L4.Nodup := by decide
      have huniv : (Finset.univ : Finset (QuadraticMonomial 4)) = L4.toFinset := by
        ext ⟨⟨i, j⟩, hij⟩; fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [L4]
      simp only [quadraticEvaluation, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
        evalQuadric, huniv, List.sum_toFinset _ hnodup]
      rcases hQ with rfl | rfl | rfl <;> simp [L4, M0, M1, M2, hv_eq] <;> ring
    · let L4 : List (QuadraticMonomial 4) :=
        [⟨(0, 0), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
         ⟨(1, 1), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 2), by decide⟩,
         ⟨(2, 3), by decide⟩, ⟨(3, 3), by decide⟩]
      have hnodup : L4.Nodup := by decide
      have huniv : (Finset.univ : Finset (QuadraticMonomial 4)) = L4.toFinset := by
        ext ⟨⟨i, j⟩, hij⟩; fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [L4]
      have hv0 : v 0 = 0 := hv_inf 0 (by decide)
      have hv1 : v 1 = 0 := hv_inf 1 (by decide)
      have hv2 : v 2 = 0 := hv_inf 2 (by decide)
      simp only [quadraticEvaluation, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply,
        evalQuadric, huniv, List.sum_toFinset _ hnodup]
      rcases hQ with rfl | rfl | rfl <;> simp [L4, M0, M1, M2, hv0, hv1, hv2]
  have hle : Submodule.span F (Set.range ![M0, M1, M2]) ≤
      (quadraticEvaluation (fun x : S => x.1)).ker := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hvan _ (by fin_cases i <;> simp)
  calc 3 = Module.finrank F (Submodule.span F (Set.range ![M0, M1, M2])) := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
    _ ≤ Module.finrank F (quadraticEvaluation (fun x : S => x.1)).ker := Submodule.finrank_mono hle

/-- **Twisted-cubic elimination (`d = 3`):** If an arc `S ⊂ F⁴` with `h(S) = 8` contains at least
`(q + 3)/2` projectively distinct points on a twisted cubic `M(R₃)`, then under `(HR3)` and
odd `q ≥ 205` we obtain a contradiction. -/
theorem elim_rnc3_subset {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) (hq : 205 ≤ Fintype.card F) (hHR3 : HypothesisHR3.{u})
    {S : Finset (Fin 4 → F)} (harc : IsArc F S)
    (hrank : Module.finrank F (quadraticEvaluation (fun x : S => x.1)).range = 8)
    (M : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F))
    (T : Finset (Option F)) (hT : (Fintype.card F + 3) / 2 ≤ T.card)
    (hmem : ∀ t ∈ T, ∃ c : F, c ≠ 0 ∧ c • M (rncPoint F 4 t) ∈ S) : False := by
  classical
  let S₁ := S.image M.symm
  have harc1 : IsArc F S₁ := harc.map_linearEquiv M.symm
  have hrank1 : Module.finrank F (quadraticEvaluation (fun x : S₁ => x.1)).range = 8 := by
    rw [quadraticEvaluation_finrank_map_linearEquiv, hrank]
  by_cases hall : ∀ v ∈ S₁, v ∈ rationalNormalCone 3
  · have hker := quadric_nullity_ge_three_of_subset_rnc3 hall
    have hnull := quadraticEvaluation_rank_nullity (fun x : S₁ => x.1)
    have h10 : Fintype.card (QuadraticMonomial 4) = 10 := by decide
    rw [h10, hrank1] at hnull
    omega
  · push Not at hall
    obtain ⟨Q, hQS1, hQnot⟩ := hall
    choose cf hcf_ne hcf_mem using hmem
    have hcf_in : ∀ t (ht : t ∈ T), cf t ht • rncPoint F 4 t ∈ S₁ := fun t ht => by
      have : M.symm (cf t ht • M (rncPoint F 4 t)) ∈ S₁ := Finset.mem_image_of_mem M.symm (hcf_mem t ht)
      simpa using this
    have hrnc_inj : ∀ t₁ (h1 : t₁ ∈ T) t₂ (h2 : t₂ ∈ T),
        cf t₁ h1 • rncPoint F 4 t₁ = cf t₂ h2 • rncPoint F 4 t₂ → t₁ = t₂ := by
      intro t₁ h1 t₂ h2 heq
      by_contra hne
      have h0 : rncPoint F 4 t₁ = ((cf t₁ h1)⁻¹ * cf t₂ h2) • rncPoint F 4 t₂ := by
        have := congrArg ((cf t₁ h1)⁻¹ • ·) heq
        simpa [smul_smul, inv_mul_cancel₀ (hcf_ne t₁ h1)] using this
      cases t₁ with
      | none =>
        cases t₂ with
        | none => exact hne rfl
        | some x =>
          have h00 := congrFun h0 0; simp [rncPoint] at h00
          rcases h00 with h1' | h2'
          · exact hcf_ne none h1 h1'
          · exact hcf_ne (some x) h2 h2'
      | some x =>
        cases t₂ with
        | none =>
          have h00 := congrFun h0 0; simp [rncPoint] at h00
        | some y =>
          have h00 := congrFun h0 0; simp [rncPoint] at h00
          have h11 := congrFun h0 1; simp [rncPoint, ← h00] at h11
          exact hne (congrArg some h11)
    let scale : (Fin 4 → F) → F := fun v =>
      if h : ∃ t : Option F, ∃ ht : t ∈ T, v = cf t ht • rncPoint F 4 t then
        (cf h.choose h.choose_spec.choose)⁻¹
      else 1
    have hscale_ne : ∀ v ∈ S₁, scale v ≠ 0 := fun v _ => by
      dsimp only [scale]; split_ifs with h
      · exact inv_ne_zero (hcf_ne _ _)
      · exact one_ne_zero
    have harc2 : IsArc F (S₁.image (fun v => scale v • v)) :=
      (harc1.rescale (by decide) scale hscale_ne).2
    have hsub2 : T.image (rncPoint F 4) ∪ {Q} ⊆ S₁.image (fun v => scale v • v) := by
      intro v hv
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hv
      rcases hv with ⟨t, ht, hv_eq⟩ | hvQ
      · subst hv_eq
        refine Finset.mem_image.mpr ⟨cf t ht • rncPoint F 4 t, hcf_in t ht, ?_⟩
        dsimp only [scale]
        split_ifs with hex
        · have hspec := hex.choose_spec.choose_spec
          have ht_eq : hex.choose = t := hrnc_inj _ _ _ _ hspec.symm
          have h1 := congrArg ((cf hex.choose hex.choose_spec.choose)⁻¹ • ·) hspec
          rw [inv_smul_smul₀ (hcf_ne _ _)] at h1
          rw [h1, ht_eq]
        · exact (hex ⟨t, ht, rfl⟩).elim
      · rw [hvQ]
        refine Finset.mem_image.mpr ⟨Q, hQS1, ?_⟩
        dsimp only [scale]
        split_ifs with hex
        · exfalso; apply hQnot
          rcases hex with ⟨t', ht', hspec⟩
          cases t' with
          | none =>
            right; intro i hi
            have hi' : (i : ℕ) ≠ 3 := by omega
            have := congrFun hspec i
            simpa [rncPoint, hi'] using this
          | some x =>
            left; refine ⟨cf (some x) ht', x, fun i => ?_⟩
            simpa [rncPoint] using congrFun hspec i
        · exact one_smul F Q
    have harc_sub : IsArc F (T.image (rncPoint F 4) ∪ {Q}) :=
      fun U hU hc => harc2 U (hU.trans hsub2) hc
    have hbound := fan_free_rnc_extension_bound hodd hq hHR3 (d := 3) le_rfl T Q hQnot harc_sub
    omega

/-- **Lifted `R₄` elimination (`d = 4`):** If an arc `S ⊂ F⁴` contains at least `(q + 5)/2`
distinct points proportional to `π (rncPoint F 5 t)` (`t ∈ T`), where `π : F⁵ →ₗ F⁴` has
1D kernel `F • Q` with `Q ∉ rationalNormalCone 4`, then under `(HR3)` and odd `q ≥ 205`
we obtain a contradiction. -/
theorem elim_lifted_rnc4 {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) (hq : 205 ≤ Fintype.card F) (hHR3 : HypothesisHR3.{u})
    {S : Finset (Fin 4 → F)} (harc : IsArc F S)
    (π : (Fin 5 → F) →ₗ[F] (Fin 4 → F)) (Q : Fin 5 → F) (hQ : Q ∉ rationalNormalCone 4)
    (hker : ∀ v, π v = 0 ↔ ∃ c : F, v = c • Q)
    (T : Finset (Option F)) (hT : (Fintype.card F + 5) / 2 ≤ T.card)
    (hmem : ∀ t ∈ T, ∃ c : F, c ≠ 0 ∧ c • π (rncPoint F 5 t) ∈ S)
    (hinj : ∀ t₁ ∈ T, ∀ t₂ ∈ T, ∀ a : F, a ≠ 0 →
      π (rncPoint F 5 t₁) = a • π (rncPoint F 5 t₂) → t₁ = t₂) : False := by
  classical
  choose cf hcf_ne hcf_mem using hmem
  let scale : (Fin 4 → F) → F := fun v =>
    if h : ∃ t : Option F, ∃ ht : t ∈ T, v = cf t ht • π (rncPoint F 5 t) then
      (cf h.choose h.choose_spec.choose)⁻¹
    else 1
  have hscale_ne : ∀ v ∈ S, scale v ≠ 0 := fun v _ => by
    dsimp only [scale]; split_ifs with h
    · exact inv_ne_zero (hcf_ne _ _)
    · exact one_ne_zero
  let S_sc := S.image (fun v => scale v • v)
  have harc_sc : IsArc F S_sc := (harc.rescale (by decide) scale hscale_ne).2
  have hproj_mem : ∀ t ∈ T, π (rncPoint F 5 t) ∈ S_sc := fun t ht => by
    refine Finset.mem_image.mpr ⟨cf t ht • π (rncPoint F 5 t), hcf_mem t ht, ?_⟩
    dsimp only [scale]
    split_ifs with hex
    · have hspec := hex.choose_spec.choose_spec
      have ht_eq : hex.choose = t := by
        have hratio : π (rncPoint F 5 t) = ((cf t ht)⁻¹ * cf hex.choose hex.choose_spec.choose) •
            π (rncPoint F 5 hex.choose) := by
          have := congrArg ((cf t ht)⁻¹ • ·) hspec
          simpa [smul_smul, inv_mul_cancel₀ (hcf_ne t ht)] using this
        exact (hinj t ht hex.choose hex.choose_spec.choose _
          (mul_ne_zero (inv_ne_zero (hcf_ne t ht)) (hcf_ne _ _)) hratio).symm
      have h1 := congrArg ((cf hex.choose hex.choose_spec.choose)⁻¹ • ·) hspec
      rw [inv_smul_smul₀ (hcf_ne _ _)] at h1
      rw [h1, ht_eq]
    · exact (hex ⟨t, ht, rfl⟩).elim
  have hproj_inj : Set.InjOn (fun t => π (rncPoint F 5 t)) (T : Set (Option F)) :=
    fun t₁ h1 t₂ h2 heq => hinj t₁ h1 t₂ h2 1 one_ne_zero (by simpa using heq)
  have harc5 := singular_lift_arc_property (k := 4) (by decide) π Q hQ hker S_sc harc_sc T
    hproj_mem hproj_inj
  have hbound := fan_free_rnc_extension_bound hodd hq hHR3 (d := 4) (by decide) T Q hQ harc5
  omega

/-- Extract `(L, B)` from a quadric `Q : Quadric F 4` vanishing at `![1, 0, 0, 0]`. -/
def quadric4L (Q : Quadric F 4) : Fin 3 → F :=
  ![Q ⟨(0, 1), by decide⟩, Q ⟨(0, 2), by decide⟩, Q ⟨(0, 3), by decide⟩]

def quadric4B (Q : Quadric F 4) : Quadric F 3 :=
  fun m => Q ⟨(m.1.1.succ, m.1.2.succ), Fin.succ_le_succ_iff.mpr m.2⟩

theorem evalQuadric4_of_vanish_e0 (Q : Quadric F 4) (hP : evalQuadric Q ![1, 0, 0, 0] = 0)
    (v : Fin 4 → F) :
    evalQuadric Q v =
      v 0 * (∑ i : Fin 3, quadric4L Q i * projFromE0 v i) +
      evalQuadric (quadric4B Q) (projFromE0 v) := by
  let L4 : List (QuadraticMonomial 4) :=
    [⟨(0, 0), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
     ⟨(1, 1), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 2), by decide⟩,
     ⟨(2, 3), by decide⟩, ⟨(3, 3), by decide⟩]
  have hnodup : L4.Nodup := by decide
  have huniv : (Finset.univ : Finset (QuadraticMonomial 4)) = L4.toFinset := by
    ext ⟨⟨a, b⟩, hab⟩; fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simp [L4]
  have h00 : Q ⟨(0, 0), by decide⟩ = 0 := by
    rw [evalQuadric, huniv, List.sum_toFinset _ hnodup] at hP
    simpa [L4] using hP
  rw [evalQuadric, huniv, List.sum_toFinset _ hnodup, Cubic3.evalQuadric_three_expand]
  simp [L4, h00, Fin.sum_univ_three, quadric4L, quadric4B, projFromE0]
  ring

theorem quadric4_eq_zero_of_LB_zero (Q : Quadric F 4) (hP : evalQuadric Q ![1, 0, 0, 0] = 0)
    (hL : quadric4L Q = 0) (hB : quadric4B Q = 0) : Q = 0 := by
  let L4 : List (QuadraticMonomial 4) :=
    [⟨(0, 0), by decide⟩, ⟨(0, 1), by decide⟩, ⟨(0, 2), by decide⟩, ⟨(0, 3), by decide⟩,
     ⟨(1, 1), by decide⟩, ⟨(1, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(2, 2), by decide⟩,
     ⟨(2, 3), by decide⟩, ⟨(3, 3), by decide⟩]
  have hnodup : L4.Nodup := by decide
  have huniv : (Finset.univ : Finset (QuadraticMonomial 4)) = L4.toFinset := by
    ext ⟨⟨a, b⟩, hab⟩; fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | simp [L4]
  have h00 : Q ⟨(0, 0), by decide⟩ = 0 := by
    rw [evalQuadric, huniv, List.sum_toFinset _ hnodup] at hP
    simpa [L4] using hP
  funext ⟨⟨i, j⟩, hij⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | skip
  · exact h00
  · exact congrFun hL 0
  · exact congrFun hL 1
  · exact congrFun hL 2
  · exact congrFun hB ⟨(0, 0), by decide⟩
  · exact congrFun hB ⟨(0, 1), by decide⟩
  · exact congrFun hB ⟨(0, 2), by decide⟩
  · exact congrFun hB ⟨(1, 1), by decide⟩
  · exact congrFun hB ⟨(1, 2), by decide⟩
  · exact congrFun hB ⟨(2, 2), by decide⟩

end ArcHelpers

/-! ### Smooth Conic Helpers & Quadric Pullback/Descent -/

section SmoothConicHelpers

variable {F : Type*} [Field F] [DecidableEq F]

/-- Every nonzero `u : Fin 3 → F` on the standard conic `u 0 * u 2 - u 1 ^ 2 = 0` is a nonzero
scalar multiple of `rncPoint F 3 t` for a unique `t : Option F`. -/
def conicParam (u : Fin 3 → F) : Option F :=
  if u 0 = 0 then none else some (u 1 / u 0)

theorem conicParam_spec {u : Fin 3 → F} (hu : u ≠ 0) (hcon : u 0 * u 2 - u 1 ^ 2 = 0) :
    ∃ c : F, c ≠ 0 ∧ u = c • rncPoint F 3 (conicParam u) := by
  dsimp only [conicParam]
  by_cases h0 : u 0 = 0
  · rw [if_pos h0]
    have h1 : u 1 = 0 := by
      rw [h0, zero_mul, zero_sub, neg_eq_zero] at hcon
      exact sq_eq_zero_iff.mp hcon
    have h2 : u 2 ≠ 0 := by
      intro h2; apply hu; funext i; fin_cases i <;> assumption
    refine ⟨u 2, h2, funext fun i => by fin_cases i <;> simp [rncPoint, h0, h1]⟩
  · rw [if_neg h0]
    refine ⟨u 0, h0, funext fun i => by
      fin_cases i
      · simp [rncPoint]
      · simp [rncPoint, mul_div_cancel₀ _ h0]
      · change u 2 = u 0 * (u 1 / u 0) ^ 2
        field_simp [h0]; linear_combination hcon⟩

/-- Every ternary quadric vanishing on `≥ 5` projectively distinct points of the standard conic
`u 0 * u 2 - u 1 ^ 2 = 0` is a scalar multiple of `u 0 * u 2 - u 1 ^ 2`. -/
theorem quadric_eq_smul_conic_of_card_ge_five
    (B : Quadric F 3) (T : Finset (Option F)) (hT : 5 ≤ T.card)
    (hvan : ∀ t ∈ T, evalQuadric B (rncPoint F 3 t) = 0) :
    ∃ α : F, ∀ u : Fin 3 → F, evalQuadric B u = α * (u 0 * u 2 - u 1 ^ 2) := by
  let b : F[X] :=
    C (B ⟨(2, 2), by decide⟩) * X ^ 4 + C (B ⟨(1, 2), by decide⟩) * X ^ 3 +
    C (B ⟨(0, 2), by decide⟩ + B ⟨(1, 1), by decide⟩) * X ^ 2 +
    C (B ⟨(0, 1), by decide⟩) * X + C (B ⟨(0, 0), by decide⟩)
  have hb_eval : ∀ x : F, b.eval x = evalQuadric B (rncPoint F 3 (some x)) := fun x => by
    rw [Cubic3.evalQuadric_three_expand]
    simp [b, rncPoint]
    ring
  have hb_deg : b.natDegree ≤ 4 := by dsimp only [b]; compute_degree!
  let Tfin : Finset F := (T.erase none).image (fun t => t.getD 0)
  have hTfin_card : 4 ≤ Tfin.card := by
    have h1 := Finset.pred_card_le_card_erase (s := T) (a := none)
    have hinj : Set.InjOn (fun t : Option F => t.getD 0) ((T.erase none) : Set (Option F)) := by
      intro a ha b hb hab
      cases a with
      | none => exact ((Finset.mem_erase.mp ha).1 rfl).elim
      | some x => cases b with
        | none => exact ((Finset.mem_erase.mp hb).1 rfl).elim
        | some y => simpa using hab
    dsimp only [Tfin]; rw [Finset.card_image_of_injOn hinj]; omega
  have hb0 : b = 0 := by
    by_cases hnone : none ∈ T
    · have h22 : B ⟨(2, 2), by decide⟩ = 0 := by
        have h := hvan none hnone
        rw [Cubic3.evalQuadric_three_expand] at h
        simpa [rncPoint] using h
      have hb_deg3 : b.natDegree ≤ 3 := by
        have : b = C (B ⟨(1, 2), by decide⟩) * X ^ 3 +
            C (B ⟨(0, 2), by decide⟩ + B ⟨(1, 1), by decide⟩) * X ^ 2 +
            C (B ⟨(0, 1), by decide⟩) * X + C (B ⟨(0, 0), by decide⟩) := by
          dsimp only [b]; rw [h22]; simp
        rw [this]; compute_degree!
      by_contra hne
      have hle := card_finset_roots_le_deg hne hb_deg3 Tfin fun x hx => by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
        cases t with
        | none => exact ((Finset.mem_erase.mp ht).1 rfl).elim
        | some y => rw [hb_eval]; exact hvan (some y) (Finset.mem_erase.mp ht).2
      omega
    · have h5 : 5 ≤ Tfin.card := by
        have h1 : T.erase none = T := Finset.erase_eq_of_notMem hnone
        have hinj : Set.InjOn (fun t : Option F => t.getD 0) (T : Set (Option F)) := by
          intro a ha b hb hab
          cases a with
          | none => exact (hnone ha).elim
          | some x => cases b with
            | none => exact (hnone hb).elim
            | some y => simpa using hab
        dsimp only [Tfin]; rw [h1, Finset.card_image_of_injOn hinj]; exact hT
      by_contra hne
      have hle := card_finset_roots_le_deg hne hb_deg Tfin fun x hx => by
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
        cases t with
        | none => exact ((Finset.mem_erase.mp ht).1 rfl).elim
        | some y => rw [hb_eval]; exact hvan (some y) (Finset.mem_erase.mp ht).2
      omega
  have hc0 : B ⟨(0, 0), by decide⟩ = 0 := by
    have := congrArg (fun p : F[X] => p.coeff 0) hb0
    simp only [b, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at this
    simpa using this
  have hc1 : B ⟨(0, 1), by decide⟩ = 0 := by
    have := congrArg (fun p : F[X] => p.coeff 1) hb0
    simp only [b, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at this
    simpa using this
  have hc2 : B ⟨(0, 2), by decide⟩ + B ⟨(1, 1), by decide⟩ = 0 := by
    have := congrArg (fun p : F[X] => p.coeff 2) hb0
    simp only [b, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at this
    simpa using this
  have hc3 : B ⟨(1, 2), by decide⟩ = 0 := by
    have := congrArg (fun p : F[X] => p.coeff 3) hb0
    simp only [b, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at this
    simpa using this
  have hc4 : B ⟨(2, 2), by decide⟩ = 0 := by
    have := congrArg (fun p : F[X] => p.coeff 4) hb0
    simp only [b, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at this
    simpa using this
  refine ⟨B ⟨(0, 2), by decide⟩, fun u => ?_⟩
  rw [Cubic3.evalQuadric_three_expand]
  rw [hc0, hc1, hc3, hc4]
  have h11 : B ⟨(1, 1), by decide⟩ = -B ⟨(0, 2), by decide⟩ := by linear_combination hc2
  rw [h11]; ring

/-- Lift a linear equiv `T : (Fin 3 → F) ≃ₗ (Fin 3 → F)` to `id ⊕ T : (Fin 4 → F) ≃ₗ (Fin 4 → F)`
preserving `![1, 0, 0, 0]`. -/
def liftEquiv3to4 (T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) :
    (Fin 4 → F) ≃ₗ[F] (Fin 4 → F) :=
  { toFun := fun v => ![v 0, T (projFromE0 v) 0, T (projFromE0 v) 1, T (projFromE0 v) 2]
    invFun := fun v => ![v 0, T.symm (projFromE0 v) 0, T.symm (projFromE0 v) 1, T.symm (projFromE0 v) 2]
    map_add' := fun x y => by
      have hproj : projFromE0 (x + y) = projFromE0 x + projFromE0 y := by
        funext i; fin_cases i <;> rfl
      funext i; fin_cases i <;> simp [hproj, map_add]
    map_smul' := fun c x => by
      have hproj : projFromE0 (c • x) = c • projFromE0 x := by
        funext i; fin_cases i <;> rfl
      funext i; fin_cases i <;> simp [hproj, map_smul]
    left_inv := fun v => by
      have hproj : projFromE0 ![v 0, T (projFromE0 v) 0, T (projFromE0 v) 1, T (projFromE0 v) 2] =
          T (projFromE0 v) := by funext i; fin_cases i <;> rfl
      dsimp only
      rw [hproj, T.symm_apply_apply]
      funext i; fin_cases i <;> rfl
    right_inv := fun v => by
      have hproj : projFromE0 ![v 0, T.symm (projFromE0 v) 0, T.symm (projFromE0 v) 1, T.symm (projFromE0 v) 2] =
          T.symm (projFromE0 v) := by funext i; fin_cases i <;> rfl
      dsimp only
      rw [hproj, T.apply_symm_apply]
      funext i; fin_cases i <;> rfl }

/-- Pullback of a ternary quadric `B : Quadric F 3` along `T : (Fin 3 → F) ≃ₗ (Fin 3 → F)`. -/
def pullbackQuadric3 (B : Quadric F 3) (T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) : Quadric F 3 :=
  fun m =>
    if m.1.1 = m.1.2 then evalQuadric B (T (Pi.single m.1.1 1))
    else evalQuadric B (T (Pi.single m.1.1 1 + Pi.single m.1.2 1)) -
         evalQuadric B (T (Pi.single m.1.1 1)) - evalQuadric B (T (Pi.single m.1.2 1))

theorem evalQuadric_pullbackQuadric3 (h2 : (2 : F) ≠ 0) (B : Quadric F 3)
    (T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F)) (u : Fin 3 → F) :
    evalQuadric (pullbackQuadric3 B T) u = evalQuadric B (T u) := by
  have hsym : ∀ x y : Fin 3 → F,
      dotProduct x ((quadricSymMatrix B).mulVec y) =
      dotProduct y ((quadricSymMatrix B).mulVec x) := by
    intro x y; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    rw [quadricSymMatrix_symm B 0 1, quadricSymMatrix_symm B 0 2,
        quadricSymMatrix_symm B 1 2]; ring
  apply mul_left_cancel₀ h2
  rw [Cubic3.evalQuadric_three_expand]
  have h2eval : ∀ x : Fin 3 → F,
      2 * evalQuadric B (T x) = dotProduct (T x) ((quadricSymMatrix B).mulVec (T x)) :=
    fun x => two_mul_evalQuadric_eq_dot B (T x)
  rw [h2eval]
  have hTu : T u = u 0 • T (Pi.single 0 1) + u 1 • T (Pi.single 1 1) + u 2 • T (Pi.single 2 1) := by
    have hu : u = u 0 • Pi.single 0 1 + u 1 • Pi.single 1 1 + u 2 • Pi.single 2 1 := by
      funext k; fin_cases k <;> simp [Pi.single_apply]
    conv_lhs => rw [hu]; simp [map_add, map_smul]
  rw [hTu]
  have hmul2 : ∀ a b : F, 2 * (a * b) = (2 * a) * b := fun a b => (mul_assoc 2 a b).symm
  simp only [pullbackQuadric3, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide, ite_true, ite_false, mul_add, mul_sub, hmul2, h2eval]
  simp only [map_add, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul,
    hsym (T (Pi.single 1 1)) (T (Pi.single 0 1)),
    hsym (T (Pi.single 2 1)) (T (Pi.single 0 1)),
    hsym (T (Pi.single 2 1)) (T (Pi.single 1 1))]
  ring

/-- An `SL(2, F)`-induced linear equiv on `F³` preserving `u 0 * u 2 - u 1 ^ 2` so that a
nonzero linear form `L : Fin 3 → F` has `(L ∘ T) 2 ≠ 0`. -/
theorem exists_conic_aut_L2_ne_zero (h2 : (2 : F) ≠ 0)
    (L : Fin 3 → F) (hL : L ≠ 0) :
    ∃ T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F),
      (∀ u : Fin 3 → F, T u 0 * T u 2 - T u 1 ^ 2 = u 0 * u 2 - u 1 ^ 2) ∧
      (∑ i : Fin 3, L i * T ![0, 0, 1] i ≠ 0) := by
  by_cases hL2 : L 2 ≠ 0
  · exact ⟨LinearEquiv.refl F _, fun _ => rfl, by simpa [Fin.sum_univ_three] using hL2⟩
  · push Not at hL2
    by_cases hL0 : L 0 ≠ 0
    · let T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F) :=
        { toFun := fun u => ![u 2, u 1, u 0]
          invFun := fun u => ![u 2, u 1, u 0]
          map_add' := fun x y => by funext i; fin_cases i <;> simp
          map_smul' := fun c x => by funext i; fin_cases i <;> simp
          left_inv := fun u => by funext i; fin_cases i <;> simp
          right_inv := fun u => by funext i; fin_cases i <;> simp }
      exact ⟨T, fun u => by simp [T]; ring, by simpa [T, Fin.sum_univ_three] using hL0⟩
    · push Not at hL0
      have hL1 : L 1 ≠ 0 := by
        intro h1; apply hL; funext i; fin_cases i <;> assumption
      let T : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F) :=
        { toFun := fun u => ![u 0 + 2 * u 1 + u 2, u 1 + u 2, u 2]
          invFun := fun u => ![u 0 - 2 * u 1 + u 2, u 1 - u 2, u 2]
          map_add' := fun x y => by funext i; fin_cases i <;> simp <;> ring
          map_smul' := fun c x => by funext i; fin_cases i <;> simp <;> ring
          left_inv := fun u => by funext i; fin_cases i <;> simp <;> ring
          right_inv := fun u => by funext i; fin_cases i <;> simp <;> ring }
      refine ⟨T, fun u => by simp [T]; ring, ?_⟩
      simp [T, Fin.sum_univ_three, hL0, hL2, hL1]

/-- **Descent of a nonzero ternary quadric from an extension field `K`:** If a nonzero
`CK : Quadric K 3` vanishes on `f ∘ u` for all `u ∈ Sbar`, then some nonzero `C₀ : Quadric F 3`
vanishes on all `u ∈ Sbar`. -/
theorem exists_nonzero_quadric_of_ext_vanish {K : Type*} [Field K] (f : F →+* K)
    (Sbar : Finset (Fin 3 → F)) (CK : Quadric K 3) (hCK : CK ≠ 0)
    (hvan : ∀ u ∈ Sbar, evalQuadric CK (fun i => f (u i)) = 0) :
    ∃ C₀ : Quadric F 3, C₀ ≠ 0 ∧ ∀ u ∈ Sbar, evalQuadric C₀ u = 0 := by
  classical
  -- Evaluation map `ev : Quadric F 3 →ₗ (Sbar → F)`
  let ev : Quadric F 3 →ₗ[F] (Sbar → F) :=
    { toFun := fun Q u => evalQuadric Q u.1
      map_add' := fun Q₁ Q₂ => by funext u; simp [evalQuadric, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c Q => by funext u; simp [evalQuadric, mul_assoc, ← Finset.mul_sum] }
  by_cases hker : LinearMap.ker ev ≠ ⊥
  · obtain ⟨C₀, hC0_mem, hC0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
    exact ⟨C₀, hC0_ne, fun u hu => congrFun (LinearMap.mem_ker.mp hC0_mem) ⟨u, hu⟩⟩
  · exfalso
    push Not at hker
    -- `ev` is injective, so the row vectors `r u : QuadraticMonomial 3 → F` (`u ∈ Sbar`) span all of `Quadric F 3`!
    -- Extract a 6-element subset `rows : Fin 6 → Sbar` whose 6×6 matrix `B` has `det B ≠ 0`!
    let r : Sbar → (QuadraticMonomial 3 → F) := fun u m => u.1 m.1.1 * u.1 m.1.2
    have hspan_top : Submodule.span F (Set.range r) = ⊤ := by
      by_contra hntop
      -- Pick a nonzero linear functional `C₀` vanishing on `span (range r)` — that's `C₀ ∈ ker ev`!
      have hlt : Module.finrank F (Submodule.span F (Set.range r)) < 6 := by
        have hle : Module.finrank F (Submodule.span F (Set.range r)) ≤ 6 :=
          (Submodule.finrank_le _).trans (by rw [Module.finrank_fintype_fun_eq_card]; decide)
        rcases hle.eq_or_lt with heq | hlt
        · exact (hntop (Submodule.eq_top_of_finrank_eq (by
            rw [heq, Module.finrank_fintype_fun_eq_card]; decide))).elim
        · exact hlt
      -- `Submodule.span F (Set.range r) ≠ ⊤`, so there exists a nonzero linear functional vanishing on it!
      -- Wait: `r u` are the rows of `ev`; `LinearMap.range ev.dualMap`? Even simpler:
      -- `ev` injective means `finrank (range ev) = 6`, so the dual map `ev' : (Sbar → F) →ₗ Quadric F 3` is surjective!
      let evT : (Sbar → F) →ₗ[F] (QuadraticMonomial 3 → F) :=
        { toFun := fun w m => ∑ u : Sbar, w u * r u m
          map_add' := fun x y => by funext m; simp [add_mul, Finset.sum_add_distrib]
          map_smul' := fun c x => by funext m; simp [Finset.mul_sum, mul_assoc] }
      have hrg : LinearMap.range evT = Submodule.span F (Set.range r) := by
        apply le_antisymm
        · rintro _ ⟨w, rfl⟩
          have : evT w = ∑ u : Sbar, w u • r u := by funext m; simp [evT]
          rw [this]; exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
        · rw [Submodule.span_le]; rintro _ ⟨u, rfl⟩
          exact ⟨Pi.single u 1, by funext m; simp [evT, Pi.single_apply]⟩
      -- `rank evT = rank ev = 6`, contradicting `hlt`!
      let A : Matrix Sbar (QuadraticMonomial 3) F := fun u m => r u m
      have h1 : LinearMap.range ev = LinearMap.range A.mulVecLin := by
        ext g; simp only [LinearMap.mem_range]
        constructor
        · rintro ⟨Q, rfl⟩; refine ⟨Q, funext fun u => ?_⟩
          change ∑ m : QuadraticMonomial 3, r u m * Q m = evalQuadric Q u.1
          rw [evalQuadric]; refine Finset.sum_congr rfl fun m _ => by simp [r, mul_comm]
        · rintro ⟨Q, rfl⟩; refine ⟨Q, funext fun u => ?_⟩
          change evalQuadric Q u.1 = ∑ m : QuadraticMonomial 3, r u m * Q m
          rw [evalQuadric]; refine Finset.sum_congr rfl fun m _ => by simp [r, mul_comm]
      have h2' : LinearMap.range evT = LinearMap.range A.transpose.mulVecLin := by
        ext g; simp only [LinearMap.mem_range]
        constructor
        · rintro ⟨w, rfl⟩; refine ⟨w, funext fun m => ?_⟩
          change ∑ u : Sbar, r u m * w u = ∑ u : Sbar, w u * r u m
          refine Finset.sum_congr rfl fun u _ => mul_comm _ _
        · rintro ⟨w, rfl⟩; refine ⟨w, funext fun m => ?_⟩
          change ∑ u : Sbar, w u * r u m = ∑ u : Sbar, r u m * w u
          refine Finset.sum_congr rfl fun u _ => mul_comm _ _
      have hrank_ev : Module.finrank F (LinearMap.range ev) = 6 := by
        have h := LinearMap.finrank_range_add_finrank_ker ev
        rw [hker, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card] at h
        exact h.trans (by decide)
      have hrank_eq : Module.finrank F (LinearMap.range evT) = Module.finrank F (LinearMap.range ev) := by
        rw [h1, h2']; exact Matrix.rank_transpose A
      rw [← hrg, hrank_eq, hrank_ev] at hlt; omega
    -- Extract a basis of `QuadraticMonomial 3 → F` from `Set.range r`!
    obtain ⟨I, hI_sub, hI_span, hI_li⟩ := exists_linearIndependent F (Set.range r)
    have hI_basis : Module.Basis I F (QuadraticMonomial 3 → F) :=
      Module.Basis.mk hI_li (by rw [Subtype.range_coe, hI_span, hspan_top])
    haveI : Finite I := Module.Finite.finite_basis hI_basis
    letI : Fintype I := Fintype.ofFinite I
    have hI_fcard : Fintype.card I = 6 := by
      have h1 := Module.finrank_eq_card_basis hI_basis
      rw [Module.finrank_fintype_fun_eq_card] at h1
      have hfin : Fintype.card (QuadraticMonomial 3) = 6 := by decide
      omega
    let e : QuadraticMonomial 3 ≃ I :=
      (Fintype.equivFinOfCardEq (by decide : Fintype.card (QuadraticMonomial 3) = 6)).trans
        (Fintype.equivFinOfCardEq hI_fcard).symm
    have hu_ex : ∀ i : I, ∃ u : Sbar, r u = i.1 := fun i => hI_sub i.2
    choose u_of hu_of using hu_ex
    let B : Matrix (QuadraticMonomial 3) (QuadraticMonomial 3) F := fun i m => r (u_of (e i)) m
    have hdetF : B.det ≠ 0 := by
      by_contra h0
      obtain ⟨c, hc0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
        (by rwa [Matrix.det_transpose] : B.transpose.det = 0)
      have hrel : ∑ i : I, c (e.symm i) • i.1 = 0 := by
        funext m
        have hm := congrFun hmul m
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, B] at hm
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [← Equiv.sum_comp e]
        have : ∑ i : QuadraticMonomial 3, c i * (e i).1 m = 0 := by
          rw [← hm]; refine Finset.sum_congr rfl fun i _ => by rw [← hu_of (e i), mul_comm]; rfl
        simpa only [Equiv.symm_apply_apply] using this
      have h0' := Fintype.linearIndependent_iff.mp hI_li _ hrel
      apply hc0; funext i; simpa using h0' (e i)
    have hdetK : (B.map f).det ≠ 0 := by
      have hmap : (B.map f).det = f B.det := (RingHom.map_det f B).symm
      rw [hmap]; exact (map_ne_zero f).mpr hdetF
    have hmulK : (B.map f).mulVec CK = 0 := by
      funext i
      have h := hvan (u_of (e i)).1 (u_of (e i)).2
      change ∑ m : QuadraticMonomial 3, f (B i m) * CK m = 0
      rw [← h, evalQuadric]
      refine Finset.sum_congr rfl fun m _ => by simp [B, r, map_mul]; ring
    exact hCK (Matrix.eq_zero_of_mulVec_eq_zero hdetK hmulK)

end SmoothConicHelpers

/-! ### Case 1 Elimination (`F = 0`) -/

/-- **Case 1 (`L₁, L₂` linearly independent and `F = 0`):** Impossible for an arc `S ⊂ F⁴` with
`P = ![1, 0, 0, 0] ∈ S`, odd `|F|`, and `7 ≤ |S|`. -/
theorem elim_case1_cubic_zero {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F))
    {S : Finset (Fin 4 → F)} (harc : IsArc F S) (hP : (![1, 0, 0, 0] : Fin 4 → F) ∈ S)
    (hS : 7 ≤ S.card)
    (Q₁ Q₂ : Quadric F 4)
    (hQ1 : ∀ v ∈ S, evalQuadric Q₁ v = 0) (hQ2 : ∀ v ∈ S, evalQuadric Q₂ v = 0)
    (hL_li : LinearIndependent F ![quadric4L Q₁, quadric4L Q₂])
    (hF0 : Cubic3.pencilCubic (quadric4L Q₁) (quadric4L Q₂) (quadric4B Q₁) (quadric4B Q₂) = Cubic3.zero) :
    False := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_odd_card hodd
  let L₁ := quadric4L Q₁
  let L₂ := quadric4L Q₂
  let B₁ := quadric4B Q₁
  let B₂ := quadric4B Q₂
  obtain ⟨L₃, hL123⟩ : ∃ L₃ : Fin 3 → F, LinearIndependent F ![L₁, L₂, L₃] := by
    have hlt : Module.finrank F (Submodule.span F (Set.range ![L₁, L₂])) < 3 := by
      rw [finrank_span_eq_card hL_li, Fintype.card_fin]; omega
    have hntop : Submodule.span F (Set.range ![L₁, L₂]) ≠ ⊤ := by
      intro htop; rw [htop, finrank_top, Module.finrank_fin_fun] at hlt; omega
    obtain ⟨L₃, hL3_not⟩ : ∃ v : Fin 3 → F, v ∉ Submodule.span F (Set.range ![L₁, L₂]) := by
      by_contra h; push Not at h; exact hntop (Submodule.eq_top_iff'.mpr h)
    refine ⟨L₃, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc2 : c 2 = 0 := by
      by_contra hc2
      apply hL3_not
      have hrel : L₃ = (-(c 2)⁻¹ * c 0) • L₁ + (-(c 2)⁻¹ * c 1) • L₂ := by
        have h1 : c 2 • L₃ = (-c 0) • L₁ + (-c 1) • L₂ := by
          funext j; have := congrFun hc j; simp [Fin.sum_univ_three] at this ⊢; linear_combination this
        have := congrArg ((c 2)⁻¹ • ·) h1
        simpa [smul_add, smul_smul, inv_mul_cancel₀ hc2, neg_mul] using this
      rw [hrel]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    have h01 := Fintype.linearIndependent_iff.mp hL_li ![c 0, c 1] (by
      simpa [Fin.sum_univ_three, Fin.sum_univ_two, hc2] using hc)
    fin_cases i
    · exact h01 0
    · exact h01 1
    · exact hc2
  let E : (Fin 3 → F) →ₗ[F] (Fin 3 → F) :=
    { toFun := fun u => ![∑ j, L₁ j * u j, ∑ j, L₂ j * u j, ∑ j, L₃ j * u j]
      map_add' := fun x y => by funext i; fin_cases i <;> simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by funext i; fin_cases i <;> simp [Finset.mul_sum, mul_left_comm] }
  have hEinj : Function.Injective E := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    let A : Matrix (Fin 3) (Fin 3) F := fun i j => ![L₁, L₂, L₃] i j
    have hdet : A.det ≠ 0 := by
      by_contra h0
      obtain ⟨c, hc0, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (by rwa [Matrix.det_transpose] : A.transpose.det = 0)
      have hrel : ∑ i : Fin 3, c i • ![L₁, L₂, L₃] i = 0 := by
        funext j; have hj := congrFun hmul j
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, A] at hj
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [← hj]; refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      exact hc0 (funext (Fintype.linearIndependent_iff.mp hL123 c hrel))
    exact Matrix.eq_zero_of_mulVec_eq_zero hdet (by
      funext i; fin_cases i
      · simpa [A, Matrix.mulVec, dotProduct, E] using congrFun hu 0
      · simpa [A, Matrix.mulVec, dotProduct, E] using congrFun hu 1
      · simpa [A, Matrix.mulVec, dotProduct, E] using congrFun hu 2)
  let Eeq : (Fin 3 → F) ≃ₗ[F] (Fin 3 → F) :=
    LinearEquiv.ofBijective E ⟨hEinj, LinearMap.surjective_of_injective hEinj⟩
  let T := Eeq.symm
  let B1s := pullbackQuadric3 B₁ T
  have hB1s_eval : ∀ u : Fin 3 → F, evalQuadric B1s u = evalQuadric B₁ (T u) :=
    evalQuadric_pullbackQuadric3 h2 B₁ T
  have hF_van : ∀ u : Fin 3 → F, u 0 * evalQuadric B₂ (T u) - u 1 * evalQuadric B1s u = 0 := by
    intro u
    have h0 : (Cubic3.pencilCubic L₁ L₂ B₁ B₂).eval (T u) = 0 := by
      rw [hF0]; simp [Cubic3.eval, Cubic3.zero]
    rw [Cubic3.pencilCubic_eval] at h0
    have hL1T : ∑ i : Fin 3, L₁ i * T u i = u 0 := congrFun (Eeq.apply_symm_apply u) 0
    have hL2T : ∑ i : Fin 3, L₂ i * T u i = u 1 := congrFun (Eeq.apply_symm_apply u) 1
    rw [hL1T, hL2T, ← hB1s_eval] at h0
    exact h0
  have h11 : B1s ⟨(1, 1), by decide⟩ = 0 := by
    have h := hF_van ![0, 1, 0]
    rw [Cubic3.evalQuadric_three_expand B1s] at h; simpa using h
  have h12_add_22 : B1s ⟨(1, 2), by decide⟩ + B1s ⟨(2, 2), by decide⟩ = 0 := by
    have h := hF_van ![0, 1, 1]
    rw [Cubic3.evalQuadric_three_expand B1s] at h; simp [h11] at h; linear_combination -h
  have h12_sub_22 : -B1s ⟨(1, 2), by decide⟩ + B1s ⟨(2, 2), by decide⟩ = 0 := by
    have h := hF_van ![0, 1, -1]
    rw [Cubic3.evalQuadric_three_expand B1s] at h; simp [h11] at h; linear_combination -h
  have h22 : B1s ⟨(2, 2), by decide⟩ = 0 := by
    have : 2 * B1s ⟨(2, 2), by decide⟩ = 0 := by linear_combination h12_add_22 + h12_sub_22
    exact (mul_eq_zero.mp this).resolve_left h2
  have h12 : B1s ⟨(1, 2), by decide⟩ = 0 := by linear_combination h12_add_22 - h22
  let M4 := liftEquiv3to4 Eeq
  let S_std := S.image M4
  have harc_std : IsArc F S_std := harc.map_linearEquiv M4
  have hSstd_card : S_std.card = S.card := Finset.card_image_of_injective S M4.injective
  let w1 : Fin 4 → F := ![0, 1, 0, 0]
  let w2 : Fin 4 → F := ![1, B1s ⟨(0, 0), by decide⟩, B1s ⟨(0, 1), by decide⟩, B1s ⟨(0, 2), by decide⟩]
  have hw1 : w1 ≠ 0 := fun h => one_ne_zero (α := F) (by simpa [w1] using congrFun h 1)
  have hw2 : w2 ≠ 0 := fun h => one_ne_zero (α := F) (by simpa [w2] using congrFun h 0)
  have hsub : S_std ⊆ S_std.filter (fun v => ∑ j : Fin 4, w1 j * v j = 0) ∪
      S_std.filter (fun v => ∑ j : Fin 4, w2 j * v j = 0) := by
    intro v hv
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hv
    have hxQ1 := hQ1 x hxS
    rw [evalQuadric4_of_vanish_e0 Q₁ (hQ1 _ hP)] at hxQ1
    have hproj : projFromE0 (M4 x) = Eeq (projFromE0 x) := by funext i; fin_cases i <;> rfl
    have hL1x : ∑ i : Fin 3, L₁ i * projFromE0 x i = (M4 x) 1 := rfl
    have hB1x : evalQuadric B₁ (projFromE0 x) = evalQuadric B1s (projFromE0 (M4 x)) := by
      rw [hB1s_eval, hproj]; simp [T]
    have hx0 : (M4 x) 0 = x 0 := rfl
    rw [hL1x, hB1x, Cubic3.evalQuadric_three_expand, h11, h12, h22] at hxQ1
    have hfac : (M4 x) 1 * ((M4 x) 0 + B1s ⟨(0, 0), by decide⟩ * (M4 x) 1 +
        B1s ⟨(0, 1), by decide⟩ * (M4 x) 2 + B1s ⟨(0, 2), by decide⟩ * (M4 x) 3) = 0 := by
      simp [projFromE0] at hxQ1
      rw [← hx0] at hxQ1; linear_combination hxQ1
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases mul_eq_zero.mp hfac with h1 | h2'
    · left; exact ⟨hv, by simpa [w1, Fin.sum_univ_four] using h1⟩
    · right; exact ⟨hv, by simp [w2, Fin.sum_univ_four]; linear_combination h2'⟩
  have hc1 := plane_card_le_three_of_arc harc_std w1 hw1
  have hc2 := plane_card_le_three_of_arc harc_std w2 hw2
  have hle6 : S_std.card ≤ 6 := by
    calc S_std.card ≤ (S_std.filter (fun v => ∑ j : Fin 4, w1 j * v j = 0) ∪
          S_std.filter (fun v => ∑ j : Fin 4, w2 j * v j = 0)).card := Finset.card_le_card hsub
      _ ≤ (S_std.filter (fun v => ∑ j : Fin 4, w1 j * v j = 0)).card +
          (S_std.filter (fun v => ∑ j : Fin 4, w2 j * v j = 0)).card := Finset.card_union_le _ _
      _ ≤ 3 + 3 := Nat.add_le_add hc1 hc2
  omega

end InfoTheory.PaperProofs.NonGrsMdsSchurClassification
