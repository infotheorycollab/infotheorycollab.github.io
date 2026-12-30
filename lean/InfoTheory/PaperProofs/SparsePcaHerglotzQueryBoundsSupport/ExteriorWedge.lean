import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic

/-! Exterior algebra `⋀^r ℝ^N` in Plücker coordinates, Cauchy-Binet orthogonal invariance,
interior multiplication `ι_s`, the gradient-span projection polarization identity
`⟨ι_s u, ι_{s'} u⟩ = ⟨P_V s, P_V s'⟩ ‖u‖²`, and the adapted-ONB Leibniz contraction
`∑_β ‖ι_{f_β} W‖² ≤ j ‖W‖²`. -/

open Finset Matrix
open scoped BigOperators

namespace InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

noncomputable section

/-! ### Plücker basis indices and wedge product -/

/-- Strictly increasing `r`-tuples in `Fin N`, indexing the orthonormal basis of `⋀^r ℝ^N`. -/
abbrev BladeIdx (N r : ℕ) := { f : Fin r → Fin N // StrictMono f }

/-- Two strictly increasing maps `Fin r → Fin N` with the same image are equal. -/
theorem strictMono_eq_of_image_eq {N r : ℕ} {f g : Fin r → Fin N}
    (hf : StrictMono f) (hg : StrictMono g)
    (himg : Finset.univ.image f = Finset.univ.image g) : f = g := by
  let S := Finset.univ.image g
  let mkIso : ∀ (h : Fin r → Fin N), StrictMono h → Finset.univ.image h = S → (Fin r ≃o S) :=
    fun h hh hhi =>
      RelIso.ofSurjective
        ⟨⟨fun i => ⟨h i, hhi ▸ Finset.mem_image_of_mem h (Finset.mem_univ i)⟩,
          fun _ _ heq => hh.injective (congrArg Subtype.val heq)⟩,
          fun {_ _} => hh.le_iff_le⟩
        (fun ⟨x, hx⟩ => by
          rw [← hhi] at hx
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
          exact ⟨i, rfl⟩)
  have hiso : mkIso f hf himg = mkIso g hg rfl := Subsingleton.elim _ _
  funext i
  exact congrArg (fun (iso : Fin r ≃o S) => (iso i).val) hiso

/-- Wedge product `v_0 ∧ ⋯ ∧ v_{r-1}` in Plücker coordinates. -/
def wedge {N r : ℕ} (v : Fin r → (Fin N → ℝ)) : BladeIdx N r → ℝ :=
  fun I => Matrix.det (Matrix.of fun i j : Fin r => v i (I.val j))

/-- Euclidean inner product on `⋀^r ℝ^N`. -/
def bladeInner {N r : ℕ} (u w : BladeIdx N r → ℝ) : ℝ :=
  ∑ I : BladeIdx N r, u I * w I

/-- Squared Euclidean norm on `⋀^r ℝ^N`. -/
def bladeNormSq {N r : ℕ} (u : BladeIdx N r → ℝ) : ℝ :=
  ∑ I : BladeIdx N r, (u I) ^ 2

theorem bladeNormSq_nonneg {N r : ℕ} (u : BladeIdx N r → ℝ) : 0 ≤ bladeNormSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem bladeInner_self {N r : ℕ} (u : BladeIdx N r → ℝ) : bladeInner u u = bladeNormSq u := by
  unfold bladeInner bladeNormSq; refine Finset.sum_congr rfl fun _ _ => (sq _).symm

/-- Interior multiplication `ι_s : ⋀^{r+1} ℝ^N → ⋀^r ℝ^N`. -/
def interiorMult {N r : ℕ} (s : Fin N → ℝ) (u : BladeIdx N (r + 1) → ℝ) : BladeIdx N r → ℝ :=
  fun J => ∑ I : BladeIdx N (r + 1), u I *
    ∑ k : Fin (r + 1),
      if (fun i : Fin r => I.val (k.succAbove i)) = J.val then
        (-1 : ℝ) ^ (k : ℕ) * s (I.val k)
      else 0

theorem interiorMult_add_right {N r : ℕ} (s : Fin N → ℝ) (u w : BladeIdx N (r + 1) → ℝ) :
    interiorMult s (u + w) = interiorMult s u + interiorMult s w := by
  ext J; simp [interiorMult, add_mul, Finset.sum_add_distrib]

theorem interiorMult_smul_right {N r : ℕ} (s : Fin N → ℝ) (c : ℝ) (u : BladeIdx N (r + 1) → ℝ) :
    interiorMult s (c • u) = c • interiorMult s u := by
  ext J; simp [interiorMult, mul_assoc, Finset.mul_sum]

theorem interiorMult_add_left {N r : ℕ} (s s' : Fin N → ℝ) (u : BladeIdx N (r + 1) → ℝ) :
    interiorMult (s + s') u = interiorMult s u + interiorMult s' u := by
  ext J
  simp only [interiorMult, Pi.add_apply, ← Finset.sum_add_distrib, ← mul_add]
  refine Finset.sum_congr rfl fun I _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

theorem interiorMult_smul_left {N r : ℕ} (c : ℝ) (s : Fin N → ℝ) (u : BladeIdx N (r + 1) → ℝ) :
    interiorMult (c • s) u = c • interiorMult s u := by
  ext J
  simp only [interiorMult, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> ring

theorem interiorMult_sum_right {N r : ℕ} {α : Type*} (t : Finset α) (s : Fin N → ℝ)
    (u : α → BladeIdx N (r + 1) → ℝ) :
    interiorMult s (∑ a ∈ t, u a) = ∑ a ∈ t, interiorMult s (u a) := by
  classical
  induction t using Finset.induction_on with
  | empty => ext J; simp [interiorMult]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, interiorMult_add_right, ih, Finset.sum_insert ha]

/-- Basis `r`-blade `e_I = wedge (fun i => Pi.single (I.val i) 1)` equals `Pi.single I 1`. -/
theorem wedge_stdBasis {N r : ℕ} (I : BladeIdx N r) :
    wedge (fun i => Pi.single (I.val i) (1 : ℝ)) = Pi.single I (1 : ℝ) := by
  classical
  ext K
  unfold wedge
  by_cases h : K = I
  · subst h
    rw [Pi.single_eq_same]
    have hm : (Matrix.of fun i j : Fin r => (Pi.single (M := fun _ => ℝ) (K.val i) (1 : ℝ)) (K.val j)) =
        (1 : Matrix (Fin r) (Fin r) ℝ) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.one_apply, Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : K.val j ≠ K.val i := fun heq => hij (K.property.injective heq).symm
        simp [hij, hne]
    rw [hm, Matrix.det_one]
  · rw [Pi.single_eq_of_ne h]
    have hnot : ∃ j : Fin r, ∀ i : Fin r, K.val j ≠ I.val i := by
      by_contra hall
      push Not at hall
      have hsub : Finset.univ.image K.val ⊆ Finset.univ.image I.val := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        rcases hall j with ⟨i, hi⟩
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi.symm⟩
      have hcard : (Finset.univ.image K.val).card = (Finset.univ.image I.val).card := by
        rw [Finset.card_image_of_injective _ K.property.injective,
          Finset.card_image_of_injective _ I.property.injective]
      have heq_img := Finset.eq_of_subset_of_card_le hsub hcard.ge
      exact h (Subtype.ext (strictMono_eq_of_image_eq K.property I.property heq_img))
    rcases hnot with ⟨j, hj⟩
    refine Matrix.det_eq_zero_of_column_eq_zero j fun i => ?_
    simp [Matrix.of_apply, Pi.single_apply, hj i]

/-! ### Cauchy-Binet identity -/

private def injEquivBladePerm (N r : ℕ) :
    { f : Fin r → Fin N // Function.Injective f } ≃ BladeIdx N r × Equiv.Perm (Fin r) :=
  { toFun := fun f =>
      let S : Finset (Fin N) := Finset.univ.image f.val
      have hcard : S.card = r := by
        rw [Finset.card_image_of_injective _ f.property, Finset.card_fin]
      let e : Fin r ≃o S := S.orderIsoOfFin hcard
      let I : BladeIdx N r := ⟨fun i => (e i).val, fun _ _ hij => e.strictMono hij⟩
      let τ : Equiv.Perm (Fin r) :=
        Equiv.ofBijective (fun i => e.symm ⟨f.val i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
          ((Finite.injective_iff_bijective).mp fun i j hij => by
            have := e.symm.injective hij
            exact f.property (congrArg Subtype.val this))
      (I, τ)
    invFun := fun p =>
      ⟨p.1.val ∘ p.2, p.1.property.injective.comp p.2.injective⟩
    left_inv := fun f => by
      apply Subtype.ext
      funext i
      dsimp only [Function.comp_apply, Equiv.ofBijective_apply]
      have h := OrderIso.apply_symm_apply
        ((Finset.univ.image f.val).orderIsoOfFin
          (by rw [Finset.card_image_of_injective _ f.property, Finset.card_fin]))
        ⟨f.val i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      exact congrArg Subtype.val h
    right_inv := fun ⟨I, τ⟩ => by
      have hS : Finset.univ.image (I.val ∘ τ) = Finset.univ.image I.val := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
        exact ⟨fun ⟨i, hi⟩ => ⟨τ i, hi⟩, fun ⟨j, hj⟩ => ⟨τ.symm j, by simpa using hj⟩⟩
      let S := Finset.univ.image (I.val ∘ τ)
      have hcard : S.card = r := by
        rw [Finset.card_image_of_injective _ (I.property.injective.comp τ.injective),
          Finset.card_fin]
      let e : Fin r ≃o S := S.orderIsoOfFin hcard
      have hI_eq : (fun i : Fin r => (e i).val) = I.val := by
        apply strictMono_eq_of_image_eq (fun _ _ h => e.strictMono h) I.property
        rw [← hS]
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ => hi ▸ Finset.mem_image.mp (e i).property |> fun ⟨a, _, ha⟩ => ⟨a, ha⟩,
          fun ⟨a, ha⟩ => ⟨e.symm ⟨x, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩⟩,
            congrArg Subtype.val (OrderIso.apply_symm_apply e _)⟩⟩
      apply Prod.ext
      · exact Subtype.ext hI_eq
      · apply Equiv.ext; intro i
        apply I.property.injective
        change I.val (e.symm ⟨(I.val ∘ τ) i, _⟩) = I.val (τ i)
        rw [← congrFun hI_eq (e.symm ⟨(I.val ∘ τ) i, _⟩), OrderIso.apply_symm_apply]
        rfl }

/-- Cauchy-Binet formula: `det (A * B) = ∑_{I : BladeIdx N r} det(A_{·, I}) det(B_{I, ·})`. -/
theorem cauchy_binet {N r : ℕ} (A : Matrix (Fin r) (Fin N) ℝ) (B : Matrix (Fin N) (Fin r) ℝ) :
    Matrix.det (A * B) =
      ∑ I : BladeIdx N r,
        Matrix.det (Matrix.of fun i j : Fin r => A i (I.val j)) *
        Matrix.det (Matrix.of fun i j : Fin r => B (I.val i) j) := by
  classical
  have h1 : Matrix.det (A * B) =
      ∑ f : Fin r → Fin N,
        (∏ i : Fin r, A i (f i)) * Matrix.det (Matrix.of fun i j : Fin r => B (f i) j) := by
    rw [← Matrix.det_transpose (A * B), Matrix.det_apply']
    have hprod : ∀ σ : Equiv.Perm (Fin r),
        ∏ i : Fin r, (A * B)ᵀ (σ i) i =
          ∑ f : Fin r → Fin N, (∏ i : Fin r, A i (f i)) * (∏ i : Fin r, B (f i) (σ i)) := by
      intro σ
      have hm : ∀ i : Fin r, (A * B)ᵀ (σ i) i = ∑ a : Fin N, A i a * B a (σ i) := by
        intro i; simp [Matrix.transpose_apply, Matrix.mul_apply]
      simp_rw [hm]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => Finset.prod_mul_distrib
    simp_rw [hprod, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Matrix.det_transpose (Matrix.of fun i j : Fin r => B (f i) j), Matrix.det_apply',
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by
      simp only [Matrix.transpose_apply, Matrix.of_apply]; ring
  rw [h1]
  have hzero : ∀ f : Fin r → Fin N, ¬ Function.Injective f →
      (∏ i : Fin r, A i (f i)) * Matrix.det (Matrix.of fun i j : Fin r => B (f i) j) = 0 := by
    intro f hni
    unfold Function.Injective at hni
    push Not at hni
    rcases hni with ⟨i₁, i₂, hfeq, hne⟩
    have hdet : Matrix.det (Matrix.of fun i j : Fin r => B (f i) j) = 0 :=
      Matrix.det_zero_of_row_eq hne (by ext j; simp [hfeq])
    rw [hdet, mul_zero]
  rw [← Finset.sum_filter_of_ne (p := fun f => Function.Injective f) (fun f _ hne => by
    by_contra hni; exact hne (hzero f hni))]
  have hsub : ∑ f ∈ Finset.univ.filter (fun f : Fin r → Fin N => Function.Injective f),
        (∏ i : Fin r, A i (f i)) * Matrix.det (Matrix.of fun i j : Fin r => B (f i) j) =
      ∑ f : { f : Fin r → Fin N // Function.Injective f },
        (∏ i : Fin r, A i (f.val i)) * Matrix.det (Matrix.of fun i j : Fin r => B (f.val i) j) :=
    (Finset.sum_subtype (Finset.univ.filter fun f : Fin r → Fin N => Function.Injective f)
      (fun _ => by simp)
      (fun f => (∏ i : Fin r, A i (f i)) * Matrix.det (Matrix.of fun i j : Fin r => B (f i) j)))
  rw [hsub, ← (injEquivBladePerm N r).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hperm : ∀ τ : Equiv.Perm (Fin r),
      (∏ i : Fin r, A i (I.val (τ i))) *
        Matrix.det (Matrix.of fun i j : Fin r => B (I.val (τ i)) j) =
      ((Equiv.Perm.sign τ : ℤ) : ℝ) * (∏ i : Fin r, A i (I.val (τ i))) *
        Matrix.det (Matrix.of fun i j : Fin r => B (I.val i) j) := by
    intro τ
    have hsubm : Matrix.det (Matrix.of fun i j : Fin r => B (I.val (τ i)) j) =
        ((Equiv.Perm.sign τ : ℤ) : ℝ) *
          Matrix.det (Matrix.of fun i j : Fin r => B (I.val i) j) := by
      have := Matrix.det_permute τ (Matrix.of fun i j : Fin r => B (I.val i) j)
      simpa [Matrix.submatrix] using this
    rw [hsubm]; ring
  simp_rw [injEquivBladePerm, Equiv.coe_fn_symm_mk, Function.comp_apply, hperm, ← Finset.sum_mul]
  congr 1
  rw [Matrix.det_apply']
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin r))) _ _ fun τ => ?_
  simp only [Equiv.inv_apply, map_inv, Int.units_inv_eq_self, Matrix.of_apply]
  congr 1
  exact Fintype.prod_equiv τ _ _ fun i => by simp

/-! ### Action of `interiorMult` on a decomposable blade `wedge v` -/

private theorem det_insert_col_zero {N r : ℕ} (v : Fin (r + 1) → (Fin N → ℝ))
    (J : BladeIdx N r) (a : Fin N) :
    Matrix.det (Matrix.of fun i (m : Fin (r + 1)) =>
      Fin.cases (motive := fun _ => ℝ) (v i a) (fun j => v i (J.val j)) m) =
      ∑ I : BladeIdx N (r + 1), wedge v I *
        ∑ k : Fin (r + 1),
          if (fun i : Fin r => I.val (k.succAbove i)) = J.val ∧ I.val k = a then
            (-1 : ℝ) ^ (k : ℕ)
          else 0 := by
  classical
  by_cases ha : ∃ j : Fin r, J.val j = a
  · rcases ha with ⟨j₀, hj₀⟩
    have hdet0 : Matrix.det (Matrix.of fun i (m : Fin (r + 1)) =>
        Fin.cases (motive := fun _ => ℝ) (v i a) (fun j => v i (J.val j)) m) = 0 :=
      Matrix.det_zero_of_column_eq (Fin.succ_ne_zero j₀).symm (fun i => by simp [hj₀])
    rw [hdet0]
    symm
    refine Finset.sum_eq_zero fun I _ => ?_
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
    split_ifs with h
    · exfalso
      have h1 : I.val (k.succAbove j₀) = I.val k := by
        have := congrFun h.1 j₀
        simpa [hj₀, h.2] using this
      exact Fin.succAbove_ne k j₀ (I.property.injective h1)
    · rfl
  · push Not at ha
    let S : Finset (Fin N) := insert a (Finset.univ.image J.val)
    have ha_not_mem : a ∉ Finset.univ.image J.val := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
      exact ha j hj
    have hScard : S.card = r + 1 := by
      rw [Finset.card_insert_of_notMem ha_not_mem,
        Finset.card_image_of_injective _ J.property.injective, Finset.card_fin]
    let e : Fin (r + 1) ≃o S := S.orderIsoOfFin hScard
    let I₀ : BladeIdx N (r + 1) := ⟨fun m => (e m).val, fun _ _ h => e.strictMono h⟩
    let k₀ : Fin (r + 1) := e.symm ⟨a, Finset.mem_insert_self a _⟩
    have hI₀k₀ : I₀.val k₀ = a := by simp [I₀, k₀]
    have hI₀succ : (fun i : Fin r => I₀.val (k₀.succAbove i)) = J.val := by
      apply strictMono_eq_of_image_eq (I₀.property.comp (Fin.strictMono_succAbove k₀)) J.property
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        have hmem : I₀.val (k₀.succAbove i) ∈ S := (e (k₀.succAbove i)).property
        rcases Finset.mem_insert.mp hmem with heq | hmem'
        · exfalso
          have := I₀.property.injective (heq.trans hI₀k₀.symm)
          exact Fin.succAbove_ne k₀ i this
        · rcases Finset.mem_image.mp hmem' with ⟨j, _, hj⟩
          exact ⟨j, hj⟩
      · rintro ⟨j, rfl⟩
        have hmem : J.val j ∈ S := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        let m := e.symm ⟨J.val j, hmem⟩
        have hm : m ≠ k₀ := by
          intro heq
          have : I₀.val m = a := by rw [heq, hI₀k₀]
          have : J.val j = a := by simpa [I₀, m] using this
          exact ha j this
        rcases Fin.exists_succAbove_eq hm with ⟨i, hi⟩
        exact ⟨i, by simp [I₀, m, hi]⟩
    have huniq : ∀ (I : BladeIdx N (r + 1)) (k : Fin (r + 1)),
        ((fun i : Fin r => I.val (k.succAbove i)) = J.val ∧ I.val k = a) ↔ I = I₀ ∧ k = k₀ := by
      intro I k
      constructor
      · rintro ⟨hsucc, hka⟩
        have hIimg : Finset.univ.image I.val = Finset.univ.image I₀.val := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨m, rfl⟩
            by_cases hmk : m = k
            · exact ⟨k₀, by rw [hI₀k₀, hmk, hka]⟩
            · rcases Fin.exists_succAbove_eq hmk with ⟨i, rfl⟩
              exact ⟨k₀.succAbove i, by rw [congrFun hI₀succ i, congrFun hsucc i]⟩
          · rintro ⟨m, rfl⟩
            by_cases hmk : m = k₀
            · exact ⟨k, by rw [hka, hmk, hI₀k₀]⟩
            · rcases Fin.exists_succAbove_eq hmk with ⟨i, rfl⟩
              exact ⟨k.succAbove i, by rw [congrFun hsucc i, congrFun hI₀succ i]⟩
        have hIeq : I = I₀ := Subtype.ext (strictMono_eq_of_image_eq I.property I₀.property hIimg)
        subst hIeq
        exact ⟨rfl, I₀.property.injective (hka.trans hI₀k₀.symm)⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨hI₀succ, hI₀k₀⟩
    have hrhs : ∑ I : BladeIdx N (r + 1), wedge v I *
        ∑ k : Fin (r + 1),
          (if (fun i : Fin r => I.val (k.succAbove i)) = J.val ∧ I.val k = a then
            (-1 : ℝ) ^ (k : ℕ) else 0) =
        wedge v I₀ * (-1 : ℝ) ^ (k₀ : ℕ) := by
      simp_rw [huniq]
      rw [Finset.sum_eq_single I₀]
      · congr 1
        rw [Finset.sum_eq_single k₀]
        · simp
        · intro k _ hk; simp [hk]
        · simp
      · intro I _ hI
        have : ∑ k : Fin (r + 1), (if I = I₀ ∧ k = k₀ then (-1 : ℝ) ^ (k : ℕ) else 0) = 0 :=
          Finset.sum_eq_zero fun k _ => by simp [hI]
        rw [this, mul_zero]
      · simp
    rw [hrhs]
    let σ : Equiv.Perm (Fin (r + 1)) := (Fin.cycleRange k₀)⁻¹
    have hσ0 : σ 0 = k₀ := by
      change (Fin.cycleRange k₀).symm 0 = k₀
      rw [Equiv.symm_apply_eq]
      exact (Fin.cycleRange_self k₀).symm
    have hσs : ∀ j : Fin r, σ j.succ = k₀.succAbove j := by
      intro j
      change (Fin.cycleRange k₀).symm j.succ = k₀.succAbove j
      rw [Equiv.symm_apply_eq]
      by_cases h : j.castSucc < k₀
      · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.cycleRange_of_lt h]
        apply Fin.ext
        have hlt : j.val + 1 < r + 1 := Nat.succ_lt_succ j.isLt
        have h1 : ((1 : Fin (r + 1)) : ℕ) = 1 := by
          have : 1 < r + 1 := by have := j.isLt; omega
          exact Nat.mod_eq_of_lt this
        rw [Fin.val_succ, Fin.val_add, Fin.val_castSucc, h1, Nat.mod_eq_of_lt hlt]
      · push Not at h
        rw [Fin.succAbove_of_le_castSucc _ _ h]
        have hgt : k₀ < j.succ := lt_of_le_of_lt h (Fin.castSucc_lt_succ)
        exact (Fin.cycleRange_of_gt hgt).symm
    have hmat : (Matrix.of fun i (m : Fin (r + 1)) =>
        Fin.cases (motive := fun _ => ℝ) (v i a) (fun j => v i (J.val j)) m) =
        (Matrix.of fun i m => v i (I₀.val m)).submatrix id σ := by
      ext i m
      simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq]
      refine Fin.cases ?_ ?_ m
      · simp [hσ0, hI₀k₀]
      · intro j; simp [hσs, ← congrFun hI₀succ j]
    rw [hmat, Matrix.det_permute']
    have hsign : (Equiv.Perm.sign σ : ℤ) = (-1 : ℤ) ^ (k₀ : ℕ) := by
      simp only [σ, map_inv, Int.units_inv_eq_self, Fin.sign_cycleRange]
      rfl
    have hsignR : (((Equiv.Perm.sign σ : ℤ) : ℝ)) = (-1 : ℝ) ^ (k₀ : ℕ) := by exact_mod_cast hsign
    rw [hsignR, mul_comm]; rfl

/-- Exact formula for interior multiplication on a decomposable blade `wedge v`:
`(ι_s (v_0 ∧ ⋯ ∧ v_r))_J = ∑_i (-1)^i ⟨s, v_i⟩ (v_0 ∧ ⋯ ∧ v̂_i ∧ ⋯ ∧ v_r)_J`. -/
theorem interiorMult_wedge {N r : ℕ} (s : Fin N → ℝ) (v : Fin (r + 1) → (Fin N → ℝ))
    (J : BladeIdx N r) :
    interiorMult s (wedge v) J =
      ∑ i : Fin (r + 1), (-1 : ℝ) ^ (i : ℕ) * (∑ a : Fin N, s a * v i a) *
        wedge (fun m : Fin r => v (i.succAbove m)) J := by
  classical
  have h1 : interiorMult s (wedge v) J =
      ∑ a : Fin N, s a * Matrix.det (Matrix.of fun i (m : Fin (r + 1)) =>
        Fin.cases (motive := fun _ => ℝ) (v i a) (fun j => v i (J.val j)) m) := by
    simp_rw [det_insert_col_zero, Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold interiorMult
    refine Finset.sum_congr rfl fun I _ => ?_
    symm
    calc ∑ a : Fin N, ∑ k : Fin (r + 1),
          s a * (wedge v I * if (fun i : Fin r => I.val (k.succAbove i)) = J.val ∧ I.val k = a then
            (-1 : ℝ) ^ (k : ℕ) else 0)
        = ∑ k : Fin (r + 1), ∑ a : Fin N,
            s a * (wedge v I * if (fun i : Fin r => I.val (k.succAbove i)) = J.val ∧ I.val k = a then
              (-1 : ℝ) ^ (k : ℕ) else 0) := Finset.sum_comm
      _ = ∑ k : Fin (r + 1), wedge v I *
            (if (fun i : Fin r => I.val (k.succAbove i)) = J.val then
              (-1 : ℝ) ^ (k : ℕ) * s (I.val k) else 0) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_eq_single (I.val k)]
          · by_cases h : (fun i : Fin r => I.val (k.succAbove i)) = J.val <;> simp [h] <;> ring
          · intro a _ ha
            have hne : ¬ ((fun i : Fin r => I.val (k.succAbove i)) = J.val ∧ I.val k = a) :=
              fun h => ha h.2.symm
            simp [hne]
          · simp
      _ = wedge v I * ∑ k : Fin (r + 1),
            if (fun i : Fin r => I.val (k.succAbove i)) = J.val then
              (-1 : ℝ) ^ (k : ℕ) * s (I.val k) else 0 := (Finset.mul_sum _ _ _).symm
  rw [h1]
  have hlap : ∀ a : Fin N,
      Matrix.det (Matrix.of fun i (m : Fin (r + 1)) =>
        Fin.cases (motive := fun _ => ℝ) (v i a) (fun j => v i (J.val j)) m) =
      ∑ i : Fin (r + 1), (-1 : ℝ) ^ (i : ℕ) * v i a *
        wedge (fun m : Fin r => v (i.succAbove m)) J := by
    intro a
    rw [Matrix.det_succ_column_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [wedge, Matrix.submatrix]
  simp_rw [hlap, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => by ring

/-! ### Orthogonal transformations on `⋀^r ℝ^N` -/

/-- The `r`-th exterior power `⋀^r O` of a matrix `O : Matrix (Fin N) (Fin N) ℝ`. -/
def extMap {N r : ℕ} (O : Matrix (Fin N) (Fin N) ℝ) (u : BladeIdx N r → ℝ) : BladeIdx N r → ℝ :=
  fun I => ∑ K : BladeIdx N r, Matrix.det (Matrix.of fun i j : Fin r => O (I.val i) (K.val j)) * u K

theorem extMap_add {N r : ℕ} (O : Matrix (Fin N) (Fin N) ℝ) (u w : BladeIdx N r → ℝ) :
    extMap O (u + w) = extMap O u + extMap O w := by
  ext I; simp [extMap, mul_add, Finset.sum_add_distrib]

theorem extMap_smul {N r : ℕ} (O : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) (u : BladeIdx N r → ℝ) :
    extMap O (c • u) = c • extMap O u := by
  ext I; simp [extMap, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring

theorem extMap_wedge {N r : ℕ} (O : Matrix (Fin N) (Fin N) ℝ) (v : Fin r → (Fin N → ℝ)) :
    extMap O (wedge v) = wedge (fun i => O.mulVec (v i)) := by
  ext I
  unfold extMap wedge
  have hmul : (Matrix.of fun i j : Fin r => (O.mulVec (v i)) (I.val j)) =
      (Matrix.of fun i a => v i a) * (Matrix.of fun a j => O (I.val j) a) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [hmul, cauchy_binet]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [mul_comm]
  congr 1
  rw [← Matrix.det_transpose]
  rfl

/-- Orthogonal matrices induce isometries on `⋀^r ℝ^N`. -/
theorem bladeInner_extMap {N r : ℕ} {O : Matrix (Fin N) (Fin N) ℝ} (hO : Oᵀ * O = 1)
    (u w : BladeIdx N r → ℝ) :
    bladeInner (extMap O u) (extMap O w) = bladeInner u w := by
  classical
  unfold bladeInner extMap
  have h1 : ∑ I : BladeIdx N r,
      (∑ K : BladeIdx N r, Matrix.det (Matrix.of fun i j => O (I.val i) (K.val j)) * u K) *
      (∑ L : BladeIdx N r, Matrix.det (Matrix.of fun i j => O (I.val i) (L.val j)) * w L) =
      ∑ K : BladeIdx N r, ∑ L : BladeIdx N r,
        (∑ I : BladeIdx N r,
          Matrix.det (Matrix.of fun i j => O (I.val i) (K.val j)) *
          Matrix.det (Matrix.of fun i j => O (I.val i) (L.val j))) * (u K * w L) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun L _ => ?_
    refine Finset.sum_congr rfl fun I _ => by ring
  rw [h1]
  have hcb : ∀ K L : BladeIdx N r,
      ∑ I : BladeIdx N r,
        Matrix.det (Matrix.of fun i j => O (I.val i) (K.val j)) *
        Matrix.det (Matrix.of fun i j => O (I.val i) (L.val j)) =
      if K = L then 1 else 0 := by
    intro K L
    have htrans : ∀ I : BladeIdx N r,
        Matrix.det (Matrix.of fun i j => O (I.val i) (K.val j)) =
          Matrix.det (Matrix.of fun i j => Oᵀ (K.val i) (I.val j)) := fun I => by
      rw [← Matrix.det_transpose]; rfl
    simp_rw [htrans]
    have hcb' := cauchy_binet (Matrix.of fun i a => Oᵀ (K.val i) a) (Matrix.of fun a j => O a (L.val j))
    simp only [Matrix.of_apply] at hcb'
    rw [← hcb']
    have hprod : (Matrix.of fun i a => Oᵀ (K.val i) a) * (Matrix.of fun a j => O a (L.val j)) =
        Matrix.of fun i j => (1 : Matrix (Fin N) (Fin N) ℝ) (K.val i) (L.val j) := by
      ext i j
      have := congrFun (congrFun hO (K.val i)) (L.val j)
      simpa [Matrix.mul_apply] using this
    rw [hprod]
    have hmat : (Matrix.of fun i j : Fin r => (1 : Matrix (Fin N) (Fin N) ℝ) (K.val i) (L.val j)) =
        (Matrix.of fun i j : Fin r => (Pi.single (M := fun _ => ℝ) (K.val i) (1 : ℝ)) (L.val j)) := by
      ext i j; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [hmat]
    change wedge (fun i => Pi.single (K.val i) (1 : ℝ)) L = _
    rw [wedge_stdBasis K, Pi.single_apply]
    by_cases hKL : K = L <;> simp [hKL, eq_comm]
  simp_rw [hcb, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_eq_left trivial]

theorem bladeNormSq_extMap {N r : ℕ} {O : Matrix (Fin N) (Fin N) ℝ} (hO : Oᵀ * O = 1)
    (u : BladeIdx N r → ℝ) :
    bladeNormSq (extMap O u) = bladeNormSq u := by
  rw [← bladeInner_self, bladeInner_extMap hO, bladeInner_self]

/-- `extMap O` intertwines `interiorMult`: `ι_{O s} (⋀^{r+1} O u) = ⋀^r O (ι_s u)`. -/
theorem extMap_interiorMult {N r : ℕ} {O : Matrix (Fin N) (Fin N) ℝ} (hO : Oᵀ * O = 1)
    (s : Fin N → ℝ) (u : BladeIdx N (r + 1) → ℝ) :
    interiorMult (O.mulVec s) (extMap O u) = extMap O (interiorMult s u) := by
  classical
  have hu : u = ∑ K : BladeIdx N (r + 1), u K • Pi.single K (1 : ℝ) := by
    ext I; simp [Finset.sum_apply, Pi.single_apply]
  have hlin_ext : ∀ {m : ℕ} (f : BladeIdx N (r + 1) → (BladeIdx N m → ℝ)),
      extMap O (∑ K : BladeIdx N (r + 1), f K) = ∑ K : BladeIdx N (r + 1), extMap O (f K) := by
    intro m f
    ext I; simp [extMap, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
  conv_lhs => rw [hu]
  conv_rhs => rw [hu]
  rw [hlin_ext, interiorMult_sum_right, interiorMult_sum_right, hlin_ext]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [extMap_smul, interiorMult_smul_right, interiorMult_smul_right, extMap_smul]
  congr 1
  rw [← wedge_stdBasis K, extMap_wedge]
  ext J
  rw [interiorMult_wedge]
  have hrhs_vec : interiorMult s (wedge (fun i => Pi.single (K.val i) (1 : ℝ))) =
      ∑ i : Fin (r + 1), ((-1 : ℝ) ^ (i : ℕ) * s (K.val i)) •
        wedge (fun m : Fin r => Pi.single (K.val (i.succAbove m)) (1 : ℝ)) := by
    ext L
    rw [interiorMult_wedge, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    congr 1
    have hdot : ∑ a : Fin N, s a * (Pi.single (M := fun _ => ℝ) (K.val i) (1 : ℝ)) a = s (K.val i) := by
      rw [Finset.sum_eq_single (K.val i)]
      · simp
      · intro a _ ha; simp [Pi.single_apply, ha]
      · simp
    rw [hdot]
  rw [hrhs_vec]
  have hlin2 : extMap O (∑ i : Fin (r + 1), ((-1 : ℝ) ^ (i : ℕ) * s (K.val i)) •
      wedge (fun m : Fin r => Pi.single (K.val (i.succAbove m)) (1 : ℝ))) J =
      ∑ i : Fin (r + 1), ((-1 : ℝ) ^ (i : ℕ) * s (K.val i)) *
        extMap O (wedge (fun m : Fin r => Pi.single (K.val (i.succAbove m)) (1 : ℝ))) J := by
    simp only [extMap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun L _ => by ring
  rw [hlin2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [extMap_wedge]
  have hdotO : ∑ a : Fin N, O.mulVec s a * O.mulVec (Pi.single (K.val i) (1 : ℝ)) a = s (K.val i) := by
    have he : ∀ a : Fin N, O.mulVec (Pi.single (K.val i) (1 : ℝ)) a = O a (K.val i) := by
      intro a; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    simp_rw [he, Matrix.mulVec, dotProduct, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hcol : ∀ b : Fin N, ∑ a : Fin N, O a b * s b * O a (K.val i) =
        (if b = K.val i then 1 else 0) * s b := by
      intro b
      have h1 : ∑ a : Fin N, O a b * s b * O a (K.val i) =
          (∑ a : Fin N, Oᵀ b a * O a (K.val i)) * s b := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by simp [Matrix.transpose_apply]; ring
      rw [h1]
      have := congrFun (congrFun hO b) (K.val i)
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (· * s b) this
    simp_rw [hcol, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
    simp
  rw [hdotO]

/-! ### Polarization and adapted-ONB contraction identities -/

/-- Standard initial index `I₀(i) = ⟨i, ...⟩` in `BladeIdx N m` when `m ≤ N`. -/
def initBladeIdx {N m : ℕ} (hm : m ≤ N) : BladeIdx N m :=
  ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hm⟩, fun _ _ h => h⟩

/-- If `v_0, ..., v_r` all lie in the span of the first `r + 1` columns of an orthogonal matrix `O`,
then `⟨ι_s (wedge v), ι_{s'} (wedge v)⟩ = (∑_{i : Fin (r+1)} ⟨O e_i, s⟩ ⟨O e_i, s'⟩) * ‖wedge v‖²`. -/
theorem bladeInner_interiorMult_wedge_ortho {N r : ℕ} (hr : r + 1 ≤ N)
    {O : Matrix (Fin N) (Fin N) ℝ} (hO : Oᵀ * O = 1) (hO' : O * Oᵀ = 1)
    (v : Fin (r + 1) → (Fin N → ℝ))
    (hspan : ∀ (i : Fin (r + 1)) (a : Fin N), r + 1 ≤ a.val → Oᵀ.mulVec (v i) a = 0)
    (s s' : Fin N → ℝ) :
    bladeInner (interiorMult s (wedge v)) (interiorMult s' (wedge v)) =
      (∑ i : Fin (r + 1),
        (Oᵀ.mulVec s ⟨i.val, lt_of_lt_of_le i.isLt hr⟩) *
        (Oᵀ.mulVec s' ⟨i.val, lt_of_lt_of_le i.isLt hr⟩)) *
      bladeNormSq (wedge v) := by
  classical
  have hOT : Oᵀᵀ * Oᵀ = 1 := by simpa using hO'
  have hinner : bladeInner (interiorMult s (wedge v)) (interiorMult s' (wedge v)) =
      bladeInner (interiorMult (Oᵀ.mulVec s) (wedge (fun i => Oᵀ.mulVec (v i))))
        (interiorMult (Oᵀ.mulVec s') (wedge (fun i => Oᵀ.mulVec (v i)))) := by
    rw [← bladeInner_extMap hOT, ← extMap_interiorMult hOT, ← extMap_interiorMult hOT, extMap_wedge]
  have hnorm : bladeNormSq (wedge v) = bladeNormSq (wedge (fun i => Oᵀ.mulVec (v i))) := by
    rw [← bladeNormSq_extMap hOT, extMap_wedge]
  rw [hinner, hnorm]
  set w : Fin (r + 1) → (Fin N → ℝ) := fun i => Oᵀ.mulVec (v i)
  set t : Fin N → ℝ := Oᵀ.mulVec s
  set t' : Fin N → ℝ := Oᵀ.mulVec s'
  let I₀ : BladeIdx N (r + 1) := initBladeIdx hr
  have hsupp : ∀ I : BladeIdx N (r + 1), I ≠ I₀ → wedge w I = 0 := by
    intro I hne
    have hex : ∃ j : Fin (r + 1), r + 1 ≤ (I.val j).val := by
      by_contra hall
      push Not at hall
      have hle : ∀ j : Fin (r + 1), j.val ≤ (I.val j).val := by
        intro j
        induction j using Fin.induction with
        | zero => exact Nat.zero_le _
        | succ j ih =>
          have hlt := I.property (Fin.castSucc_lt_succ (i := j))
          exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt)
      have hge : ∀ j : Fin (r + 1), (I.val j).val ≤ j.val := by
        intro j
        have hdown : ∀ (k : ℕ) (hk : k ≤ r), (I.val ⟨r - k, by omega⟩).val ≤ r - k := by
          intro k
          induction k with
          | zero =>
            intro _
            have hlt := hall ⟨r, by omega⟩
            simpa using Nat.lt_succ_iff.mp hlt
          | succ k ih =>
            intro hk
            have hlt : (I.val ⟨r - (k + 1), by omega⟩).val < (I.val ⟨r - k, by omega⟩).val :=
              I.property (show (⟨r - (k + 1), by omega⟩ : Fin (r + 1)) < ⟨r - k, by omega⟩ by
                simp only [Fin.lt_def]; omega)
            have := ih (by omega)
            omega
        have := hdown (r - j.val) (by omega)
        have heq : (⟨r - (r - j.val), by omega⟩ : Fin (r + 1)) = j := by ext; simp; omega
        rw [heq] at this
        omega
      apply hne
      ext j
      exact le_antisymm (hge j) (hle j)
    rcases hex with ⟨j, hj⟩
    exact Matrix.det_eq_zero_of_column_eq_zero j fun i => hspan i (I.val j) hj
  have hnorm_eq : bladeNormSq (wedge w) = (wedge w I₀) ^ 2 := by
    unfold bladeNormSq
    rw [Finset.sum_eq_single I₀]
    · intro I _ hI; rw [hsupp I hI, zero_pow (by norm_num)]
    · simp
  rw [hnorm_eq]
  have hint_eval : ∀ (x : Fin N → ℝ) (J : BladeIdx N r),
      interiorMult x (wedge w) J =
        wedge w I₀ * ∑ k : Fin (r + 1),
          if (fun i : Fin r => I₀.val (k.succAbove i)) = J.val then
            (-1 : ℝ) ^ (k : ℕ) * x (I₀.val k) else 0 := by
    intro x J
    unfold interiorMult
    rw [Finset.sum_eq_single I₀]
    · intro I _ hI; rw [hsupp I hI, zero_mul]
    · simp
  unfold bladeInner
  simp_rw [hint_eval]
  let Jk : Fin (r + 1) → BladeIdx N r :=
    fun k => ⟨fun i => I₀.val (k.succAbove i), I₀.property.comp (Fin.strictMono_succAbove k)⟩
  have hJk_inj : Function.Injective Jk := by
    intro k₁ k₂ heq
    by_contra hne
    have hval : ∀ i : Fin r, k₁.succAbove i = k₂.succAbove i := fun i =>
      I₀.property.injective (congrFun (congrArg Subtype.val heq) i)
    rcases Fin.exists_succAbove_eq hne with ⟨i, hi⟩
    have h1 := hval i
    rw [hi] at h1
    exact Fin.succAbove_ne k₁ i h1
  have hterm : ∀ J : BladeIdx N r,
      (wedge w I₀ * ∑ k : Fin (r + 1),
          if (fun i : Fin r => I₀.val (k.succAbove i)) = J.val then
            (-1 : ℝ) ^ (k : ℕ) * t (I₀.val k) else 0) *
      (wedge w I₀ * ∑ k : Fin (r + 1),
          if (fun i : Fin r => I₀.val (k.succAbove i)) = J.val then
            (-1 : ℝ) ^ (k : ℕ) * t' (I₀.val k) else 0) =
      ∑ k : Fin (r + 1), if J = Jk k then
        t (I₀.val k) * t' (I₀.val k) * (wedge w I₀) ^ 2 else 0 := by
    intro J
    by_cases hJ : ∃ k : Fin (r + 1), J = Jk k
    · rcases hJ with ⟨k₀, rfl⟩
      have hcond : ∀ k : Fin (r + 1),
          ((fun i : Fin r => I₀.val (k.succAbove i)) = (Jk k₀).val) ↔ k = k₀ := fun k => by
        constructor
        · intro h; exact hJk_inj (Subtype.ext h)
        · rintro rfl; rfl
      simp_rw [hcond]
      rw [Finset.sum_ite_eq' _ k₀, Finset.sum_ite_eq' _ k₀]
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_eq_single k₀]
      · simp only [↓reduceIte]
        have hsq1 : ((-1 : ℝ) ^ (k₀ : ℕ)) * ((-1 : ℝ) ^ (k₀ : ℕ)) = 1 := by
          rw [← mul_pow]; norm_num
        calc (wedge w I₀ * ((-1 : ℝ) ^ (k₀ : ℕ) * t (I₀.val k₀))) *
              (wedge w I₀ * ((-1 : ℝ) ^ (k₀ : ℕ) * t' (I₀.val k₀)))
            = (((-1 : ℝ) ^ (k₀ : ℕ)) * ((-1 : ℝ) ^ (k₀ : ℕ))) *
                (t (I₀.val k₀) * t' (I₀.val k₀) * (wedge w I₀) ^ 2) := by ring
          _ = _ := by rw [hsq1, one_mul]
      · intro k _ hk
        have hne : Jk k₀ ≠ Jk k := fun h => hk (hJk_inj h).symm
        simp [hne]
      · simp
    · push Not at hJ
      have h0 : ∀ (x : Fin N → ℝ),
          ∑ k : Fin (r + 1),
            (if (fun i : Fin r => I₀.val (k.succAbove i)) = J.val then
              (-1 : ℝ) ^ (k : ℕ) * x (I₀.val k) else 0) = 0 := fun x =>
        Finset.sum_eq_zero fun k _ => by
          have hne : (fun i : Fin r => I₀.val (k.succAbove i)) ≠ J.val :=
            fun h => hJ k (Subtype.ext h.symm)
          simp [hne]
      rw [h0 t, mul_zero, zero_mul]
      symm
      exact Finset.sum_eq_zero fun k _ => by simp [hJ k]
  simp_rw [hterm]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, I₀, initBladeIdx]

/-- Adapted-ONB contraction bound (Lemma 3 core exterior-algebra estimate):
if `W' = extMap Oᵀ W` vanishes on every `I` having more than `j` indices `≥ r + 1`, then
`∑_{β ≥ r + 1} ‖ι_{O e_β} W‖² ≤ j * ‖W‖²`. -/
theorem adapted_onb_contraction {N r j : ℕ}
    {O : Matrix (Fin N) (Fin N) ℝ} (hO : Oᵀ * O = 1) (hO' : O * Oᵀ = 1)
    (W : BladeIdx N (r + 1) → ℝ)
    (hsupp : ∀ I : BladeIdx N (r + 1),
      j < (Finset.univ.filter fun m : Fin (r + 1) => r + 1 ≤ (I.val m).val).card →
      extMap Oᵀ W I = 0) :
    ∑ β ∈ Finset.univ.filter (fun a : Fin N => r + 1 ≤ a.val),
      bladeNormSq (interiorMult (O.mulVec (Pi.single β (1 : ℝ))) W) ≤
      (j : ℝ) * bladeNormSq W := by
  classical
  have hOT : Oᵀᵀ * Oᵀ = 1 := by simpa using hO'
  set W' := extMap Oᵀ W
  have hWnorm : bladeNormSq W = bladeNormSq W' := (bladeNormSq_extMap hOT W).symm
  have hterm_eq : ∀ β : Fin N,
      bladeNormSq (interiorMult (O.mulVec (Pi.single β (1 : ℝ))) W) =
        bladeNormSq (interiorMult (Pi.single β (1 : ℝ)) W') := by
    intro β
    rw [← bladeNormSq_extMap hOT, ← extMap_interiorMult hOT]
    congr 2
    rw [Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]
  simp_rw [hterm_eq, hWnorm]
  have hsingle : ∀ β : Fin N,
      bladeNormSq (interiorMult (Pi.single β (1 : ℝ)) W') =
        ∑ I : BladeIdx N (r + 1), if ∃ m : Fin (r + 1), I.val m = β then (W' I) ^ 2 else 0 := by
    intro β
    unfold bladeNormSq interiorMult
    have hcoord : ∀ J : BladeIdx N r,
        (∑ I : BladeIdx N (r + 1), W' I *
          ∑ k : Fin (r + 1),
            if (fun i : Fin r => I.val (k.succAbove i)) = J.val then
              (-1 : ℝ) ^ (k : ℕ) * (Pi.single (M := fun _ => ℝ) β (1 : ℝ)) (I.val k) else 0) ^ 2 =
        ∑ I : BladeIdx N (r + 1),
          if ∃ k : Fin (r + 1), (fun i : Fin r => I.val (k.succAbove i)) = J.val ∧ I.val k = β then
            (W' I) ^ 2 else 0 := by
      intro J
      by_cases hex : ∃ (I : BladeIdx N (r + 1)) (k : Fin (r + 1)),
          (fun i : Fin r => I.val (k.succAbove i)) = J.val ∧ I.val k = β
      · rcases hex with ⟨I₀, k₀, hsucc₀, hβ₀⟩
        have huniq : ∀ (I : BladeIdx N (r + 1)) (k : Fin (r + 1)),
            ((fun i : Fin r => I.val (k.succAbove i)) = J.val ∧ I.val k = β) ↔ I = I₀ ∧ k = k₀ := by
          intro I k
          constructor
          · rintro ⟨hsucc, hβ⟩
            have himg : Finset.univ.image I.val = Finset.univ.image I₀.val := by
              ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨m, rfl⟩
                by_cases hmk : m = k
                · exact ⟨k₀, by rw [hβ₀, hmk, hβ]⟩
                · rcases Fin.exists_succAbove_eq hmk with ⟨i, rfl⟩
                  exact ⟨k₀.succAbove i, by rw [congrFun hsucc₀ i, congrFun hsucc i]⟩
              · rintro ⟨m, rfl⟩
                by_cases hmk : m = k₀
                · exact ⟨k, by rw [hβ, hmk, hβ₀]⟩
                · rcases Fin.exists_succAbove_eq hmk with ⟨i, rfl⟩
                  exact ⟨k.succAbove i, by rw [congrFun hsucc i, congrFun hsucc₀ i]⟩
            have hIeq : I = I₀ := Subtype.ext (strictMono_eq_of_image_eq I.property I₀.property himg)
            subst hIeq
            exact ⟨rfl, I.property.injective (hβ.trans hβ₀.symm)⟩
          · rintro ⟨rfl, rfl⟩; exact ⟨hsucc₀, hβ₀⟩
        have hlhs : ∑ I : BladeIdx N (r + 1), W' I *
            ∑ k : Fin (r + 1),
              (if (fun i : Fin r => I.val (k.succAbove i)) = J.val then
                (-1 : ℝ) ^ (k : ℕ) * (Pi.single (M := fun _ => ℝ) β (1 : ℝ)) (I.val k) else 0) =
            W' I₀ * (-1 : ℝ) ^ (k₀ : ℕ) := by
          rw [Finset.sum_eq_single I₀]
          · congr 1
            rw [Finset.sum_eq_single k₀]
            · simp [hsucc₀, hβ₀]
            · intro k _ hk
              split_ifs with h1
              · have hne : I₀.val k ≠ β := fun h => hk ((huniq I₀ k).mp ⟨h1, h⟩).2
                simp [Pi.single_apply, hne]
              · rfl
            · simp
          · intro I _ hI
            have h0 : ∑ k : Fin (r + 1),
                (if (fun i : Fin r => I.val (k.succAbove i)) = J.val then
                  (-1 : ℝ) ^ (k : ℕ) * (Pi.single (M := fun _ => ℝ) β (1 : ℝ)) (I.val k) else 0) = 0 :=
              Finset.sum_eq_zero fun k _ => by
                split_ifs with h1
                · have hne : I.val k ≠ β := fun h => hI ((huniq I k).mp ⟨h1, h⟩).1
                  simp [Pi.single_apply, hne]
                · rfl
            rw [h0, mul_zero]
          · simp
        rw [hlhs, mul_pow, ← pow_mul, mul_comm (k₀ : ℕ) 2, pow_mul]
        norm_num
        symm
        rw [Finset.sum_eq_single I₀]
        · rw [ite_eq_left ⟨k₀, hsucc₀, hβ₀⟩]
        · intro I _ hI
          have hne : ¬ ∃ k : Fin (r + 1), (fun i : Fin r => I.val (k.succAbove i)) = J.val ∧ I.val k = β :=
            fun ⟨k, hk⟩ => hI ((huniq I k).mp hk).1
          simp [hne]
        · simp
      · push Not at hex
        have hlhs : ∑ I : BladeIdx N (r + 1), W' I *
            ∑ k : Fin (r + 1),
              (if (fun i : Fin r => I.val (k.succAbove i)) = J.val then
                (-1 : ℝ) ^ (k : ℕ) * (Pi.single (M := fun _ => ℝ) β (1 : ℝ)) (I.val k) else 0) = 0 :=
          Finset.sum_eq_zero fun I _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => by
            split_ifs with h1
            · simp [hex I k h1]
            · rfl)
        rw [hlhs, zero_pow (by norm_num)]
        symm
        exact Finset.sum_eq_zero fun I _ => by
          have hne : ¬ ∃ k : Fin (r + 1), (fun i : Fin r => I.val (k.succAbove i)) = J.val ∧ I.val k = β :=
            fun ⟨k, h1, h2⟩ => hex I k h1 h2
          simp [hne]
    simp_rw [hcoord]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases hmem : ∃ m : Fin (r + 1), I.val m = β
    · rw [ite_eq_left hmem]
      rcases hmem with ⟨m₀, hm₀⟩
      let J₀ : BladeIdx N r :=
        ⟨fun i => I.val (m₀.succAbove i), I.property.comp (Fin.strictMono_succAbove m₀)⟩
      rw [Finset.sum_eq_single J₀]
      · rw [ite_eq_left ⟨m₀, rfl, hm₀⟩]
      · intro J _ hJ
        have hne : ¬ ∃ k : Fin (r + 1), (fun i : Fin r => I.val (k.succAbove i)) = J.val ∧ I.val k = β := by
          rintro ⟨k, hk1, hk2⟩
          have hkm : k = m₀ := I.property.injective (hk2.trans hm₀.symm)
          subst hkm
          exact hJ (Subtype.ext hk1.symm)
        simp [hne]
      · simp
    · simp only [hmem, ↓reduceIte]
      exact Finset.sum_eq_zero fun J _ => by
        have hne : ¬ ∃ k : Fin (r + 1), (fun i : Fin r => I.val (k.succAbove i)) = J.val ∧ I.val k = β :=
          fun ⟨k, _, hk2⟩ => hmem ⟨k, hk2⟩
        simp [hne]
  simp_rw [hsingle]
  rw [Finset.sum_comm]
  unfold bladeNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun I _ => ?_
  have hcnt : ∑ β ∈ Finset.univ.filter (fun a : Fin N => r + 1 ≤ a.val),
      (if ∃ m : Fin (r + 1), I.val m = β then (W' I) ^ 2 else 0) =
      ((Finset.univ.filter fun m : Fin (r + 1) => r + 1 ≤ (I.val m).val).card : ℝ) * (W' I) ^ 2 := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 2
    have himg : (Finset.univ.filter (fun m : Fin (r + 1) => r + 1 ≤ (I.val m).val)).image I.val =
        (Finset.univ.filter (fun a : Fin N => r + 1 ≤ a.val)).filter
          (fun β => ∃ m : Fin (r + 1), I.val m = β) := by
      ext β
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨m, hm, rfl⟩; exact ⟨hm, m, rfl⟩
      · rintro ⟨hβ, m, rfl⟩; exact ⟨m, hβ, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ I.property.injective]
  rw [hcnt]
  by_cases hj : j < (Finset.univ.filter fun m : Fin (r + 1) => r + 1 ≤ (I.val m).val).card
  · rw [hsupp I hj, zero_pow (by norm_num), mul_zero, mul_zero]
  · push Not at hj
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (sq_nonneg _)

end

end InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds
