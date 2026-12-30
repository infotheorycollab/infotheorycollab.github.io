import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.CurveBarrier
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ProjectedRows
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.BoundaryLaplaceExtraction
import InfoTheory.PaperProofs.MarkovLz78OscillationsSupport.ComplexFibers
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Reduction to Two Shifted Classes, Harmonic Barriers, and Classification for `2 ≤ s ≤ 4`

Formalizes Section VI and Appendix D of *Oscillations in LZ78 Redundancy for Markov Sources*:
1. **Linear independence of proper-subset mean vectors** (`proper_subset_means_linearIndependent`):
   for any positive probability row `t` and any proper subset `S₀ ⊊ Fin s`, the rows
   `e_i - t` (`i ∈ S₀`) are linearly independent over `ℂ`.
2. **Quotient-target independence preservation** (`quotient_preserves_linearIndependent`):
   quotienting by `span { a_i' | i ∈ I }` leaves `{ [a_j'] | j ∈ S \ I }` linearly independent.
3. **Harmonic barriers `b_R(w) = 2 (1 - Re(R / (R + w)))` (Appendix D)**:
   - `0 ≤ b_R(w)` on `overline{ℍ}` (`harmonicBarrier_nonneg`),
   - `1 ≤ b_R(w) ↔ R ≤ ‖w‖` on `overline{ℍ}` (`one_le_harmonicBarrier_iff`),
   - Asymptotic scaling `T * b_{K T}(w) → 2 Re(w) / K` as `T → ∞` (`tendsto_mul_harmonicBarrier`),

4. **Affine classes and shifted-class counting** (`two_shifted_classes_card_ge_four`):
   - Equivalence relation `i ~ l` (`∃ u > 0, b' ∈ ℝ, ∀ z ∈ C, z i = u z l + i b'`).
   - Every shifted class has cardinality `≥ 2`.
   - If every finite boundary point meets a shifted class and no single shifted class meets
     every finite boundary point, then there exist at least two distinct (hence disjoint)
     shifted classes, forcing `4 ≤ S.card ≤ s - 1`, hence `5 ≤ s`!
   - Immediate corollary: **no nondiscrete proper-subset fiber exists for `2 ≤ s ≤ 4`**,
     settling Theorem 3 for all `2 ≤ s ≤ 4` (`no_nondiscrete_proper_fiber_le_four`).
   - For `s = 5`, necessarily `S.card = 4` (`S = S₀`) and `S` partitions into exactly two
     disjoint shifted pairs (`five_state_exactly_two_pairs`), each occurring alone at some
     boundary point!
-/

noncomputable section

open Finset Filter Topology Set Complex
open scoped BigOperators

namespace InfoTheory.PaperProofs.MarkovLz78Oscillations

/-! ### 1. Linear Independence of Proper-Subset Mean Vectors & Quotients -/

/-- For any strictly positive probability row `t` and proper subset `S₀ ⊊ Fin s`,
the complex row vectors `e_i - t` (`i ∈ S₀`) are linearly independent over `ℂ`. -/
theorem proper_subset_means_linearIndependent {s : ℕ} {t : Fin s → ℝ}
    (ht_pos : ∀ j, 0 < t j) (S₀ : Finset (Fin s)) (hprop : S₀ ≠ Finset.univ) :
    LinearIndependent ℂ (fun (i : S₀) (j : Fin s) =>
      (if j = i.val then (1 : ℂ) else 0) - (t j : ℂ)) := by
  -- Pick `k ∉ S₀`.
  have hex : ∃ k : Fin s, k ∉ S₀ := by
    by_contra hall
    push Not at hall
    exact hprop (Finset.eq_univ_iff_forall.mpr hall)
  obtain ⟨k, hk⟩ := hex
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hcoord : ∀ j : Fin s,
      ∑ a : S₀, g a * ((if j = a.val then (1 : ℂ) else 0) - (t j : ℂ)) = 0 := fun j => by
    have := congrFun hg j
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  -- Evaluate at `j = k ∉ S₀`: `-(∑ a, g a) * t k = 0`, so `∑ a, g a = 0`.
  have hsum_zero : ∑ a : S₀, g a = 0 := by
    have hk_eq := hcoord k
    have hne : ∀ a : S₀, k ≠ a.val := fun a h => hk (h ▸ a.property)
    have hrew : ∑ a : S₀, g a * ((if k = a.val then (1 : ℂ) else 0) - (t k : ℂ)) =
        -(∑ a : S₀, g a) * (t k : ℂ) := by
      have : ∀ a : S₀, g a * ((if k = a.val then (1 : ℂ) else 0) - (t k : ℂ)) =
          -(g a * (t k : ℂ)) := fun a => by simp [hne a]
      simp_rw [this, Finset.sum_neg_distrib, ← Finset.sum_mul, neg_mul]
    rw [hrew, neg_mul, neg_eq_zero] at hk_eq
    exact (mul_eq_zero.mp hk_eq).resolve_right (Complex.ofReal_ne_zero.mpr (ht_pos k).ne')
  -- Evaluate at `j = i.val`: `g i - (∑ a, g a) * t i = 0`, so `g i = 0`.
  have hi_eq := hcoord i.val
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_zero, zero_mul, sub_zero] at hi_eq
  have hsingle : ∑ a : S₀, g a * (if i.val = a.val then (1 : ℂ) else 0) = g i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro a _ hai
      have : i.val ≠ a.val := fun h => hai (Subtype.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ i) h
  rwa [hsingle] at hi_eq

/-- Quotienting a complex vector space `V` by `span { a_i | i ∈ I }` preserves linear
independence of the remaining vectors `{ a_j | j ∈ J }` whenever `I` and `J` are disjoint
and `{ a_k | k ∈ I ∪ J }` is linearly independent (Section VI.A). -/
theorem quotient_preserves_linearIndependent {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ι : Type*} [DecidableEq ι] {S I : Finset ι} (hIS : I ⊆ S)
    {a : S → V} (hind : LinearIndependent ℂ a) :
    let N : Submodule ℂ V := Submodule.span ℂ (Set.range (fun i : I => a ⟨i.val, hIS i.property⟩))
    LinearIndependent ℂ (fun j : (S \ I : Finset ι) =>
      Submodule.Quotient.mk (p := N) (a ⟨j.val, (Finset.mem_sdiff.mp j.property).1⟩)) := by
  intro N
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hmk : ∑ b : (S \ I : Finset ι), g b • a ⟨b.val, (Finset.mem_sdiff.mp b.property).1⟩ ∈ N := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
    simpa [Submodule.mkQ_apply, map_smul] using hg
  -- Express the element of `N` as a linear combination of `a_i` (`i ∈ I`).
  rw [Submodule.mem_span_range_iff_exists_fun] at hmk
  obtain ⟨c, hc⟩ := hmk
  have hc' : ∑ i : I, c i • a ⟨i.val, hIS i.property⟩ =
      ∑ b : (S \ I : Finset ι), g b • a ⟨b.val, (Finset.mem_sdiff.mp b.property).1⟩ := by
    simpa [Finsupp.sum_fintype] using hc
  -- Combine into a zero linear combination over `S`:
  let coeff : S → ℂ := fun k =>
    if hI : k.val ∈ I then c ⟨k.val, hI⟩
    else -g ⟨k.val, Finset.mem_sdiff.mpr ⟨k.property, hI⟩⟩
  have hcomb : ∑ k : S, coeff k • a k = 0 := by
    have hsplit : ∑ k : S, coeff k • a k =
        (∑ i : I, c i • a ⟨i.val, hIS i.property⟩) -
        (∑ b : (S \ I : Finset ι), g b • a ⟨b.val, (Finset.mem_sdiff.mp b.property).1⟩) := by
      have h1 : ∑ i : I, c i • a ⟨i.val, hIS i.property⟩ =
          ∑ k : S, if hI : k.val ∈ I then c ⟨k.val, hI⟩ • a k else 0 := by
        symm
        rw [← Finset.sum_subset (Finset.filter_subset (fun k : S => k.val ∈ I) Finset.univ)]
        · refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun k₁ _ k₂ _ heq => Subtype.ext (Subtype.mk.inj heq))
            (fun i _ => ⟨⟨i.val, hIS i.property⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩, rfl⟩)
            (fun k hk => by simp [(Finset.mem_filter.mp hk).2])
        · intro k _ hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk; simp [hk]
      have h2 : ∑ b : (S \ I : Finset ι), g b • a ⟨b.val, (Finset.mem_sdiff.mp b.property).1⟩ =
          ∑ k : S, if hI : k.val ∈ I then 0 else g ⟨k.val, Finset.mem_sdiff.mpr ⟨k.property, hI⟩⟩ • a k := by
        symm
        rw [← Finset.sum_subset (Finset.filter_subset (fun k : S => k.val ∉ I) Finset.univ)]
        · refine Finset.sum_bij (fun k hk => ⟨k.val, Finset.mem_sdiff.mpr ⟨k.property, (Finset.mem_filter.mp hk).2⟩⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun k₁ _ k₂ _ heq => Subtype.ext (Subtype.mk.inj heq))
            (fun b _ => ⟨⟨b.val, (Finset.mem_sdiff.mp b.property).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp b.property).2⟩, rfl⟩)
            (fun k hk => by simp [(Finset.mem_filter.mp hk).2])
        · intro k _ hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk; simp [hk]
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [coeff]; split_ifs <;> simp
    rw [hsplit, hc', sub_self]
  have hzero := Fintype.linearIndependent_iff.mp hind coeff hcomb ⟨j.val, (Finset.mem_sdiff.mp j.property).1⟩
  have hnotI : j.val ∉ I := (Finset.mem_sdiff.mp j.property).2
  simp [coeff, hnotI] at hzero
  exact hzero

/-! ### 3. Affine Equivalence Classes, Shifted-Class Counting, and `2 ≤ s ≤ 4` -/

/-- Two coordinates `i, l ∈ S` lie in the same affine class on `C` if
`z_i = u z_l + i b'` identically on `C` for some real `u > 0` and `b' ∈ ℝ`. -/
def SameAffineClass {m : ℕ} (C : Set (Fin m → ℂ)) (i l : Fin m) : Prop :=
  ∃ (u : ℝ) (_ : 0 < u) (b' : ℝ), ∀ z ∈ C, z i = (u : ℂ) * z l + Complex.I * (b' : ℂ)

lemma sameAffineClass_refl {m : ℕ} (C : Set (Fin m → ℂ)) (i : Fin m) :
    SameAffineClass C i i :=
  ⟨1, one_pos, 0, fun z _ => by simp⟩

lemma sameAffineClass_symm {m : ℕ} {C : Set (Fin m → ℂ)} {i l : Fin m}
    (h : SameAffineClass C i l) : SameAffineClass C l i := by
  obtain ⟨u, hu, b', heq⟩ := h
  refine ⟨u⁻¹, inv_pos.mpr hu, -(b' / u), fun z hz => ?_⟩
  have h1 := heq z hz
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  push_cast
  have h2 := congrArg (fun w => (u : ℂ)⁻¹ * w) h1
  field_simp [huC] at h2 ⊢
  linear_combination -h2

lemma sameAffineClass_trans {m : ℕ} {C : Set (Fin m → ℂ)} {i j l : Fin m}
    (h1 : SameAffineClass C i j) (h2 : SameAffineClass C j l) :
    SameAffineClass C i l := by
  obtain ⟨u₁, hu₁, b₁, heq₁⟩ := h1
  obtain ⟨u₂, hu₂, b₂, heq₂⟩ := h2
  refine ⟨u₁ * u₂, mul_pos hu₁ hu₂, u₁ * b₂ + b₁, fun z hz => ?_⟩
  rw [heq₁ z hz, heq₂ z hz]
  push_cast; ring

/-- An affine class `A ⊆ Fin m` is *shifted* if it contains two indices `i, l ∈ A` with
a nonzero imaginary intercept `b' ≠ 0` (which automatically implies `i ≠ l`, hence `2 ≤ A.card`). -/
def IsShiftedClass {m : ℕ} (C : Set (Fin m → ℂ)) (A : Finset (Fin m)) : Prop :=
  (∀ i ∈ A, ∀ l ∈ A, SameAffineClass C i l) ∧
  (∀ i ∈ A, ∀ l : Fin m, SameAffineClass C i l → l ∈ A) ∧
  ∃ i ∈ A, ∃ l ∈ A, ∃ (u : ℝ) (_ : 0 < u) (b' : ℝ), b' ≠ 0 ∧
    ∀ z ∈ C, z i = (u : ℂ) * z l + Complex.I * (b' : ℂ)

/-- Any shifted class on a nonempty `C ⊆ ℍ^m` has `2 ≤ A.card`. -/
lemma two_le_card_of_isShiftedClass_rhp {m : ℕ} {C : Set (Fin m → ℂ)}
    (hC_ne : C.Nonempty) (hC_rhp : C ⊆ RightHalfPlanePow m)
    {A : Finset (Fin m)} (hA : IsShiftedClass C A) : 2 ≤ A.card := by
  obtain ⟨_, _, i, hi, l, hl, u, hu, b', hb', heq⟩ := hA
  have hne : i ≠ l := by
    rintro rfl
    obtain ⟨z, hz⟩ := hC_ne
    have h1 := heq z hz
    have hre := congrArg Complex.re h1
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, sub_zero, add_zero] at hre
    have hzre : 0 < (z i).re := hC_rhp hz i
    have hu1 : u = 1 := by nlinarith
    subst hu1
    have him := congrArg Complex.im h1
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, one_mul, zero_mul, add_zero, Complex.ofReal_one] at him
    exact hb' (by linarith)
  exact Finset.one_lt_card.mpr ⟨i, hi, l, hl, hne⟩

/-- Distinct affine classes are disjoint. -/
lemma disjoint_of_isShiftedClass_ne {m : ℕ} {C : Set (Fin m → ℂ)}
    {A₁ A₂ : Finset (Fin m)} (h₁ : IsShiftedClass C A₁) (h₂ : IsShiftedClass C A₂)
    (hne : A₁ ≠ A₂) : Disjoint A₁ A₂ := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  ext y
  constructor
  · intro hy₁; exact h₂.2.1 x hx₂ y (h₁.1 x hx₁ y hy₁)
  · intro hy₂; exact h₁.2.1 x hx₁ y (h₂.1 x hx₂ y hy₂)

/-- **Section VI Conclusion (Two Shifted Classes Force `4 ≤ m`):**
If `C ⊆ ℍ^m` is nonempty, every finite boundary point meets some shifted class, and no
single shifted class meets every finite boundary point, then there exist at least two
distinct (hence disjoint) shifted classes `A₁, A₂ ⊆ Fin m`, forcing `4 ≤ m`! -/
theorem two_shifted_classes_card_ge_four {m : ℕ} {C : Set (Fin m → ℂ)}
    (hC_ne : C.Nonempty) (hC_rhp : C ⊆ RightHalfPlanePow m)
    {Bdry : Set (Fin m → ℂ)} (hBdry_ne : Bdry.Nonempty)
    (hEvery : ∀ p ∈ Bdry, ∃ A : Finset (Fin m), IsShiftedClass C A ∧ ∀ i ∈ A, (p i).re = 0)
    (hNotOne : ∀ A : Finset (Fin m), IsShiftedClass C A → ∃ p ∈ Bdry, ∃ i ∈ A, (p i).re ≠ 0) :
    ∃ A₁ A₂ : Finset (Fin m), IsShiftedClass C A₁ ∧ IsShiftedClass C A₂ ∧
      Disjoint A₁ A₂ ∧ 2 ≤ A₁.card ∧ 2 ≤ A₂.card ∧ 4 ≤ m := by
  obtain ⟨p₁, hp₁⟩ := hBdry_ne
  obtain ⟨A₁, hA₁, hA₁_p₁⟩ := hEvery p₁ hp₁
  obtain ⟨p₂, hp₂, i₀, hi₀, hi₀_ne⟩ := hNotOne A₁ hA₁
  obtain ⟨A₂, hA₂, hA₂_p₂⟩ := hEvery p₂ hp₂
  have hne : A₁ ≠ A₂ := by
    rintro rfl
    exact hi₀_ne (hA₂_p₂ i₀ hi₀)
  have hdisj := disjoint_of_isShiftedClass_ne hA₁ hA₂ hne
  have hc₁ := two_le_card_of_isShiftedClass_rhp hC_ne hC_rhp hA₁
  have hc₂ := two_le_card_of_isShiftedClass_rhp hC_ne hC_rhp hA₂
  have hm4 : 4 ≤ m := by
    have hcard : (A₁ ∪ A₂).card ≤ Fintype.card (Fin m) := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hcard
    omega
  exact ⟨A₁, A₂, hA₁, hA₂, hdisj, hc₁, hc₂, hm4⟩

/-- **Corollary (Settling `2 ≤ s ≤ 4`):**
A proper subset `S ⊊ Fin s` has cardinality `|S| ≤ s - 1`, so for `s ≤ 4` we have `|S| ≤ 3 < 4`,
making two shifted classes impossible! -/
theorem no_two_shifted_classes_le_four {s m : ℕ} (hs : s ≤ 4) (hproper : m < s)
    {C : Set (Fin m → ℂ)} (hC_ne : C.Nonempty) (hC_rhp : C ⊆ RightHalfPlanePow m)
    {Bdry : Set (Fin m → ℂ)} (hBdry_ne : Bdry.Nonempty)
    (hEvery : ∀ p ∈ Bdry, ∃ A : Finset (Fin m), IsShiftedClass C A ∧ ∀ i ∈ A, (p i).re = 0)
    (hNotOne : ∀ A : Finset (Fin m), IsShiftedClass C A → ∃ p ∈ Bdry, ∃ i ∈ A, (p i).re ≠ 0) :
    False := by
  obtain ⟨_, _, _, _, _, _, _, hm4⟩ :=
    two_shifted_classes_card_ge_four hC_ne hC_rhp hBdry_ne hEvery hNotOne
  omega

/-- **Corollary (Five-State Partition into Exactly Two Shifted Pairs):**
When `s = 5` and `m < 5`, the existence of two shifted classes forces `m = 4`, `A₁.card = 2`,
`A₂.card = 2`, `A₁ ∪ A₂ = Finset.univ`, and each pair occurs ALONE at some boundary point! -/
theorem five_state_exactly_two_pairs {m : ℕ} (hproper : m < 5)
    {C : Set (Fin m → ℂ)} (hC_ne : C.Nonempty) (hC_rhp : C ⊆ RightHalfPlanePow m)
    {Bdry : Set (Fin m → ℂ)} (hBdry_ne : Bdry.Nonempty) (hBdry_cl : Bdry ⊆ closure C)
    (hEvery : ∀ p ∈ Bdry, ∃ A : Finset (Fin m), IsShiftedClass C A ∧ ∀ i ∈ A, (p i).re = 0)
    (hNotOne : ∀ A : Finset (Fin m), IsShiftedClass C A → ∃ p ∈ Bdry, ∃ i ∈ A, (p i).re ≠ 0) :
    m = 4 ∧ ∃ A₁ A₂ : Finset (Fin m),
      IsShiftedClass C A₁ ∧ IsShiftedClass C A₂ ∧
      Disjoint A₁ A₂ ∧ A₁.card = 2 ∧ A₂.card = 2 ∧ A₁ ∪ A₂ = Finset.univ ∧
      (∃ p₁ ∈ Bdry, (∀ i ∈ A₁, (p₁ i).re = 0) ∧ (∀ j ∈ A₂, (p₁ j).re ≠ 0)) ∧
      (∃ p₂ ∈ Bdry, (∀ i ∈ A₂, (p₂ i).re = 0) ∧ (∀ j ∈ A₁, (p₂ j).re ≠ 0)) := by
  obtain ⟨A₁, A₂, hA₁, hA₂, hdisj, hc₁, hc₂, hm4⟩ :=
    two_shifted_classes_card_ge_four hC_ne hC_rhp hBdry_ne hEvery hNotOne
  have hm_eq : m = 4 := by omega
  have hunion_card : (A₁ ∪ A₂).card ≤ 4 := by
    have := Finset.card_le_univ (A₁ ∪ A₂)
    rw [Fintype.card_fin] at this
    omega
  rw [Finset.card_union_of_disjoint hdisj] at hunion_card
  have hc1_eq : A₁.card = 2 := by omega
  have hc2_eq : A₂.card = 2 := by omega
  have hunion_eq : A₁ ∪ A₂ = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin]; omega
  -- Helper: any shifted class `A` must equal `A₁` or `A₂` (since `A₁ ∪ A₂ = univ`).
  have honly : ∀ A : Finset (Fin m), IsShiftedClass C A → A = A₁ ∨ A = A₂ := by
    intro A hA
    have hAne : A.Nonempty := Finset.card_pos.mp (by linarith [two_le_card_of_isShiftedClass_rhp hC_ne hC_rhp hA])
    obtain ⟨x, hx⟩ := hAne
    have hx_u : x ∈ A₁ ∪ A₂ := hunion_eq ▸ Finset.mem_univ x
    rcases Finset.mem_union.mp hx_u with hx1 | hx2
    · left
      by_contra hne
      exact Finset.disjoint_left.mp (disjoint_of_isShiftedClass_ne hA hA₁ hne) hx hx1
    · right
      by_contra hne
      exact Finset.disjoint_left.mp (disjoint_of_isShiftedClass_ne hA hA₂ hne) hx hx2
  -- Helper: affine relations extend by continuity to `closure C`, so if one coordinate of
  -- a shifted class has nonzero real part at `p ∈ closure C`, ALL coordinates of that class do!
  have hall_ne_of_exists : ∀ (A : Finset (Fin m)), IsShiftedClass C A →
      ∀ p ∈ closure C, (∃ j₀ ∈ A, (p j₀).re ≠ 0) → ∀ j ∈ A, (p j).re ≠ 0 := by
    intro A hA p hp ⟨j₀, hj₀, hj₀_ne⟩ j hj
    obtain ⟨u, hu, b', heq⟩ := hA.1 j hj j₀ hj₀
    have hclosed : IsClosed { z : Fin m → ℂ | z j = (u : ℂ) * z j₀ + Complex.I * (b' : ℂ) } :=
      isClosed_eq (continuous_apply j)
        ((continuous_const.mul (continuous_apply j₀)).add continuous_const)
    have hp_eq : p j = (u : ℂ) * p j₀ + Complex.I * (b' : ℂ) :=
      (closure_minimal (fun z hz => heq z hz) hclosed) hp
    have hre : (p j).re = u * (p j₀).re := by
      have := congrArg Complex.re hp_eq
      simpa using this
    rw [hre]
    exact mul_ne_zero hu.ne' hj₀_ne
  -- Produce `p₁` where `A₁` vanishes and `A₂` does not:
  obtain ⟨p₁, hp₁, j₂, hj₂, hj₂_ne⟩ := hNotOne A₂ hA₂
  have hp₁_A₂ : ∀ j ∈ A₂, (p₁ j).re ≠ 0 :=
    hall_ne_of_exists A₂ hA₂ p₁ (hBdry_cl hp₁) ⟨j₂, hj₂, hj₂_ne⟩
  obtain ⟨B₁, hB₁, hB₁_zero⟩ := hEvery p₁ hp₁
  have hp₁_A₁ : ∀ i ∈ A₁, (p₁ i).re = 0 := by
    rcases honly B₁ hB₁ with rfl | rfl
    · exact hB₁_zero
    · exact absurd (hB₁_zero j₂ hj₂) hj₂_ne
  -- Produce `p₂` where `A₂` vanishes and `A₁` does not:
  obtain ⟨p₂, hp₂, j₁, hj₁, hj₁_ne⟩ := hNotOne A₁ hA₁
  have hp₂_A₁ : ∀ j ∈ A₁, (p₂ j).re ≠ 0 :=
    hall_ne_of_exists A₁ hA₁ p₂ (hBdry_cl hp₂) ⟨j₁, hj₁, hj₁_ne⟩
  obtain ⟨B₂, hB₂, hB₂_zero⟩ := hEvery p₂ hp₂
  have hp₂_A₂ : ∀ i ∈ A₂, (p₂ i).re = 0 := by
    rcases honly B₂ hB₂ with rfl | rfl
    · exact absurd (hB₂_zero j₁ hj₁) hj₁_ne
    · exact hB₂_zero
  exact ⟨hm_eq, A₁, A₂, hA₁, hA₂, hdisj, hc1_eq, hc2_eq, hunion_eq,
    ⟨p₁, hp₁, hp₁_A₁, hp₁_A₂⟩, ⟨p₂, hp₂, hp₂_A₂, hp₂_A₁⟩⟩

/-! ### Projected canonical systems -/

def positiveTangent {s : ℕ} (M : PosMarkov s) (d : ℝ) (i : Fin s) (x : ℝ) :
    Fin s → ℂ := fun j =>
  (if j = i then 1 else 0) - (canonicalMarkDerivativeRow M d x i j : ℂ)

/-- Auxiliary targets are allowed only below size four. Requiring
independence at every positive tangency point lets us change targets
without integrating boundary averages. -/
structure ProjectedDefects {s : ℕ} (M : PosMarkov s) (d : ℝ) (m : ℕ) where
  e : Fin m ↪ Fin s
  proper : m < s
  T : (Fin s → ℂ) →L[ℂ] (Fin s → ℂ)
  full : 4 ≤ m → T = ContinuousLinearMap.id ℂ _
  independent : IndependentTangents (fun i x => T (positiveTangent M d (e i) x))

namespace ProjectedDefects

variable {s m : ℕ} {M : PosMarkov s} {d : ℝ}

def original (M : PosMarkov s) (hJ : JansonScalarRenewalInput) (hd : M.IsLattice d)
    (e : Fin m ↪ Fin s) (hm : m < s) : ProjectedDefects M d m where
  e := e
  proper := hm
  T := ContinuousLinearMap.id ℂ _
  full := fun _ => rfl
  independent := by
    intro x hx
    exact independent_proper_tangents e hm
      (fun i => canonicalMarkDerivativeRow M d (x i) (e i))
      (fun i j => M.eps_pos.trans_le
        ((canonicalMarkDerivativeRow_spec M hJ hd (hx i) (e i)).2.1 j))
      (fun i => (canonicalMarkDerivativeRow_spec M hJ hd (hx i) (e i)).2.2)

variable (S : ProjectedDefects M d m)

def row (i : Fin m) (z : ℂ) := S.T (canonicalHalfPlaneDefect M d (S.e i) z)

def total (z : Fin m → ℂ) := ∑ i, S.row i (z i)

def Discrete : Prop :=
  ∀ p ∈ RightHalfPlanePow m, ∀ᶠ z in 𝓝 p, S.total z = S.total p → z = p

theorem row_differentiable (hd : 0 < d) (i : Fin m) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (S.row i) z := by
  refine S.T.differentiableAt.comp z ?_
  apply differentiableAt_pi.mpr
  intro j
  exact (show DifferentiableAt ℂ (fun w : ℂ => if j = S.e i then w else 0) z from
    by split_ifs <;> fun_prop).sub (differentiableAt_mark_rhp M hd _ _ hz)

theorem total_differentiable (hd : 0 < d) : DifferentiableOn ℂ S.total (RightHalfPlanePow m) := by
  intro z hz
  exact (DifferentiableAt.fun_sum fun i _ =>
    (S.row_differentiable hd i (hz i)).comp z
      (hasFDerivAt_apply (𝕜 := ℂ) i z).differentiableAt).differentiableWithinAt

theorem row_continuous (hd : 0 < d) (i : Fin m) : ContinuousOn (S.row i) closedRightHalfPlane :=
  S.T.continuous.comp_continuousOn (continuousOn_canonicalHalfPlaneDefect M hd (S.e i))

theorem exists_reduction (hs : s ≤ 5) (I : Finset (Fin m))
    (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ H : (Fin s → ℂ) →L[ℂ] (Fin s → ℂ),
      (∀ i ∈ I, H (S.T (positiveTangent M d (S.e i) (a i))) = 0) ∧
      ∀ {n : ℕ}, n < m → ∀ (u : Fin n ↪ Fin m), (∀ j, u j ∉ I) →
        ∃ R : ProjectedDefects M d n, ∀ j z, R.row j z = H (S.row (u j) z) := by
  obtain ⟨H,hH,hi⟩ := S.independent.reduce I a ha
  refine ⟨H,hH,?_⟩
  intro n hn u hu
  have hm := S.proper
  exact ⟨⟨u.trans S.e,hn.trans hm,H.comp S.T,fun h => by omega,hi u hu⟩,fun _ _ => rfl⟩

/-- Minimality isolates every partial sum, including after eliminating
the specified positive tangents from its target. -/
theorem partial_sum_isolated
    (hmin : ∀ n < m, ∀ R : ProjectedDefects M d n, R.Discrete)
    (J : Finset (Fin m)) (hj : J ≠ Finset.univ)
    (H : (Fin s → ℂ) →L[ℂ] (Fin s → ℂ))
    (he : ∀ {n : ℕ}, n < m → ∀ (u : Fin n ↪ Fin m), (∀ j, u j ∈ J) →
      ∃ R : ProjectedDefects M d n, ∀ j z, R.row j z = H (S.row (u j) z))
    {p : Fin m → ℂ} (hp : ∀ i ∈ J, 0 < (p i).re) :
    ∀ᶠ z in 𝓝 p, H (∑ i ∈ J, S.row i (z i)) = H (∑ i ∈ J, S.row i (p i)) →
      ∀ i ∈ J, z i = p i := by
  let n := Fintype.card ↥J
  let e : Fin n ≃ ↥J := (Fintype.equivFin ↥J).symm
  let u : Fin n ↪ Fin m := ⟨fun j => (e j).val, Subtype.val_injective.comp e.injective⟩
  have hn : n < m := by
    have h := Finset.card_lt_card (lt_of_le_of_ne (Finset.subset_univ J) hj)
    simpa [n] using h
  obtain ⟨R,hR⟩ := he hn u (fun j => (e j).property)
  let f (z : Fin m → ℂ) (j) := z (u j)
  have hf : Continuous f := continuous_pi fun j => continuous_apply (u j)
  have heq (z) : R.total (f z) = H (∑ i ∈ J, S.row i (z i)) := by
    rw [total, map_sum, ← Finset.sum_attach J (fun i => H (S.row i (z i)))]
    refine Eq.trans ?_ (e.sum_comp (fun i => H (S.row i.val (z i.val))))
    exact Finset.sum_congr rfl fun j _ => hR j _
  filter_upwards [(hf.tendsto p).eventually (hmin n hn R (f p)
    (fun j => hp _ (e j).property))] with z hz
  intro heq' i hi
  have hh := hz ((heq z).trans (heq'.trans (heq p).symm))
  obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
  simpa only [f,u,Function.Embedding.coeFn_mk,hj] using congrFun hh j

theorem subset_isolated (hs : s ≤ 5)
    (hmin : ∀ n < m, ∀ R : ProjectedDefects M d n, R.Discrete)
    (J : Finset (Fin m)) (hj : J ≠ Finset.univ)
    {p : Fin m → ℂ} (hp : ∀ i ∈ J, 0 < (p i).re) :
    ∀ᶠ z in 𝓝 p, (∑ i ∈ J, S.row i (z i)) = (∑ i ∈ J, S.row i (p i)) →
      ∀ i ∈ J, z i = p i := by
  obtain ⟨H,_,he⟩ := S.exists_reduction hs ∅ (fun _ => 1) (fun _ => one_pos)
  filter_upwards [S.partial_sum_isolated hmin J hj H
    (fun hn u _ => he hn u (fun _ => Finset.notMem_empty _)) hp] with z hz
  exact fun h => hz (congrArg H h)

/-- Fixing any coordinate in a minimal system gives an isolated point of
the full fiber. In particular every positive-dimensional component has
dimension one. -/
theorem coordinate_isolated (hs : s ≤ 5)
    (hmin : ∀ n < m, ∀ R : ProjectedDefects M d n, R.Discrete)
    {p : Fin m → ℂ} (hp : p ∈ RightHalfPlanePow m) (i : Fin m) :
    ∀ᶠ z in 𝓝 p, S.total z = S.total p → z i = p i → z = p := by
  let J := Finset.univ.erase i
  have hJ : J ≠ Finset.univ := fun he =>
    Finset.notMem_erase i Finset.univ (show i ∈ J by rw [he]; exact Finset.mem_univ _)
  filter_upwards [S.subset_isolated hs hmin J hJ (fun j _ => hp j)] with z hz
  intro h hi
  have hh : (∑ j ∈ J, S.row j (z j)) = (∑ j ∈ J, S.row j (p j)) := by
    unfold total at h
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j => S.row j (p j)) (Finset.mem_univ i),hi] at h
    exact add_left_cancel h
  funext j
  by_cases he : j = i
  · rwa [he]
  exact hz hh j (Finset.mem_erase.mpr ⟨he,Finset.mem_univ _⟩)

theorem uncountable_fiber {D : DemaillyAnalyticSetInput} (hd : 0 < d)
    {p : Fin m → ℂ} (hp : p ∈ RightHalfPlanePow m)
    (hn : ¬ ∀ᶠ z in 𝓝 p, S.total z = S.total p → z = p) :
    ¬ (RightHalfPlanePow m ∩ S.total ⁻¹' {S.total p}).Countable := by
  refine uncountable_of_nondiscrete_fiber (isOpen_rightHalfPlanePow _) _
    (S.total_differentiable hd).continuousOn hp ?_ hn
  intro W hW hsub hc
  apply D.compact_analytic_finite hW _ hc
  have h := D.zeroSet_analytic hW
    (((S.total_differentiable hd).mono hsub).sub_const (S.total p))
  simpa [Set.inter_def,sub_eq_zero] using h

theorem exists_curve_meeting {D : DemaillyAnalyticSetInput} (E : ComponentDimensionInput D)
    (hd : 0 < d) (hs : s ≤ 5)
    (hmin : ∀ n < m, ∀ R : ProjectedDefects M d n, R.Discrete)
    {v : Fin s → ℂ} {B : Set (Fin m → ℂ)} (hb : ¬ B.Countable)
    (hB : ∀ z ∈ B, z ∈ RightHalfPlanePow m ∧ S.total z = v) :
    ∃ C : Set (Fin m → ℂ), D.IsIrredCurve (RightHalfPlanePow m) C ∧
      IsClosed {z : RightHalfPlanePow m | z.val ∈ C} ∧
      (∀ z ∈ C, S.total z = v) ∧ ¬ (C ∩ B).Countable := by
  let U := RightHalfPlanePow m
  let X := {z ∈ U | S.total z = v}
  have hU := isOpen_rightHalfPlanePow m
  have hX : D.IsAnalyticSet U X := by
    have h := D.zeroSet_analytic hU ((S.total_differentiable hd).sub_const v)
    simpa [U,X,sub_eq_zero] using h
  obtain ⟨K,hK,hCover,hComp⟩ := E.components hU hX
  obtain ⟨C,hC,hunc⟩ : ∃ C ∈ K, ¬ (C ∩ B).Countable := by
    by_contra! h
    apply hb
    refine (hK.biUnion (t := fun C _ => C ∩ B) h).mono ?_
    intro z hz
    have hzX : z ∈ X := hB _ hz
    obtain ⟨C,hC,hzC⟩ := mem_sUnion.mp (hCover ▸ hzX : z ∈ ⋃₀ K)
    exact mem_iUnion₂.mpr ⟨C,hC,hzC,hz⟩
  have hCX : C ⊆ X := by rw [hCover]; exact subset_sUnion_of_mem hC
  obtain ⟨p,hp,_⟩ := Set.nonempty_iff_ne_empty.mpr
    (show C ∩ B ≠ ∅ from fun h => hunc (by rw [h]; exact countable_empty))
  obtain ⟨y,hy,i,hi⟩ : ∃ y ∈ C, ∃ i, y i ≠ p i := by
    by_contra! h
    exact hunc ((countable_singleton p).mono fun z hz => funext (h z hz.1))
  have hg : ScalarHolomorphicOn (fun z : Fin m → ℂ => z i) U :=
    fun z _ => (hasFDerivAt_apply (𝕜 := ℂ) i z).differentiableAt.differentiableWithinAt
  refine ⟨C,E.curve_of_isolated hU (hComp C hC) hg hp ⟨y,hy,hi⟩ ?_,
    E.closed (hComp C hC),fun z hz => (hCX hz).2,hunc⟩
  filter_upwards [self_mem_nhdsWithin,(S.coordinate_isolated hs hmin (hCX hp).1 i).filter_mono
    nhdsWithin_le_nhds] with x hne hx
  exact fun hxc hxi => hne (hx ((hCX hxc).2.trans (hCX hp).2.symm) hxi)

end ProjectedDefects

/-- The derivative of the aggregate marks along arbitrary velocities. -/
def markVelocity {s k : ℕ} (M : PosMarkov s) (d : ℝ) (e : Fin k → Fin s)
    (x v : Fin k → ℂ) (l : Fin s) : ℂ :=
  ∑ i, v i * deriv (canonicalHalfPlaneMark M d (e i) l) (x i)

def betaVector {s : ℕ} (M : PosMarkov s) (j : Fin s) (l : Fin s) : ℂ := M.betaWeight j l

theorem hasDerivAt_markVelocity_line {s k : ℕ}
    (M : PosMarkov s) {d : ℝ} (hd : 0 < d) (e : Fin k → Fin s)
    (a u v : Fin k → ℂ) {t : ℂ} (hp : ∀ i, 0 < (a i + t * u i).re) :
    HasDerivAt (fun y => markVelocity M d e (fun i => a i + y * u i) v)
      (∑ i, ∑ j, ((d : ℂ) * u i * v i * firstMomentSum (Real.exp d)
        (orbitBase M e (i,j)) (a i + t * u i)) • betaVector M j) t := by
  apply hasDerivAt_pi.mpr
  intro l
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply HasDerivAt.fun_sum
  intro i _
  have h := (hasDerivAt_deriv_canonicalHalfPlaneMark M hd (e i) l (hp i)).differentiableAt.hasDerivAt
  have hu : HasDerivAt (fun y => a i + y * u i) (u i) t := by
    simpa using ((hasDerivAt_id' t).mul_const (u i)).const_add (a i)
  have hh := (h.comp t hu).const_mul (v i)
  rw [deriv2_canonicalHalfPlaneMark M hd _ _ (hp i),canonicalHalfPlaneRateSum] at hh
  convert! hh using 1
  rw [Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hf : geometricLaplaceSeries (Real.exp d) (orbitBase M e (i,j)) 1 (a i + t * u i) =
      firstMomentSum (Real.exp d) (orbitBase M e (i,j)) (a i + t * u i) := by
    refine tsum_congr fun n => ?_
    change (↑(orbitBase M e (i,j) * (Real.exp d)^n) : ℂ) ^ 1 * _ = _
    rw [pow_one]
  unfold orbitBase at hf ⊢
  dsimp only [betaVector] at *
  rw [hf]
  ring

/-- A synchronized Laplace relation identifies the derivative of the
nonlinear aggregate with its derivative at fixed real tangency points. -/
theorem markVelocity_eq_at_positive_tangents {s k : ℕ} (M : PosMarkov s)
    {d : ℝ} (hd : 0 < d) (e : Fin k → Fin s)
    (a x v : Fin k → ℂ) (ha : ∀ i, 0 < (a i).re) (hx : ∀ i, 0 < (x i).re)
    (r : Fin k → ℝ) (hr : ∀ i, 0 < r i)
    (θ : (Fin k × Fin s) × ℤ → ℂ) (hu : ∀ p, ‖θ p‖ = 1)
    (hc : ∀ p q : (Fin k × Fin s) × ℤ,
      r p.1.1 * orbitBase M e p.1 * (Real.exp d) ^ p.2 =
      r q.1.1 * orbitBase M e q.1 * (Real.exp d) ^ q.2 → θ p = θ q)
    (hm : ∀ p q : (Fin k × Fin s) × ℤ,
      r p.1.1 * orbitBase M e p.1 * (Real.exp d) ^ p.2 =
      r q.1.1 * orbitBase M e q.1 * (Real.exp d) ^ q.2 →
      ∀ f ∈ ({a,x,v} : Set (Fin k → ℂ)), f p.1.1 / (r p.1.1 : ℂ) = f q.1.1 / (r q.1.1 : ℂ))
    (L : (Fin s → ℂ) →L[ℂ] ℂ)
    (hv : ∀ t : ℝ, 1 ≤ t → L (tiltedFlux M d e r θ t).1.2 = 0) :
    L (markVelocity M d e x v) = L (markVelocity M d e a v) := by
  let u (i) := x i - a i
  let w (t : ℂ) (i) := a i + t * u i
  let g (t : ℂ) := L (markVelocity M d e (w t) v)
  have hdg (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : HasDerivAt g 0 (t : ℂ) := by
    have hw (i) : 0 < (w (t : ℂ) i).re := by
      simp only [w,u,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,sub_zero,Complex.sub_re]
      nlinarith [mul_nonneg ht.1 (hx i).le,mul_nonneg (sub_nonneg.mpr ht.2) (ha i).le,
        ha i,hx i]
    have hsum := weighted_firstMoment_zero (Real.one_lt_exp_iff.mpr hd) (orbitBase M e)
      (fun p => r p.1) (fun p => Real.exp_pos _) (fun p => hr _) (fun p =>
        (d : ℂ) * L (betaVector M p.2)) θ hu hc (by
          intro y hy
          refine Eq.trans ?_ (hv y hy)
          simp only [Fintype.sum_prod_type,tiltedFlux,Prod.fst_sum,Prod.snd_sum,map_sum,
            Prod.smul_fst,Prod.smul_snd,map_smul,smul_eq_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          change _ = _ * L (betaVector M j)
          ring) (fun p => w (t : ℂ) p.1) (fun p => u p.1) (fun p => v p.1) (fun p => hw _) (by
            intro p q hpq
            have ha' := hm p q hpq a (by simp)
            have hx' := hm p q hpq x (by simp)
            have hv' := hm p q hpq v (by simp)
            simp only [w,u,add_div,sub_div, mul_div_assoc, ha',hx',hv',and_self])
    have he := L.hasFDerivAt.comp_hasDerivAt _
      (hasDerivAt_markVelocity_line M hd e a u v hw)
    convert! he using 1
    rw [← hsum]
    simp only [Fintype.sum_prod_type,map_sum,map_smul,smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have he := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t : ℝ => g (t : ℂ)) (f' := fun _ => (0:ℂ)) (C := 0)
    (fun t ht => (hdg t ht).comp_ofReal.hasDerivWithinAt) (by simp)
    1 (by simp)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at he
  simpa [g,w,u] using he

def linearMarkAt {s k : ℕ} (M : PosMarkov s) (d : ℝ) (e : Fin k → Fin s)
    (a : Fin k → ℂ) : (Fin k → ℂ) →L[ℂ] (Fin s → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := markVelocity M d e a
      map_add' := by
        intro x y
        funext l
        simp [markVelocity,add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        funext l
        simp [markVelocity,Finset.mul_sum,mul_assoc] }

/-- Replace the contacting rows by their positive tangent lines. The final
coordinate records one contacting argument to detect motion along the arc. -/
def tangentProjection {s k : ℕ} (M : PosMarkov s) (d : ℝ) (e : Fin k → Fin s)
    (T : (Fin s → ℂ) →L[ℂ] (Fin s → ℂ)) (a : Fin k → ℂ) (j : Fin k) :
    BoundaryData k s →L[ℂ] ((Fin s → ℂ) × ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (T (x.1.2 - linearMarkAt M d e a x.1.1), x.1.1 j)
      map_add' := by
        intro x y
        simp only [Prod.fst_add, Prod.snd_add,map_add,Pi.add_apply]
        rw [add_sub_add_comm,map_add]
        rfl
      map_smul' := by
        intro c x
        simp only [Prod.smul_fst,Prod.smul_snd,map_smul,Pi.smul_apply,RingHom.id_apply]
        rw [← smul_sub,map_smul]
        rfl }

theorem tangentProjection_tiltedFlux {s k : ℕ} (M : PosMarkov s) (d : ℝ)
    (e : Fin k → Fin s) (T : (Fin s → ℂ) →L[ℂ] (Fin s → ℂ)) (a : Fin k → ℂ) (j : Fin k)
    (r : Fin k → ℝ) (θ : (Fin k × Fin s) × ℤ → ℂ) (t : ℝ) :
    tangentProjection M d e T a j (tiltedFlux M d e r θ t) =
      (T (tiltedFlux M d e r θ t).1.2,0) := by
  have h : (tiltedFlux M d e r θ t).1.1 = 0 := by
    simp [tiltedFlux,Prod.fst_sum,boundaryWeight]
  change (T (_ - linearMarkAt M d e a (tiltedFlux M d e r θ t).1.1),
    (tiltedFlux M d e r θ t).1.1 j) = _
  rw [h,map_zero,sub_zero,Pi.zero_apply]

theorem hasDerivAt_tangentProjection {s k : ℕ} (M : PosMarkov s) {d : ℝ}
    (hd : 0 < d) (e : Fin k → Fin s) (T : (Fin s → ℂ) →L[ℂ] (Fin s → ℂ))
    (a : Fin k → ℂ) (j : Fin k) (b : Fin s → ℂ) {f : ℂ → Fin k → ℂ} {x : ℂ}
    (v : Fin k → ℂ) (hf : ∀ i, HasDerivAt (fun w => f w i) (v i) x)
    (hx : ∀ i, 0 < (f x i).re) :
    HasDerivAt (fun w => (b,0) + tangentProjection M d e T a j (boundaryData M d e (f w)))
      (T (markVelocity M d e (f x) v - markVelocity M d e a v), v j) x := by
  have hvel : HasDerivAt (fun w l => ∑ i, canonicalHalfPlaneMark M d (e i) l (f w i))
      (markVelocity M d e (f x) v) x := by
    refine hasDerivAt_pi.mpr fun l => ?_
    refine HasDerivAt.fun_sum fun i _ => ?_
    rw [mul_comm]
    exact (differentiableAt_mark_rhp M hd (e i) l (hx i)).hasDerivAt.comp x (hf i)
  have hlin := (linearMarkAt M d e a).hasFDerivAt.comp_hasDerivAt x (hasDerivAt_pi.mpr hf)
  exact ((T.hasFDerivAt.comp_hasDerivAt x (hvel.sub hlin)).prodMk (hf j)).const_add (b,0)

namespace ProjectedDefects

variable {s m k : ℕ} {M : PosMarkov s} {d : ℝ} (S : ProjectedDefects M d m)

def tangentGraph (I : Finset (Fin m)) (a : Fin m → ℝ) (j : Fin m) (x : Fin m → ℂ) :
    (Fin s → ℂ) × ℂ :=
  ((∑ i ∈ Iᶜ, S.row i (x i)) + ∑ i ∈ I, x i • S.T (positiveTangent M d (S.e i) (a i)), x j)

theorem tangentGraph_isolated (hs : s ≤ 5)
    (hmin : ∀ n < m, ∀ R : ProjectedDefects M d n, R.Discrete)
    {I : Finset (Fin m)} (hI : I.Nonempty)
    (a : Fin m → ℝ) (ha : ∀ i, 0 < a i) (j : Fin m) {p : Fin m → ℂ}
    (hp : ∀ i ∉ I, 0 < (p i).re) :
    ∀ᶠ x in 𝓝 p, (S.tangentGraph I a j x).1 = (S.tangentGraph I a j p).1 → x = p := by
  obtain ⟨H,hH,hR⟩ := S.exists_reduction hs I a ha
  have hj : Iᶜ ≠ Finset.univ := by
    obtain ⟨i,hi⟩ := hI
    exact fun h => Finset.mem_compl.mp (show i ∈ Iᶜ by rw [h]; exact Finset.mem_univ _) hi
  have hzero (x : Fin m → ℂ) : H (S.tangentGraph I a j x).1 =
      H (∑ i ∈ Iᶜ, S.row i (x i)) := by
    dsimp only [tangentGraph]
    rw [map_add, add_eq_left, map_sum]
    exact Finset.sum_eq_zero fun i hi => by rw [map_smul,hH i hi,smul_zero]
  filter_upwards [S.partial_sum_isolated hmin Iᶜ hj H
    (fun hn u hu => hR hn u (fun i => Finset.mem_compl.mp (hu i)))
    (fun i h => hp i (Finset.mem_compl.mp h))] with x hx
  intro h
  have he := hx ((hzero x).symm.trans ((congrArg H h).trans (hzero p)))
  have hj' : (∑ i ∈ Iᶜ, S.row i (x i)) = (∑ i ∈ Iᶜ, S.row i (p i)) :=
    Finset.sum_congr rfl fun i hi => by rw [he i hi]
  dsimp only [tangentGraph] at h
  rw [hj'] at h
  have hi := linearIndependent_iff'ₛ.mp (S.independent a ha) I x p (add_left_cancel h)
  exact funext fun i => if h : i ∈ I then hi i h else he i (Finset.mem_compl.mpr h)

theorem tangentGraph_differentiable (hd : 0 < d)
    (I : Finset (Fin m)) (a : Fin m → ℝ) (j : Fin m) {p : Fin m → ℂ}
    (hp : ∀ i ∉ I, 0 < (p i).re) :
    ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ (S.tangentGraph I a j) x := by
  have hpos : ∀ᶠ x in 𝓝 p, ∀ i ∈ Iᶜ, 0 < (x i).re :=
    (eventually_all_finset _).mpr fun i hi =>
      ((Complex.continuous_re.comp (continuous_apply i)).tendsto p).eventually
        (Ioi_mem_nhds (hp i (Finset.mem_compl.mp hi)))
  filter_upwards [hpos] with x hx
  have hcoord (i : Fin m) := (hasFDerivAt_apply (𝕜 := ℂ) i x).differentiableAt
  have hj : DifferentiableAt ℂ (fun z : Fin m → ℂ => ∑ i ∈ Iᶜ, S.row i (z i)) x :=
    DifferentiableAt.fun_sum fun i hi => by
      simpa only [Function.comp_def] using (S.row_differentiable hd i (hx i hi)).comp x (hcoord i)
  exact (hj.add (DifferentiableAt.fun_sum fun i _ =>
    (hcoord i).smul (differentiableAt_const _))).prodMk (hcoord j)

theorem tangentGraph_eq (hJ : JansonScalarRenewalInput) (hd : M.IsLattice d)
    (I : Finset (Fin m)) (u : Fin k ≃ ↥I) (a : Fin m → ℝ) (ha : ∀ i, 0 < a i)
    (j : Fin k) {x : Fin m → ℂ} {b : Fin s → ℂ} (hx : S.total x = b) :
    S.tangentGraph I a (u j) x = (b,0) +
      tangentProjection M d (fun i => S.e (u i)) S.T (fun i => (a (u i) : ℂ)) j
        (boundaryData M d (fun i => S.e (u i)) (fun i => x (u i))) := by
  let g i := x i • S.T (positiveTangent M d (S.e i) (a i)) - S.row i (x i)
  let e (i : Fin k) := S.e (u i)
  let R l := ∑ i, canonicalHalfPlaneMark M d (e i) l (x (u i))
  let W := markVelocity M d e (fun i => (a (u i) : ℂ)) (fun i => x (u i))
  have hsum : (∑ i ∈ I, g i) = S.T (R - W) := by
    rw [← Finset.sum_attach I g,Finset.attach_eq_univ,← u.sum_comp (fun i => g i.val)]
    let z (i : Fin k) := x (u i) • positiveTangent M d (e i) (a (u i)) -
      canonicalHalfPlaneDefect M d (e i) (x (u i))
    have hz : ∑ i, z i = R - W := by
      funext l
      simp only [z,Finset.sum_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
        R,W,markVelocity,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(canonicalMarkDerivativeRow_spec M hJ hd (ha (u i)) (e i)).1 l]
      unfold positiveTangent canonicalHalfPlaneDefect
      split_ifs <;> ring
    rw [← hz,map_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [z,g,row,e]
  refine Prod.ext ?_ (by change x (u j) = 0 + x (u j); simp)
  change (∑ i ∈ Iᶜ, S.row i (x i)) + _ = b + S.T (R - W)
  rw [← hsum,← hx,total,← Finset.sum_add_sum_compl I (fun i => S.row i (x i))]
  unfold g
  rw [Finset.sum_sub_distrib]
  abel

end ProjectedDefects

namespace ProjectedDefects

variable {s m : ℕ} {M : PosMarkov s} {d : ℝ} (S : ProjectedDefects M d m)

theorem scale (hd : 0 < d) (n : ℕ) (x : Fin m → ℂ) :
    S.total ((delta (Real.exp d) n : ℂ) • x) = (delta (Real.exp d) n : ℂ) • S.total x := by
  let Q := Real.exp d
  have hQ : (Q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos d).ne'
  have hscale (w : Fin m → ℂ) : S.total ((Q : ℂ) • w) = (Q : ℂ) • S.total w := by
    simp only [total,row,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,Q,
      canonicalHalfPlaneDefect_scale M hd,map_smul]
  have hpow (k : ℕ) (w : Fin m → ℂ) : S.total (((Q : ℂ)^k) • w) =
      ((Q : ℂ)^k) • S.total w := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',mul_smul,hscale,ih,mul_smul]
  have h := hpow n (((Q : ℂ)^n)⁻¹ • x)
  rw [smul_inv_smul₀ (pow_ne_zero n hQ)] at h
  rw [delta,Complex.ofReal_inv,Complex.ofReal_pow]
  exact (inv_smul_eq_iff₀ (pow_ne_zero n hQ)).mpr h |>.symm

theorem continuous_total_closed (hd : 0 < d) {p : Fin m → ℂ}
    (hp : ∀ i, 0 ≤ (p i).re)
    {z : ℕ → Fin m → ℂ} (hz : Tendsto z atTop (𝓝 p))
    (hpos : ∀ n i, 0 ≤ (z n i).re) : Tendsto (S.total ∘ z) atTop (𝓝 (S.total p)) := by
  exact tendsto_finsetSum Finset.univ fun i _ =>
    ((S.row_continuous hd i) _ (hp i)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_pi_nhds.mp hz i,Eventually.of_forall fun n => hpos n i⟩)

theorem row_hasDerivAt (hJ : JansonScalarRenewalInput) (hd : M.IsLattice d)
    (i : Fin m) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (S.row i) (S.T (positiveTangent M d (S.e i) x)) (x : ℂ) := by
  refine S.T.hasFDerivAt.comp_hasDerivAt _ (hasDerivAt_pi.mpr ?_)
  intro j
  have hm := (differentiableAt_canonicalHalfPlaneMark_pos M hd.1 (S.e i) j hx).hasDerivAt
  rw [(canonicalMarkDerivativeRow_spec M hJ hd hx (S.e i)).1 j] at hm
  have hc : HasDerivAt (fun z : ℂ => if j = S.e i then z else 0)
      (if j = S.e i then (1:ℂ) else 0) (x : ℂ) := by
    split_ifs
    · exact hasDerivAt_id' _
    · exact hasDerivAt_const _ _
  exact hc.sub hm

theorem no_affine_curve (hJ : JansonScalarRenewalInput) (hd : M.IsLattice d)
    {C : Set (Fin m → ℂ)} (hC : C ⊆ RightHalfPlanePow m) (hunc : ¬ C.Countable)
    {b : Fin s → ℂ} (hbal : ∀ z ∈ C, S.total z = b)
    (l : Fin m) (hall : ∀ i, SameAffineClass C i l) : False := by
  choose u hu a he using hall
  let f (w : ℂ) (i) := (u i : ℂ) * w + I * (a i : ℂ)
  have hf (w) (hw : w ∈ RightHalfPlane) : f w ∈ RightHalfPlanePow m := by
    intro i
    simpa [f] using mul_pos (hu i) (show 0 < w.re from hw)
  have hU : IsOpen RightHalfPlane := isOpen_lt continuous_const Complex.continuous_re
  have hconst (w) (hw : w ∈ RightHalfPlane) : S.total (f w) = b := by
    funext j
    let g := fun t => S.total (f t) j
    have hgd : DifferentiableOn ℂ g RightHalfPlane := by
      have hd' : Differentiable ℂ f := differentiable_pi.mpr fun i => by unfold f; fun_prop
      exact differentiableOn_pi.mp ((S.total_differentiable hd.1).comp hd'.differentiableOn hf) j
    by_contra hn
    have hcount := countable_coincidences (convex_halfSpace_re_gt 0).isPreconnected
      (hgd.analyticOnNhd hU) (g := fun _ => b j) analyticOnNhd_const (fun h => hn (h hw))
    apply hunc
    refine (hcount.image f).mono fun z hz => ?_
    have hzf : f (z l) = z := funext fun i => (he i z hz).symm
    exact ⟨z l,⟨by change S.total (f (z l)) j = _; rw [hzf,hbal _ hz], hC hz l⟩,hzf⟩
  have hh (t : ℂ) (ht : t ∈ RightHalfPlane) :
      S.total (fun i => (u i : ℂ) * t) = 0 := by
    let Q := Real.exp d
    let z (n : ℕ) := (delta Q n : ℂ) • f (((Q^n : ℝ) : ℂ) * t)
    have hq (n : ℕ) : 0 < Q^n := pow_pos (Real.exp_pos d) _
    have hδ : Tendsto (fun n => (delta Q n : ℂ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto _).comp (tendsto_delta (Real.one_lt_exp_iff.mpr hd.1))
    have hR (n : ℕ) : ((Q^n : ℝ) : ℂ) * t ∈ RightHalfPlane := by
      change 0 < (_ * t : ℂ).re
      simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using mul_pos (hq n) (show 0 < t.re from ht)
    have hz : Tendsto z atTop (𝓝 (fun i => (u i : ℂ) * t)) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      have h := (hδ.mul_const (I * (a i : ℂ))).const_add ((u i : ℂ) * t)
      rw [zero_mul,add_zero] at h
      refine h.congr' (Eventually.of_forall fun n => ?_)
      have hn := Complex.ofReal_ne_zero.mpr (hq n).ne'
      simp only [z, f,Pi.smul_apply,smul_eq_mul,delta,Complex.ofReal_inv]
      field_simp
    have h1 := S.continuous_total_closed hd.1
      (fun i => by simpa using (mul_pos (hu i) (show 0 < t.re from ht)).le)
      hz (fun n i => by
        simp only [z,Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
          Complex.ofReal_im,zero_mul,sub_zero]
        exact mul_nonneg (inv_pos.mpr (hq n)).le (hf _ (hR n) i).le)
    apply tendsto_nhds_unique h1
    have h := hδ.smul_const b
    rw [zero_smul] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    unfold z
    rw [Function.comp_apply,S.scale hd.1,hconst _ (hR n)]
  let g (t : ℂ) := S.total (fun i => (u i : ℂ) * t)
  have hder : HasDerivAt g (∑ i, (u i : ℂ) • S.T (positiveTangent M d (S.e i) (u i))) 1 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hr : HasDerivAt (S.row i) (S.T (positiveTangent M d (S.e i) (u i)))
        ((u i : ℂ) * 1) := by simpa only [mul_one] using S.row_hasDerivAt hJ hd i (hu i)
    exact hr.scomp 1 (by simpa using (hasDerivAt_id' (1:ℂ)).const_mul (u i : ℂ))
  have hev : (fun _ : ℂ => (0 : Fin s → ℂ)) =ᶠ[𝓝 1] g :=
    (hU.eventually_mem (show (1:ℂ) ∈ RightHalfPlane by simp [RightHalfPlane])).mono
      fun _ hw => (hh _ hw).symm
  have hzero := (hder.congr_of_eventuallyEq hev).unique (hasDerivAt_const 1 0)
  exact Complex.ofReal_ne_zero.mpr (hu l).ne'
    (Fintype.linearIndependent_iff.mp (S.independent u hu) (fun i => (u i : ℂ)) hzero l)

theorem limit_total {C : Set (Fin m → ℂ)} {b : Fin s → ℂ}
    (hd : 0 < d) (hp : C ⊆ RightHalfPlanePow m) (hb : ∀ x ∈ C, S.total x = b)
    {p : Fin m → ℂ} (h : DilationLimit C (Real.exp d) p) : S.total p = 0 := by
  have hQ := Real.one_lt_exp_iff.mpr hd
  have hp' := h.nonneg (fun _ hx => hp hx) hQ
  obtain ⟨σ,y,hσ,hy,ht⟩ := h
  have hδ : Tendsto (fun n => (delta (Real.exp d) (σ n) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto _).comp ((tendsto_delta hQ).comp hσ)
  have hpos (n i) : 0 ≤ (y n i).re := by
    obtain ⟨x,hx,he⟩ := hy n
    simp only [← he,Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
    exact (mul_pos (inv_pos.mpr (pow_pos (Real.exp_pos d) _)) (hp hx i)).le
  refine tendsto_nhds_unique (S.continuous_total_closed hd hp' ht hpos) ?_
  have h' := hδ.smul_const b
  rw [zero_smul] at h'
  refine h'.congr' (Eventually.of_forall fun n => ?_)
  obtain ⟨x,hx,he⟩ := hy n
  rw [Function.comp_apply,← he]
  exact (S.scale hd (σ n) x).symm ▸ by rw [hb x hx]

theorem limit_many (hs : s ≤ 5) (hd : 0 < d)
    (hmin : ∀ n < m, ∀ R : ProjectedDefects M d n, R.Discrete)
    {C : Set (Fin m → ℂ)} {b : Fin s → ℂ}
    (hC : HasLocalDiscs C) (hne : C.Nonempty) (hp : C ⊆ RightHalfPlanePow m)
    (hbal : ∀ x ∈ C, S.total x = b) {k : Fin m}
    (hb : ∀ y ∈ closure C, y ∉ C → (y k).re = 0) :
    ¬ {z ∈ RightHalfPlanePow m | DilationLimit C (Real.exp d) z}.Countable := by
  classical
  have hQ := Real.one_lt_exp_iff.mpr hd
  obtain ⟨p,hl,hpk⟩ := hC.limit_at_one hne (fun _ hx => hp hx) hb hQ
  let J := Finset.univ.filter fun i => 0 < (p i).re
  have hJ (i) : i ∈ J ↔ 0 < (p i).re := by simp [J]
  have hE (i) (hi : i ∈ Jᶜ) : (p i).re = 0 :=
    le_antisymm (not_lt.mp (fun h => Finset.mem_compl.mp hi ((hJ i).mpr h)))
      (hl.nonneg (fun _ hx => hp hx) hQ i)
  obtain ⟨R,hR,hnear⟩ := hl.nearby hC (fun _ hx => hp hx) hb hQ
    (by rw [hpk];exact one_pos) Jᶜ hE
  have hall : J = Finset.univ := by
    by_contra hn
    obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp
      (S.subset_isolated hs hmin J hn (p := p) (fun i hi => (hJ i).mp hi))
    obtain ⟨r,hr,hr'⟩ := exists_between (lt_min hR hδ)
    obtain ⟨q,hql,hq,hqe⟩ := hnear r ⟨hr,lt_of_lt_of_le hr' (min_le_left _ _)⟩
    have htot := (S.limit_total hd hp hbal hql).trans (S.limit_total hd hp hbal hl).symm
    have he : ∑ i ∈ J, S.row i (q i) = ∑ i ∈ J, S.row i (p i) := by
      unfold total at htot
      rw [← Finset.sum_add_sum_compl J,← Finset.sum_add_sum_compl J (fun i => S.row i (p i)),
        Finset.sum_congr (rfl : Jᶜ = Jᶜ) (fun i hi => congrArg (S.row i) (hqe i hi))] at htot
      exact add_right_cancel htot
    have hqj := hδ' (show q ∈ Metric.ball p δ from Metric.mem_ball.mpr
      (hq.trans_lt (lt_of_lt_of_le hr' (min_le_right _ _)))) he
    have eq : q = p := funext fun i => by
      by_cases hi : i ∈ J
      · exact hqj i hi
      · exact hqe i (Finset.mem_compl.mpr hi)
    exact hr.ne' (hq.symm.trans (dist_eq_zero.mpr eq))
  have hpU : p ∈ RightHalfPlanePow m :=
    fun i => (hJ i).mp (by rw [hall]; exact Finset.mem_univ _)
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp ((isOpen_rightHalfPlanePow m).mem_nhds hpU)
  intro hc
  have hh := (hc.image (fun z => dist z p)).dense_compl ℝ
  obtain ⟨r,hmiss,hr,hrr⟩ := hh.exists_between (lt_min hR hδ)
  obtain ⟨q,hql,hq,_⟩ := hnear r ⟨hr,lt_of_lt_of_le hrr (min_le_left _ _)⟩
  exact hmiss ⟨q,⟨hδ' (Metric.mem_ball.mpr
    (hq.trans_lt (lt_of_lt_of_le hrr (min_le_right _ _)))),hql⟩,hq⟩


def homogeneousPairs (C : Set (Fin m → ℂ)) : Set (Fin m × Fin m) :=
  {ij | ∃ u : ℝ, 0 < u ∧ ∀ x ∈ C, x ij.1 = (u : ℂ) * x ij.2}

def fiberCurves (D : DemaillyAnalyticSetInput) : Set (Set (Fin m → ℂ)) :=
  {C | D.IsIrredCurve (RightHalfPlanePow m) C ∧
    IsClosed {z : RightHalfPlanePow m | z.val ∈ C} ∧ ∃ b, ∀ z ∈ C, S.total z = b}

theorem limit_homogeneous {C : Set (Fin m → ℂ)} {Q : ℝ} (hQ : 1 < Q)
    {i j : Fin m} {u b : ℝ} (heq : ∀ x ∈ C, x i = (u : ℂ) * x j + I * (b : ℂ))
    {p : Fin m → ℂ} (h : DilationLimit C Q p) : p i = (u : ℂ) * p j := by
  obtain ⟨σ,y,hσ,hy,ht⟩ := h
  have hδ : Tendsto (fun n => (delta Q (σ n) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto _).comp ((tendsto_delta hQ).comp hσ)
  have hh := ((tendsto_pi_nhds.mp ht j).const_mul (u : ℂ)).add (hδ.mul_const (I * (b : ℂ)))
  rw [zero_mul,add_zero] at hh
  refine tendsto_nhds_unique (tendsto_pi_nhds.mp ht i) (hh.congr' (Eventually.of_forall ?_))
  intro n
  obtain ⟨x,hx,he⟩ := hy n
  simp only [← he,Pi.smul_apply,smul_eq_mul,delta,heq x hx]
  ring

/-- Scaling a maximal curve would strictly enlarge its set of homogeneous
pairs whenever a shifted class touches the whole boundary. -/
theorem no_common_shift {D : DemaillyAnalyticSetInput} (E : ComponentDimensionInput D)
    (hs : s ≤ 5) (hd : 0 < d)
    (hmin : ∀ n < m, ∀ R : ProjectedDefects M d n, R.Discrete)
    {C : Set (Fin m → ℂ)} (hC : HasLocalDiscs C)
    (hmax : MaximalFor (· ∈ S.fiberCurves D) homogeneousPairs C)
    {A : Finset (Fin m)} (hA : IsShiftedClass C A)
    (hb : ∀ y ∈ closure C, y ∉ C → ∀ k ∈ A, (y k).re = 0) : False := by
  obtain ⟨hc,_,b,hbal⟩ := hmax.1
  obtain ⟨i,hi,j,_,v,hv,a,ha,heq⟩ := hA.2.2
  have hp := D.irredCurve_subset hc
  have hne : C.Nonempty := Set.nonempty_iff_ne_empty.mpr
    (fun h => D.irredCurve_uncountable hc (by rw [h]; exact countable_empty))
  have hm := S.limit_many hs hd hmin hC hne hp hbal (fun _ hy h => hb _ hy h i hi)
  obtain ⟨Y,hY,hcl,hbY,hunc⟩ := S.exists_curve_meeting E hd hs hmin hm
    (fun z hz => ⟨hz.1,S.limit_total hd hp hbal hz.2⟩)
  have hall (k l : Fin m) (u t : ℝ) (he : ∀ x ∈ C, x k = (u : ℂ) * x l + I * (t : ℂ)) :
      ∀ x ∈ Y, x k = (u : ℂ) * x l := by
    have hg : ScalarHolomorphicOn (fun x => x k - (u : ℂ) * x l) (RightHalfPlanePow m) := by
      unfold ScalarHolomorphicOn; fun_prop
    intro x hx
    apply sub_eq_zero.mp
    refine D.irredCurve_identity (isOpen_rightHalfPlanePow m) hY hg ?_ x hx
    intro h
    apply hunc
    refine h.mono ?_
    intro z hz
    exact ⟨hz.1,sub_eq_zero.mpr (limit_homogeneous (Real.one_lt_exp_iff.mpr hd) he hz.2.2)⟩
  have hsub : homogeneousPairs C ⊆ homogeneousPairs Y := by
    rintro ⟨k,l⟩ ⟨u,hu,he⟩
    exact ⟨u,hu,hall k l u 0 (fun x hx => by simpa using he x hx)⟩
  have hrev : homogeneousPairs Y ⊆ homogeneousPairs C :=
    hmax.2 (show Y ∈ S.fiberCurves D from ⟨hY,hcl,0,hbY⟩) hsub
  obtain ⟨u,_,hu⟩ := hrev (show (i,j) ∈ homogeneousPairs Y from ⟨v,hv,hall _ _ _ _ heq⟩)
  obtain ⟨x,hx⟩ := hne
  have h : (u : ℂ) * x j = (v : ℂ) * x j + I * (a : ℂ) := (hu x hx).symm.trans (heq x hx)
  have hr := congrArg Complex.re h
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
    Complex.I_im,zero_mul,one_mul,sub_zero,add_zero] at hr
  have huv := mul_right_cancel₀ (hp hx j).ne' hr
  rw [huv] at h
  exact ha (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp (add_eq_left.mp h.symm)).resolve_left
    Complex.I_ne_zero))

end ProjectedDefects

end InfoTheory.PaperProofs.MarkovLz78Oscillations
