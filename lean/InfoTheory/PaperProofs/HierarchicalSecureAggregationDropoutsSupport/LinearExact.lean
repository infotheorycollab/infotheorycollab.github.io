import InfoTheory.PaperProofs.HierarchicalSecureAggregationDropoutsSupport.Model
import InfoTheory.PaperProofs.HierarchicalSecureAggregationDropoutsSupport.ClusterMI
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Adaptive Key-Linear Schemes and Exactness Theorems Over Arbitrary Finite Fields (Theorems 7–8)

Formalizes Section VI of the manuscript:
- **Definition 1** (`KeyLinearScheme`): announcement-adaptive key-linear schemes over any finite
  field `Fq` with arbitrary (possibly nonlinear) relay maps `g_u^{(2)}`, plus the shift-invariance
  deduction `row(N_A) ⊆ row(M_D)`.
- **Theorem 7** (`thm_linear_t1_converse`): over EVERY finite field `Fq` (arbitrary characteristic),
  every announcement-adaptive key-linear scheme at `V₀ = 1, T = 1, L = k = U₀ - 1, x = y = 1/k`
  satisfies `dim(Z_i) ≥ k + U + 1` (i.e., `R_Z ≥ 1 + (U + 1) / k`), without any pad-separation
  assumption, and every relay map `g_u^{(2)}` is injective on `Fq`.
- **Theorem 8** (`thm_fd_v01_converse`): characteristic-free Determinant Finite-Difference lemma
  (`det_finite_diff_contradiction`) and adaptive key-linear converse over EVERY finite field `Fq`
  (including `𝔽₂`) on `(U ≥ 3, U₀ = 2, V ≥ 2, V₀ = 1, T = 0)` at `x = y = 1/2` of blocklength
  `L = 2m ≤ 2((U - 1)V - 1)`: `dim(Z_i) ≥ (V + 2)m` (i.e., `R_Z ≥ (V + 2)/2`).
-/

open scoped BigOperators
open Matrix Finset Submodule

namespace InfoTheory.PaperProofs.HierarchicalSecureAggregationDropouts

/-! ### Characteristic-Free Determinant Finite-Difference Lemma -/

section DetFiniteDiff

/-- Alternating sum over all subsets `S ⊇ T` of `Fin n` vanishes whenever `T ≠ univ`,
    over EVERY commutative ring `R` (including characteristic 2, where `-1 = 1` and `1 + 1 = 0`). -/
lemma alt_sum_supersets_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    (T : Finset (Fin n)) (hT : T ≠ Finset.univ) :
    ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => T ⊆ S),
      ((-1 : R) ^ S.card) = 0 := by
  have hex : ∃ r₀ : Fin n, r₀ ∉ T := by
    by_contra h
    apply hT
    ext r; simp only [Finset.mem_univ, iff_true]
    by_contra hr; exact h ⟨r, hr⟩
  obtain ⟨r₀, hr₀⟩ := hex
  let F := (Finset.univ : Finset (Finset (Fin n))).filter (fun S => T ⊆ S)
  let F0 := F.filter (fun S => r₀ ∉ S)
  let F1 := F.filter (fun S => r₀ ∈ S)
  have hpart : ∑ S ∈ F, ((-1 : R) ^ S.card) =
      (∑ S ∈ F0, ((-1 : R) ^ S.card)) + (∑ S ∈ F1, ((-1 : R) ^ S.card)) := by
    rw [← Finset.sum_filter_add_sum_filter_not F (fun S => r₀ ∈ S) (fun S => (-1 : R) ^ S.card),
      add_comm]
  rw [hpart]
  have hbij : ∑ S ∈ F1, ((-1 : R) ^ S.card) = ∑ S ∈ F0, (-((-1 : R) ^ S.card)) := by
    refine Finset.sum_bij (fun S _ => S.erase r₀) ?_ ?_ ?_ ?_
    · intro S hS
      have hS1 := Finset.mem_filter.mp hS
      have hSF := Finset.mem_filter.mp hS1.1
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.notMem_erase r₀ S⟩
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun h => hr₀ (h ▸ hx), hSF.2 hx⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (Finset.mem_filter.mp hS₁).2
      have h2 := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
    · intro S hS
      have hS0 := Finset.mem_filter.mp hS
      have hSF := Finset.mem_filter.mp hS0.1
      refine ⟨insert r₀ S, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.Subset.trans hSF.2 (Finset.subset_insert r₀ S)⟩, Finset.mem_insert_self r₀ S⟩,
        Finset.erase_insert hS0.2⟩
    · intro S hS
      have hrS := (Finset.mem_filter.mp hS).2
      have hcard : S.card = (S.erase r₀).card + 1 := (Finset.card_erase_add_one hrS).symm
      rw [hcard, pow_succ]; ring
  rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

/-- **Characteristic-Free Determinant Finite-Difference Contradiction**:
    Over ANY commutative ring `R` with `1 ≠ 0` (in particular ANY finite field `Fq`,
    including `𝔽₂`), there do NOT exist `n ≥ 1` matrices `A : Fin n → Matrix (Fin n) (Fin n) R`
    such that for every nonempty `S : Finset (Fin n)`,
    `det(∑ r ∈ S, A r) = 0` AND `det(1 + ∑ r ∈ S, A r) = 0`. -/
theorem det_finite_diff_contradiction {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (hn : 1 ≤ n) (A : Fin n → Matrix (Fin n) (Fin n) R)
    (h0 : ∀ S : Finset (Fin n), S.Nonempty → (∑ r ∈ S, A r).det = 0)
    (h1 : ∀ S : Finset (Fin n), S.Nonempty → (1 + ∑ r ∈ S, A r).det = 0) :
    False := by
  let P : Finset (Fin n) → R := fun S => (1 + ∑ r ∈ S, A r).det - (∑ r ∈ S, A r).det
  -- On one hand, ∑_S (-1)^(#S) P(S) = P(∅) = det(1) - det(0) = 1
  have hLHS : ∑ S : Finset (Fin n), (-1 : R) ^ S.card * P S = 1 := by
    rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
    · simp only [P, Finset.card_empty, pow_zero, one_mul, Finset.sum_empty, add_zero,
        Matrix.det_one]
      have hdet0 : (0 : Matrix (Fin n) (Fin n) R).det = 0 := by
        have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
        exact Matrix.det_zero
      rw [hdet0, sub_zero]
    · intro S _ hSne
      have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSne
      simp only [P, h0 S hne, h1 S hne, sub_self, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- On the other hand, expanding via Matrix.det_apply and Finset.prod_add gives 0
  have hP_expand : ∀ S : Finset (Fin n),
      P S = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : R) *
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
          (∏ i ∈ I, (1 : Matrix (Fin n) (Fin n) R) (σ i) i) *
          (∏ i ∈ Iᶜ, (∑ r ∈ S, A r (σ i) i)) := by
    intro S
    simp only [P, Matrix.det_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul, Int.cast_mul, ← mul_sub]
    congr 1
    have hsum_entry : ∀ i : Fin n,
        (1 + ∑ r ∈ S, A r) (σ i) i =
          (1 : Matrix (Fin n) (Fin n) R) (σ i) i + ∑ r ∈ S, A r (σ i) i := by
      intro i; simp [Matrix.add_apply, Matrix.sum_apply]
    have hsum_entry0 : ∀ i : Fin n, (∑ r ∈ S, A r) (σ i) i = ∑ r ∈ S, A r (σ i) i := by
      intro i; simp [Matrix.sum_apply]
    simp_rw [hsum_entry, hsum_entry0]
    rw [Finset.prod_add]
    have hpow : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by
      ext I; simp
    rw [hpow, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
    simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty, add_sub_cancel_left]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hcompl : (Finset.univ : Finset (Fin n)) \ I = Iᶜ := rfl
    rw [hcompl]
  have hRHS : ∑ S : Finset (Fin n), (-1 : R) ^ S.card * P S = 0 := by
    simp_rw [hP_expand, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun σ _ => ?_
    simp_rw [← mul_assoc, mul_comm ((-1 : R) ^ _) (Equiv.Perm.sign σ : R), mul_assoc,
      ← Finset.mul_sum]
    suffices hσ : ∑ S : Finset (Fin n), (-1 : R) ^ S.card *
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
          (∏ i ∈ I, (1 : Matrix (Fin n) (Fin n) R) (σ i) i) *
          (∏ i ∈ Iᶜ, ∑ r ∈ S, A r (σ i) i) = 0 by rw [hσ, mul_zero]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun I hI => ?_
    have hIne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hI).1
    have hIc_lt : Iᶜ.card < n := by
      have hcard : I.card + Iᶜ.card = n := by simp [Fintype.card_fin]
      have hpos : 0 < I.card := Finset.card_pos.mpr hIne
      omega
    -- Pull out constant factor ∏ i ∈ I, 1 (σ i) i
    simp_rw [← mul_assoc, mul_comm ((-1 : R) ^ _) (∏ i ∈ I, _), mul_assoc, ← Finset.mul_sum]
    suffices hI0 : ∑ S : Finset (Fin n), (-1 : R) ^ S.card *
        ∏ i ∈ Iᶜ, ∑ r ∈ S, A r (σ i) i = 0 by rw [hI0, mul_zero]
    -- Rewrite ∏ i ∈ Iᶜ, ∑ r ∈ S, A r (σ i) i as ∑ f : Iᶜ → Fin n, (if image f ⊆ S then 1 else 0) * ∏ A
    have hprod_sum : ∀ S : Finset (Fin n),
        ∏ i ∈ Iᶜ, (∑ r ∈ S, A r (σ i) i) =
          ∑ f : ((Iᶜ : Finset (Fin n)) → Fin n),
            (if (Finset.univ.image f) ⊆ S then (1 : R) else 0) *
              ∏ i : (Iᶜ : Finset (Fin n)), A (f i) (σ i.1) i.1 := by
      intro S
      rw [← Finset.prod_coe_sort Iᶜ (fun i => ∑ r ∈ S, A r (σ i) i)]
      have h1 : ∀ i : (Iᶜ : Finset (Fin n)), ∑ r ∈ S, A r (σ i.1) i.1 =
          ∑ r : Fin n, (if r ∈ S then A r (σ i.1) i.1 else 0) := by
        intro i; rw [← Finset.sum_filter]; simp
      simp_rw [h1]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hsub : Finset.univ.image f ⊆ S
      · rw [ite_eq_left hsub, one_mul]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hmem : f i ∈ S := hsub (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
        rw [ite_eq_left hmem]
      · rw [ite_eq_right hsub, zero_mul]
        have hex : ∃ i : (Iᶜ : Finset (Fin n)), f i ∉ S := by
          by_contra hall; push_neg at hall
          apply hsub; intro r hr
          rcases Finset.mem_image.mp hr with ⟨i, _, rfl⟩
          exact hall i
        obtain ⟨i₀, hi₀⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)
    simp_rw [hprod_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun f _ => ?_
    have hfactor : ∑ S : Finset (Fin n),
        (-1 : R) ^ S.card * ((if Finset.univ.image f ⊆ S then (1 : R) else 0) *
          ∏ i : (Iᶜ : Finset (Fin n)), A (f i) (σ i.1) i.1) =
        (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun S => Finset.univ.image f ⊆ S),
          (-1 : R) ^ S.card) * (∏ i : (Iᶜ : Finset (Fin n)), A (f i) (σ i.1) i.1) := by
      rw [Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs <;> ring
    rw [hfactor]
    have hne_univ : Finset.univ.image f ≠ Finset.univ := by
      intro heq
      have hcard : (Finset.univ.image f).card ≤ Iᶜ.card := by
        simpa [Fintype.card_coe] using
          Finset.card_image_le (s := (Finset.univ : Finset (Iᶜ : Finset (Fin n)))) (f := f)
      rw [heq, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    rw [alt_sum_supersets_eq_zero (Finset.univ.image f) hne_univ, zero_mul]
  have h01 : (1 : R) = 0 := hLHS.symm.trans hRHS
  exact one_ne_zero h01

end DetFiniteDiff

/-! ### Definition 1: Announcement-Adaptive Key-Linear Scheme (V₀ = 1) -/

/-- Row space of an `L × R` matrix over `Fq` as a submodule of `Fin R → Fq`. -/
def rowSpace {Fq : Type*} [Field Fq] {L R : ℕ} (M : Matrix (Fin L) (Fin R) Fq) :
    Submodule Fq (Fin R → Fq) :=
  Submodule.span Fq (Set.range M)

/-- Row space of an `L × R` matrix over `Fq` has dimension at most `L`. -/
lemma finrank_rowSpace_le {Fq : Type*} [Field Fq] {L R : ℕ} (M : Matrix (Fin L) (Fin R) Fq) :
    Module.finrank Fq (rowSpace M) ≤ L := by
  let f : (Fin L → Fq) →ₗ[Fq] (Fin R → Fq) :=
    { toFun := fun c => ∑ r : Fin L, c r • M r
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by simp [mul_smul, Finset.smul_sum] }
  have hle : rowSpace M ≤ LinearMap.range f := by
    rw [rowSpace, Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    refine ⟨Pi.single r 1, ?_⟩
    change ∑ x : Fin L, (Pi.single r (1 : Fq) : Fin L → Fq) x • M x = M r
    rw [Finset.sum_eq_single r]
    · simp
    · intro x _ hxr; simp [Pi.single_eq_of_ne hxr]
    · intro h; exact absurd (Finset.mem_univ r) h
  calc
    Module.finrank Fq (rowSpace M)
      ≤ Module.finrank Fq (LinearMap.range f) := Submodule.finrank_mono hle
    _ ≤ Module.finrank Fq (Fin L → Fq) := LinearMap.finrank_range_le f
    _ = L := Module.finrank_fin_fun Fq

/-- Dual-kernel characterization of subspace inclusion in `Fin R → Fq`:
    if every `z : Fin R → Fq` annihilated by `S` is orthogonal to `v`, then `v ∈ S`. -/
lemma mem_of_ker_le {Fq : Type*} [Field Fq] {R : ℕ}
    (S : Submodule Fq (Fin R → Fq)) (v : Fin R → Fq)
    (hker : ∀ z : Fin R → Fq, (∀ w ∈ S, dotProduct w z = 0) → dotProduct v z = 0) :
    v ∈ S := by
  by_contra hv
  let π := S.mkQ
  have hπv : π v ≠ 0 := by
    intro h0; exact hv ((Submodule.Quotient.mk_eq_zero S).mp h0)
  have hli : LinearIndependent Fq (fun _ : Unit => π v) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg ()
    have h1 : g () • π v = 0 := by simpa using hg
    exact (smul_eq_zero.mp h1).resolve_right hπv
  let b1 := Module.Basis.span hli
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend (b1.coord ())
  have hψ1 : ψ (π v) = 1 := by
    have hmem : π v ∈ Submodule.span Fq (Set.range (fun _ : Unit => π v)) :=
      Submodule.subset_span ⟨(), rfl⟩
    have h1 := LinearMap.congr_fun hψ ⟨π v, hmem⟩
    have hb : (⟨π v, hmem⟩ : Submodule.span Fq (Set.range (fun _ : Unit => π v))) = b1 () := by
      ext; simp [b1]
    rw [hb, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at h1
    simpa [LinearMap.comp_apply, Submodule.coe_subtype, b1] using h1
  let φ : (Fin R → Fq) →ₗ[Fq] Fq := ψ.comp π
  let z : Fin R → Fq := fun j => φ (Pi.single j 1)
  have hφ_eq : ∀ w : Fin R → Fq, dotProduct w z = φ w := by
    intro w
    have hw : w = ∑ j : Fin R, w j • Pi.single j (1 : Fq) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, dotProduct, z]
  have hS0 : ∀ w ∈ S, dotProduct w z = 0 := by
    intro w hw
    rw [hφ_eq w]
    change ψ (S.mkQ w) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hw, map_zero]
  have hv0 := hker z hS0
  rw [hφ_eq v] at hv0
  change ψ (π v) = 0 at hv0
  rw [hψ1] at hv0
  exact one_ne_zero hv0

/-- **Definition 1**: Announcement-adaptive key-linear scheme at `V₀ = 1` over an arbitrary
    finite field `Fq` of blocklength `L` and Round-2 user dimension `d2 = x * L`,
    with arbitrary (possibly nonlinear) relay maps `g_u^{(2)}`. -/
structure KeyLinearScheme (U U₀ V T : ℕ) (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (L d2 : ℕ) where
  R : ℕ
  K : User U V → Submodule Fq (Fin R → Fq)
  N : User U V → Matrix (Fin L) (Fin R) Fq
  hN_mem : ∀ i l, N i l ∈ K i
  M2 : User U V → Finset (User U V) → Matrix (Fin d2) (Fin R) Fq
  hM2_mem : ∀ i A r, M2 i A r ∈ K i
  Y2Type : Type
  g2 : Fin U → User U V → Finset (User U V) → (Fin d2 → Fq) → Y2Type
  /-- Exact decodability from timely Round-1 sums and arbitrary relay maps `g2` on timely Round-2 users. -/
  dec : ∀ (B : Finset (Fin U)) (_ : U₀ ≤ B.card)
          (A_u : Fin U → Finset (Fin V)) (_ : ∀ u ∈ B, (A_u u).Nonempty)
          (D : Finset (Fin U)) (_ : D ⊆ B) (_ : U₀ ≤ D.card)
          (i_u : ∀ u : D, Fin V) (_ : ∀ u : D, i_u u ∈ A_u u.1),
        let A : Finset (User U V) := Finset.univ.filter (fun i => i.1 ∈ B ∧ i.2 ∈ A_u i.1)
        ∃ decFn : (∀ _ : B, Fin L → Fq) → (∀ _ : D, Y2Type) → (Fin L → Fq),
          ∀ (W : User U V → Fin L → Fq) (z : Fin R → Fq),
            decFn
              (fun u l => ∑ v ∈ A_u u.1, (W (u.1, v) l + (N (u.1, v) *ᵥ z) l))
              (fun u => g2 u.1 (u.1, i_u u) A (M2 (u.1, i_u u) A *ᵥ z)) =
            (fun l => ∑ i ∈ A, W i l)

namespace KeyLinearScheme

variable {U U₀ V T L d2 : ℕ} {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
variable (S : KeyLinearScheme U U₀ V T Fq L d2)

/-- Aggregate pad matrix `N_A = ∑_{i ∈ A} N_i`. -/
def N_sum (A : Finset (User U V)) : Matrix (Fin L) (Fin S.R) Fq :=
  ∑ i ∈ A, S.N i

/-- **Shift-invariance lemma (Definition 1)**: Even for arbitrary (possibly nonlinear) relay maps
    `g2`, decodability forces `ker(M_D) ⊆ ker(N_A)` and hence `row(N_A) ⊆ ∑_{u ∈ D} row(M_{i_u, A})`. -/
theorem row_NA_le_row_MD
    (B : Finset (Fin U)) (hB : U₀ ≤ B.card)
    (A_u : Fin U → Finset (Fin V)) (hAu : ∀ u ∈ B, (A_u u).Nonempty)
    (D : Finset (Fin U)) (hDB : D ⊆ B) (hD : U₀ ≤ D.card)
    (i_u : ∀ u : D, Fin V) (hiu : ∀ u : D, i_u u ∈ A_u u.1) :
    let A : Finset (User U V) := Finset.univ.filter (fun i => i.1 ∈ B ∧ i.2 ∈ A_u i.1)
    rowSpace (S.N_sum A) ≤ ⨆ u : D, rowSpace (S.M2 (u.1, i_u u) A) := by
  intro A
  obtain ⟨decFn, hdec⟩ := S.dec B hB A_u hAu D hDB hD i_u hiu
  -- First prove ker(M_D) ⊆ ker(N_A) via the shift (W_i, z) ↦ (W_i - N_i z, z) vs (W_i, 0)
  have hker : ∀ z : Fin S.R → Fq,
      (∀ u : D, S.M2 (u.1, i_u u) A *ᵥ z = 0) → S.N_sum A *ᵥ z = 0 := by
    intro z hz
    let W0 : User U V → Fin L → Fq := fun _ _ => 0
    let W1 : User U V → Fin L → Fq := fun i l => -(S.N i *ᵥ z) l
    have h0 := hdec W0 0
    have h1 := hdec W1 z
    -- Round-1 and Round-2 inputs to decFn are identical under (W0, 0) and (W1, z)!
    have hR1 : (fun (u : B) (l : Fin L) => ∑ v ∈ A_u u.1, (W0 (u.1, v) l + (S.N (u.1, v) *ᵥ 0) l)) =
               (fun (u : B) (l : Fin L) => ∑ v ∈ A_u u.1, (W1 (u.1, v) l + (S.N (u.1, v) *ᵥ z) l)) := by
      funext u l; simp [W0, W1]
    have hR2 : (fun (u : D) => S.g2 u.1 (u.1, i_u u) A (S.M2 (u.1, i_u u) A *ᵥ 0)) =
               (fun (u : D) => S.g2 u.1 (u.1, i_u u) A (S.M2 (u.1, i_u u) A *ᵥ z)) := by
      funext u; rw [Matrix.mulVec_zero, hz u]
    rw [hR1, hR2] at h0
    have heq : (fun l => ∑ i ∈ A, W0 i l) = (fun l => ∑ i ∈ A, W1 i l) := h0.symm.trans h1
    funext l
    have hl := congrFun heq l
    simp only [W0, W1, Finset.sum_const_zero, Finset.sum_neg_distrib] at hl
    have hsum : (S.N_sum A *ᵥ z) l = ∑ i ∈ A, (S.N i *ᵥ z) l := by
      simp [N_sum, Matrix.sum_mulVec]
    rw [hsum]
    exact neg_eq_zero.mp hl.symm
  -- Lift ker(M_D) ⊆ ker(N_A) to rowSpace(N_A) ≤ ⨆ u : D, rowSpace(M2 (u, i_u u) A)
  rw [rowSpace, Submodule.span_le]
  rintro _ ⟨l, rfl⟩
  refine mem_of_ker_le _ _ fun z hz => ?_
  have hzD : ∀ u : D, S.M2 (u.1, i_u u) A *ᵥ z = 0 := by
    intro u; funext r
    have hr : S.M2 (u.1, i_u u) A r ∈ ⨆ u' : D, rowSpace (S.M2 (u'.1, i_u u') A) :=
      le_iSup (fun u' : D => rowSpace (S.M2 (u'.1, i_u u') A)) u
        (Submodule.subset_span ⟨r, rfl⟩)
    exact hz _ hr
  have hNA := hker z hzD
  exact congrFun hNA l

/-! ### Theorem 8: Adaptive Linear Exactness via Determinant Finite Differences -/

/-- **Theorem 8 (Determinant Finite-Difference Converse over EVERY finite field `Fq`)**:
    For `U ≥ 3, U₀ = 2, V ≥ 2, V₀ = 1, T = 0`, in every announcement-adaptive key-linear scheme
    over ANY finite field `Fq` (including `𝔽₂`) at `x = y = 1/2` (`d2 = m`, `L = 2m`) with
    `1 ≤ m ≤ (U - 1) * V - 1`, every user `i₀` satisfies `dim(K i₀) ≥ (V + 2) * m`. -/
theorem thm_fd_v01_converse {U V m : ℕ} (hU : 3 ≤ U) (hV : 2 ≤ V)
    (hm1 : 1 ≤ m) (hm_ub : m ≤ (U - 1) * V - 1)
    (S : KeyLinearScheme U 2 V 0 Fq (2 * m) m)
    (i₀ : User U V)
    -- Relay-i₀.1 privacy: local pads N_{i₀.1, v} have full rank 2*m*V,
    -- and Round-2 message for A_0 = {i₀, outside} intersects local pad span trivially
    (hrel_dim : Module.finrank Fq (⨆ v : Fin V, rowSpace (S.N (i₀.1, v)) : Submodule Fq (Fin S.R → Fq)) = 2 * m * V)
    (hrel_r2 : ∀ j_out : User U V, j_out.1 ≠ i₀.1 →
      rowSpace (S.M2 i₀ {i₀, j_out}) ⊓ (⨆ v : Fin V, rowSpace (S.N (i₀.1, v))) = ⊥)
    -- Round-1 server privacy: every admissible announcement A has full pad rank 2*m
    (hr1_rank : ∀ (A : Finset (User U V)),
      (∃ u₁ u₂ : Fin U, u₁ ≠ u₂ ∧ (∃ v₁, (u₁, v₁) ∈ A) ∧ (∃ v₂, (u₂, v₂) ∈ A)) →
      Module.finrank Fq (rowSpace (S.N_sum A)) = 2 * m) :
    (V + 2) * m ≤ Module.finrank Fq (S.K i₀) := by
  let u₀ : Fin U := i₀.1
  let v₀ : Fin V := i₀.2
  let Z1 : Submodule Fq (Fin S.R → Fq) := S.K i₀
  let S1 : Submodule Fq (Fin S.R → Fq) := ⨆ v : Fin V, rowSpace (S.N (u₀, v))
  -- Pick an outside relay u₁ ≠ u₀
  have hex_u1 : ∃ u₁ : Fin U, u₁ ≠ u₀ := by
    by_cases h0 : u₀ = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
  obtain ⟨u₁, hu₁⟩ := hex_u1
  let j₀ : User U V := (u₁, ⟨0, by omega⟩)
  -- Helper: for any admissible A containing i₀ and some outside user j_out (j_out.1 ≠ u₀),
  -- row(N_A) ⊆ row(M2 i₀ A) + row(M2 j_out A), hence dim(π(row(N_A))) ≤ m!
  let π := Z1.mkQ
  have hdim_img_le : ∀ (A : Finset (User U V)) (j_out : User U V),
      i₀ ∈ A → j_out ∈ A → j_out.1 ≠ u₀ →
      (∀ u ∈ (A.image Prod.fst), (Finset.univ.filter (fun v : Fin V => (u, v) ∈ A)).Nonempty) →
      Module.finrank Fq (Submodule.map π (rowSpace (S.N_sum A))) ≤ m := by
    intro A j_out hi₀A hjA hjne _
    let B : Finset (Fin U) := A.image Prod.fst
    let A_u : Fin U → Finset (Fin V) := fun u => Finset.univ.filter (fun v => (u, v) ∈ A)
    let D : Finset (Fin U) := {u₀, j_out.1}
    have hDcard : 2 ≤ D.card := by rw [Finset.card_pair hjne.symm]
    have hDB : D ⊆ B := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact Finset.mem_image.mpr ⟨i₀, hi₀A, rfl⟩
      · rw [Finset.mem_singleton.mp hu']
        exact Finset.mem_image.mpr ⟨j_out, hjA, rfl⟩
    have hBcard : 2 ≤ B.card := le_trans hDcard (Finset.card_le_card hDB)
    have hAu : ∀ u ∈ B, (A_u u).Nonempty := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨⟨u', v'⟩, hmem, rfl⟩
      exact ⟨v', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩
    let i_u : ∀ u : D, Fin V := fun u => if u.1 = u₀ then v₀ else j_out.2
    have hiu : ∀ u : D, i_u u ∈ A_u u.1 := by
      intro u
      dsimp only [i_u, A_u]
      split_ifs with h
      · rw [h]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀A⟩
      · have h2 : u.1 = j_out.1 := by
          rcases Finset.mem_insert.mp u.2 with h1 | h1
          · exact absurd h1 h
          · exact Finset.mem_singleton.mp h1
        rw [h2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjA⟩
    have hA_eq : Finset.univ.filter (fun i : User U V => i.1 ∈ B ∧ i.2 ∈ A_u i.1) = A := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, A_u]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨Finset.mem_image.mpr ⟨(u, v), h, rfl⟩, h⟩
    have hrow := S.row_NA_le_row_MD B hBcard A_u hAu D hDB hDcard i_u hiu
    dsimp only at hrow
    rw [hA_eq] at hrow
    -- Map by π: π kills row(M2 i₀ A) ⊆ Z1, leaving only π(row(M2 j_out A)) of dim ≤ m!
    have hmap_le : Submodule.map π (rowSpace (S.N_sum A)) ≤
        Submodule.map π (rowSpace (S.M2 j_out A)) := by
      calc
        Submodule.map π (rowSpace (S.N_sum A))
          ≤ Submodule.map π (⨆ u : D, rowSpace (S.M2 (u.1, i_u u) A)) :=
              Submodule.map_mono hrow
        _ = ⨆ u : D, Submodule.map π (rowSpace (S.M2 (u.1, i_u u) A)) :=
              Submodule.map_iSup _ _
        _ ≤ Submodule.map π (rowSpace (S.M2 j_out A)) := by
              refine iSup_le fun u => ?_
              by_cases hu : u.1 = u₀
              · have heq : (u.1, i_u u) = i₀ := Prod.ext hu (by simp [i_u, hu, v₀])
                rw [heq]
                have hleZ : rowSpace (S.M2 i₀ A) ≤ Z1 := by
                  rw [rowSpace, Submodule.span_le]
                  rintro _ ⟨r, rfl⟩; exact S.hM2_mem i₀ A r
                have hbot : Submodule.map π (rowSpace (S.M2 i₀ A)) = ⊥ :=
                  eq_bot_iff.mpr (by
                    rintro _ ⟨x, hx, rfl⟩; exact (Submodule.Quotient.mk_eq_zero Z1).mpr (hleZ hx))
                rw [hbot]; exact bot_le
              · have h2 : u.1 = j_out.1 := by
                  rcases Finset.mem_insert.mp u.2 with h1 | h1
                  · exact absurd h1 hu
                  · exact Finset.mem_singleton.mp h1
                have heq : (u.1, i_u u) = j_out := Prod.ext h2 (by simp [i_u, hu])
                rw [heq]
    have hdim_M2 : Module.finrank Fq (rowSpace (S.M2 j_out A)) ≤ m :=
      finrank_rowSpace_le (S.M2 j_out A)
    calc
      Module.finrank Fq (Submodule.map π (rowSpace (S.N_sum A)))
        ≤ Module.finrank Fq (Submodule.map π (rowSpace (S.M2 j_out A))) :=
            Submodule.finrank_mono hmap_le
      _ ≤ Module.finrank Fq (rowSpace (S.M2 j_out A)) :=
            Submodule.finrank_map_le π _
      _ ≤ m := hdim_M2
  -- Step 1: dim(Z1 ∩ S1) ≤ dim(Z1) - m using A_0 = {i₀, j₀}
  have hZ1_S1 : Module.finrank Fq (Z1 ⊓ S1 : Submodule Fq (Fin S.R → Fq)) + m ≤
      Module.finrank Fq Z1 := by
    let A0 : Finset (User U V) := {i₀, j₀}
    let U0 : Submodule Fq (Fin S.R → Fq) := rowSpace (S.M2 i₀ A0)
    have hU0_le_Z1 : U0 ≤ Z1 := by
      dsimp only [U0]; rw [rowSpace, Submodule.span_le]; rintro _ ⟨r, rfl⟩; exact S.hM2_mem i₀ A0 r
    have hU0_disj : U0 ⊓ S1 = ⊥ := hrel_r2 j₀ hu₁
    -- Show m ≤ finrank U0: since row(N_{A0}) ⊆ U0 + row(M2 j₀ A0) has rank 2m and row(M2 j₀ A0) has rank ≤ m
    have hU0_dim : m ≤ Module.finrank Fq U0 := by
      let B0 : Finset (Fin U) := {u₀, u₁}
      let Au0 : Fin U → Finset (Fin V) := fun u => if u = u₀ then {v₀} else {j₀.2}
      have hB0 : 2 ≤ B0.card := by rw [Finset.card_pair hu₁.symm]
      have hAu0 : ∀ u ∈ B0, (Au0 u).Nonempty := by
        intro u _; dsimp only [Au0]; split_ifs <;> exact Finset.singleton_nonempty _
      let iu0 : ∀ u : B0, Fin V := fun u => if u.1 = u₀ then v₀ else j₀.2
      have hiu0 : ∀ u : B0, iu0 u ∈ Au0 u.1 := by
        intro u; dsimp only [iu0, Au0]; split_ifs <;> exact Finset.mem_singleton_self _
      have hrow0 := S.row_NA_le_row_MD B0 hB0 Au0 hAu0 B0 (Finset.Subset.refl _) hB0 iu0 hiu0
      have hA0_eq : Finset.univ.filter (fun i : User U V => i.1 ∈ B0 ∧ i.2 ∈ Au0 i.1) = A0 := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, B0, Au0, A0,
          Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
        by_cases h : u = u₀
        · subst h; simp [hu₁.symm, u₀, v₀, j₀]
        · simp [h, u₀, v₀, j₀]
      dsimp only at hrow0
      rw [hA0_eq] at hrow0
      have hle_sup : rowSpace (S.N_sum A0) ≤ U0 ⊔ rowSpace (S.M2 j₀ A0) := by
        refine le_trans hrow0 (iSup_le fun u => ?_)
        by_cases hu : u.1 = u₀
        · have heq : (u.1, iu0 u) = i₀ := Prod.ext hu (by simp [iu0, hu, v₀])
          rw [heq]; exact le_sup_left
        · have h2 : u.1 = u₁ := by
            rcases Finset.mem_insert.mp u.2 with h1 | h1
            · exact absurd h1 hu
            · exact Finset.mem_singleton.mp h1
          have heq : (u.1, iu0 u) = j₀ := Prod.ext h2 (by simp [iu0, hu])
          rw [heq]; exact le_sup_right
      have hrank_A0 : Module.finrank Fq (rowSpace (S.N_sum A0)) = 2 * m :=
        hr1_rank A0 ⟨u₀, u₁, hu₁.symm, ⟨v₀, Finset.mem_insert_self _ _⟩,
          ⟨j₀.2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩⟩
      have hrank_j0 : Module.finrank Fq (rowSpace (S.M2 j₀ A0)) ≤ m :=
        finrank_rowSpace_le (S.M2 j₀ A0)
      have hsup_le := Submodule.finrank_sup_add_finrank_inf_eq U0 (rowSpace (S.M2 j₀ A0))
      have hmono := Submodule.finrank_mono hle_sup
      omega
    have hdisj_Z : (Z1 ⊓ S1) ⊓ U0 = ⊥ := by
      rw [inf_comm, ← inf_assoc]
      have : U0 ⊓ Z1 = U0 := inf_eq_left.mpr hU0_le_Z1
      rw [this, hU0_disj]
    have hsup_le_Z : (Z1 ⊓ S1) ⊔ U0 ≤ Z1 := sup_le inf_le_left hU0_le_Z1
    have hdim_sup := Submodule.finrank_sup_add_finrank_inf_eq (Z1 ⊓ S1) U0
    rw [hdisj_Z, finrank_bot, add_zero] at hdim_sup
    have hmono := Submodule.finrank_mono hsup_le_Z
    omega
  -- Step 2: Claim finrank (π(row(N_{u₀, v}))) ≤ m for EVERY v : Fin V!
  have hPv_le : ∀ v : Fin V, Module.finrank Fq (Submodule.map π (rowSpace (S.N (u₀, v)))) ≤ m := by
    intro v
    by_cases hv : v = v₀
    · subst hv
      have hle : rowSpace (S.N i₀) ≤ Z1 := by
        rw [rowSpace, Submodule.span_le]; rintro _ ⟨l, rfl⟩; exact S.hN_mem i₀ l
      have hbot : Submodule.map π (rowSpace (S.N i₀)) = ⊥ :=
        eq_bot_iff.mpr (by
          rintro _ ⟨x, hx, rfl⟩; exact (Submodule.Quotient.mk_eq_zero Z1).mpr (hle hx))
      rw [hbot, finrank_bot]; exact Nat.zero_le m
    · by_contra hgt
      push_neg at hgt
      -- finrank (π(row(N_{u₀, v}))) ≥ m + 1!
      -- Pick m + 1 distinct outside users j_1, ..., j_{m+1} with j_r.1 ≠ u₀
      let M_out : Finset (User U V) := Finset.univ.filter (fun i => i.1 ≠ u₀)
      have hMout_card : M_out.card = (U - 1) * V := by
        have heq : M_out = (Finset.univ.erase u₀) ×ˢ (Finset.univ : Finset (Fin V)) := by
          ext ⟨u, v'⟩; simp [M_out]
        rw [heq, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ u₀),
          Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
      obtain ⟨J_out, hJsub, hJcard⟩ := Finset.exists_subset_card_eq (s := M_out) (n := m + 1)
        (by omega)
      let eJ : Fin (m + 1) ≃ J_out := (Fintype.equivFinOfCardEq (by simp [hJcard])).symm
      let j_out : Fin (m + 1) → User U V := fun r => (eJ r).1
      have hj_ne : ∀ r : Fin (m + 1), (j_out r).1 ≠ u₀ := fun r =>
        (Finset.mem_filter.mp (hJsub (eJ r).2)).2
      have hj_inj : Function.Injective j_out := fun r₁ r₂ h => eJ.injective (Subtype.ext h)
      -- Construct the linear map P_i : (Fin (2m) → Fq) →ₗ[Fq] (Fin R → Fq) ⧸ Z1 via π ∘ (row combination)
      -- Better: work directly with the matrix P_i : Fin (2m) → Q where Q = (Fin R → Fq) ⧸ Z1!
      -- Since finrank (span (range (π ∘ N_{u₀, v}))) ≥ m + 1, pick m + 1 row indices r_0, ..., r_m : Fin (2m)
      -- whose images b_t = π(N_{u₀, v} (r_t)) are linearly independent in Q!
      let Q := (Fin S.R → Fq) ⧸ Z1
      let pVec : User U V → Fin (2 * m) → Q := fun i l => π (S.N i l)
      have hspan_eq : Submodule.span Fq (Set.range (pVec (u₀, v))) =
          Submodule.map π (rowSpace (S.N (u₀, v))) := by
        rw [rowSpace, Submodule.map_span]
        congr 1; ext y; constructor
        · rintro ⟨l, rfl⟩; exact ⟨S.N (u₀, v) l, ⟨l, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨l, rfl⟩, rfl⟩; exact ⟨l, rfl⟩
      -- Extract an (m + 1)-element linearly independent subset of range (pVec (u₀, v))
      have hdim_ge : m + 1 ≤ Module.finrank Fq (Submodule.span Fq (Set.range (pVec (u₀, v)))) := by
        rw [hspan_eq]; exact hgt
      -- Pick a basis of span(range(pVec (u₀, v))) from elements of range(pVec (u₀, v))
      obtain ⟨idxSet, hidx_sub, hidx_span, hidx_li⟩ :=
        exists_linearIndependent Fq (Set.range (pVec (u₀, v)))
      have hidx_fin : idxSet.Finite := Set.Finite.subset (Set.finite_range _) hidx_sub
      have hidx_card : m + 1 ≤ hidx_fin.toFinset.card := by
        have h1 : Module.finrank Fq (Submodule.span Fq idxSet) = hidx_fin.toFinset.card := by
          have : Fintype idxSet := hidx_fin.fintype
          let b := Module.Basis.span hidx_li
          have hcard := Module.finrank_eq_card_basis b
          rw [Subtype.range_coe] at hcard
          rw [hcard]
          simpa using (Set.Finite.card_toFinset hidx_fin).symm
        rw [hidx_span] at h1
        omega
      obtain ⟨Bset, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hidx_card
      let eB : Fin (m + 1) ≃ Bset := (Fintype.equivFinOfCardEq (by simp [hBcard])).symm
      -- For each t : Fin (m + 1), eB t is in range (pVec (u₀, v)), so pick row index rowIdx t : Fin (2m)
      have hB_in_range : ∀ t : Fin (m + 1), (eB t).1 ∈ Set.range (pVec (u₀, v)) := fun t =>
        hidx_sub (hidx_fin.mem_toFinset.mp (hBsub (eB t).2))
      choose rowIdx hrowIdx using hB_in_range
      -- The m + 1 vectors b t := pVec (u₀, v) (rowIdx t) are linearly independent in Q!
      have hb_li : LinearIndependent Fq (fun t : Fin (m + 1) => pVec (u₀, v) (rowIdx t)) := by
        have hcomp : (fun t : Fin (m + 1) => pVec (u₀, v) (rowIdx t)) =
            (fun x : idxSet => (x : Q)) ∘ (fun t => ⟨(eB t).1, hidx_fin.mem_toFinset.mp (hBsub (eB t).2)⟩) := by
          funext t; exact hrowIdx t
        rw [hcomp]
        refine hidx_li.comp _ (fun t₁ t₂ h => ?_)
        exact eB.injective (Subtype.ext (Subtype.mk.inj h))
      -- Extend b to dual functionals φ_s : Q →ₗ[Fq] Fq such that φ_s (b t) = δ_{s, t}!
      let Wsub : Submodule Fq Q := Submodule.span Fq (Set.range (fun t => pVec (u₀, v) (rowIdx t)))
      let bBasis : Module.Basis (Fin (m + 1)) Fq Wsub := Module.Basis.span hb_li
      -- Extend each coordinate functional bBasis.coord s : Wsub →ₗ[Fq] Fq to Q →ₗ[Fq] Fq
      have hex_φ : ∀ s : Fin (m + 1), ∃ φ : Q →ₗ[Fq] Fq,
          ∀ t : Fin (m + 1), φ (pVec (u₀, v) (rowIdx t)) = if t = s then 1 else 0 := by
        intro s
        obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (bBasis.coord s)
        refine ⟨φ, fun t => ?_⟩
        have hmem : pVec (u₀, v) (rowIdx t) ∈ Wsub := Submodule.subset_span ⟨t, rfl⟩
        have h1 : φ (pVec (u₀, v) (rowIdx t)) = bBasis.coord s ⟨pVec (u₀, v) (rowIdx t), hmem⟩ :=
          LinearMap.congr_fun hφ ⟨pVec (u₀, v) (rowIdx t), hmem⟩
        rw [h1]
        have hbt : (⟨pVec (u₀, v) (rowIdx t), hmem⟩ : Wsub) = bBasis t :=
          (Module.Basis.span_apply hb_li t).symm
        rw [hbt, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
      choose φ hφ using hex_φ
      -- Define the (m + 1) × (m + 1) matrices A_r (t, s) := φ s (pVec (j_out r) (rowIdx t))
      let A_mat : Fin (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) Fq :=
        fun r t s => φ s (pVec (j_out r) (rowIdx t))
      -- Helper: if finrank (span (range (fun l => q l))) ≤ m, then det (fun t s => φ s (q (rowIdx t))) = 0!
      have hdet_zero_of_rank_le : ∀ (q : Fin (2 * m) → Q),
          Module.finrank Fq (Submodule.span Fq (Set.range q)) ≤ m →
          (Matrix.of fun (t s : Fin (m + 1)) => φ s (q (rowIdx t))).det = 0 := by
        intro q hq
        let Lmap : (Fin (m + 1) → Fq) →ₗ[Fq] Submodule.span Fq (Set.range q) :=
          { toFun := fun c => ⟨∑ t : Fin (m + 1), c t • q (rowIdx t),
              Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨rowIdx t, rfl⟩)⟩
            map_add' := fun c₁ c₂ => by ext; simp [add_smul, Finset.sum_add_distrib]
            map_smul' := fun a c => by ext; simp [mul_smul, Finset.smul_sum] }
        have hker_nontriv : LinearMap.ker Lmap ≠ ⊥ := by
          intro hbot
          have hinj := LinearMap.ker_eq_bot.mp hbot
          have hle := LinearMap.finrank_le_finrank_of_injective hinj
          rw [Module.finrank_fin_fun] at hle
          omega
        obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_nontriv
        have hc_sum : ∑ t : Fin (m + 1), c t • q (rowIdx t) = 0 := congrArg Subtype.val hc_ker
        -- Then c ᵥ* M = 0, so M.det = 0!
        have hvecM : Matrix.vecMul c (Matrix.of fun (t s : Fin (m + 1)) => φ s (q (rowIdx t))) = 0 := by
          funext s
          simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
          have h0 := congrArg (φ s) hc_sum
          rw [map_sum, map_zero] at h0
          simpa [map_smul, smul_eq_mul] using h0
        by_contra hdet_ne
        have hunit : IsUnit (Matrix.of fun (t s : Fin (m + 1)) => φ s (q (rowIdx t))).det :=
          isUnit_iff_ne_zero.mpr hdet_ne
        have hmul := Matrix.vecMul_vecMul c (Matrix.of fun (t s : Fin (m + 1)) => φ s (q (rowIdx t)))
          (Matrix.of fun (t s : Fin (m + 1)) => φ s (q (rowIdx t)))⁻¹
        rw [hvecM, Matrix.zero_vecMul, Matrix.mul_nonsing_inv _ hunit, Matrix.vecMul_one] at hmul
        exact hc_ne hmul.symm
      -- Verify hypotheses of det_finite_diff_contradiction for A_mat!
      have hA_det0 : ∀ T : Finset (Fin (m + 1)), T.Nonempty → (∑ r ∈ T, A_mat r).det = 0 := by
        intro T hTne
        obtain ⟨r₀, hr₀T⟩ := hTne
        let Aset : Finset (User U V) := insert i₀ (T.image j_out)
        have hdim := hdim_img_le Aset (j_out r₀) (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r₀, hr₀T, rfl⟩)) (hj_ne r₀)
          (fun u hu => by
            rcases Finset.mem_image.mp hu with ⟨⟨u', v'⟩, hmem, rfl⟩
            exact ⟨v', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩)
        -- Since π(N_{i₀}) = 0, π(N_{Aset}) = ∑ r ∈ T, pVec (j_out r)!
        let q : Fin (2 * m) → Q := fun l => π (S.N_sum Aset l)
        have hq_eq : ∀ l, q l = ∑ r ∈ T, pVec (j_out r) l := by
          intro l
          simp only [q, N_sum, Aset]
          have hi₀_not : i₀ ∉ T.image j_out := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨r, _, heq⟩
            exact hj_ne r (congrArg Prod.fst heq)
          rw [Finset.sum_insert hi₀_not]
          have hrow_add : (S.N i₀ + ∑ x ∈ T.image j_out, S.N x) l =
              S.N i₀ l + ∑ x ∈ T.image j_out, S.N x l := by
            funext c; simp [Matrix.add_apply, Matrix.sum_apply, Finset.sum_apply]
          rw [hrow_add, map_add]
          have h0 : π (S.N i₀ l) = 0 := (Submodule.Quotient.mk_eq_zero Z1).mpr (S.hN_mem i₀ l)
          rw [h0, zero_add, map_sum, Finset.sum_image (fun r₁ _ r₂ _ h => hj_inj h)]
        have hmat_eq : (∑ r ∈ T, A_mat r) = Matrix.of fun (t s : Fin (m + 1)) => φ s (q (rowIdx t)) := by
          ext t s
          rw [Matrix.sum_apply]
          simp only [Matrix.of_apply, A_mat, hq_eq, map_sum]
        rw [hmat_eq]
        refine hdet_zero_of_rank_le q ?_
        have hsp : Submodule.span Fq (Set.range q) = Submodule.map π (rowSpace (S.N_sum Aset)) := by
          rw [rowSpace, Submodule.map_span]
          congr 1; ext y; constructor
          · rintro ⟨l, rfl⟩; exact ⟨S.N_sum Aset l, ⟨l, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨l, rfl⟩, rfl⟩; exact ⟨l, rfl⟩
        rw [hsp]; exact hdim
      have hA_det1 : ∀ T : Finset (Fin (m + 1)), T.Nonempty → (1 + ∑ r ∈ T, A_mat r).det = 0 := by
        intro T hTne
        obtain ⟨r₀, hr₀T⟩ := hTne
        let Aset : Finset (User U V) := insert i₀ (insert (u₀, v) (T.image j_out))
        have hdim := hdim_img_le Aset (j_out r₀) (Finset.mem_insert_self _ _)
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r₀, hr₀T, rfl⟩)))
          (hj_ne r₀)
          (fun u hu => by
            rcases Finset.mem_image.mp hu with ⟨⟨u', v'⟩, hmem, rfl⟩
            exact ⟨v', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩)
        let q : Fin (2 * m) → Q := fun l => π (S.N_sum Aset l)
        have hq_eq : ∀ l, q l = pVec (u₀, v) l + ∑ r ∈ T, pVec (j_out r) l := by
          intro l
          simp only [q, N_sum, Aset]
          have hu0v_not : (u₀, v) ∉ T.image j_out := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨r, _, heq⟩
            exact hj_ne r (by rw [heq])
          have hi₀_not : i₀ ∉ insert (u₀, v) (T.image j_out) := by
            intro hmem
            rcases Finset.mem_insert.mp hmem with heq | hmem'
            · exact hv (congrArg Prod.snd heq).symm
            · rcases Finset.mem_image.mp hmem' with ⟨r, _, heq⟩
              exact hj_ne r (congrArg Prod.fst heq)
          rw [Finset.sum_insert hi₀_not, Finset.sum_insert hu0v_not]
          have hrow_add : (S.N i₀ + (S.N (u₀, v) + ∑ x ∈ T.image j_out, S.N x)) l =
              S.N i₀ l + (S.N (u₀, v) l + ∑ x ∈ T.image j_out, S.N x l) := by
            funext c; simp [Matrix.add_apply, Matrix.sum_apply, Finset.sum_apply]
          rw [hrow_add, map_add, map_add]
          have h0 : π (S.N i₀ l) = 0 := (Submodule.Quotient.mk_eq_zero Z1).mpr (S.hN_mem i₀ l)
          rw [h0, zero_add, map_sum, Finset.sum_image (fun r₁ _ r₂ _ h => hj_inj h)]
        have hmat_eq : (1 + ∑ r ∈ T, A_mat r) = Matrix.of fun (t s : Fin (m + 1)) => φ s (q (rowIdx t)) := by
          ext t s
          rw [Matrix.add_apply, Matrix.one_apply, Matrix.sum_apply]
          simp only [Matrix.of_apply, A_mat, hq_eq, map_add, map_sum, hφ s t]
        rw [hmat_eq]
        refine hdet_zero_of_rank_le q ?_
        have hsp : Submodule.span Fq (Set.range q) = Submodule.map π (rowSpace (S.N_sum Aset)) := by
          rw [rowSpace, Submodule.map_span]
          congr 1; ext y; constructor
          · rintro ⟨l, rfl⟩; exact ⟨S.N_sum Aset l, ⟨l, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨l, rfl⟩, rfl⟩; exact ⟨l, rfl⟩
        rw [hsp]; exact hdim
      exact det_finite_diff_contradiction (by omega : 1 ≤ m + 1) A_mat hA_det0 hA_det1
  -- Step 3: Combine finrank(π(S1)) = dim(S1) - dim(Z1 ∩ S1) with subadditivity over v ≠ v₀!
  have hπS1_eq : Module.finrank Fq (Submodule.map π S1) +
      Module.finrank Fq (Z1 ⊓ S1 : Submodule Fq (Fin S.R → Fq)) = 2 * m * V := by
    have hker_eq : LinearMap.ker (π.domRestrict S1) = (Z1 ⊓ S1).comap S1.subtype := by
      ext ⟨x, hx⟩; simp [π, Submodule.ker_mkQ, hx]
    have hrank_null := LinearMap.finrank_range_add_finrank_ker (π.domRestrict S1)
    have hrange : LinearMap.range (π.domRestrict S1) = Submodule.map π S1 := by
      ext y; simp [Submodule.mem_map]
    have hker_dim : Module.finrank Fq (LinearMap.ker (π.domRestrict S1)) =
        Module.finrank Fq (Z1 ⊓ S1 : Submodule Fq (Fin S.R → Fq)) := by
      rw [hker_eq]
      let e : ((Z1 ⊓ S1).comap S1.subtype) ≃ₗ[Fq] (Z1 ⊓ S1 : Submodule Fq (Fin S.R → Fq)) :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, y.2.2⟩, y.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact e.finrank_eq
    rw [hrange, hker_dim, hrel_dim] at hrank_null
    exact hrank_null
  have hπS1_le : Module.finrank Fq (Submodule.map π S1) ≤ (V - 1) * m := by
    have hmap_sup : Submodule.map π S1 =
        ⨆ v ∈ (Finset.univ.erase v₀ : Finset (Fin V)), Submodule.map π (rowSpace (S.N (u₀, v))) := by
      dsimp only [S1]
      rw [Submodule.map_iSup]
      apply le_antisymm
      · refine iSup_le fun v => ?_
        by_cases hv : v = v₀
        · subst hv
          have hle : rowSpace (S.N i₀) ≤ Z1 := by
            rw [rowSpace, Submodule.span_le]; rintro _ ⟨l, rfl⟩; exact S.hN_mem i₀ l
          have hbot : Submodule.map π (rowSpace (S.N i₀)) = ⊥ :=
            eq_bot_iff.mpr (by
              rintro _ ⟨x, hx, rfl⟩; exact (Submodule.Quotient.mk_eq_zero Z1).mpr (hle hx))
          rw [hbot]; exact bot_le
        · exact le_iSup₂_of_le v (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩) le_rfl
      · refine iSup₂_le fun v _ => le_iSup (fun v' : Fin V => Submodule.map π (rowSpace (S.N (u₀, v')))) v
    rw [hmap_sup]
    have hsubadd : ∀ (T : Finset (Fin V)),
        Module.finrank Fq (⨆ v ∈ T, Submodule.map π (rowSpace (S.N (u₀, v))) :
          Submodule Fq ((Fin S.R → Fq) ⧸ Z1)) ≤ T.card * m := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih =>
        rw [Finset.iSup_insert, Finset.card_insert_of_notMem ha, Nat.add_mul, one_mul]
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.map π (rowSpace (S.N (u₀, a))))
          (⨆ v ∈ T, Submodule.map π (rowSpace (S.N (u₀, v))))
        have h2 := hPv_le a
        omega
    have hle := hsubadd (Finset.univ.erase v₀)
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  -- Finally: 2*m*V - dim(Z1) + m ≤ (V - 1)*m  ==>  (V + 2)*m ≤ dim(Z1)!
  have hV1 : (V - 1) * m + m = V * m := by
    cases V with
    | zero => omega
    | succ n => simp [Nat.succ_mul]
  have hV2 : (V + 2) * m = V * m + 2 * m := by ring
  have h2mV : 2 * m * V = 2 * (V * m) := by ring
  change (V + 2) * m ≤ Module.finrank Fq Z1
  omega

/-! ### Theorem 7: Non-Pad-Separated Linear Optimality for V₀ = 1, T = 1 -/

/-- **Theorem 7, Step 1 (Universal rank-`(k+1)` structure and relay-map injectivity without pad separation)**:
    For `U₀ ≥ 3, V₀ = 1, T = 1, k = U₀ - 1, L = k, d2 = 1` over any finite field `Fq`,
    for any admissible announcement `(B, A_u)` with timely users `i_u ∈ A_u u` (`u ∈ B`):
    1. `V_A := span { x_{u, A} : u ∈ B }` has dimension `k + 1` and equals `row(N_A) ⊔ span {x_{u, A}}`
       for every `u ∈ B`;
    2. For every size-`(k+1)` subset `D ⊆ B` and every `u ∈ D`, the (possibly nonlinear) relay map
       `g2 u (u, i_u u) A` is injective on `Fin 1 → Fq`! -/
theorem thm_linear_t1_step1 {U U₀ V : ℕ} (hU0 : 3 ≤ U₀)
    (S : KeyLinearScheme U U₀ V 1 Fq (U₀ - 1) 1)
    (B : Finset (Fin U)) (hB : U₀ ≤ B.card)
    (A_u : Fin U → Finset (Fin V)) (hAu : ∀ u ∈ B, (A_u u).Nonempty)
    (i_u : ∀ u : B, Fin V) (hiu : ∀ u : B, i_u u ∈ A_u u.1)
    (hrank : Module.finrank Fq (rowSpace (S.N_sum (Finset.univ.filter fun i => i.1 ∈ B ∧ i.2 ∈ A_u i.1))) = U₀ - 1)
    -- No active user's nonzero Round-2 scalar row lies in row(N_A) (else colluder i_u learns c^T S_A before R2)
    (hno_leak : ∀ u : B,
      S.M2 (u.1, i_u u) (Finset.univ.filter fun i => i.1 ∈ B ∧ i.2 ∈ A_u i.1) 0 ∈
        rowSpace (S.N_sum (Finset.univ.filter fun i => i.1 ∈ B ∧ i.2 ∈ A_u i.1)) →
      S.M2 (u.1, i_u u) (Finset.univ.filter fun i => i.1 ∈ B ∧ i.2 ∈ A_u i.1) 0 = 0) :
    let A : Finset (User U V) := Finset.univ.filter fun i => i.1 ∈ B ∧ i.2 ∈ A_u i.1
    let x_vec : B → (Fin S.R → Fq) := fun u => S.M2 (u.1, i_u u) A 0
    let V_A : Submodule Fq (Fin S.R → Fq) := Submodule.span Fq (Set.range x_vec)
    (∀ u : B, x_vec u ∉ rowSpace (S.N_sum A)) ∧
    Module.finrank Fq V_A = U₀ ∧
    (∀ (D : Finset (Fin U)) (hDB : D ⊆ B) (hD : D.card = U₀) (u : D),
      Function.Injective (S.g2 u.1 (u.1, i_u ⟨u.1, hDB u.2⟩) A)) := by
  intro A x_vec V_A
  change Module.finrank Fq (rowSpace (S.N_sum A)) = U₀ - 1 at hrank
  -- Helper: for any size-U₀ subset D ⊆ B, row(N_A) ≤ span {x_vec u | u ∈ D}
  have hrow_D : ∀ (D : Finset (Fin U)) (hDB : D ⊆ B) (hD : U₀ ≤ D.card),
      rowSpace (S.N_sum A) ≤ ⨆ u : D, Submodule.span Fq {x_vec ⟨u.1, hDB u.2⟩} := by
    intro D hDB hD
    have hrow := S.row_NA_le_row_MD B hB A_u hAu D hDB hD (fun u => i_u ⟨u.1, hDB u.2⟩)
      (fun u => hiu ⟨u.1, hDB u.2⟩)
    refine le_trans hrow (iSup_le fun u => ?_)
    refine le_iSup_of_le u ?_
    rw [rowSpace, Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    have hr0 : r = 0 := Subsingleton.elim r 0
    subst hr0
    exact Submodule.subset_span (Set.mem_singleton _)
  -- Helper: finrank of ⨆ u ∈ T, span {x_vec u} ≤ T.card
  have hfinrank_iSup_le : ∀ (T : Finset (Fin U)) (hTB : T ⊆ B),
      Module.finrank Fq (⨆ u : T, Submodule.span Fq {x_vec ⟨u.1, hTB u.2⟩} :
        Submodule Fq (Fin S.R → Fq)) ≤ T.card := by
    intro T hTB
    let f : (T → Fq) →ₗ[Fq] (Fin S.R → Fq) :=
      { toFun := fun c => ∑ u : T, c u • x_vec ⟨u.1, hTB u.2⟩
        map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun a c => by simp [mul_smul, Finset.smul_sum] }
    have hle : (⨆ u : T, Submodule.span Fq {x_vec ⟨u.1, hTB u.2⟩} :
        Submodule Fq (Fin S.R → Fq)) ≤ LinearMap.range f := by
      refine iSup_le fun u => ?_
      rw [Submodule.span_singleton_le_iff_mem]
      refine ⟨Pi.single u 1, ?_⟩
      change ∑ v : T, (Pi.single u (1 : Fq) : T → Fq) v • x_vec ⟨v.1, hTB v.2⟩ = x_vec ⟨u.1, hTB u.2⟩
      rw [Finset.sum_eq_single u]
      · simp
      · intro v _ hvu; simp [Pi.single_eq_of_ne hvu]
      · intro h; exact absurd (Finset.mem_univ u) h
    calc
      Module.finrank Fq (⨆ u : T, Submodule.span Fq {x_vec ⟨u.1, hTB u.2⟩} :
          Submodule Fq (Fin S.R → Fq))
        ≤ Module.finrank Fq (LinearMap.range f) := Submodule.finrank_mono hle
      _ ≤ Module.finrank Fq (T → Fq) := LinearMap.finrank_range_le f
      _ = Fintype.card T := Module.finrank_fintype_fun_eq_card Fq
      _ = T.card := Fintype.card_coe T
  -- Part 1: x_vec u ∉ row(N_A) for every u : B
  have hnot_mem : ∀ u : B, x_vec u ∉ rowSpace (S.N_sum A) := by
    intro u hmem
    have hx0 : x_vec u = 0 := hno_leak u hmem
    -- Pick a size-U₀ subset D ⊆ B containing u.1
    obtain ⟨D', hD'sub, hD'card⟩ := Finset.exists_subset_card_eq (s := B.erase u.1) (n := U₀ - 1)
      (by rw [Finset.card_erase_of_mem u.2]; omega)
    have huD' : u.1 ∉ D' := fun h => (Finset.mem_erase.mp (hD'sub h)).1 rfl
    let D : Finset (Fin U) := insert u.1 D'
    have hDB : D ⊆ B := Finset.insert_subset u.2 (Finset.Subset.trans hD'sub (Finset.erase_subset _ _))
    have hDcard : D.card = U₀ := by rw [Finset.card_insert_of_notMem huD', hD'card]; omega
    have hD'B : D' ⊆ B := Finset.Subset.trans hD'sub (Finset.erase_subset _ _)
    -- Since x_vec u = 0, row(N_A) ≤ ⨆ w : D', span {x_vec w}
    have hrow' : rowSpace (S.N_sum A) ≤
        ⨆ w : D', Submodule.span Fq {x_vec ⟨w.1, hD'B w.2⟩} := by
      refine le_trans (hrow_D D hDB (by omega)) (iSup_le fun w => ?_)
      by_cases hwu : w.1 = u.1
      · have hxu : x_vec ⟨w.1, hDB w.2⟩ = 0 := by
          have : (⟨w.1, hDB w.2⟩ : B) = u := Subtype.ext hwu
          rw [this, hx0]
        rw [hxu, Submodule.span_zero_singleton]; exact bot_le
      · have hwD' : w.1 ∈ D' := (Finset.mem_insert.mp w.2).resolve_left hwu
        exact le_iSup (fun v : D' => Submodule.span Fq {x_vec ⟨v.1, hD'B v.2⟩}) ⟨w.1, hwD'⟩
    -- Both sides have finrank U₀ - 1, so they are equal!
    have hdim_le : Module.finrank Fq (⨆ w : D', Submodule.span Fq {x_vec ⟨w.1, hD'B w.2⟩} :
        Submodule Fq (Fin S.R → Fq)) ≤ U₀ - 1 := by
      simpa [hD'card] using hfinrank_iSup_le D' hD'B
    have heq : rowSpace (S.N_sum A) =
        ⨆ w : D', Submodule.span Fq {x_vec ⟨w.1, hD'B w.2⟩} :=
      Submodule.eq_of_le_of_finrank_le hrow' (by omega)
    -- Pick any v ∈ D' (possible since U₀ - 1 ≥ 2 > 0)
    have hD'ne : D'.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hvD'⟩ := hD'ne
    have hv_in : x_vec ⟨v, hD'B hvD'⟩ ∈ rowSpace (S.N_sum A) := by
      rw [heq]
      exact le_iSup (fun w : D' => Submodule.span Fq {x_vec ⟨w.1, hD'B w.2⟩}) ⟨v, hvD'⟩
        (Submodule.subset_span (Set.mem_singleton _))
    have hv0 : x_vec ⟨v, hD'B hvD'⟩ = 0 := hno_leak ⟨v, hD'B hvD'⟩ hv_in
    -- Dropping v from D' gives finrank ≤ U₀ - 2, contradicting finrank = U₀ - 1!
    have hrow'' : rowSpace (S.N_sum A) ≤
        ⨆ w : (D'.erase v : Finset (Fin U)),
          Submodule.span Fq {x_vec ⟨w.1, hD'B (Finset.erase_subset _ _ w.2)⟩} := by
      rw [heq]
      refine iSup_le fun w => ?_
      by_cases hwv : w.1 = v
      · have hxv : x_vec ⟨w.1, hD'B w.2⟩ = 0 := by
          have : (⟨w.1, hD'B w.2⟩ : B) = ⟨v, hD'B hvD'⟩ := Subtype.ext hwv
          rw [this, hv0]
        rw [hxv, Submodule.span_zero_singleton]; exact bot_le
      · exact le_iSup (fun w' : (D'.erase v : Finset (Fin U)) =>
          Submodule.span Fq {x_vec ⟨w'.1, hD'B (Finset.erase_subset _ _ w'.2)⟩})
          ⟨w.1, Finset.mem_erase.mpr ⟨hwv, w.2⟩⟩
    have hdim_le2 := hfinrank_iSup_le (D'.erase v) (Finset.Subset.trans (Finset.erase_subset _ _) hD'B)
    rw [Finset.card_erase_of_mem hvD', hD'card] at hdim_le2
    have hmono := Submodule.finrank_mono hrow''
    omega
  -- Part 2: For any size-U₀ subset D ⊆ B and u ∈ D, row(N_A) ⊔ span {x_vec u} = ⨆ w : D, span {x_vec w}
  have hD_eq : ∀ (D : Finset (Fin U)) (hDB : D ⊆ B) (hD : D.card = U₀) (u : D),
      rowSpace (S.N_sum A) ⊔ Submodule.span Fq {x_vec ⟨u.1, hDB u.2⟩} =
        ⨆ w : D, Submodule.span Fq {x_vec ⟨w.1, hDB w.2⟩} := by
    intro D hDB hD u
    have hle : rowSpace (S.N_sum A) ⊔ Submodule.span Fq {x_vec ⟨u.1, hDB u.2⟩} ≤
        ⨆ w : D, Submodule.span Fq {x_vec ⟨w.1, hDB w.2⟩} :=
      sup_le (hrow_D D hDB (by omega))
        (le_iSup (fun w : D => Submodule.span Fq {x_vec ⟨w.1, hDB w.2⟩}) u)
    have hinf_bot : rowSpace (S.N_sum A) ⊓ Submodule.span Fq {x_vec ⟨u.1, hDB u.2⟩} = ⊥ := by
      refine eq_bot_iff.mpr fun y ⟨hy1, hy2⟩ => ?_
      rcases Submodule.mem_span_singleton.mp hy2 with ⟨c, rfl⟩
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        have hmem : x_vec ⟨u.1, hDB u.2⟩ ∈ rowSpace (S.N_sum A) := by
          have := Submodule.smul_mem _ c⁻¹ hy1
          rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
        exact hnot_mem ⟨u.1, hDB u.2⟩ hmem
    have hx_ne : x_vec ⟨u.1, hDB u.2⟩ ≠ 0 := fun h0 =>
      hnot_mem ⟨u.1, hDB u.2⟩ (by rw [h0]; exact Submodule.zero_mem _)
    have hdim_span : Module.finrank Fq (Submodule.span Fq {x_vec ⟨u.1, hDB u.2⟩}) = 1 :=
      finrank_span_singleton hx_ne
    have hdim_sup := Submodule.finrank_sup_add_finrank_inf_eq
      (rowSpace (S.N_sum A)) (Submodule.span Fq {x_vec ⟨u.1, hDB u.2⟩})
    rw [hinf_bot, finrank_bot, add_zero, hrank, hdim_span] at hdim_sup
    have hdim_rhs := hfinrank_iSup_le D hDB
    rw [hD] at hdim_rhs
    exact Submodule.eq_of_le_of_finrank_le hle (by omega)
  -- Deduce finrank V_A = U₀
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₀, hu₀B⟩ := hBne
  have hVA_eq : V_A = rowSpace (S.N_sum A) ⊔ Submodule.span Fq {x_vec ⟨u₀, hu₀B⟩} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      by_cases hvu : v.1 = u₀
      · have : v = ⟨u₀, hu₀B⟩ := Subtype.ext hvu
        rw [this]; exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
      · -- Pick size-U₀ D ⊆ B containing both u₀ and v.1
        obtain ⟨D', hD'sub, hD'card⟩ := Finset.exists_subset_card_eq
          (s := (B.erase u₀).erase v.1) (n := U₀ - 2)
          (by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvu, v.2⟩),
              Finset.card_erase_of_mem hu₀B]
            omega)
        let D : Finset (Fin U) := insert u₀ (insert v.1 D')
        have hvD' : v.1 ∉ D' := fun h => (Finset.mem_erase.mp (hD'sub h)).1 rfl
        have huD' : u₀ ∉ insert v.1 D' := by
          intro h
          rcases Finset.mem_insert.mp h with h1 | h1
          · exact hvu h1.symm
          · exact (Finset.mem_erase.mp (Finset.erase_subset _ _ (hD'sub h1))).1 rfl
        have hDB : D ⊆ B := Finset.insert_subset hu₀B
          (Finset.insert_subset v.2 (Finset.Subset.trans hD'sub
            (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))))
        have hDcard : D.card = U₀ := by
          rw [Finset.card_insert_of_notMem huD', Finset.card_insert_of_notMem hvD', hD'card]; omega
        rw [hD_eq D hDB hDcard ⟨u₀, Finset.mem_insert_self _ _⟩]
        exact le_iSup (fun w : D => Submodule.span Fq {x_vec ⟨w.1, hDB w.2⟩})
          ⟨v.1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
          (Submodule.subset_span (Set.mem_singleton _))
    · obtain ⟨D', hD'sub, hD'card⟩ := Finset.exists_subset_card_eq (s := B.erase u₀) (n := U₀ - 1)
        (by rw [Finset.card_erase_of_mem hu₀B]; omega)
      have huD' : u₀ ∉ D' := fun h => (Finset.mem_erase.mp (hD'sub h)).1 rfl
      let D : Finset (Fin U) := insert u₀ D'
      have hDB : D ⊆ B := Finset.insert_subset hu₀B (Finset.Subset.trans hD'sub (Finset.erase_subset _ _))
      have hDcard : D.card = U₀ := by rw [Finset.card_insert_of_notMem huD', hD'card]; omega
      rw [hD_eq D hDB hDcard ⟨u₀, Finset.mem_insert_self _ _⟩]
      refine iSup_le fun w => ?_
      rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨⟨w.1, hDB w.2⟩, rfl⟩
  have hVA_dim : Module.finrank Fq V_A = U₀ := by
    rw [hVA_eq]
    have hinf_bot : rowSpace (S.N_sum A) ⊓ Submodule.span Fq {x_vec ⟨u₀, hu₀B⟩} = ⊥ := by
      refine eq_bot_iff.mpr fun y ⟨hy1, hy2⟩ => ?_
      rcases Submodule.mem_span_singleton.mp hy2 with ⟨c, rfl⟩
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        have hmem : x_vec ⟨u₀, hu₀B⟩ ∈ rowSpace (S.N_sum A) := by
          have := Submodule.smul_mem _ c⁻¹ hy1
          rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
        exact hnot_mem ⟨u₀, hu₀B⟩ hmem
    have hx_ne : x_vec ⟨u₀, hu₀B⟩ ≠ 0 := fun h0 =>
      hnot_mem ⟨u₀, hu₀B⟩ (by rw [h0]; exact Submodule.zero_mem _)
    have hdim_sup := Submodule.finrank_sup_add_finrank_inf_eq
      (rowSpace (S.N_sum A)) (Submodule.span Fq {x_vec ⟨u₀, hu₀B⟩})
    rw [hinf_bot, finrank_bot, add_zero, hrank, finrank_span_singleton hx_ne] at hdim_sup
    omega
  -- Part 3: Injectivity of g2 u (u, i_u u) A on Fin 1 → Fq for every D ⊆ B (|D| = U₀) and u ∈ D!
  refine ⟨hnot_mem, hVA_dim, fun D hDB hD u α β hEq => ?_⟩
  by_contra hne
  -- Let S_minus = ⨆ w ∈ D.erase u.1, span {x_vec w}
  let D_minus : Finset (Fin U) := D.erase u.1
  have hDmB : D_minus ⊆ B := Finset.Subset.trans (Finset.erase_subset _ _) hDB
  let S_minus : Submodule Fq (Fin S.R → Fq) :=
    ⨆ w : D_minus, Submodule.span Fq {x_vec ⟨w.1, hDmB w.2⟩}
  -- x_vec u ∉ S_minus (since finrank(S_minus ⊔ span{x_vec u}) = U₀ and finrank(S_minus) ≤ U₀ - 1)
  have hxu_not_Sm : x_vec ⟨u.1, hDB u.2⟩ ∉ S_minus := by
    intro hmem
    have hsup_eq : S_minus ⊔ Submodule.span Fq {x_vec ⟨u.1, hDB u.2⟩} = S_minus :=
      sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
    have htot : S_minus ⊔ Submodule.span Fq {x_vec ⟨u.1, hDB u.2⟩} =
        ⨆ w : D, Submodule.span Fq {x_vec ⟨w.1, hDB w.2⟩} := by
      apply le_antisymm
      · refine sup_le (iSup_le fun w => le_iSup (fun v : D => Submodule.span Fq {x_vec ⟨v.1, hDB v.2⟩})
          ⟨w.1, Finset.erase_subset _ _ w.2⟩)
          (le_iSup (fun v : D => Submodule.span Fq {x_vec ⟨v.1, hDB v.2⟩}) u)
      · refine iSup_le fun w => ?_
        by_cases hwu : w.1 = u.1
        · have : w = u := Subtype.ext hwu
          rw [this]; exact le_sup_right
        · exact le_trans (le_iSup (fun v : D_minus =>
            Submodule.span Fq {x_vec ⟨v.1, hDmB v.2⟩}) ⟨w.1, Finset.mem_erase.mpr ⟨hwu, w.2⟩⟩)
            le_sup_left
    rw [hsup_eq, ← hD_eq D hDB hD u] at htot
    have hdim_Sm := hfinrank_iSup_le D_minus hDmB
    rw [Finset.card_erase_of_mem u.2, hD] at hdim_Sm
    have hdim_tot : Module.finrank Fq ((rowSpace (S.N_sum A) ⊔ Submodule.span Fq {x_vec ⟨u.1, hDB u.2⟩}) :
        Submodule Fq (Fin S.R → Fq)) = U₀ := by
      rw [hD_eq D hDB hD u]
      -- same as hVA_dim via hD_eq
      have hinf_bot : rowSpace (S.N_sum A) ⊓ Submodule.span Fq {x_vec ⟨u.1, hDB u.2⟩} = ⊥ := by
        refine eq_bot_iff.mpr fun y ⟨hy1, hy2⟩ => ?_
        rcases Submodule.mem_span_singleton.mp hy2 with ⟨c, rfl⟩
        by_cases hc : c = 0
        · simp [hc]
        · exfalso
          have hmem' : x_vec ⟨u.1, hDB u.2⟩ ∈ rowSpace (S.N_sum A) := by
            have := Submodule.smul_mem _ c⁻¹ hy1
            rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
          exact hnot_mem ⟨u.1, hDB u.2⟩ hmem'
      have hx_ne : x_vec ⟨u.1, hDB u.2⟩ ≠ 0 := fun h0 =>
        hnot_mem ⟨u.1, hDB u.2⟩ (by rw [h0]; exact Submodule.zero_mem _)
      have hdim_sup := Submodule.finrank_sup_add_finrank_inf_eq
        (rowSpace (S.N_sum A)) (Submodule.span Fq {x_vec ⟨u.1, hDB u.2⟩})
      rw [hinf_bot, finrank_bot, add_zero, hrank, finrank_span_singleton hx_ne] at hdim_sup
      rw [← hD_eq D hDB hD u]
      omega
    rw [← htot] at hdim_tot
    change Module.finrank Fq S_minus ≤ U₀ - 1 at hdim_Sm
    omega
  -- By mem_of_ker_le, there exists z₀ ∈ Fin S.R → Fq annihilated by S_minus with x_vec u ⬝ᵥ z₀ ≠ 0!
  have hex_z0 : ∃ z₀ : Fin S.R → Fq, (∀ w ∈ S_minus, dotProduct w z₀ = 0) ∧
      dotProduct (x_vec ⟨u.1, hDB u.2⟩) z₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hxu_not_Sm (mem_of_ker_le S_minus (x_vec ⟨u.1, hDB u.2⟩) hall)
  obtain ⟨z₀, hz₀_Sm, hz₀_xu⟩ := hex_z0
  -- Also row(N_A) ⊄ S_minus (else every w ∈ D_minus has x_vec w ∈ row(N_A), impossible!)
  -- So N_sum A *ᵥ z₀ ≠ 0!
  have hz₀_NA : S.N_sum A *ᵥ z₀ ≠ 0 := by
    intro hNA0
    -- If N_sum A *ᵥ z₀ = 0, then every w ∈ row(N_A) has w ⬝ᵥ z₀ = 0.
    -- Since row(N_A) ⊆ S_minus ⊔ span{x_vec u} and finrank(S_minus) ≤ U₀ - 1 = finrank(row(N_A)),
    -- actually for any v ∈ row(N_A), write v = s + c * x_vec u (s ∈ S_minus);
    -- dotting with z₀ gives 0 = 0 + c * (x_vec u ⬝ᵥ z₀), hence c = 0, so v ∈ S_minus!
    -- Thus row(N_A) ≤ S_minus, so by finrank equality row(N_A) = S_minus, contradicting hnot_mem!
    have hNA_le_Sm : rowSpace (S.N_sum A) ≤ S_minus := by
      intro v hv
      have hv_tot : v ∈ S_minus ⊔ Submodule.span Fq {x_vec ⟨u.1, hDB u.2⟩} := by
        have htot : S_minus ⊔ Submodule.span Fq {x_vec ⟨u.1, hDB u.2⟩} =
            ⨆ w : D, Submodule.span Fq {x_vec ⟨w.1, hDB w.2⟩} := by
          apply le_antisymm
          · refine sup_le (iSup_le fun w => le_iSup (fun v : D => Submodule.span Fq {x_vec ⟨v.1, hDB v.2⟩})
              ⟨w.1, Finset.erase_subset _ _ w.2⟩)
              (le_iSup (fun v : D => Submodule.span Fq {x_vec ⟨v.1, hDB v.2⟩}) u)
          · refine iSup_le fun w => ?_
            by_cases hwu : w.1 = u.1
            · have : w = u := Subtype.ext hwu
              rw [this]; exact le_sup_right
            · exact le_trans (le_iSup (fun v : D_minus =>
                Submodule.span Fq {x_vec ⟨v.1, hDmB v.2⟩}) ⟨w.1, Finset.mem_erase.mpr ⟨hwu, w.2⟩⟩)
                le_sup_left
        rw [htot]
        exact hrow_D D hDB (by omega) hv
      rcases Submodule.mem_sup.mp hv_tot with ⟨s, hs, t, ht, rfl⟩
      rcases Submodule.mem_span_singleton.mp ht with ⟨c, rfl⟩
      have hvz : dotProduct (s + c • x_vec ⟨u.1, hDB u.2⟩) z₀ = 0 := by
        -- v ∈ row(N_A) and N_sum A *ᵥ z₀ = 0
        have hmem_ker : ∀ w ∈ rowSpace (S.N_sum A), dotProduct w z₀ = 0 := by
          intro w hw
          refine Submodule.span_induction (fun _ hx => ?_) (by simp)
            (fun _ _ _ _ h1 h2 => by rw [add_dotProduct, h1, h2, add_zero])
            (fun a _ _ h1 => by rw [smul_dotProduct, h1, smul_zero]) hw
          rcases hx with ⟨l, rfl⟩
          exact congrFun hNA0 l
        exact hmem_ker _ hv
      rw [add_dotProduct, hz₀_Sm s hs, zero_add, smul_dotProduct, smul_eq_mul] at hvz
      have hc0 : c = 0 := (mul_eq_zero.mp hvz).resolve_right hz₀_xu
      simpa [hc0] using hs
    have hdim_Sm := hfinrank_iSup_le D_minus hDmB
    rw [Finset.card_erase_of_mem u.2, hD] at hdim_Sm
    change Module.finrank Fq S_minus ≤ U₀ - 1 at hdim_Sm
    have heq_Sm : rowSpace (S.N_sum A) = S_minus :=
      Submodule.eq_of_le_of_finrank_le hNA_le_Sm (by omega)
    have hDm_ne : D_minus.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem u.2, hD]; omega)
    obtain ⟨w, hwDm⟩ := hDm_ne
    have hw_in : x_vec ⟨w, hDmB hwDm⟩ ∈ rowSpace (S.N_sum A) := by
      rw [heq_Sm]
      exact le_iSup (fun v : D_minus => Submodule.span Fq {x_vec ⟨v.1, hDmB v.2⟩}) ⟨w, hwDm⟩
        (Submodule.subset_span (Set.mem_singleton _))
    exact hnot_mem ⟨w, hDmB hwDm⟩ hw_in
  -- Now scale z₀ so that (x_vec u ⬝ᵥ z_shift) = β 0 - α 0, and pick z_base with (x_vec u ⬝ᵥ z_base) = α 0!
  have hαβ : α 0 ≠ β 0 := fun h => hne (funext fun r => by rw [Subsingleton.elim r 0]; exact h)
  let c_shift : Fq := (β 0 - α 0) * (dotProduct (x_vec ⟨u.1, hDB u.2⟩) z₀)⁻¹
  have hc_ne : c_shift ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (Ne.symm hαβ)) (inv_ne_zero hz₀_xu)
  let z_shift : Fin S.R → Fq := c_shift • z₀
  let c_base : Fq := α 0 * (dotProduct (x_vec ⟨u.1, hDB u.2⟩) z₀)⁻¹
  let z_base : Fin S.R → Fq := c_base • z₀
  obtain ⟨decFn, hdec⟩ := S.dec B hB A_u hAu D hDB (by omega)
    (fun w => i_u ⟨w.1, hDB w.2⟩) (fun w => hiu ⟨w.1, hDB w.2⟩)
  let W0 : User U V → Fin (U₀ - 1) → Fq := fun _ _ => 0
  let W1 : User U V → Fin (U₀ - 1) → Fq := fun i l => -(S.N i *ᵥ z_shift) l
  have h0 := hdec W0 z_base
  have h1 := hdec W1 (z_base + z_shift)
  -- Round-1 inputs are identical!
  have hR1 : (fun (w : B) (l : Fin (U₀ - 1)) =>
        ∑ v ∈ A_u w.1, (W0 (w.1, v) l + (S.N (w.1, v) *ᵥ z_base) l)) =
      (fun (w : B) (l : Fin (U₀ - 1)) =>
        ∑ v ∈ A_u w.1, (W1 (w.1, v) l + (S.N (w.1, v) *ᵥ (z_base + z_shift)) l)) := by
    funext w l
    refine Finset.sum_congr rfl fun v _ => ?_
    simp [W0, W1, Matrix.mulVec_add]
  -- Round-2 inputs are identical!
  have hR2 : (fun w : D => S.g2 w.1 (w.1, i_u ⟨w.1, hDB w.2⟩) A
        (S.M2 (w.1, i_u ⟨w.1, hDB w.2⟩) A *ᵥ z_base)) =
      (fun w : D => S.g2 w.1 (w.1, i_u ⟨w.1, hDB w.2⟩) A
        (S.M2 (w.1, i_u ⟨w.1, hDB w.2⟩) A *ᵥ (z_base + z_shift))) := by
    funext w
    by_cases hwu : w.1 = u.1
    · have hw_eq : w = u := Subtype.ext hwu
      subst hw_eq
      have hm1 : S.M2 (w.1, i_u ⟨w.1, hDB w.2⟩) A *ᵥ z_base = α := by
        funext r; rw [Subsingleton.elim r 0]
        change dotProduct (x_vec ⟨w.1, hDB w.2⟩) (c_base • z₀) = α 0
        rw [dotProduct_smul, smul_eq_mul]
        dsimp only [c_base]
        field_simp [hz₀_xu]
      have hm2 : S.M2 (w.1, i_u ⟨w.1, hDB w.2⟩) A *ᵥ (z_base + z_shift) = β := by
        funext r; rw [Subsingleton.elim r 0]
        change dotProduct (x_vec ⟨w.1, hDB w.2⟩) (c_base • z₀ + c_shift • z₀) = β 0
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        dsimp only [c_base, c_shift]
        field_simp [hz₀_xu]; ring
      rw [hm1, hm2, hEq]
    · have hwDm : w.1 ∈ D_minus := Finset.mem_erase.mpr ⟨hwu, w.2⟩
      have hzero : S.M2 (w.1, i_u ⟨w.1, hDB w.2⟩) A *ᵥ z_shift = 0 := by
        funext r; rw [Subsingleton.elim r 0]
        change dotProduct (x_vec ⟨w.1, hDB w.2⟩) (c_shift • z₀) = 0
        rw [dotProduct_smul, smul_eq_mul,
          hz₀_Sm _ (le_iSup (fun v : D_minus => Submodule.span Fq {x_vec ⟨v.1, hDmB v.2⟩})
            ⟨w.1, hwDm⟩ (Submodule.subset_span (Set.mem_singleton _))), mul_zero]
      rw [Matrix.mulVec_add, hzero, add_zero]
  rw [hR1, hR2] at h0
  have heq_sum := h0.symm.trans h1
  -- Thus N_sum A *ᵥ z_shift = 0, contradicting c_shift ≠ 0 and N_sum A *ᵥ z₀ ≠ 0!
  have hNA_shift : S.N_sum A *ᵥ z_shift = 0 := by
    funext l
    have hl := congrFun heq_sum l
    simp only [W0, W1, Finset.sum_const_zero, Finset.sum_neg_distrib] at hl
    have hsum : (S.N_sum A *ᵥ z_shift) l = ∑ i ∈ A, (S.N i *ᵥ z_shift) l := by
      simp [N_sum, Matrix.sum_mulVec]
    rw [hsum]
    exact neg_eq_zero.mp hl.symm
  apply hz₀_NA
  rw [show z_shift = c_shift • z₀ from rfl, Matrix.mulVec_smul] at hNA_shift
  exact (smul_eq_zero.mp hNA_shift).resolve_left hc_ne

/-- **Theorem 7 (Non-Pad-Separated Linear Optimality for `V₀ = 1, T = 1` over EVERY finite field `Fq`)**:
    For `3 ≤ U₀ < U`, `V ≥ 2`, `V₀ = 1`, `T = 1`, `k = U₀ - 1 ≥ 2`, in every announcement-adaptive
    key-linear scheme over ANY finite field `Fq` at blocklength `L = k` (`d2 = 1`, `x = y = 1/k`),
    every user `i₀` satisfies `dim(K i₀) ≥ k + U + 1`. -/
theorem thm_linear_t1_converse {U U₀ V : ℕ} (hU0 : 3 ≤ U₀) (hUU0 : U₀ < U) (hV : 2 ≤ V)
    (S : KeyLinearScheme U U₀ V 1 Fq (U₀ - 1) 1)
    (i₀ : User U V)
    -- Step 1 hypotheses (Round-1 rank k and no single-colluder pre-R2 leak) for every admissible A
    (hrank : ∀ (B : Finset (Fin U)) (_ : U₀ ≤ B.card)
      (A_u : Fin U → Finset (Fin V)) (_ : ∀ u ∈ B, (A_u u).Nonempty),
      Module.finrank Fq (rowSpace (S.N_sum (Finset.univ.filter fun i => i.1 ∈ B ∧ i.2 ∈ A_u i.1))) = U₀ - 1)
    (hno_leak : ∀ (B : Finset (Fin U)) (_ : U₀ ≤ B.card)
      (A_u : Fin U → Finset (Fin V)) (_ : ∀ u ∈ B, (A_u u).Nonempty)
      (u : B) (v : Fin V) (_ : v ∈ A_u u.1),
      let A := Finset.univ.filter fun i => i.1 ∈ B ∧ i.2 ∈ A_u i.1
      S.M2 (u.1, v) A 0 ∈ rowSpace (S.N_sum A) → S.M2 (u.1, v) A 0 = 0)
    -- Round-1 server privacy with 1 colluder: the (U + 1) user pads (one per relay plus a second user
    -- in relay u₂) have linearly independent rows (total rank (U + 1) * k)
    (hpads_li : ∀ (u_sel : Fin U → Fin V) (u₂ : Fin U) (v₂' : Fin V),
      v₂' ≠ u_sel u₂ →
      let padUsers : Finset (User U V) := insert (u₂, v₂') (Finset.univ.image fun u => (u, u_sel u))
      LinearIndependent Fq (fun p : padUsers × Fin (U₀ - 1) => S.N p.1.1 p.2))
    -- Delayed-packet Round-2 server privacy for (A, colluder i_c): any linear functional in the
    -- span of pad rows that is observable from (K i_c, V_A) must lie in row(N i_c) ⊔ row(N_A)
    (hr2_priv : ∀ (B : Finset (Fin U)) (_ : U₀ ≤ B.card)
      (A_u : Fin U → Finset (Fin V)) (_ : ∀ u ∈ B, (A_u u).Nonempty)
      (i_u : ∀ u : B, Fin V) (_ : ∀ u : B, i_u u ∈ A_u u.1)
      (i_c : User U V) (_ : i_c.1 ∉ B)
      (padUsers : Finset (User U V))
      (_ : ∀ i ∈ padUsers, i ≠ i_c → ∀ j ∈ padUsers, j ≠ i_c → i.1 = j.1 → i = j)
      (_ : ∀ u ∈ B, ∀ i ∈ padUsers, i.1 = u → A_u u = {i.2})
      (Λ : Fin S.R → Fq),
      let A := Finset.univ.filter fun i => i.1 ∈ B ∧ i.2 ∈ A_u i.1
      let V_A := Submodule.span Fq (Set.range fun u : B => S.M2 (u.1, i_u u) A 0)
      Λ ∈ (S.K i_c ⊔ V_A) →
      Λ ∈ (⨆ i ∈ padUsers, rowSpace (S.N i)) →
      Λ ∈ (rowSpace (S.N i_c) ⊔ rowSpace (S.N_sum A))) :
    (U₀ - 1) + U + 1 ≤ Module.finrank Fq (S.K i₀) := by
  let k := U₀ - 1
  let u₁ : Fin U := i₀.1
  let v₁ : Fin V := i₀.2
  -- Choose one user per relay (with u_sel u₁ = v₁)
  let u_sel : Fin U → Fin V := fun u => if u = u₁ then v₁ else ⟨0, by omega⟩
  have husel1 : (u₁, u_sel u₁) = i₀ := Prod.ext rfl (by simp [u_sel, v₁])
  -- Partition univ.erase u₁ into Mset (size U₀) and Eset (size U - U₀ - 1)
  have herase_card : U₀ ≤ (Finset.univ.erase u₁ : Finset (Fin U)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u₁), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨Mset, hMsub, hMcard⟩ := Finset.exists_subset_card_eq herase_card
  have hu1_notM : u₁ ∉ Mset := fun h => (Finset.mem_erase.mp (hMsub h)).1 rfl
  let Eset : Finset (Fin U) := (Finset.univ.erase u₁) \ Mset
  -- Pick u₂ ∈ Mset and a second user v₂' ≠ u_sel u₂ in M_{u₂}
  have hMne : Mset.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₂, hu₂M⟩ := hMne
  have hex_v2' : ∃ v₂' : Fin V, v₂' ≠ u_sel u₂ := by
    by_cases h0 : u_sel u₂ = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
  obtain ⟨v₂', hv₂'⟩ := hex_v2'
  let j₂ : User U V := (u₂, v₂')
  -- Pick u_last ∈ Mset.erase u₂ (exists since |Mset| = U₀ ≥ 3)
  have hMe_ne : (Mset.erase u₂).Nonempty := Finset.card_pos.mp
    (by rw [Finset.card_erase_of_mem hu₂M, hMcard]; omega)
  obtain ⟨u_last, hu_last⟩ := hMe_ne
  have hu_last_ne : u_last ≠ u₂ := (Finset.mem_erase.mp hu_last).1
  have hu_last_M : u_last ∈ Mset := (Finset.mem_erase.mp hu_last).2
  -- Pick M_small ⊆ Mset.erase u₂ of size U₀ - 2 (so insert u₂ M_small has size U₀ - 1)
  obtain ⟨M_small, hMsm_sub, hMsm_card⟩ := Finset.exists_subset_card_eq
    (s := Mset.erase u₂) (n := U₀ - 2) (by rw [Finset.card_erase_of_mem hu₂M, hMcard]; omega)
  have hu2_not_Msm : u₂ ∉ M_small := fun h => (Finset.mem_erase.mp (hMsm_sub h)).1 rfl
  -- Define the U + 1 announcement index type:
  --   Sum.inl u (u : Mset)       -> A_{-u}: B = insert u₁ (Mset.erase u)
  --   Sum.inr (Sum.inl ())       -> A_0:    B = insert u₁ Mset
  --   Sum.inr (Sum.inr (Sum.inl e)) (e : Eset) -> A_e: B = insert u₁ (insert e (insert u₂ M_small))
  --   Sum.inr (Sum.inr (Sum.inr ())) -> A_{+,2}: B = insert u₁ (Mset.erase u_last), A_{u₂} = {u_sel u₂, v₂'}
  let Idx := Mset ⊕ Unit ⊕ Eset ⊕ Unit
  have hIdx_card : Fintype.card Idx = U + 1 := by
    simp only [Idx, Fintype.card_sum, Fintype.card_coe, Fintype.card_unit]
    have hEcard : Eset.card = U - 1 - U₀ := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hMsub,
        Finset.card_erase_of_mem (Finset.mem_univ u₁), Finset.card_univ, Fintype.card_fin, hMcard]
    omega
  -- Define B_idx, Au_idx, A_idx for each α : Idx
  let B_idx : Idx → Finset (Fin U)
    | Sum.inl u => insert u₁ (Mset.erase u.1)
    | Sum.inr (Sum.inl ()) => insert u₁ Mset
    | Sum.inr (Sum.inr (Sum.inl e)) => insert u₁ (insert e.1 (insert u₂ M_small))
    | Sum.inr (Sum.inr (Sum.inr ())) => insert u₁ (Mset.erase u_last)
  let Au_idx : Idx → Fin U → Finset (Fin V)
    | Sum.inr (Sum.inr (Sum.inr ())), u => if u = u₂ then {u_sel u₂, v₂'} else {u_sel u}
    | _, u => {u_sel u}
  let A_idx : Idx → Finset (User U V) := fun α =>
    Finset.univ.filter fun i => i.1 ∈ B_idx α ∧ i.2 ∈ Au_idx α i.1
  have hB_card : ∀ α : Idx, U₀ ≤ (B_idx α).card := by
    rintro (u | ⟨⟩ | e | ⟨⟩)
    · have hu1 : u₁ ∉ Mset.erase u.1 := fun h => hu1_notM (Finset.erase_subset _ _ h)
      rw [Finset.card_insert_of_notMem hu1, Finset.card_erase_of_mem u.2, hMcard]; omega
    · rw [Finset.card_insert_of_notMem hu1_notM, hMcard]; omega
    · have heM : e.1 ∉ Mset := (Finset.mem_sdiff.mp e.2).2
      have he_not : e.1 ∉ insert u₂ M_small := by
        intro h; rcases Finset.mem_insert.mp h with h1 | h1
        · exact heM (h1 ▸ hu₂M)
        · exact heM (Finset.erase_subset _ _ (hMsm_sub h1))
      have hu1_not : u₁ ∉ insert e.1 (insert u₂ M_small) := by
        intro h; rcases Finset.mem_insert.mp h with h1 | h1
        · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp e.2).1).1 h1.symm
        · rcases Finset.mem_insert.mp h1 with h2 | h2
          · exact hu1_notM (h2 ▸ hu₂M)
          · exact hu1_notM (Finset.erase_subset _ _ (hMsm_sub h2))
      rw [Finset.card_insert_of_notMem hu1_not, Finset.card_insert_of_notMem he_not,
        Finset.card_insert_of_notMem hu2_not_Msm, hMsm_card]; omega
    · have hu1 : u₁ ∉ Mset.erase u_last := fun h => hu1_notM (Finset.erase_subset _ _ h)
      rw [Finset.card_insert_of_notMem hu1, Finset.card_erase_of_mem hu_last_M, hMcard]; omega
  have hAu_ne : ∀ α : Idx, ∀ u ∈ B_idx α, (Au_idx α u).Nonempty := by
    rintro (u | ⟨⟩ | e | ⟨⟩) w _ <;> simp only [Au_idx]
    · exact Finset.singleton_nonempty _
    · exact Finset.singleton_nonempty _
    · exact Finset.singleton_nonempty _
    · split_ifs <;> simp
  have hu1_in_B : ∀ α : Idx, u₁ ∈ B_idx α := by
    rintro (u | ⟨⟩ | e | ⟨⟩) <;> exact Finset.mem_insert_self _ _
  have husel_in_Au : ∀ α : Idx, ∀ u : B_idx α, u_sel u.1 ∈ Au_idx α u.1 := by
    rintro (u | ⟨⟩ | e | ⟨⟩) ⟨wv, hw⟩ <;> simp only [Au_idx]
    · exact Finset.mem_singleton_self _
    · exact Finset.mem_singleton_self _
    · exact Finset.mem_singleton_self _
    · split_ifs with h
      · subst h; exact Finset.mem_insert_self _ _
      · exact Finset.mem_singleton_self _
  -- Define padUsers = { (u₂, v₂') } ∪ { (u, u_sel u) | u : Fin U }
  let padUsers : Finset (User U V) := insert j₂ (Finset.univ.image fun u => (u, u_sel u))
  have hli_pads := hpads_li u_sel u₂ v₂' hv₂'
  have hj2_not_img : j₂ ∉ Finset.univ.image (fun u : Fin U => (u, u_sel u)) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨u, _, heq⟩
    have hu : u = u₂ := (Prod.mk.inj heq).1
    subst hu
    exact hv₂' (Prod.mk.inj heq).2.symm
  -- Step 1 on each α : Idx gives x_{u, α} ∉ row(N_{A_α}), dim(V_{A_α}) = U₀,
  -- and picking r_α := x_{u₁, α} ∈ V_{A_α} \ row(N_{A_α}) (so b_{u₁, α} = 1, a_{u₁, α} = 0!),
  -- every u ∈ B_idx α writes uniquely as x_{u, α} = a_{u, α}^T N_{A_α} + b_{u, α} r_α with b_{u, α} ≠ 0!
  -- Wait: choosing r_α := x_{u₁, α} directly makes a_{u₁, α} = 0 and b_{u₁, α} = 1!
  -- Then w_{u, u₁, α} = (1 / b_{u, α}) * a_{u, α}, i.e.,
  --   b_{u, α}⁻¹ • x_{u, α} - x_{u₁, α} = (b_{u, α}⁻¹ • a_{u, α})^T N_{A_α}!
  -- OMG THAT'S EVEN SIMPLER!!
  have hstep1 : ∀ α : Idx,
      let x_vec : B_idx α → (Fin S.R → Fq) := fun u => S.M2 (u.1, u_sel u.1) (A_idx α) 0
      (∀ u : B_idx α, x_vec u ∉ rowSpace (S.N_sum (A_idx α))) ∧
      (∀ u : B_idx α, ∃ (b : Fq) (w : Fin k → Fq),
        b ≠ 0 ∧ b • x_vec u - x_vec ⟨u₁, hu1_in_B α⟩ = ∑ l : Fin k, w l • S.N_sum (A_idx α) l) := by
    intro α x_vec
    have hs1 := thm_linear_t1_step1 hU0 S (B_idx α) (hB_card α) (Au_idx α) (hAu_ne α)
      (fun u => u_sel u.1) (husel_in_Au α)
      (hrank (B_idx α) (hB_card α) (Au_idx α) (hAu_ne α))
      (fun u => hno_leak (B_idx α) (hB_card α) (Au_idx α) (hAu_ne α) u (u_sel u.1) (husel_in_Au α u))
    rcases hs1 with ⟨hnot, hdimV, _⟩
    change ∀ u : B_idx α, x_vec u ∉ rowSpace (S.N_sum (A_idx α)) at hnot
    change Module.finrank Fq (Submodule.span Fq (Set.range x_vec)) = U₀ at hdimV
    refine ⟨hnot, fun u => ?_⟩
    -- Since row(N_{A_α}) ⊔ span {x_{u₁, α}} ≤ V_{A_α} and both have finrank U₀, they are equal!
    have hinf_bot : rowSpace (S.N_sum (A_idx α)) ⊓
        Submodule.span Fq {x_vec ⟨u₁, hu1_in_B α⟩} = ⊥ := by
      refine eq_bot_iff.mpr fun y ⟨hy1, hy2⟩ => ?_
      rcases Submodule.mem_span_singleton.mp hy2 with ⟨c, rfl⟩
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        have hmem : x_vec ⟨u₁, hu1_in_B α⟩ ∈ rowSpace (S.N_sum (A_idx α)) := by
          have := Submodule.smul_mem _ c⁻¹ hy1
          rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
        exact hnot ⟨u₁, hu1_in_B α⟩ hmem
    have hx1_ne : x_vec ⟨u₁, hu1_in_B α⟩ ≠ 0 := fun h0 =>
      hnot ⟨u₁, hu1_in_B α⟩ (by rw [h0]; exact Submodule.zero_mem _)
    have hdim_sup := Submodule.finrank_sup_add_finrank_inf_eq
      (rowSpace (S.N_sum (A_idx α))) (Submodule.span Fq {x_vec ⟨u₁, hu1_in_B α⟩})
    rw [hinf_bot, finrank_bot, add_zero, hrank (B_idx α) (hB_card α) (Au_idx α) (hAu_ne α),
      finrank_span_singleton hx1_ne] at hdim_sup
    have hle_V : rowSpace (S.N_sum (A_idx α)) ⊔ Submodule.span Fq {x_vec ⟨u₁, hu1_in_B α⟩} ≤
        Submodule.span Fq (Set.range x_vec) := by
      -- row(N_A) ≤ span(range x_vec) from row_NA_le_row_MD with any size-U₀ D ⊆ B_idx α
      obtain ⟨D, hDB, hDcard⟩ := Finset.exists_subset_card_eq (hB_card α)
      have hrow := S.row_NA_le_row_MD (B_idx α) (hB_card α) (Au_idx α) (hAu_ne α) D hDB (by omega)
        (fun w => u_sel w.1) (fun w => husel_in_Au α ⟨w.1, hDB w.2⟩)
      refine sup_le (le_trans hrow (iSup_le fun w => ?_))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨⟨u₁, hu1_in_B α⟩, rfl⟩)))
      rw [rowSpace, Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      rw [Subsingleton.elim r 0]
      exact Submodule.subset_span ⟨⟨w.1, hDB w.2⟩, rfl⟩
    have heq_V : rowSpace (S.N_sum (A_idx α)) ⊔ Submodule.span Fq {x_vec ⟨u₁, hu1_in_B α⟩} =
        Submodule.span Fq (Set.range x_vec) :=
      Submodule.eq_of_le_of_finrank_le hle_V (by omega)
    have hxu_mem : x_vec u ∈ rowSpace (S.N_sum (A_idx α)) ⊔
        Submodule.span Fq {x_vec ⟨u₁, hu1_in_B α⟩} := by
      rw [heq_V]; exact Submodule.subset_span ⟨u, rfl⟩
    rcases Submodule.mem_sup.mp hxu_mem with ⟨v, hv, t, ht, hvteq⟩
    rcases Submodule.mem_span_singleton.mp ht with ⟨β, rfl⟩
    have hβ_ne : β ≠ 0 := by
      intro h0; rw [h0, zero_smul, add_zero] at hvteq
      rw [hvteq] at hv
      exact hnot u hv
    -- Express v ∈ rowSpace (S.N_sum (A_idx α)) as ∑ l, a l • N_sum (A_idx α) l
    have hv_sum : ∃ a : Fin k → Fq, v = ∑ l : Fin k, a l • S.N_sum (A_idx α) l := by
      have hmem_range : v ∈ LinearMap.range
          ({ toFun := fun a : Fin k → Fq => ∑ l : Fin k, a l • S.N_sum (A_idx α) l
             map_add' := fun a₁ a₂ => by simp [add_smul, Finset.sum_add_distrib]
             map_smul' := fun c a => by simp [mul_smul, Finset.smul_sum] } :
            (Fin k → Fq) →ₗ[Fq] (Fin S.R → Fq)) := by
        refine Submodule.span_le.mpr ?_ hv
        rintro _ ⟨l, rfl⟩
        refine ⟨Pi.single l 1, ?_⟩
        change ∑ l' : Fin k, (Pi.single l (1 : Fq) : Fin k → Fq) l' • S.N_sum (A_idx α) l' =
          S.N_sum (A_idx α) l
        rw [Finset.sum_eq_single l]
        · simp
        · intro l' _ hl'; simp [Pi.single_eq_of_ne hl']
        · intro h; exact absurd (Finset.mem_univ l) h
      rcases hmem_range with ⟨a, ha⟩
      exact ⟨a, ha.symm⟩
    rcases hv_sum with ⟨a, rfl⟩
    refine ⟨β⁻¹, fun l => β⁻¹ * a l, inv_ne_zero hβ_ne, ?_⟩
    rw [← hvteq, smul_add, smul_smul, inv_mul_cancel₀ hβ_ne, one_smul, add_sub_cancel_right,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => by rw [mul_smul]
  -- Extract b_coeff and w_vec for every α : Idx and u : B_idx α
  choose b_coeff w_vec hb_ne hw_eq using fun α => (hstep1 α).2
  -- Key property of w_vec:
  -- (a) w_vec α u ≠ 0 whenever u.1 ≠ u₁
  -- (b) w_vec α u ≠ w_vec α u' whenever u, u', u₁ are distinct in a size-U₀ subset D ⊆ B_idx α!
  have hw_ne_zero : ∀ (α : Idx) (u : B_idx α), u.1 ≠ u₁ → w_vec α u ≠ 0 := by
    intro α u hne hw0
    have hrel := hw_eq α u
    rw [hw0] at hrel
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, sub_eq_zero] at hrel
    -- Then b_coeff α u • x_vec u = x_vec u₁, so in any size-U₀ D ⊆ B_idx α containing {u₁, u.1},
    -- the U₀ vectors {x_vec w | w ∈ D} have span of dimension ≤ U₀ - 1, contradicting Step 1!
    obtain ⟨D', hD'sub, hD'card⟩ := Finset.exists_subset_card_eq
      (s := ((B_idx α).erase u₁).erase u.1) (n := U₀ - 2)
      (by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, u.2⟩),
          Finset.card_erase_of_mem (hu1_in_B α)]
        have := hB_card α; omega)
    let D : Finset (Fin U) := insert u₁ (insert u.1 D')
    have huD' : u.1 ∉ D' := fun h => (Finset.mem_erase.mp (hD'sub h)).1 rfl
    have hu1D' : u₁ ∉ insert u.1 D' := by
      intro h; rcases Finset.mem_insert.mp h with h1 | h1
      · exact hne h1.symm
      · exact (Finset.mem_erase.mp (Finset.erase_subset _ _ (hD'sub h1))).1 rfl
    have hDB : D ⊆ B_idx α := Finset.insert_subset (hu1_in_B α)
      (Finset.insert_subset u.2 (Finset.Subset.trans hD'sub
        (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _))))
    have hDcard : D.card = U₀ := by
      rw [Finset.card_insert_of_notMem hu1D', Finset.card_insert_of_notMem huD', hD'card]; omega
    have hrow := S.row_NA_le_row_MD (B_idx α) (hB_card α) (Au_idx α) (hAu_ne α) D hDB (by omega)
      (fun w => u_sel w.1) (fun w => husel_in_Au α ⟨w.1, hDB w.2⟩)
    -- Every row of N_A lies in span of D.erase u₁ (since x_vec u₁ = b • x_vec u)!
    let D_no1 : Finset (Fin U) := insert u.1 D'
    have hDn1B : D_no1 ⊆ B_idx α := Finset.Subset.trans (Finset.subset_insert _ _) hDB
    have hrow' : rowSpace (S.N_sum (A_idx α)) ≤
        ⨆ w : D_no1, Submodule.span Fq {S.M2 (w.1, u_sel w.1) (A_idx α) 0} := by
      refine le_trans hrow (iSup_le fun w => ?_)
      rw [rowSpace, Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      rw [Subsingleton.elim r 0]
      by_cases hw1 : w.1 = u₁
      · rw [hw1]
        have hmem_u : S.M2 (u.1, u_sel u.1) (A_idx α) 0 ∈
            ⨆ w' : D_no1, Submodule.span Fq {S.M2 (w'.1, u_sel w'.1) (A_idx α) 0} :=
          le_iSup (fun w' : D_no1 => Submodule.span Fq {S.M2 (w'.1, u_sel w'.1) (A_idx α) 0})
            ⟨u.1, Finset.mem_insert_self _ _⟩ (Submodule.subset_span (Set.mem_singleton _))
        have hsmul := Submodule.smul_mem _ (b_coeff α u) hmem_u
        simpa [hrel] using hsmul
      · have hw_in : w.1 ∈ D_no1 := (Finset.mem_insert.mp w.2).resolve_left hw1
        exact le_iSup (fun w' : D_no1 => Submodule.span Fq {S.M2 (w'.1, u_sel w'.1) (A_idx α) 0})
          ⟨w.1, hw_in⟩ (Submodule.subset_span (Set.mem_singleton _))
    -- Finrank of RHS ≤ |D_no1| = U₀ - 1 = finrank(row(N_A)), so equality holds, putting x_vec u ∈ row(N_A)!
    let f : (D_no1 → Fq) →ₗ[Fq] (Fin S.R → Fq) :=
      { toFun := fun c => ∑ w : D_no1, c w • S.M2 (w.1, u_sel w.1) (A_idx α) 0
        map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun a c => by simp [mul_smul, Finset.smul_sum] }
    have hle_rng : (⨆ w : D_no1, Submodule.span Fq {S.M2 (w.1, u_sel w.1) (A_idx α) 0} :
        Submodule Fq (Fin S.R → Fq)) ≤ LinearMap.range f := by
      refine iSup_le fun w => Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨Pi.single w 1, ?_⟩)
      change ∑ w' : D_no1, (Pi.single w (1 : Fq) : D_no1 → Fq) w' • S.M2 (w'.1, u_sel w'.1) (A_idx α) 0 = _
      rw [Finset.sum_eq_single w]
      · simp
      · intro w' _ hne'; simp [Pi.single_eq_of_ne hne']
      · intro h; exact absurd (Finset.mem_univ w) h
    have hdim_rhs : Module.finrank Fq (⨆ w : D_no1,
        Submodule.span Fq {S.M2 (w.1, u_sel w.1) (A_idx α) 0} : Submodule Fq (Fin S.R → Fq)) ≤ U₀ - 1 := by
      calc
        _ ≤ Module.finrank Fq (LinearMap.range f) := Submodule.finrank_mono hle_rng
        _ ≤ Module.finrank Fq (D_no1 → Fq) := LinearMap.finrank_range_le f
        _ = D_no1.card := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
        _ = U₀ - 1 := by rw [Finset.card_insert_of_notMem huD', hD'card]; omega
    have heq_sub : rowSpace (S.N_sum (A_idx α)) =
        ⨆ w : D_no1, Submodule.span Fq {S.M2 (w.1, u_sel w.1) (A_idx α) 0} :=
      Submodule.eq_of_le_of_finrank_le hrow'
        (by rw [hrank (B_idx α) (hB_card α) (Au_idx α) (hAu_ne α)]; exact hdim_rhs)
    have hu_in : S.M2 (u.1, u_sel u.1) (A_idx α) 0 ∈ rowSpace (S.N_sum (A_idx α)) := by
      rw [heq_sub]
      exact le_iSup (fun w : D_no1 => Submodule.span Fq {S.M2 (w.1, u_sel w.1) (A_idx α) 0})
        ⟨u.1, Finset.mem_insert_self _ _⟩ (Submodule.subset_span (Set.mem_singleton _))
    exact (hstep1 α).1 u hu_in
  have hw_ne_distinct : ∀ (α : Idx) (u u' : B_idx α),
      u.1 ≠ u₁ → u'.1 ≠ u₁ → u.1 ≠ u'.1 → w_vec α u ≠ w_vec α u' := by
    intro α u u' hu1 hu1' huu' hweq
    have hrel : b_coeff α u • S.M2 (u.1, u_sel u.1) (A_idx α) 0 - S.M2 (u₁, u_sel u₁) (A_idx α) 0 =
        b_coeff α u' • S.M2 (u'.1, u_sel u'.1) (A_idx α) 0 - S.M2 (u₁, u_sel u₁) (A_idx α) 0 := by
      have h1 := hw_eq α u
      have h2 := hw_eq α u'
      dsimp only at h1 h2
      rw [h1, hweq, ← h2]
    have hx_rel : b_coeff α u • S.M2 (u.1, u_sel u.1) (A_idx α) 0 =
        b_coeff α u' • S.M2 (u'.1, u_sel u'.1) (A_idx α) 0 := sub_left_inj.mp hrel
    -- Pick size-U₀ D ⊆ B_idx α containing {u₁, u.1, u'.1} (valid since U₀ ≥ 3)
    obtain ⟨D', hD'sub, hD'card⟩ := Finset.exists_subset_card_eq
      (s := (((B_idx α).erase u₁).erase u.1).erase u'.1) (n := U₀ - 3)
      (by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huu'.symm, Finset.mem_erase.mpr ⟨hu1', u'.2⟩⟩),
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hu1, u.2⟩),
          Finset.card_erase_of_mem (hu1_in_B α)]
        have := hB_card α; omega)
    let D_no_u : Finset (Fin U) := insert u₁ (insert u'.1 D')
    let D : Finset (Fin U) := insert u.1 D_no_u
    have hu'D' : u'.1 ∉ D' := fun h => (Finset.mem_erase.mp (hD'sub h)).1 rfl
    have hu1_not : u₁ ∉ insert u'.1 D' := by
      intro h; rcases Finset.mem_insert.mp h with h1 | h1
      · exact hu1' h1.symm
      · exact (Finset.mem_erase.mp (Finset.erase_subset _ _ (Finset.erase_subset _ _ (hD'sub h1)))).1 rfl
    have hu_not : u.1 ∉ D_no_u := by
      intro h; rcases Finset.mem_insert.mp h with h1 | h1
      · exact hu1 h1
      · rcases Finset.mem_insert.mp h1 with h2 | h2
        · exact huu' h2
        · exact (Finset.mem_erase.mp (Finset.erase_subset _ _ (hD'sub h2))).1 rfl
    have hD'B : D' ⊆ B_idx α := Finset.Subset.trans hD'sub
      (Finset.Subset.trans (Finset.erase_subset _ _)
        (Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)))
    have hDB : D ⊆ B_idx α := Finset.insert_subset u.2
      (Finset.insert_subset (hu1_in_B α) (Finset.insert_subset u'.2 hD'B))
    have hDcard : D.card = U₀ := by
      rw [Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hu1_not,
        Finset.card_insert_of_notMem hu'D', hD'card]; omega
    have hrow := S.row_NA_le_row_MD (B_idx α) (hB_card α) (Au_idx α) (hAu_ne α) D hDB (by omega)
      (fun w => u_sel w.1) (fun w => husel_in_Au α ⟨w.1, hDB w.2⟩)
    have hrow' : rowSpace (S.N_sum (A_idx α)) ≤
        ⨆ w : D_no_u, Submodule.span Fq {S.M2 (w.1, u_sel w.1) (A_idx α) 0} := by
      refine le_trans hrow (iSup_le fun w => ?_)
      rw [rowSpace, Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      rw [Subsingleton.elim r 0]
      by_cases hwu : w.1 = u.1
      · rw [hwu]
        have hmem_u' : S.M2 (u'.1, u_sel u'.1) (A_idx α) 0 ∈
            ⨆ w' : D_no_u, Submodule.span Fq {S.M2 (w'.1, u_sel w'.1) (A_idx α) 0} :=
          le_iSup (fun w' : D_no_u => Submodule.span Fq {S.M2 (w'.1, u_sel w'.1) (A_idx α) 0})
            ⟨u'.1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
            (Submodule.subset_span (Set.mem_singleton _))
        have hsmul := Submodule.smul_mem _ ((b_coeff α u)⁻¹ * b_coeff α u') hmem_u'
        have hxu_eq : S.M2 (u.1, u_sel u.1) (A_idx α) 0 =
            ((b_coeff α u)⁻¹ * b_coeff α u') • S.M2 (u'.1, u_sel u'.1) (A_idx α) 0 := by
          rw [mul_smul, ← hx_rel, smul_smul, inv_mul_cancel₀ (hb_ne α u), one_smul]
        rwa [hxu_eq]
      · have hw_in : w.1 ∈ D_no_u := (Finset.mem_insert.mp w.2).resolve_left hwu
        exact le_iSup (fun w' : D_no_u => Submodule.span Fq {S.M2 (w'.1, u_sel w'.1) (A_idx α) 0})
          ⟨w.1, hw_in⟩ (Submodule.subset_span (Set.mem_singleton _))
    let f : (D_no_u → Fq) →ₗ[Fq] (Fin S.R → Fq) :=
      { toFun := fun c => ∑ w : D_no_u, c w • S.M2 (w.1, u_sel w.1) (A_idx α) 0
        map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun a c => by simp [mul_smul, Finset.smul_sum] }
    have hle_rng : (⨆ w : D_no_u, Submodule.span Fq {S.M2 (w.1, u_sel w.1) (A_idx α) 0} :
        Submodule Fq (Fin S.R → Fq)) ≤ LinearMap.range f := by
      refine iSup_le fun w => Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨Pi.single w 1, ?_⟩)
      change ∑ w' : D_no_u, (Pi.single w (1 : Fq) : D_no_u → Fq) w' • S.M2 (w'.1, u_sel w'.1) (A_idx α) 0 = _
      rw [Finset.sum_eq_single w]
      · simp
      · intro w' _ hne'; simp [Pi.single_eq_of_ne hne']
      · intro h; exact absurd (Finset.mem_univ w) h
    have hdim_rhs : Module.finrank Fq (⨆ w : D_no_u,
        Submodule.span Fq {S.M2 (w.1, u_sel w.1) (A_idx α) 0} : Submodule Fq (Fin S.R → Fq)) ≤ U₀ - 1 := by
      calc
        _ ≤ Module.finrank Fq (LinearMap.range f) := Submodule.finrank_mono hle_rng
        _ ≤ Module.finrank Fq (D_no_u → Fq) := LinearMap.finrank_range_le f
        _ = D_no_u.card := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
        _ = U₀ - 1 := by rw [Finset.card_insert_of_notMem hu1_not, Finset.card_insert_of_notMem hu'D', hD'card]; omega
    have heq_sub : rowSpace (S.N_sum (A_idx α)) =
        ⨆ w : D_no_u, Submodule.span Fq {S.M2 (w.1, u_sel w.1) (A_idx α) 0} :=
      Submodule.eq_of_le_of_finrank_le hrow'
        (by rw [hrank (B_idx α) (hB_card α) (Au_idx α) (hAu_ne α)]; exact hdim_rhs)
    have hu1_in : S.M2 (u₁, u_sel u₁) (A_idx α) 0 ∈ rowSpace (S.N_sum (A_idx α)) := by
      rw [heq_sub]
      exact le_iSup (fun w : D_no_u => Submodule.span Fq {S.M2 (w.1, u_sel w.1) (A_idx α) 0})
        ⟨u₁, Finset.mem_insert_self _ _⟩ (Submodule.subset_span (Set.mem_singleton _))
    exact (hstep1 α).1 ⟨u₁, hu1_in_B α⟩ hu1_in
  -- Step 2: Suppose for contradiction that dim(K i₀) < k + U + 1!
  by_contra hlt
  push Not at hlt
  -- The k rows of N i₀ plus the U + 1 rows { x_{i₀, α} | α : Idx } lie in K i₀,
  -- so there is a nontrivial linear relation ∑ α, c α • x_{i₀, α} = ∑ l, d1 l • N i₀ l
  let Lmap : (Idx ⊕ Fin k → Fq) →ₗ[Fq] S.K i₀ :=
    { toFun := fun g =>
        ⟨(∑ α : Idx, g (Sum.inl α) • S.M2 i₀ (A_idx α) 0) -
          (∑ l : Fin k, g (Sum.inr l) • S.N i₀ l),
         Submodule.sub_mem _
           (Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ (S.hM2_mem i₀ (A_idx α) 0))
           (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (S.hN_mem i₀ l))⟩
      map_add' := fun g₁ g₂ => by
        ext; simp [add_smul, Finset.sum_add_distrib]; ring
      map_smul' := fun a g => by
        ext; simp [mul_smul, Finset.smul_sum, smul_sub] }
  have hker_ne : LinearMap.ker Lmap ≠ ⊥ := by
    intro hbot
    have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, hIdx_card, Fintype.card_fin] at hle
    omega
  obtain ⟨g, hg_ker, hg_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let c : Idx → Fq := fun α => g (Sum.inl α)
  let d1 : Fin k → Fq := fun l => g (Sum.inr l)
  have hdep : ∑ α : Idx, c α • S.M2 i₀ (A_idx α) 0 = ∑ l : Fin k, d1 l • S.N i₀ l :=
    sub_eq_zero.mp (congrArg Subtype.val hg_ker)
  -- Check that c ≠ 0 (if c = 0 then d1 = 0 by linear independence of rows of N i₀, contradicting g ≠ 0)
  have hc_ne : ∃ α : Idx, c α ≠ 0 := by
    by_contra hall; push Not at hall
    have hd0 : ∀ l : Fin k, d1 l = 0 := by
      have hsum0 : ∑ l : Fin k, d1 l • S.N i₀ l = 0 := by
        rw [← hdep]; exact Finset.sum_eq_zero fun α _ => by rw [hall α, zero_smul]
      have hi₀_mem : i₀ ∈ padUsers := Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨u₁, Finset.mem_univ u₁, husel1⟩)
      have hcoeff : ∀ p : padUsers × Fin k,
          (if p.1.1 = i₀ then d1 p.2 else 0) = 0 := by
        refine (Fintype.linearIndependent_iff.mp hli_pads) (fun p => if p.1.1 = i₀ then d1 p.2 else 0) ?_
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single ⟨i₀, hi₀_mem⟩]
        · simpa using hsum0
        · intro x _ hx
          have hne : x.1 ≠ i₀ := fun h => hx (Subtype.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      intro l
      simpa using hcoeff (⟨i₀, hi₀_mem⟩, l)
    apply hg_ne; funext x; cases x with
    | inl α => exact hall α
    | inr l => exact hd0 l
  -- Helper: extract coefficient of N i l in a linear combination of padUsers rows!
  have hpad_coeff_eq : ∀ (f₁ f₂ : padUsers → Fin k → Fq),
      (∑ i : padUsers, ∑ l : Fin k, f₁ i l • S.N i.1 l) =
      (∑ i : padUsers, ∑ l : Fin k, f₂ i l • S.N i.1 l) →
      ∀ i : padUsers, ∀ l : Fin k, f₁ i l = f₂ i l := by
    intro f₁ f₂ heq i l
    have hdiff : ∑ p : padUsers × Fin k, (f₁ p.1 p.2 - f₂ p.1 p.2) • S.N p.1.1 p.2 = 0 := by
      rw [Fintype.sum_prod_type]
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr heq
    have h0 := Fintype.linearIndependent_iff.mp hli_pads (fun p => f₁ p.1 p.2 - f₂ p.1 p.2) hdiff (i, l)
    exact sub_eq_zero.mp h0
  -- Helper: every A_idx α ⊆ padUsers!
  have hA_sub_pad : ∀ α : Idx, A_idx α ⊆ padUsers := by
    intro α i hi
    have hhi := (Finset.mem_filter.mp hi).2
    cases α with
    | inl u =>
      simp only [Au_idx, Finset.mem_singleton] at hhi
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i.1, Finset.mem_univ _, Prod.ext rfl hhi.2.symm⟩)
    | inr α' => cases α' with
      | inl u =>
        simp only [Au_idx, Finset.mem_singleton] at hhi
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i.1, Finset.mem_univ _, Prod.ext rfl hhi.2.symm⟩)
      | inr α'' => cases α'' with
        | inl e =>
          simp only [Au_idx, Finset.mem_singleton] at hhi
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i.1, Finset.mem_univ _, Prod.ext rfl hhi.2.symm⟩)
        | inr u =>
          dsimp only [Au_idx] at hhi
          by_cases h2 : i.1 = u₂
          · rw [ite_eq_left h2] at hhi
            rcases Finset.mem_insert.mp hhi.2 with hv | hv
            · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i.1, Finset.mem_univ _, Prod.ext rfl (by rw [hv, h2])⟩)
            · have : i = j₂ := Prod.ext h2 (Finset.mem_singleton.mp hv)
              rw [this]; exact Finset.mem_insert_self _ _
          · rw [ite_eq_right h2] at hhi
            rw [Finset.mem_singleton] at hhi
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i.1, Finset.mem_univ _, Prod.ext rfl hhi.2.symm⟩)
  -- Helper: expand ∑ l, w l • N_sum A l = ∑ i ∈ A, ∑ l, w l • N i l
  have hNsum_expand : ∀ (A : Finset (User U V)) (w : Fin k → Fq),
      (∑ l : Fin k, w l • S.N_sum A l) = ∑ i ∈ A, ∑ l : Fin k, w l • S.N i l := by
    intro A w
    have hrow : ∀ l : Fin k, S.N_sum A l = ∑ i ∈ A, S.N i l := by
      intro l; funext col; simp [N_sum, Matrix.sum_apply, Finset.sum_apply]
    simp_rw [hrow, Finset.smul_sum]
    exact Finset.sum_comm
  -- Key peeling lemma: for any u ∈ Mset, if every α with c α ≠ 0 and α ≠ Sum.inl u has u.1 ∈ B_idx α,
  -- then Λ_u := ∑_{α ≠ inl u} c α * b_{u, α} • x_{u, α} + c (inl u) • x_{u₁, inl u}
  -- lies in (K (u, u_sel u) ⊔ V_{A_{-u}}) ∩ (⨆ i ∈ padUsers, row(N i)), hence in row(N_{i_u}) ⊔ row(N_{A_{-u}})!
  have hpeel : ∀ (u : Mset) (padS : Finset (User U V))
      (_ : ∀ α : Idx, α ≠ Sum.inl u → c α ≠ 0 → A_idx α ⊆ padS)
      (_ : i₀ ∈ padS)
      (_ : ∀ i ∈ padS, i ≠ (u.1, u_sel u.1) → ∀ j ∈ padS, j ≠ (u.1, u_sel u.1) → i.1 = j.1 → i = j)
      (_ : ∀ w ∈ B_idx (Sum.inl u), ∀ i ∈ padS, i.1 = w → Au_idx (Sum.inl u) w = {i.2})
      (hcont : ∀ α : Idx, α ≠ Sum.inl u → c α ≠ 0 → u.1 ∈ B_idx α),
      ∃ (p_u q_u : Fin k → Fq),
        (∑ α ∈ (Finset.univ : Finset Idx).erase (Sum.inl u),
          if h : u.1 ∈ B_idx α then ∑ i ∈ A_idx α, ∑ l : Fin k, (c α * w_vec α ⟨u.1, h⟩ l) • S.N i l else 0) +
        (∑ l : Fin k, d1 l • S.N i₀ l) =
        (∑ l : Fin k, p_u l • S.N (u.1, u_sel u.1) l) +
        (∑ i ∈ A_idx (Sum.inl u), ∑ l : Fin k, q_u l • S.N i l) := by
    intro u padS hsub_padS hi₀_padS hps_single hps_B hcont
    -- Form Λ_u = ∑_{α ≠ inl u, u ∈ B_idx α} (c α * b_coeff α u) • x_{u, α} + c (inl u) • x_{u₁, inl u}
    let Λ_u : Fin S.R → Fq :=
      (∑ α ∈ (Finset.univ : Finset Idx).erase (Sum.inl u),
        if h : u.1 ∈ B_idx α then (c α * b_coeff α ⟨u.1, h⟩) • S.M2 (u.1, u_sel u.1) (A_idx α) 0 else 0) +
      c (Sum.inl u) • S.M2 i₀ (A_idx (Sum.inl u)) 0
    -- Compute Λ_u using hw_eq and hdep!
    have hΛ_eq : Λ_u =
        (∑ α ∈ (Finset.univ : Finset Idx).erase (Sum.inl u),
          if h : u.1 ∈ B_idx α then ∑ i ∈ A_idx α, ∑ l : Fin k, (c α * w_vec α ⟨u.1, h⟩ l) • S.N i l else 0) +
        (∑ l : Fin k, d1 l • S.N i₀ l) := by
      -- For each α ≠ inl u with u ∈ B_idx α:
      --   (c α * b) • x_{u, α} = c α • (b • x_{u, α} - x_{i₀, α}) + c α • x_{i₀, α}
      have hterm : ∀ α ∈ (Finset.univ : Finset Idx).erase (Sum.inl u),
          (if h : u.1 ∈ B_idx α then (c α * b_coeff α ⟨u.1, h⟩) • S.M2 (u.1, u_sel u.1) (A_idx α) 0 else 0) =
          (if h : u.1 ∈ B_idx α then ∑ i ∈ A_idx α, ∑ l : Fin k, (c α * w_vec α ⟨u.1, h⟩ l) • S.N i l else 0) +
          c α • S.M2 i₀ (A_idx α) 0 := by
        intro α hα
        by_cases h : u.1 ∈ B_idx α
        · rw [dite_eq_left h, dite_eq_left h]
          have h1 := hw_eq α ⟨u.1, h⟩
          dsimp only at h1
          rw [husel1] at h1
          have h2 : b_coeff α ⟨u.1, h⟩ • S.M2 (u.1, u_sel u.1) (A_idx α) 0 =
              (∑ l : Fin k, w_vec α ⟨u.1, h⟩ l • S.N_sum (A_idx α) l) + S.M2 i₀ (A_idx α) 0 :=
            eq_add_of_sub_eq h1
          rw [mul_smul, h2, smul_add, hNsum_expand, Finset.smul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun l _ => by rw [mul_smul]
        · rw [dite_eq_right h, dite_eq_right h, zero_add]
          have hc0 : c α = 0 := by
            by_contra hcne; exact h (hcont α (Finset.mem_erase.mp hα).1 hcne)
          rw [hc0, zero_smul]
      dsimp only [Λ_u]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, add_assoc]
      congr 1
      rw [add_comm]
      exact (Finset.add_sum_erase Finset.univ (fun α => c α • S.M2 i₀ (A_idx α) 0)
        (Finset.mem_univ (Sum.inl u))).trans hdep
    -- Show Λ_u ∈ K (u.1, u_sel u.1) ⊔ V_{A_{-u}}
    have hΛ_obs : Λ_u ∈ S.K (u.1, u_sel u.1) ⊔
        Submodule.span Fq (Set.range fun w : B_idx (Sum.inl u) => S.M2 (w.1, u_sel w.1) (A_idx (Sum.inl u)) 0) := by
      refine Submodule.add_mem _ ?_ ?_
      · refine Submodule.mem_sup_left (Submodule.sum_mem _ fun α _ => ?_)
        split_ifs
        · exact Submodule.smul_mem _ _ (S.hM2_mem (u.1, u_sel u.1) (A_idx α) 0)
        · exact Submodule.zero_mem _
      · refine Submodule.mem_sup_right (Submodule.smul_mem _ _ ?_)
        rw [← husel1]
        exact Submodule.subset_span ⟨⟨u₁, hu1_in_B (Sum.inl u)⟩, rfl⟩
    -- Show Λ_u ∈ ⨆ i ∈ padS, rowSpace (S.N i)
    have hΛ_pads : Λ_u ∈ (⨆ i ∈ padS, rowSpace (S.N i) : Submodule Fq (Fin S.R → Fq)) := by
      rw [hΛ_eq]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun α hα => ?_) ?_
      · split_ifs
        · by_cases hcα : c α = 0
          · simp [hcα]
          · refine Submodule.sum_mem _ fun i hi => Submodule.sum_mem _ fun l _ => ?_
            exact Submodule.smul_mem _ _
              (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem
                (hsub_padS α (Finset.mem_erase.mp hα).1 hcα hi)
                (Submodule.subset_span ⟨l, rfl⟩)))
        · exact Submodule.zero_mem _
      · refine Submodule.sum_mem _ fun l _ => ?_
        exact Submodule.smul_mem _ _
          (Submodule.mem_iSup_of_mem i₀ (Submodule.mem_iSup_of_mem hi₀_padS
            (Submodule.subset_span ⟨l, rfl⟩)))
    -- Apply Round-2 server privacy for (A_{-u}, colluder (u.1, u_sel u.1))!
    have hu_not_B : u.1 ∉ B_idx (Sum.inl u) := by
      simp only [B_idx, Finset.mem_insert, Finset.mem_erase, not_or]
      exact ⟨fun h => hu1_notM (h ▸ u.2), fun h => h.1 rfl⟩
    have hpriv := hr2_priv (B_idx (Sum.inl u)) (hB_card (Sum.inl u)) (Au_idx (Sum.inl u))
      (hAu_ne (Sum.inl u)) (fun w => u_sel w.1) (husel_in_Au (Sum.inl u))
      (u.1, u_sel u.1) hu_not_B padS hps_single hps_B Λ_u hΛ_obs hΛ_pads
    rcases Submodule.mem_sup.mp hpriv with ⟨v1, hv1, v2, hv2, hveq⟩
    -- Express v1 ∈ row(N_{i_u}) and v2 ∈ row(N_{A_{-u}}) as linear combinations of rows
    have hex_comb : ∀ (M : Matrix (Fin k) (Fin S.R) Fq) (v : Fin S.R → Fq),
        v ∈ rowSpace M → ∃ coeff : Fin k → Fq, v = ∑ l : Fin k, coeff l • M l := by
      intro M v hv
      let fM : (Fin k → Fq) →ₗ[Fq] (Fin S.R → Fq) :=
        { toFun := fun a => ∑ l : Fin k, a l • M l
          map_add' := fun a₁ a₂ => by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun a b => by simp [mul_smul, Finset.smul_sum] }
      have hle : rowSpace M ≤ LinearMap.range fM := by
        rw [rowSpace, Submodule.span_le]
        rintro _ ⟨l, rfl⟩
        refine ⟨Pi.single l 1, ?_⟩
        change ∑ l' : Fin k, (Pi.single l (1 : Fq) : Fin k → Fq) l' • M l' = M l
        rw [Finset.sum_eq_single l]
        · simp
        · intro l' _ hl'; simp [Pi.single_eq_of_ne hl']
        · intro h; exact absurd (Finset.mem_univ l) h
      rcases hle hv with ⟨coeff, hcoeff⟩
      exact ⟨coeff, hcoeff.symm⟩
    obtain ⟨p_u, hp_u⟩ := hex_comb (S.N (u.1, u_sel u.1)) v1 hv1
    obtain ⟨q_u, hq_u⟩ := hex_comb (S.N_sum (A_idx (Sum.inl u))) v2 hv2
    refine ⟨p_u, q_u, ?_⟩
    rw [← hΛ_eq, ← hveq, hp_u, hq_u, hNsum_expand]
  -- Phase 1: Peel off c_{+,2} and c_e (e ∈ Eset) using u = u₂!
  have hu2_in_all : ∀ α : Idx, α ≠ Sum.inl ⟨u₂, hu₂M⟩ → u₂ ∈ B_idx α := by
    rintro (u | ⟨⟩ | e | ⟨⟩) hne
    · have hu_ne : u.1 ≠ u₂ := fun h => hne (congrArg Sum.inl (Subtype.ext h))
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hu_ne.symm, hu₂M⟩)
    · exact Finset.mem_insert_of_mem hu₂M
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hu_last_ne.symm, hu₂M⟩)
  obtain ⟨p2, q2, hpeel2⟩ := hpeel ⟨u₂, hu₂M⟩ padUsers
    (fun α _ _ => hA_sub_pad α)
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u₁, Finset.mem_univ u₁, husel1⟩))
    (fun i hi hne_i j hj hne_j heq1 => by
      rcases Finset.mem_insert.mp hi with rfl | hi' <;> rcases Finset.mem_insert.mp hj with rfl | hj'
      · rfl
      · rcases Finset.mem_image.mp hj' with ⟨w, _, rfl⟩
        have hw : w = u₂ := heq1.symm
        subst hw; exact absurd rfl hne_j
      · rcases Finset.mem_image.mp hi' with ⟨w, _, rfl⟩
        have hw : w = u₂ := heq1
        subst hw; exact absurd rfl hne_i
      · rcases Finset.mem_image.mp hi' with ⟨w₁, _, rfl⟩
        rcases Finset.mem_image.mp hj' with ⟨w₂, _, rfl⟩
        have : w₁ = w₂ := heq1; subst this; rfl)
    (fun w hw i hi heq1 => by
      have hw_ne_u2 : w ≠ u₂ := by
        simp only [B_idx, Finset.mem_insert, Finset.mem_erase] at hw
        rcases hw with rfl | ⟨hne, _⟩
        · exact fun h => hu1_notM (h ▸ hu₂M)
        · exact hne
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact absurd heq1.symm hw_ne_u2
      · rcases Finset.mem_image.mp hi' with ⟨w', _, rfl⟩
        have : w' = w := heq1; subst this; rfl)
    (fun α hne _ => hu2_in_all α hne)
  -- Express both sides of hpeel2 as ∑ i : padUsers, ∑ l, f i l • S.N i.1 l
  have hpeel_extract : ∀ (u : Mset) (p_u q_u : Fin k → Fq)
      (heq : (∑ α ∈ (Finset.univ : Finset Idx).erase (Sum.inl u),
          if h : u.1 ∈ B_idx α then ∑ i ∈ A_idx α, ∑ l : Fin k, (c α * w_vec α ⟨u.1, h⟩ l) • S.N i l else 0) +
        (∑ l : Fin k, d1 l • S.N i₀ l) =
        (∑ l : Fin k, p_u l • S.N (u.1, u_sel u.1) l) +
        (∑ i ∈ A_idx (Sum.inl u), ∑ l : Fin k, q_u l • S.N i l)),
      ∀ (i : padUsers) (l : Fin k),
        (∑ α ∈ (Finset.univ : Finset Idx).erase (Sum.inl u),
          if h : u.1 ∈ B_idx α then (if i.1 ∈ A_idx α then c α * w_vec α ⟨u.1, h⟩ l else 0) else 0) +
        (if i.1 = i₀ then d1 l else 0) =
        (if i.1 = (u.1, u_sel u.1) then p_u l else 0) +
        (if i.1 ∈ A_idx (Sum.inl u) then q_u l else 0) := by
    intro u p_u q_u heq
    refine hpad_coeff_eq _ _ ?_
    have hL : (∑ i : padUsers, ∑ l : Fin k,
        ((∑ α ∈ (Finset.univ : Finset Idx).erase (Sum.inl u),
          if h : u.1 ∈ B_idx α then (if i.1 ∈ A_idx α then c α * w_vec α ⟨u.1, h⟩ l else 0) else 0) +
        (if i.1 = i₀ then d1 l else 0)) • S.N i.1 l) =
        (∑ α ∈ (Finset.univ : Finset Idx).erase (Sum.inl u),
          if h : u.1 ∈ B_idx α then ∑ i ∈ A_idx α, ∑ l : Fin k, (c α * w_vec α ⟨u.1, h⟩ l) • S.N i l else 0) +
        (∑ l : Fin k, d1 l • S.N i₀ l) := by
      simp_rw [add_smul, Finset.sum_add_distrib]
      congr 1
      · simp_rw [Finset.sum_smul]
        have hswap : ∀ i : padUsers,
            (∑ l : Fin k, ∑ α ∈ (Finset.univ : Finset Idx).erase (Sum.inl u),
              (if h : u.1 ∈ B_idx α then if i.1 ∈ A_idx α then c α * w_vec α ⟨u.1, h⟩ l else 0 else 0) • S.N i.1 l) =
            (∑ α ∈ (Finset.univ : Finset Idx).erase (Sum.inl u), ∑ l : Fin k,
              (if h : u.1 ∈ B_idx α then if i.1 ∈ A_idx α then c α * w_vec α ⟨u.1, h⟩ l else 0 else 0) • S.N i.1 l) :=
          fun _ => Finset.sum_comm
        simp_rw [hswap]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ => ?_
        by_cases h : u.1 ∈ B_idx α
        · simp only [dite_eq_left h]
          have hsub : A_idx α ⊆ padUsers := hA_sub_pad α
          calc
            ∑ i : padUsers, ∑ l : Fin k, (if i.1 ∈ A_idx α then c α * w_vec α ⟨u.1, h⟩ l else 0) • S.N i.1 l
              = ∑ i ∈ padUsers, ∑ l : Fin k, (if i ∈ A_idx α then c α * w_vec α ⟨u.1, h⟩ l else 0) • S.N i l :=
                  Finset.sum_coe_sort padUsers (fun i => ∑ l : Fin k, (if i ∈ A_idx α then c α * w_vec α ⟨u.1, h⟩ l else 0) • S.N i l)
            _ = ∑ i ∈ padUsers, if i ∈ A_idx α then ∑ l : Fin k, (c α * w_vec α ⟨u.1, h⟩ l) • S.N i l else 0 := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  split_ifs <;> simp
            _ = ∑ i ∈ A_idx α, ∑ l : Fin k, (c α * w_vec α ⟨u.1, h⟩ l) • S.N i l := by
                  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
        · simp only [dite_eq_right h, zero_smul, Finset.sum_const_zero]
      · have hi₀_mem : i₀ ∈ padUsers := Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨u₁, Finset.mem_univ u₁, husel1⟩)
        rw [Finset.sum_eq_single ⟨i₀, hi₀_mem⟩]
        · simp
        · intro x _ hx; have hne : x.1 ≠ i₀ := fun h => hx (Subtype.ext h); simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    have hR : (∑ i : padUsers, ∑ l : Fin k,
        ((if i.1 = (u.1, u_sel u.1) then p_u l else 0) +
        (if i.1 ∈ A_idx (Sum.inl u) then q_u l else 0)) • S.N i.1 l) =
        (∑ l : Fin k, p_u l • S.N (u.1, u_sel u.1) l) +
        (∑ i ∈ A_idx (Sum.inl u), ∑ l : Fin k, q_u l • S.N i l) := by
      simp_rw [add_smul, Finset.sum_add_distrib]
      congr 1
      · have hu_mem : (u.1, u_sel u.1) ∈ padUsers := Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨u.1, Finset.mem_univ _, rfl⟩)
        rw [Finset.sum_eq_single ⟨(u.1, u_sel u.1), hu_mem⟩]
        · simp
        · intro x _ hx; have hne : x.1 ≠ (u.1, u_sel u.1) := fun h => hx (Subtype.ext h); simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hsub : A_idx (Sum.inl u) ⊆ padUsers := hA_sub_pad (Sum.inl u)
        calc
          ∑ i : padUsers, ∑ l : Fin k, (if i.1 ∈ A_idx (Sum.inl u) then q_u l else 0) • S.N i.1 l
            = ∑ i ∈ padUsers, ∑ l : Fin k, (if i ∈ A_idx (Sum.inl u) then q_u l else 0) • S.N i l :=
                Finset.sum_coe_sort padUsers (fun i => ∑ l : Fin k, (if i ∈ A_idx (Sum.inl u) then q_u l else 0) • S.N i l)
          _ = ∑ i ∈ padUsers, if i ∈ A_idx (Sum.inl u) then ∑ l : Fin k, q_u l • S.N i l else 0 := by
                refine Finset.sum_congr rfl fun i _ => ?_
                split_ifs <;> simp
          _ = ∑ i ∈ A_idx (Sum.inl u), ∑ l : Fin k, q_u l • S.N i l := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    rw [hL, hR]; exact heq
  have hcoeff2 := hpeel_extract ⟨u₂, hu₂M⟩ p2 q2 hpeel2
  -- Extract c_{+,2} = 0 from i = j₂ (which appears ONLY in A_{+,2}!)
  have hc_plus2 : c (Sum.inr (Sum.inr (Sum.inr ()))) = 0 := by
    have hj2_mem : j₂ ∈ padUsers := Finset.mem_insert_self _ _
    have hnot_i0 : j₂ ≠ i₀ := fun h => hj2_not_img (h ▸ Finset.mem_image.mpr ⟨u₁, Finset.mem_univ _, husel1⟩)
    have hnot_u2 : j₂ ≠ (u₂, u_sel u₂) := fun h => hv₂' (Prod.mk.inj h).2
    have hnot_A : ∀ α : Idx, α ≠ Sum.inr (Sum.inr (Sum.inr ())) → j₂ ∉ A_idx α := by
      intro α hne hmem
      have hhi := (Finset.mem_filter.mp hmem).2.2
      cases α with
      | inl _ => exact hv₂' (Finset.mem_singleton.mp hhi)
      | inr α' => cases α' with
        | inl _ => exact hv₂' (Finset.mem_singleton.mp hhi)
        | inr α'' => cases α'' with
          | inl _ => exact hv₂' (Finset.mem_singleton.mp hhi)
          | inr _ => exact hne rfl
    have hplus2_in : u₂ ∈ B_idx (Sum.inr (Sum.inr (Sum.inr ()))) :=
      hu2_in_all (Sum.inr (Sum.inr (Sum.inr ()))) (by simp)
    have hj2_in_plus2 : j₂ ∈ A_idx (Sum.inr (Sum.inr (Sum.inr ()))) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hplus2_in, ?_⟩
      simp [Au_idx, j₂]
    have hvec0 : ∀ l : Fin k, c (Sum.inr (Sum.inr (Sum.inr ()))) *
        w_vec (Sum.inr (Sum.inr (Sum.inr ()))) ⟨u₂, hplus2_in⟩ l = 0 := by
      intro l
      have h := hcoeff2 ⟨j₂, hj2_mem⟩ l
      dsimp only at h
      rw [ite_eq_right hnot_i0, add_zero, ite_eq_right hnot_u2, zero_add,
        ite_eq_right (hnot_A (Sum.inl ⟨u₂, hu₂M⟩) (by simp))] at h
      rw [Finset.sum_eq_single (Sum.inr (Sum.inr (Sum.inr ())))] at h
      · rw [dite_eq_left hplus2_in, ite_eq_left hj2_in_plus2] at h
        exact h
      · intro α _ hne
        split_ifs with h1 h2
        · exact absurd h2 (hnot_A α hne)
        · rfl
        · rfl
      · intro hmem; exact absurd (Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩) hmem
    have hw_ne := hw_ne_zero (Sum.inr (Sum.inr (Sum.inr ()))) ⟨u₂, hplus2_in⟩
      (fun h => hu1_notM (h ▸ hu₂M))
    by_contra hcne
    apply hw_ne; funext l
    exact (mul_eq_zero.mp (hvec0 l)).resolve_left hcne
  -- Extract c_e = 0 for every e : Eset from i = (e.1, u_sel e.1) (appears ONLY in A_e!)
  have hc_E : ∀ e : Eset, c (Sum.inr (Sum.inr (Sum.inl e))) = 0 := by
    intro e
    let ie : User U V := (e.1, u_sel e.1)
    have hie_mem : ie ∈ padUsers := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨e.1, Finset.mem_univ _, rfl⟩)
    have he_ne_u1 : e.1 ≠ u₁ := (Finset.mem_erase.mp (Finset.mem_sdiff.mp e.2).1).1
    have he_not_M : e.1 ∉ Mset := (Finset.mem_sdiff.mp e.2).2
    have hnot_i0 : ie ≠ i₀ := fun h => he_ne_u1 (Prod.mk.inj h).1
    have hnot_u2 : ie ≠ (u₂, u_sel u₂) := fun h => he_not_M ((Prod.mk.inj h).1 ▸ hu₂M)
    have hnot_A : ∀ α : Idx, α ≠ Sum.inr (Sum.inr (Sum.inl e)) → ie ∉ A_idx α := by
      intro α hne hmem
      have hB := (Finset.mem_filter.mp hmem).2.1
      cases α with
      | inl _ =>
        rcases Finset.mem_insert.mp hB with h1 | h1
        · exact he_ne_u1 h1
        · exact he_not_M (Finset.erase_subset _ _ h1)
      | inr α' => cases α' with
        | inl _ =>
          rcases Finset.mem_insert.mp hB with h1 | h1
          · exact he_ne_u1 h1
          · exact he_not_M h1
        | inr α'' => cases α'' with
            | inl e' =>
              rcases Finset.mem_insert.mp hB with h1 | h1
              · exact he_ne_u1 h1
              · rcases Finset.mem_insert.mp h1 with h2 | h2
                · exact hne (congrArg (fun x => Sum.inr (Sum.inr (Sum.inl x))) (Subtype.ext h2.symm))
                · rcases Finset.mem_insert.mp h2 with h3 | h3
                  · exact he_not_M (by change ie.1 ∈ Mset; rw [h3]; exact hu₂M)
                  · exact he_not_M (Finset.erase_subset _ _ (hMsm_sub h3))
            | inr _ =>
              rcases Finset.mem_insert.mp hB with h1 | h1
              · exact he_ne_u1 h1
              · exact he_not_M (Finset.erase_subset _ _ h1)
    have hu2_in_Ae : u₂ ∈ B_idx (Sum.inr (Sum.inr (Sum.inl e))) :=
      hu2_in_all (Sum.inr (Sum.inr (Sum.inl e))) (by simp)
    have hie_in_Ae : ie ∈ A_idx (Sum.inr (Sum.inr (Sum.inl e))) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Finset.mem_singleton_self _⟩
    have hvec0 : ∀ l : Fin k, c (Sum.inr (Sum.inr (Sum.inl e))) *
        w_vec (Sum.inr (Sum.inr (Sum.inl e))) ⟨u₂, hu2_in_Ae⟩ l = 0 := by
      intro l
      have h := hcoeff2 ⟨ie, hie_mem⟩ l
      dsimp only at h
      rw [ite_eq_right hnot_i0, add_zero, ite_eq_right hnot_u2, zero_add,
        ite_eq_right (hnot_A (Sum.inl ⟨u₂, hu₂M⟩) (by simp))] at h
      rw [Finset.sum_eq_single (Sum.inr (Sum.inr (Sum.inl e)))] at h
      · rw [dite_eq_left hu2_in_Ae, ite_eq_left hie_in_Ae] at h
        exact h
      · intro α _ hne
        split_ifs with h1 h2
        · exact absurd h2 (hnot_A α hne)
        · rfl
        · rfl
      · intro hmem; exact absurd (Finset.mem_erase.mpr ⟨by simp, Finset.mem_univ _⟩) hmem
    have hw_ne := hw_ne_zero (Sum.inr (Sum.inr (Sum.inl e))) ⟨u₂, hu2_in_Ae⟩
      (fun h => hu1_notM (h ▸ hu₂M))
    by_contra hcne
    apply hw_ne; funext l
    exact (mul_eq_zero.mp (hvec0 l)).resolve_left hcne
  -- Phase 2: Contradiction on the core {Sum.inl w : w : Mset} ∪ {Sum.inr (Sum.inl ())}!
  -- For every u : Mset, apply hpeel to u!
  have hcore_rel : ∀ (u w : Mset) (huw : u ≠ w),
      ∀ l : Fin k, c (Sum.inl w) * w_vec (Sum.inl w) ⟨u.1,
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => huw (Subtype.ext h), u.2⟩)⟩ l = -d1 l := by
    intro u w huw
    have hcont_u : ∀ α : Idx, α ≠ Sum.inl u → c α ≠ 0 → u.1 ∈ B_idx α := by
      rintro (v | ⟨⟩ | e | ⟨⟩) hne hcne
      · have huv : u.1 ≠ v.1 := fun h => hne (congrArg Sum.inl (Subtype.ext h.symm))
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv, u.2⟩)
      · exact Finset.mem_insert_of_mem u.2
      · exact absurd (hc_E e) hcne
      · exact absurd hc_plus2 hcne
    let pad1 : Finset (User U V) := Finset.univ.image fun w => (w, u_sel w)
    obtain ⟨pu, qu, hpeel_u⟩ := hpeel u pad1
      (fun α _ hcne i hi => by
        have hhi := (Finset.mem_filter.mp hi).2
        rcases α with v | ⟨⟩ | e | ⟨⟩
        · simp only [Au_idx, Finset.mem_singleton] at hhi
          exact Finset.mem_image.mpr ⟨i.1, Finset.mem_univ _, Prod.ext rfl hhi.2.symm⟩
        · simp only [Au_idx, Finset.mem_singleton] at hhi
          exact Finset.mem_image.mpr ⟨i.1, Finset.mem_univ _, Prod.ext rfl hhi.2.symm⟩
        · exact absurd (hc_E e) hcne
        · exact absurd hc_plus2 hcne)
      (Finset.mem_image.mpr ⟨u₁, Finset.mem_univ u₁, husel1⟩)
      (fun i hi _ j hj _ heq1 => by
        rcases Finset.mem_image.mp hi with ⟨w₁, _, rfl⟩
        rcases Finset.mem_image.mp hj with ⟨w₂, _, rfl⟩
        have : w₁ = w₂ := heq1; subst this; rfl)
      (fun w _ i hi heq1 => by
        rcases Finset.mem_image.mp hi with ⟨w', _, rfl⟩
        have : w' = w := heq1; subst this; rfl)
      hcont_u
    have hcoeff_u := hpeel_extract u pu qu hpeel_u
    -- Compare i = i₀ (coefficient of N_{i₀} is S_u + d1 = q_u)
    -- and i = (w.1, u_sel w.1) (coefficient of N_{i_w} is S_u - c_{-w} * w_{u, u₁, -w} = q_u)!
    have hi0_mem : i₀ ∈ padUsers := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨u₁, Finset.mem_univ _, husel1⟩)
    have hiw_mem : (w.1, u_sel w.1) ∈ padUsers := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨w.1, Finset.mem_univ _, rfl⟩)
    have hi0_ne_iu : i₀ ≠ (u.1, u_sel u.1) := fun h => hu1_notM (by
      have h1 : u₁ = u.1 := (Prod.mk.inj h).1; rw [h1]; exact u.2)
    have hiw_ne_i0 : (w.1, u_sel w.1) ≠ i₀ := fun h => hu1_notM (by
      have h1 : w.1 = u₁ := (Prod.mk.inj h).1; rw [← h1]; exact w.2)
    have hiw_ne_iu : (w.1, u_sel w.1) ≠ (u.1, u_sel u.1) := fun h => huw (Subtype.ext (Prod.mk.inj h).1.symm)
    have hi0_in_Au : i₀ ∈ A_idx (Sum.inl u) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _, ?_⟩
      simp [Au_idx, v₁, u_sel, u₁]
    have hiw_in_Au : (w.1, u_sel w.1) ∈ A_idx (Sum.inl u) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => huw (Subtype.ext h.symm), w.2⟩),
        Finset.mem_singleton_self _⟩
    intro l
    have h1 := hcoeff_u ⟨i₀, hi0_mem⟩ l
    have h2 := hcoeff_u ⟨(w.1, u_sel w.1), hiw_mem⟩ l
    dsimp only at h1 h2
    rw [ite_eq_left rfl, ite_eq_right hi0_ne_iu, zero_add, ite_eq_left hi0_in_Au] at h1
    rw [ite_eq_right hiw_ne_i0, add_zero, ite_eq_right hiw_ne_iu, zero_add, ite_eq_left hiw_in_Au] at h2
    -- Subtract h2 from h1! Every α ≠ inl u, inl w with c α ≠ 0 contains BOTH i₀ and (w.1, u_sel w.1)!
    have hdiff_sum :
        (∑ α ∈ (Finset.univ : Finset Idx).erase (Sum.inl u),
          if h : u.1 ∈ B_idx α then (if i₀ ∈ A_idx α then c α * w_vec α ⟨u.1, h⟩ l else 0) else 0) -
        (∑ α ∈ (Finset.univ : Finset Idx).erase (Sum.inl u),
          if h : u.1 ∈ B_idx α then (if (w.1, u_sel w.1) ∈ A_idx α then c α * w_vec α ⟨u.1, h⟩ l else 0) else 0) =
        c (Sum.inl w) * w_vec (Sum.inl w) ⟨u.1,
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => huw (Subtype.ext h), u.2⟩)⟩ l := by
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single (Sum.inl w)]
      · have hu_in_w : u.1 ∈ B_idx (Sum.inl w) :=
          Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => huw (Subtype.ext h), u.2⟩)
        have hi0_in_w : i₀ ∈ A_idx (Sum.inl w) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _, by simp [Au_idx, v₁, u_sel, u₁]⟩
        have hiw_not_w : (w.1, u_sel w.1) ∉ A_idx (Sum.inl w) := by
          intro hmem
          have hB := (Finset.mem_filter.mp hmem).2.1
          rcases Finset.mem_insert.mp hB with h1' | h1'
          · exact hu1_notM (h1' ▸ w.2)
          · exact (Finset.mem_erase.mp h1').1 rfl
        simp only [dite_eq_left hu_in_w, ite_eq_left hi0_in_w, ite_eq_right hiw_not_w, sub_zero]
      · intro α hα hαw
        by_cases hc0 : c α = 0
        · split_ifs <;> simp [hc0]
        · have hαu : α ≠ Sum.inl u := (Finset.mem_erase.mp hα).1
          cases α with
          | inl v =>
            have hvw : v.1 ≠ w.1 := fun h => hαw (congrArg Sum.inl (Subtype.ext h))
            have huv : u.1 ≠ v.1 := fun h => hαu (congrArg Sum.inl (Subtype.ext h.symm))
            have hu_in_v : u.1 ∈ B_idx (Sum.inl v) :=
              Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv, u.2⟩)
            have hi0_in_v : i₀ ∈ A_idx (Sum.inl v) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _, by simp [Au_idx, v₁, u_sel, u₁]⟩
            have hiw_in_v : (w.1, u_sel w.1) ∈ A_idx (Sum.inl v) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvw.symm, w.2⟩),
                Finset.mem_singleton_self _⟩
            simp only [dite_eq_left hu_in_v, ite_eq_left hi0_in_v, ite_eq_left hiw_in_v, sub_self]
          | inr α' => cases α' with
            | inl u0 =>
              cases u0
              have hu_in_0 : u.1 ∈ B_idx (Sum.inr (Sum.inl ())) := Finset.mem_insert_of_mem u.2
              have hi0_in_0 : i₀ ∈ A_idx (Sum.inr (Sum.inl ())) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _, by simp [Au_idx, v₁, u_sel, u₁]⟩
              have hiw_in_0 : (w.1, u_sel w.1) ∈ A_idx (Sum.inr (Sum.inl ())) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_of_mem w.2,
                  Finset.mem_singleton_self _⟩
              simp only [dite_eq_left hu_in_0, ite_eq_left hi0_in_0, ite_eq_left hiw_in_0, sub_self]
            | inr α'' => cases α'' with
              | inl e => exact absurd (hc_E e) hc0
              | inr _ => exact absurd hc_plus2 hc0
      · intro hmem
        exact absurd (Finset.mem_erase.mpr ⟨fun h => huw (Sum.inl.inj h).symm, Finset.mem_univ _⟩) hmem
    have hsub := congrArg₂ (· - ·) h1 h2
    rw [sub_self, add_sub_right_comm, hdiff_sum] at hsub
    exact eq_neg_of_add_eq_zero_left hsub
  -- Case split on d1 = 0 vs d1 ≠ 0!
  by_cases hd1 : d1 = 0
  · -- If d1 = 0, then c (Sum.inl w) = 0 for all w : Mset!
    have hc_M : ∀ w : Mset, c (Sum.inl w) = 0 := by
      intro w
      -- Pick any u ∈ Mset.erase w.1 (exists since |Mset| = U₀ ≥ 3)
      have hne : (Mset.erase w.1).Nonempty := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem w.2, hMcard]; omega)
      obtain ⟨u_val, hu_mem⟩ := hne
      have hu_M : u_val ∈ Mset := (Finset.mem_erase.mp hu_mem).2
      have huw : (⟨u_val, hu_M⟩ : Mset) ≠ w := fun h => (Finset.mem_erase.mp hu_mem).1 (congrArg Subtype.val h)
      have hrel := hcore_rel ⟨u_val, hu_M⟩ w huw
      have hw_ne := hw_ne_zero (Sum.inl w) ⟨u_val,
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => huw (Subtype.ext h), hu_M⟩)⟩
        (fun h => hu1_notM (h ▸ hu_M))
      by_contra hcne
      apply hw_ne; funext l
      have hl := hrel l
      rw [hd1, Pi.zero_apply, neg_zero] at hl
      exact (mul_eq_zero.mp hl).resolve_left hcne
    -- Then hdep reduces to c (Sum.inr (Sum.inl ())) • x_{i₀, A_0} = 0, so c (A_0) = 0!
    have hc_0 : c (Sum.inr (Sum.inl ())) = 0 := by
      rw [hd1] at hdep
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hdep
      rw [Finset.sum_eq_single (Sum.inr (Sum.inl ()))] at hdep
      · have hx0_ne : S.M2 i₀ (A_idx (Sum.inr (Sum.inl ()))) 0 ≠ 0 := fun h0 => by
          have h1 := (hstep1 (Sum.inr (Sum.inl ()))).1 ⟨u₁, hu1_in_B (Sum.inr (Sum.inl ()))⟩
          dsimp only at h1
          rw [husel1, h0] at h1
          exact h1 (Submodule.zero_mem _)
        exact (smul_eq_zero.mp hdep).resolve_right hx0_ne
      · rintro (w | ⟨⟩ | e | ⟨⟩) _ hne
        · rw [hc_M w, zero_smul]
        · exact absurd rfl hne
        · rw [hc_E e, zero_smul]
        · rw [hc_plus2, zero_smul]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Contradicts hc_ne!
    rcases hc_ne with ⟨(w | ⟨⟩ | e | ⟨⟩), hcne⟩
    · exact hcne (hc_M w)
    · exact hcne hc_0
    · exact hcne (hc_E e)
    · exact hcne hc_plus2
  · -- If d1 ≠ 0, fix w = ⟨u_last, hu_last_M⟩ and pick two distinct u, u' ∈ Mset.erase u_last!
    let w : Mset := ⟨u_last, hu_last_M⟩
    have hcard_er : 2 ≤ (Mset.erase u_last).card := by
      rw [Finset.card_erase_of_mem hu_last_M, hMcard]; omega
    obtain ⟨pair, hpair_sub, hpair_card⟩ := Finset.exists_subset_card_eq hcard_er
    obtain ⟨u_a, u_b, hab_ne, hpair_eq⟩ := Finset.card_eq_two.mp hpair_card
    have hua_er : u_a ∈ Mset.erase u_last := hpair_sub (hpair_eq ▸ Finset.mem_insert_self _ _)
    have hub_er : u_b ∈ Mset.erase u_last := hpair_sub (hpair_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    let ua : Mset := ⟨u_a, (Finset.mem_erase.mp hua_er).2⟩
    let ub : Mset := ⟨u_b, (Finset.mem_erase.mp hub_er).2⟩
    have huaw : ua ≠ w := fun h => (Finset.mem_erase.mp hua_er).1 (congrArg Subtype.val h)
    have hubw : ub ≠ w := fun h => (Finset.mem_erase.mp hub_er).1 (congrArg Subtype.val h)
    have ha_rel := hcore_rel ua w huaw
    have hb_rel := hcore_rel ub w hubw
    -- Since d1 ≠ 0, pick l₀ with d1 l₀ ≠ 0, hence c (Sum.inl w) ≠ 0!
    have hex_l0 : ∃ l₀ : Fin k, d1 l₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hd1 (funext hall)
    obtain ⟨l₀, hl₀⟩ := hex_l0
    have hcw_ne : c (Sum.inl w) ≠ 0 := by
      intro h0
      have hl := ha_rel l₀
      rw [h0, zero_mul] at hl
      exact hl₀ (neg_eq_zero.mp hl.symm)
    -- Therefore w_vec (Sum.inl w) ua = w_vec (Sum.inl w) ub, contradicting hw_ne_distinct!
    have hw_eq_ab : w_vec (Sum.inl w) ⟨u_a,
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => huaw (Subtype.ext h), ua.2⟩)⟩ =
      w_vec (Sum.inl w) ⟨u_b,
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun h => hubw (Subtype.ext h), ub.2⟩)⟩ := by
      funext l
      exact mul_left_cancel₀ hcw_ne ((ha_rel l).trans (hb_rel l).symm)
    exact hw_ne_distinct (Sum.inl w) _ _
      (fun h => hu1_notM (h ▸ ua.2)) (fun h => hu1_notM (h ▸ ub.2)) hab_ne hw_eq_ab

end KeyLinearScheme

/-! ### Bridge from Full Information-Theoretic `Scheme.IsValid` to `KeyLinearScheme` (Definition 1 & Theorems 7–8) -/

section SchemeBridge

open InfoTheory InfoTheory.Bridge

/-- **Definition 1 (`IsKeyLinearScheme`)**:
    A valid two-round scheme `S : Scheme U U₀ V 1 T` is an announcement-adaptive key-linear
    scheme of Round-2 user dimension `d2` if:
    - the master key `Z_Σ` is uniform on `Fin R → S.Fq`,
    - each user's key is linear `Z_i = K_i Z_Σ`,
    - Round-1 user messages are linear pads `X_i^{(1)} = W_i + N_i Z_Σ` with `row(N_i) ⊆ row(K_i)`
      and Round-1 relay messages are exact sums `Y_u^{(1)} = ∑_{i ∈ A_u} X_i^{(1)}`,
    - Round-2 user messages are announcement-adaptive linear functions `X_i^{(2)}(A) = M_{i, A} Z_Σ`
      with `row(M_{i, A}) ⊆ row(K_i)`,
    - while Round-2 relay maps `g_u^{(2)}` and the server decoder remain completely arbitrary
      (possibly nonlinear). -/
structure IsKeyLinearScheme {U U₀ V T : ℕ} (S : Scheme U U₀ V 1 T) (d2 : ℕ) where
  R : ℕ
  eZSigma : S.ZSigmaType ≃ (Fin R → S.Fq)
  hP_Z : S.P_Z = ProbDist.uniform
  kDim : User U V → ℕ
  eZ : ∀ i : User U V, S.ZType i ≃ (Fin (kDim i) → S.Fq)
  Kmat : ∀ i : User U V, Matrix (Fin (kDim i)) (Fin R) S.Fq
  hkeyAssign : ∀ i z, eZ i (S.keyAssign i z) = Kmat i *ᵥ eZSigma z
  eX1 : S.X1Type ≃ (Fin S.L → S.Fq)
  eY1 : S.Y1Type ≃ (Fin S.L → S.Fq)
  N : User U V → Matrix (Fin S.L) (Fin R) S.Fq
  hN_mem : ∀ i l, N i l ∈ rowSpace (Kmat i)
  hf1 : ∀ i w z, eX1 (S.f1 i w (S.keyAssign i z)) = w + N i *ᵥ eZSigma z
  hg1 : ∀ u A_u xs l, eY1 (S.g1 u A_u xs) l = ∑ v : A_u, eX1 (xs v) l
  eX2 : S.X2Type ≃ (Fin d2 → S.Fq)
  M2 : User U V → Finset (User U V) → Matrix (Fin d2) (Fin R) S.Fq
  hM2_mem : ∀ i A r, M2 i A r ∈ rowSpace (Kmat i)
  hf2 : ∀ i w z A, eX2 (S.f2 i w (S.keyAssign i z) A) = M2 i A *ᵥ eZSigma z

private lemma kl_dist_pos {U U₀ V T d2 : ℕ} {S : Scheme U U₀ V 1 T}
    (kl : IsKeyLinearScheme S d2) (ω : S.Ω) : 0 < S.dist.pmf ω := by
  unfold Scheme.dist
  rw [kl.hP_Z]
  change 0 < (1 / (Fintype.card (User U V → Fin S.L → S.Fq) : ℝ)) *
    (1 / (Fintype.card S.ZSigmaType : ℝ))
  have h1 : (0 : ℝ) < (Fintype.card (User U V → Fin S.L → S.Fq) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have h2 : (0 : ℝ) < (Fintype.card S.ZSigmaType : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  exact mul_pos (one_div_pos.mpr h1) (one_div_pos.mpr h2)

private lemma probDist_map_pmf {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (P : ProbDist Ω) (f : Ω → α) (a : α) :
    (P.map f).pmf a = (Finset.univ.filter (fun ω => f ω = a)).sum P.pmf := by
  simp only [ProbDist.map, Finset.sum_filter]
  congr 1; funext ω; split_ifs <;> rfl

private lemma shannonEntropy_mul_log2 {ι : Type*} [Fintype ι] (Q : ProbDist ι) :
    shannonEntropy Q * Real.log 2 =
      ∑ a : ι, if 0 < Q.pmf a then -(Q.pmf a * Real.log (Q.pmf a)) else 0 := by
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  unfold shannonEntropy negPLogP log2
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : 0 < Q.pmf a
  · rw [if_neg (not_le.mpr ha), if_pos ha]; field_simp [hlog2_ne]
  · rw [if_pos (not_lt.mp ha), if_neg ha, zero_mul]

private lemma probDist_pmf_le_map {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (P : ProbDist Ω) (f : Ω → α) (ω : Ω) : P.pmf ω ≤ (P.map f).pmf (f ω) := by
  rw [probDist_map_pmf]
  exact Finset.single_le_sum (fun ω' _ => P.nonneg ω') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

/-- On a full-support finite probability space, `H(X | Y) = 0` forces `X` to be a
    deterministic function of `Y` pointwise on `Ω`. -/
private lemma kl_det_of_rvHc_zero {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (P : ProbDist Ω) (hpos : ∀ ω, 0 < P.pmf ω)
    (X : Ω → α) (Y : Ω → β) (hH : rvHc P X Y = 0) :
    ∀ ω₁ ω₂ : Ω, Y ω₁ = Y ω₂ → X ω₁ = X ω₂ := by
  classical
  let pXY : α × β → ℝ := (P.map (fun ω => (X ω, Y ω))).pmf
  let pY : β → ℝ := (P.map Y).pmf
  have hpY_sum : ∀ y : β, ∑ x : α, pXY (x, y) = pY y := by
    intro y
    simp only [pXY, pY, probDist_map_pmf]
    rw [← Finset.sum_biUnion]
    · congr 1; ext ω; simp
    · intro x₁ _ x₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro ω h1 h2
      have hx1 : X ω = x₁ := (Prod.mk.inj (Finset.mem_filter.mp h1).2).1
      have hx2 : X ω = x₂ := (Prod.mk.inj (Finset.mem_filter.mp h2).2).1
      exact hne (hx1.symm.trans hx2)
  have hpXY_le : ∀ x y, pXY (x, y) ≤ pY y := by
    intro x y
    rw [← hpY_sum y]
    exact Finset.single_le_sum (fun x' _ => (P.map _).nonneg (x', y)) (Finset.mem_univ x)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hdecomp : rvHc P X Y =
      ∑ y : β, ∑ x : α,
        if 0 < pXY (x, y) then pXY (x, y) * (log2 (pY y) - log2 (pXY (x, y))) else 0 := by
    unfold rvHc rvH shannonEntropy
    rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    change (∑ x : α, negPLogP (pXY (x, y))) - negPLogP (pY y) = _
    by_cases hy0 : pY y = 0
    · have hall0 : ∀ x : α, pXY (x, y) = 0 := fun x =>
        le_antisymm (hy0 ▸ hpXY_le x y) ((P.map _).nonneg (x, y))
      simp [negPLogP, hy0, hall0]
    · have hy_pos : 0 < pY y := lt_of_le_of_ne ((P.map Y).nonneg y) (Ne.symm hy0)
      have hterm : negPLogP (pY y) =
          ∑ x : α, if 0 < pXY (x, y) then -(pXY (x, y) * log2 (pY y)) else 0 := by
        unfold negPLogP
        rw [if_neg (not_le.mpr hy_pos), ← hpY_sum y, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : 0 < pXY (x, y)
        · simp [hx]
        · have hx0 : pXY (x, y) = 0 := le_antisymm (not_lt.mp hx) ((P.map _).nonneg (x, y))
          simp [hx, hx0]
      rw [hterm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold negPLogP
      by_cases hx : 0 < pXY (x, y)
      · rw [if_neg (not_le.mpr hx), if_pos hx, if_pos hx]; ring
      · rw [if_pos (not_lt.mp hx), if_neg hx, if_neg hx, sub_self]
  intro ω₁ ω₂ hY
  by_contra hX
  have hp1 : P.pmf ω₁ ≤ pXY (X ω₁, Y ω₁) := probDist_pmf_le_map P (fun ω => (X ω, Y ω)) ω₁
  have hp2 : P.pmf ω₂ ≤ pXY (X ω₂, Y ω₁) := by
    rw [hY]; exact probDist_pmf_le_map P (fun ω => (X ω, Y ω)) ω₂
  have hp1_pos : 0 < pXY (X ω₁, Y ω₁) := lt_of_lt_of_le (hpos ω₁) hp1
  have hp2_pos : 0 < pXY (X ω₂, Y ω₁) := lt_of_lt_of_le (hpos ω₂) hp2
  have hlt : pXY (X ω₁, Y ω₁) < pY (Y ω₁) := by
    have hpair : pXY (X ω₁, Y ω₁) + pXY (X ω₂, Y ω₁) ≤ pY (Y ω₁) := by
      rw [← hpY_sum (Y ω₁)]
      have hsub : ({X ω₁, X ω₂} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun x _ _ => (P.map (fun ω => (X ω, Y ω))).nonneg (x, Y ω₁))
      rwa [Finset.sum_pair hX] at hle
    linarith
  have hterm_pos : 0 < pXY (X ω₁, Y ω₁) * (log2 (pY (Y ω₁)) - log2 (pXY (X ω₁, Y ω₁))) := by
    apply mul_pos hp1_pos
    unfold log2
    rw [sub_pos, div_lt_div_iff_of_pos_right hlog2_pos]
    exact Real.log_lt_log hp1_pos hlt
  have hterm_nonneg : ∀ y x, 0 ≤
      (if 0 < pXY (x, y) then pXY (x, y) * (log2 (pY y) - log2 (pXY (x, y))) else 0) := by
    intro y x
    split_ifs with hx
    · apply mul_nonneg (le_of_lt hx)
      unfold log2
      rw [sub_nonneg, div_le_div_iff_of_pos_right hlog2_pos]
      exact Real.log_le_log hx (hpXY_le x y)
    · exact le_rfl
  have hsum_pos : 0 < rvHc P X Y := by
    rw [hdecomp]
    have h1 : (if 0 < pXY (X ω₁, Y ω₁) then
          pXY (X ω₁, Y ω₁) * (log2 (pY (Y ω₁)) - log2 (pXY (X ω₁, Y ω₁))) else 0) ≤
        ∑ x : α, if 0 < pXY (x, Y ω₁) then
          pXY (x, Y ω₁) * (log2 (pY (Y ω₁)) - log2 (pXY (x, Y ω₁))) else 0 :=
      Finset.single_le_sum (fun x _ => hterm_nonneg (Y ω₁) x) (Finset.mem_univ (X ω₁))
    have h2 : (∑ x : α, if 0 < pXY (x, Y ω₁) then
          pXY (x, Y ω₁) * (log2 (pY (Y ω₁)) - log2 (pXY (x, Y ω₁))) else 0) ≤
        ∑ y : β, ∑ x : α, if 0 < pXY (x, y) then
          pXY (x, y) * (log2 (pY y) - log2 (pXY (x, y))) else 0 :=
      Finset.single_le_sum (fun y _ => Finset.sum_nonneg fun x _ => hterm_nonneg y x)
        (Finset.mem_univ (Y ω₁))
    rw [if_pos hp1_pos] at h1
    linarith
  linarith

/-- On a full-support finite probability space, `I(X; Y | Z) = 0` implies conditional
    support-product closure: if `Z ω₁ = Z ω₂`, there exists `ω₃` matching
    `(X ω₁, Y ω₂, Z ω₁)`. -/
private lemma kl_indep_support {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : ProbDist Ω) (hpos : ∀ ω, 0 < P.pmf ω)
    (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) (hI : rvIc P X Y Z = 0) :
    ∀ ω₁ ω₂ : Ω, Z ω₁ = Z ω₂ → ∃ ω₃ : Ω, X ω₃ = X ω₁ ∧ Y ω₃ = Y ω₂ ∧ Z ω₃ = Z ω₁ := by
  classical
  let pXYZ : α × β × γ → ℝ := (P.map (fun ω => (X ω, Y ω, Z ω))).pmf
  let pXZ : α × γ → ℝ := (P.map (fun ω => (X ω, Z ω))).pmf
  let pYZ : β × γ → ℝ := (P.map (fun ω => (Y ω, Z ω))).pmf
  let pZ : γ → ℝ := (P.map Z).pmf
  have hsum_XZ : ∀ x z, ∑ y : β, pXYZ (x, y, z) = pXZ (x, z) := by
    intro x z
    simp only [pXYZ, pXZ, probDist_map_pmf]
    rw [← Finset.sum_biUnion]
    · congr 1; ext ω; simp [and_left_comm, and_comm]
    · intro y₁ _ y₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro ω h1 h2
      have hy1 : Y ω = y₁ := (Prod.mk.inj (Prod.mk.inj (Finset.mem_filter.mp h1).2).2).1
      have hy2 : Y ω = y₂ := (Prod.mk.inj (Prod.mk.inj (Finset.mem_filter.mp h2).2).2).1
      exact hne (hy1.symm.trans hy2)
  have hsum_YZ : ∀ y z, ∑ x : α, pXYZ (x, y, z) = pYZ (y, z) := by
    intro y z
    simp only [pXYZ, pYZ, probDist_map_pmf]
    rw [← Finset.sum_biUnion]
    · congr 1; ext ω; simp
    · intro x₁ _ x₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro ω h1 h2
      have hx1 : X ω = x₁ := (Prod.mk.inj (Finset.mem_filter.mp h1).2).1
      have hx2 : X ω = x₂ := (Prod.mk.inj (Finset.mem_filter.mp h2).2).1
      exact hne (hx1.symm.trans hx2)
  have hsum_Z_of_XZ : ∀ z, ∑ x : α, pXZ (x, z) = pZ z := by
    intro z
    simp only [pXZ, pZ, probDist_map_pmf]
    rw [← Finset.sum_biUnion]
    · congr 1; ext ω; simp
    · intro x₁ _ x₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro ω h1 h2
      have hx1 : X ω = x₁ := (Prod.mk.inj (Finset.mem_filter.mp h1).2).1
      have hx2 : X ω = x₂ := (Prod.mk.inj (Finset.mem_filter.mp h2).2).1
      exact hne (hx1.symm.trans hx2)
  have hsum_Z_of_YZ : ∀ z, ∑ y : β, pYZ (y, z) = pZ z := by
    intro z
    simp only [pYZ, pZ, probDist_map_pmf]
    rw [← Finset.sum_biUnion]
    · congr 1; ext ω; simp
    · intro y₁ _ y₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro ω h1 h2
      have hy1 : Y ω = y₁ := (Prod.mk.inj (Finset.mem_filter.mp h1).2).1
      have hy2 : Y ω = y₂ := (Prod.mk.inj (Finset.mem_filter.mp h2).2).1
      exact hne (hy1.symm.trans hy2)
  have hle_XZ : ∀ x y z, pXYZ (x, y, z) ≤ pXZ (x, z) := fun x y z => by
    rw [← hsum_XZ x z]; exact Finset.single_le_sum (fun y' _ => (P.map _).nonneg (x, y', z)) (Finset.mem_univ y)
  have hle_YZ : ∀ x y z, pXYZ (x, y, z) ≤ pYZ (y, z) := fun x y z => by
    rw [← hsum_YZ y z]; exact Finset.single_le_sum (fun x' _ => (P.map _).nonneg (x', y, z)) (Finset.mem_univ x)
  have hle_Z : ∀ x y z, pXYZ (x, y, z) ≤ pZ z := fun x y z => by
    calc pXYZ (x, y, z) ≤ pXZ (x, z) := hle_XZ x y z
      _ ≤ pZ z := by
        rw [← hsum_Z_of_XZ z]
        exact Finset.single_le_sum (fun x' _ => (P.map _).nonneg (x', z)) (Finset.mem_univ x)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
  -- Rewrite rvIc * log 2 = ∑_{pXYZ > 0} - pXYZ * log ((pXZ * pYZ) / (pXYZ * pZ))
  have hI_eq : rvIc P X Y Z * Real.log 2 =
      ∑ p : α × β × γ,
        if 0 < pXYZ p then
          -(pXYZ p * Real.log ((pXZ (p.1, p.2.2) * pYZ (p.2.1, p.2.2)) / (pXYZ p * pZ p.2.2)))
        else 0 := by
    have hXZ_eq : rvH P (fun ω => (X ω, Z ω)) * Real.log 2 =
        ∑ p : α × β × γ, if 0 < pXYZ p then -(pXYZ p * Real.log (pXZ (p.1, p.2.2))) else 0 := by
      unfold rvH; rw [shannonEntropy_mul_log2]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      change (if 0 < pXZ (x, z) then -(pXZ (x, z) * Real.log (pXZ (x, z))) else 0) = _
      by_cases hxz : 0 < pXZ (x, z)
      · rw [if_pos hxz, ← hsum_XZ x z, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hp : 0 < pXYZ (x, y, z)
        · rw [if_pos hp]
        · have hp0 : pXYZ (x, y, z) = 0 := le_antisymm (not_lt.mp hp) ((P.map _).nonneg _)
          simp [hp, hp0]
      · have hxz0 : pXZ (x, z) = 0 := le_antisymm (not_lt.mp hxz) ((P.map _).nonneg _)
        rw [if_neg hxz]
        symm; refine Finset.sum_eq_zero fun y _ => ?_
        have hp0 : pXYZ (x, y, z) = 0 := le_antisymm (hxz0 ▸ hle_XZ x y z) ((P.map _).nonneg _)
        simp [hp0]
    have hYZ_eq : rvH P (fun ω => (Y ω, Z ω)) * Real.log 2 =
        ∑ p : α × β × γ, if 0 < pXYZ p then -(pXYZ p * Real.log (pYZ (p.2.1, p.2.2))) else 0 := by
      unfold rvH; rw [shannonEntropy_mul_log2]
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      change (if 0 < pYZ (y, z) then -(pYZ (y, z) * Real.log (pYZ (y, z))) else 0) = _
      by_cases hyz : 0 < pYZ (y, z)
      · rw [if_pos hyz, ← hsum_YZ y z, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hp : 0 < pXYZ (x, y, z)
        · rw [if_pos hp]
        · have hp0 : pXYZ (x, y, z) = 0 := le_antisymm (not_lt.mp hp) ((P.map _).nonneg _)
          simp [hp, hp0]
      · have hyz0 : pYZ (y, z) = 0 := le_antisymm (not_lt.mp hyz) ((P.map _).nonneg _)
        rw [if_neg hyz]
        symm; refine Finset.sum_eq_zero fun x _ => ?_
        have hp0 : pXYZ (x, y, z) = 0 := le_antisymm (hyz0 ▸ hle_YZ x y z) ((P.map _).nonneg _)
        simp [hp0]
    have hZ_eq : rvH P Z * Real.log 2 =
        ∑ p : α × β × γ, if 0 < pXYZ p then -(pXYZ p * Real.log (pZ p.2.2)) else 0 := by
      unfold rvH; rw [shannonEntropy_mul_log2]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      conv_rhs => rw [Finset.sum_comm]
      conv_rhs => arg 2; ext y; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      change (if 0 < pZ z then -(pZ z * Real.log (pZ z)) else 0) = _
      by_cases hz : 0 < pZ z
      · rw [if_pos hz, ← hsum_Z_of_XZ z, Finset.sum_mul, ← Finset.sum_neg_distrib]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← hsum_XZ x z, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hp : 0 < pXYZ (x, y, z)
        · rw [if_pos hp]
        · have hp0 : pXYZ (x, y, z) = 0 := le_antisymm (not_lt.mp hp) ((P.map _).nonneg _)
          simp [hp, hp0]
      · have hz0 : pZ z = 0 := le_antisymm (not_lt.mp hz) ((P.map _).nonneg _)
        rw [if_neg hz]
        symm; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun x _ => ?_
        have hp0 : pXYZ (x, y, z) = 0 := le_antisymm (hz0 ▸ hle_Z x y z) ((P.map _).nonneg _)
        simp [hp0]
    have hXYZ_eq : rvH P (fun ω => (X ω, Y ω, Z ω)) * Real.log 2 =
        ∑ p : α × β × γ, if 0 < pXYZ p then -(pXYZ p * Real.log (pXYZ p)) else 0 := by
      unfold rvH; exact shannonEntropy_mul_log2 _
    have hcomb : rvIc P X Y Z * Real.log 2 =
        rvH P (fun ω => (X ω, Z ω)) * Real.log 2 + rvH P (fun ω => (Y ω, Z ω)) * Real.log 2 -
        rvH P (fun ω => (X ω, Y ω, Z ω)) * Real.log 2 - rvH P Z * Real.log 2 := by
      unfold rvIc; ring
    rw [hcomb, hXZ_eq, hYZ_eq, hXYZ_eq, hZ_eq]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : 0 < pXYZ p
    · have hxz : 0 < pXZ (p.1, p.2.2) := lt_of_lt_of_le hp (hle_XZ p.1 p.2.1 p.2.2)
      have hyz : 0 < pYZ (p.2.1, p.2.2) := lt_of_lt_of_le hp (hle_YZ p.1 p.2.1 p.2.2)
      have hz : 0 < pZ p.2.2 := lt_of_lt_of_le hp (hle_Z p.1 p.2.1 p.2.2)
      rw [if_pos hp, if_pos hp, if_pos hp, if_pos hp, if_pos hp]
      rw [Real.log_div (ne_of_gt (mul_pos hxz hyz)) (ne_of_gt (mul_pos hp hz)),
        Real.log_mul (ne_of_gt hxz) (ne_of_gt hyz),
        Real.log_mul (ne_of_gt hp) (ne_of_gt hz)]
      ring
    · simp [hp]
  -- Apply Gibbs' inequality: -p * log(q/p) ≥ p - q on every pXYZ > 0
  have hgibbs : ∑ p : α × β × γ,
      (if 0 < pXYZ p then pXYZ p - pXZ (p.1, p.2.2) * pYZ (p.2.1, p.2.2) / pZ p.2.2 else 0) ≤
      rvIc P X Y Z * Real.log 2 := by
    rw [hI_eq]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hp : 0 < pXYZ p
    · have hxz : 0 < pXZ (p.1, p.2.2) := lt_of_lt_of_le hp (hle_XZ p.1 p.2.1 p.2.2)
      have hyz : 0 < pYZ (p.2.1, p.2.2) := lt_of_lt_of_le hp (hle_YZ p.1 p.2.1 p.2.2)
      have hz : 0 < pZ p.2.2 := lt_of_lt_of_le hp (hle_Z p.1 p.2.1 p.2.2)
      rw [if_pos hp, if_pos hp]
      have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos hxz hyz) (mul_pos hp hz))
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hp)
      have hcancel : pXYZ p * ((pXZ (p.1, p.2.2) * pYZ (p.2.1, p.2.2)) / (pXYZ p * pZ p.2.2) - 1) =
          pXZ (p.1, p.2.2) * pYZ (p.2.1, p.2.2) / pZ p.2.2 - pXYZ p := by
        field_simp [ne_of_gt hp, ne_of_gt hz]
      linarith
    · simp [hp]
  -- Meanwhile ∑_{pXYZ > 0} pXYZ = 1 and ∑_{pZ > 0} pXZ * pYZ / pZ = 1
  have hsum_pXYZ : ∑ p : α × β × γ, (if 0 < pXYZ p then pXYZ p else 0) = 1 := by
    have h1 : ∀ p : α × β × γ, (if 0 < pXYZ p then pXYZ p else 0) = pXYZ p := by
      intro p; split_ifs with hp
      · rfl
      · exact (le_antisymm (not_lt.mp hp) ((P.map _).nonneg p)).symm
    simp_rw [h1]; exact (P.map _).sum_one
  have hsum_indep : ∑ p : α × β × γ,
      (if 0 < pZ p.2.2 then pXZ (p.1, p.2.2) * pYZ (p.2.1, p.2.2) / pZ p.2.2 else 0) = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    have hstep : ∀ z : γ, (∑ y : β, ∑ x : α,
        if 0 < pZ z then pXZ (x, z) * pYZ (y, z) / pZ z else 0) = pZ z := by
      intro z
      by_cases hz : 0 < pZ z
      · simp_rw [if_pos hz, div_eq_mul_inv, ← Finset.sum_mul, hsum_Z_of_XZ z]
        rw [← Finset.mul_sum, hsum_Z_of_YZ z, mul_assoc, mul_inv_cancel₀ (ne_of_gt hz), mul_one]
      · simp_rw [if_neg hz, Finset.sum_const_zero]
        exact (le_antisymm (not_lt.mp hz) ((P.map Z).nonneg z)).symm
    simp_rw [hstep]
    exact (P.map Z).sum_one
  have hmiss : ∑ p : α × β × γ,
      (if ¬ 0 < pXYZ p ∧ 0 < pZ p.2.2 then pXZ (p.1, p.2.2) * pYZ (p.2.1, p.2.2) / pZ p.2.2 else 0) ≤ 0 := by
    have heq : ∑ p : α × β × γ,
        (if ¬ 0 < pXYZ p ∧ 0 < pZ p.2.2 then pXZ (p.1, p.2.2) * pYZ (p.2.1, p.2.2) / pZ p.2.2 else 0) =
        ∑ p : α × β × γ, (if 0 < pXYZ p then pXYZ p - pXZ (p.1, p.2.2) * pYZ (p.2.1, p.2.2) / pZ p.2.2 else 0) := by
      have hdiff : ∑ p : α × β × γ,
          (if 0 < pXYZ p then pXYZ p - pXZ (p.1, p.2.2) * pYZ (p.2.1, p.2.2) / pZ p.2.2 else 0) =
          (∑ p : α × β × γ, if 0 < pXYZ p then pXYZ p else 0) -
          (∑ p : α × β × γ, if 0 < pXYZ p then pXZ (p.1, p.2.2) * pYZ (p.2.1, p.2.2) / pZ p.2.2 else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
      rw [hdiff, hsum_pXYZ, ← hsum_indep, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : 0 < pXYZ p
      · have hz : 0 < pZ p.2.2 := lt_of_lt_of_le hp (hle_Z p.1 p.2.1 p.2.2)
        simp [hp, hz]
      · by_cases hz : 0 < pZ p.2.2 <;> simp [hp, hz]
    rw [heq]; rw [hI, zero_mul] at hgibbs; exact hgibbs
  -- Now prove existence of ω₃!
  intro ω₁ ω₂ hZ
  by_contra hno
  push Not at hno
  let p₀ : α × β × γ := (X ω₁, Y ω₂, Z ω₁)
  have hp0 : pXYZ p₀ = 0 := by
    simp only [pXYZ, probDist_map_pmf]
    refine Finset.sum_eq_zero fun ω hω => ?_
    have heq := (Finset.mem_filter.mp hω).2
    have hx : X ω = X ω₁ := (Prod.mk.inj heq).1
    have hy : Y ω = Y ω₂ := (Prod.mk.inj (Prod.mk.inj heq).2).1
    have hz : Z ω = Z ω₁ := (Prod.mk.inj (Prod.mk.inj heq).2).2
    exact absurd hz (hno ω hx hy)
  have hxz_pos : 0 < pXZ (X ω₁, Z ω₁) :=
    lt_of_lt_of_le (hpos ω₁) (probDist_pmf_le_map P (fun ω => (X ω, Z ω)) ω₁)
  have hyz_pos : 0 < pYZ (Y ω₂, Z ω₁) := by
    rw [hZ]; exact lt_of_lt_of_le (hpos ω₂) (probDist_pmf_le_map P (fun ω => (Y ω, Z ω)) ω₂)
  have hz_pos : 0 < pZ (Z ω₁) :=
    lt_of_lt_of_le (hpos ω₁) (probDist_pmf_le_map P Z ω₁)
  have hterm_pos : 0 < pXZ (p₀.1, p₀.2.2) * pYZ (p₀.2.1, p₀.2.2) / pZ p₀.2.2 :=
    div_pos (mul_pos hxz_pos hyz_pos) hz_pos
  have hsingle := Finset.single_le_sum
    (f := fun p : α × β × γ =>
      if ¬ 0 < pXYZ p ∧ 0 < pZ p.2.2 then pXZ (p.1, p.2.2) * pYZ (p.2.1, p.2.2) / pZ p.2.2 else 0)
    (fun p _ => by
      split_ifs with h
      · exact div_nonneg (mul_nonneg ((P.map _).nonneg _) ((P.map _).nonneg _)) (le_of_lt h.2)
      · exact le_rfl)
    (Finset.mem_univ p₀)
  rw [if_pos ⟨by rw [hp0]; exact lt_irrefl 0, hz_pos⟩] at hsingle
  linarith

namespace IsKeyLinearScheme

variable {U U₀ V T d2 : ℕ} {S : Scheme U U₀ V 1 T}

/-- Extract the algebraic `KeyLinearScheme` from a valid key-linear `Scheme`. -/
noncomputable def toKeyLinearScheme (kl : IsKeyLinearScheme S d2) (hval : S.IsValid)
    (hV : 1 ≤ V) : KeyLinearScheme U U₀ V T S.Fq S.L d2 where
  R := kl.R
  K i := rowSpace (kl.Kmat i)
  N := kl.N
  hN_mem := kl.hN_mem
  M2 := kl.M2
  hM2_mem := kl.hM2_mem
  Y2Type := S.Y2Type
  g2 u i A x := S.g2 u {i.2} A (fun _ => kl.eX2.symm x)
  dec B hB A_u hAu D hDB hD i_u hiu := by
    classical
    let P : AdmissiblePattern U U₀ V 1 :=
      { A_u := fun u => if u ∈ B then A_u u else Finset.univ
        hA := fun u => by
          by_cases hu : u ∈ B
          · rw [if_pos hu]; exact Finset.one_le_card.mpr (hAu u hu)
          · rw [if_neg hu, Finset.card_univ, Fintype.card_fin]; exact hV
        B := B
        hB := hB
        C_u := fun u => if h : u ∈ D then {i_u ⟨u, h⟩} else if u ∈ B then A_u u else Finset.univ
        hC_sub := fun u hu => by
          by_cases hD' : u ∈ D
          · simp only [hD', ↓reduceDIte, hu, ↓reduceIte, Finset.singleton_subset_iff]
            exact hiu ⟨u, hD'⟩
          · simp [hD', hu]
        hC_card := fun u hu => by
          by_cases hD' : u ∈ D
          · simp [hD']
          · simp only [hD', ↓reduceDIte, hu, ↓reduceIte]
            exact Finset.one_le_card.mpr (hAu u hu)
        D := D
        hD_sub := hDB
        hD_card := hD }
    have hPA : P.A_set = Finset.univ.filter (fun i => i.1 ∈ B ∧ i.2 ∈ A_u i.1) := by
      ext i; simp only [AdmissiblePattern.A_set, P, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; rw [if_pos h1] at h2; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [if_pos h1]; exact h2⟩
    have hdet := kl_det_of_rvHc_zero S.dist (kl_dist_pos kl)
      (S.sumSet P.A_set) (fun ω => (S.Y1_B P ω, S.Y2_D P ω)) (hval.dec P)
    -- Map algebraic inputs back into (S.Y1_B P, S.Y2_D P)
    let toObs : (∀ _ : B, Fin S.L → S.Fq) → (∀ _ : D, S.Y2Type) →
        ((∀ _ : P.B, S.Y1Type) × (∀ _ : P.D, S.Y2Type)) :=
      fun y1 y2 => (fun u => kl.eY1.symm (y1 u), y2)
    let decFn : (∀ _ : B, Fin S.L → S.Fq) → (∀ _ : D, S.Y2Type) → (Fin S.L → S.Fq) :=
      fun y1 y2 =>
        if h : ∃ ω : S.Ω, (S.Y1_B P ω, S.Y2_D P ω) = toObs y1 y2 then
          S.sumSet P.A_set (Classical.choose h)
        else 0
    refine ⟨decFn, fun W z => ?_⟩
    let ω₀ : S.Ω := (W, kl.eZSigma.symm z)
    have hobs : (S.Y1_B P ω₀, S.Y2_D P ω₀) =
        toObs
          (fun u l => ∑ v ∈ A_u u.1, (W (u.1, v) l + (kl.N (u.1, v) *ᵥ z) l))
          (fun u => S.g2 u.1 {i_u u} (Finset.univ.filter fun i => i.1 ∈ B ∧ i.2 ∈ A_u i.1)
            (fun _ => kl.eX2.symm (kl.M2 (u.1, i_u u)
              (Finset.univ.filter fun i => i.1 ∈ B ∧ i.2 ∈ A_u i.1) *ᵥ z))) := by
      refine Prod.ext (funext fun u => ?_) (funext fun u => ?_)
      · apply kl.eY1.injective
        rw [Equiv.apply_symm_apply]
        funext l
        change kl.eY1 (S.g1 u.1 (P.A_u u.1) (fun v => S.f1 (u.1, v.1) (W (u.1, v.1)) (S.keyAssign (u.1, v.1) (kl.eZSigma.symm z)))) l = _
        rw [kl.hg1]
        have hAu_eq : P.A_u u.1 = A_u u.1 := if_pos u.2
        simp_rw [kl.hf1, Equiv.apply_symm_apply]
        rw [Finset.sum_coe_sort (P.A_u u.1) (fun v => (W (u.1, v) + kl.N (u.1, v) *ᵥ z) l), hAu_eq]
        rfl
      · change S.g2 u.1 (P.C_u u.1) P.A_set (fun v => S.f2 (u.1, v.1) (W (u.1, v.1))
          (S.keyAssign (u.1, v.1) (kl.eZSigma.symm z)) P.A_set) = _
        have hCu : P.C_u u.1 = {i_u u} := dif_pos u.2
        have hf2_eq : ∀ v : Fin V, S.f2 (u.1, v) (W (u.1, v))
            (S.keyAssign (u.1, v) (kl.eZSigma.symm z)) P.A_set =
            kl.eX2.symm (kl.M2 (u.1, v) P.A_set *ᵥ z) := fun v => by
          apply kl.eX2.injective
          rw [Equiv.apply_symm_apply, kl.hf2, Equiv.apply_symm_apply]
        simp_rw [hf2_eq]
        revert hCu hPA
        generalize P.C_u u.1 = Cu
        generalize P.A_set = Aset
        rintro rfl rfl
        congr 1; funext ⟨v, hv⟩
        have hveq : v = i_u u := Finset.mem_singleton.mp hv
        subst hveq; rfl
    have hex : ∃ ω : S.Ω, (S.Y1_B P ω, S.Y2_D P ω) =
        toObs
          (fun u l => ∑ v ∈ A_u u.1, (W (u.1, v) l + (kl.N (u.1, v) *ᵥ z) l))
          (fun u => S.g2 u.1 {i_u u} (Finset.univ.filter fun i => i.1 ∈ B ∧ i.2 ∈ A_u i.1)
            (fun _ => kl.eX2.symm (kl.M2 (u.1, i_u u)
              (Finset.univ.filter fun i => i.1 ∈ B ∧ i.2 ∈ A_u i.1) *ᵥ z))) := ⟨ω₀, hobs⟩
    dsimp only [decFn]
    rw [dif_pos hex]
    have heq := hdet (Classical.choose hex) ω₀ ((Classical.choose_spec hex).trans hobs.symm)
    rw [heq, hPA]; rfl

/-- Exact Round-1 rate `S.R_X1 = 1` for every key-linear scheme. -/
lemma R_X1_eq_one (kl : IsKeyLinearScheme S d2) : S.R_X1 = 1 := by
  unfold Scheme.R_X1
  rw [Fintype.card_congr kl.eX1, Fintype.card_fun, Fintype.card_fin]
  have hq : (0 : ℝ) < log2 (Fintype.card S.Fq : ℝ) := S.log2_card_Fq_pos
  have hL : (0 : ℝ) < (S.L : ℝ) := Nat.cast_pos.mpr S.hL
  have hcard : log2 ((Fintype.card S.Fq ^ S.L : ℕ) : ℝ) = (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) := by
    unfold log2; push_cast; rw [Real.log_pow, mul_div_assoc]
  rw [hcard, div_self (ne_of_gt (mul_pos hL hq))]

/-- Every user's key subspace dimension is bounded by `S.R_Z * S.L`. -/
lemma finrank_K_le_R_Z (kl : IsKeyLinearScheme S d2) (i : User U V) :
    (Module.finrank S.Fq (rowSpace (kl.Kmat i)) : ℝ) ≤ S.R_Z * (S.L : ℝ) := by
  classical
  let φ : (Fin kl.R → S.Fq) →ₗ[S.Fq] (Fin (kl.kDim i) → S.Fq) := Matrix.mulVecLin (kl.Kmat i)
  let rng := LinearMap.range φ
  let ψ : (Fin kl.R → S.Fq) →ₗ[S.Fq] rng := φ.rangeRestrict
  have hsurj : Function.Surjective ψ := LinearMap.surjective_rangeRestrict φ
  have hH_Z : rvH S.dist (S.Z_rv i) =
      (Module.finrank S.Fq (rowSpace (kl.Kmat i)) : ℝ) * log2 (Fintype.card S.Fq : ℝ) := by
    have hZ_eq : S.Z_rv i = fun ω => (kl.eZ i).symm ((ψ (kl.eZSigma ω.2)).1) := by
      funext ω
      apply (kl.eZ i).injective
      rw [Equiv.apply_symm_apply]
      exact kl.hkeyAssign i ω.2
    have hinj_emb : Function.Injective (fun y : rng => (kl.eZ i).symm y.1) :=
      fun a b h => Subtype.ext ((kl.eZ i).symm.injective h)
    have hH1 : rvH S.dist (S.Z_rv i) = rvH S.dist (fun ω => ψ (kl.eZSigma ω.2)) := by
      rw [hZ_eq]
      exact le_antisymm
        (rvH_comp_le S.dist (fun ω => ψ (kl.eZSigma ω.2)) (fun y => (kl.eZ i).symm y.1))
        (by
          have hleft : ∃ g : S.ZType i → rng, ∀ y : rng, g ((kl.eZ i).symm y.1) = y := by
            refine ⟨fun z => if h : kl.eZ i z ∈ rng then ⟨kl.eZ i z, h⟩ else 0, fun y => ?_⟩
            dsimp only; rw [Equiv.apply_symm_apply, dif_pos y.2]
          obtain ⟨g, hg⟩ := hleft
          have hcomp : (fun ω : S.Ω => ψ (kl.eZSigma ω.2)) = fun ω : S.Ω => g ((kl.eZ i).symm (ψ (kl.eZSigma ω.2)).1) :=
            funext fun ω => (hg _).symm
          calc rvH S.dist (fun ω : S.Ω => ψ (kl.eZSigma ω.2))
              = rvH S.dist (fun ω : S.Ω => g ((kl.eZ i).symm (ψ (kl.eZSigma ω.2)).1)) := by rw [hcomp]
            _ ≤ rvH S.dist (fun ω : S.Ω => (kl.eZ i).symm (ψ (kl.eZSigma ω.2)).1) :=
              rvH_comp_le S.dist _ g)
    have hmap : S.dist.map (fun ω => ψ (kl.eZSigma ω.2)) = ProbDist.uniform (α := rng) := by
      have h1 : S.dist.map (fun ω => ψ (kl.eZSigma ω.2)) =
          (ProbDist.uniform (α := S.ZSigmaType)).map (fun z => ψ (kl.eZSigma z)) := by
        unfold Scheme.dist; rw [kl.hP_Z]
        exact map_prod_snd ProbDist.uniform ProbDist.uniform (fun z => ψ (kl.eZSigma z))
      have h2 : (ProbDist.uniform (α := S.ZSigmaType)).map (fun z => ψ (kl.eZSigma z)) =
          (ProbDist.uniform (α := Fin kl.R → S.Fq)).map ψ := by
        have heq : (ProbDist.uniform (α := S.ZSigmaType)).map kl.eZSigma =
            ProbDist.uniform (α := Fin kl.R → S.Fq) := by
          refine uniform_map_of_const_fiber kl.eZSigma 1 fun y => ?_
          have hfilt : Finset.univ.filter (fun z => kl.eZSigma z = y) = {kl.eZSigma.symm y} := by
            ext z; simp [Equiv.eq_symm_apply]
          rw [hfilt, Finset.card_singleton]
        rw [← heq]
        unfold ProbDist.map; congr 1; funext y
        trans (∑ x : Fin kl.R → S.Fq, ∑ a : S.ZSigmaType,
            if kl.eZSigma a = x ∧ ψ x = y then (ProbDist.uniform (α := S.ZSigmaType)).pmf a else 0)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single (kl.eZSigma a)]
          · by_cases hψ : ψ (kl.eZSigma a) = y <;> simp [hψ]
          · intro x _ hne
            have hne' : ¬ (kl.eZSigma a = x ∧ ψ x = y) := fun h => hne h.1.symm
            rw [if_neg hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        · refine Finset.sum_congr rfl fun x _ => ?_
          by_cases h : ψ x = y
          · rw [if_pos h]
            refine Finset.sum_congr rfl fun a _ => by by_cases ha : kl.eZSigma a = x <;> simp [h, ha]
          · rw [if_neg h]
            refine Finset.sum_eq_zero fun a _ => by simp [h]
      rw [h1, h2]
      haveI : Nonempty (Fin kl.R → S.Fq) := ⟨0⟩
      haveI : Nonempty rng := ⟨0⟩
      refine uniform_map_of_const_fiber ψ (Fintype.card (LinearMap.ker ψ)) fun y => ?_
      obtain ⟨x₀, hx₀⟩ := hsurj y
      refine Finset.card_bij (fun x hx => (⟨x - x₀, by
          rw [LinearMap.mem_ker, map_sub, (Finset.mem_filter.mp hx).2, hx₀, sub_self]⟩ : LinearMap.ker ψ))
        (fun _ _ => Finset.mem_univ _)
        (fun x₁ _ x₂ _ h => sub_left_inj.mp (congrArg Subtype.val h))
        (fun k _ => ⟨x₀ + k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [map_add, hx₀, LinearMap.mem_ker.mp k.2, add_zero]⟩, by ext; simp⟩)
    rw [hH1]; unfold rvH; rw [hmap]
    have hmap_id : (ProbDist.uniform (α := rng)).map id = ProbDist.uniform (α := rng) := by
      cases (ProbDist.uniform (α := rng)) with
      | mk pmf hnn hs =>
        unfold ProbDist.map; congr 1; funext x
        simp only [id_eq, Finset.sum_filter]
        rw [Finset.sum_ite_eq' Finset.univ x]; simp
    have hU : shannonEntropy (ProbDist.uniform (α := rng)) = log2 (Fintype.card rng : ℝ) := by
      simpa [rvH, hmap_id] using (rvH_uniform (α := rng))
    have hcard_rng : Fintype.card rng = Fintype.card S.Fq ^ Module.finrank S.Fq rng :=
      Module.card_eq_pow_finrank (K := S.Fq) (V := rng)
    rw [hU, hcard_rng]
    have hdim_eq : Module.finrank S.Fq rng = Module.finrank S.Fq (rowSpace (kl.Kmat i)) := by
      have h1 : Module.finrank S.Fq rng = (kl.Kmat i).rank := rfl
      have h2 : rowSpace (kl.Kmat i) = LinearMap.range (Matrix.mulVecLin (kl.Kmat i)ᵀ) := by
        apply le_antisymm
        · rw [rowSpace, Submodule.span_le]; rintro _ ⟨r, rfl⟩
          refine ⟨Pi.single r 1, ?_⟩
          funext c; simp [Matrix.mulVec, dotProduct]
        · rintro _ ⟨v, rfl⟩
          have hv : Matrix.mulVecLin (kl.Kmat i)ᵀ v = ∑ r : Fin (kl.kDim i), v r • kl.Kmat i r := by
            funext c; simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
          rw [hv]; exact Submodule.sum_mem _ fun r _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
      rw [h1, h2]
      exact (Matrix.rank_transpose (kl.Kmat i)).symm
    rw [hdim_eq]; unfold log2; push_cast; rw [Real.log_pow, mul_div_assoc]
  have hle := S.rvH_Z_le_R_Z i
  rw [hH_Z] at hle
  have hq : (0 : ℝ) < log2 (Fintype.card S.Fq : ℝ) := S.log2_card_Fq_pos
  nlinarith

/-- Helper: if `z ↦ (fun a => M a *ᵥ z)` is surjective onto `α → Fin L → Fq`, then
    `finrank (⨆ a, rowSpace (M a)) = Fintype.card α * L`. -/
private lemma finrank_iSup_rowSpace_of_surj {Fq α : Type*} [Field Fq] [Fintype α] [DecidableEq α]
    {L R : ℕ} (M : α → Matrix (Fin L) (Fin R) Fq)
    (hsurj : Function.Surjective (fun z : Fin R → Fq => fun a : α => M a *ᵥ z)) :
    Module.finrank Fq (⨆ a : α, rowSpace (M a) : Submodule Fq (Fin R → Fq)) =
      Fintype.card α * L := by
  classical
  have hli : LinearIndependent Fq (fun p : α × Fin L => M p.1 p.2) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    obtain ⟨z, hz⟩ := hsurj (fun a l => if a = p.1 ∧ l = p.2 then 1 else 0)
    have hdot := congrArg (fun v : Fin R → Fq => dotProduct v z) hc
    simp only [zero_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul] at hdot
    have hrow : ∀ q : α × Fin L, dotProduct (M q.1 q.2) z = if q = p then 1 else 0 := by
      intro q
      have h1 : dotProduct (M q.1 q.2) z = (M q.1 *ᵥ z) q.2 := rfl
      have h2 : (M q.1 *ᵥ z) q.2 = if q.1 = p.1 ∧ q.2 = p.2 then 1 else 0 := congrFun (congrFun hz q.1) q.2
      rw [h1, h2]
      by_cases hq : q = p
      · subst hq; simp
      · have hne : ¬ (q.1 = p.1 ∧ q.2 = p.2) := fun ⟨h1, h2⟩ => hq (Prod.ext h1 h2)
        simp [hq, hne]
    simp only [hrow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hdot
    exact hdot
  have hspan : (⨆ a : α, rowSpace (M a) : Submodule Fq (Fin R → Fq)) =
      Submodule.span Fq (Set.range fun p : α × Fin L => M p.1 p.2) := by
    apply le_antisymm
    · refine iSup_le fun a => ?_
      rw [rowSpace, Submodule.span_le]; rintro _ ⟨l, rfl⟩
      exact Submodule.subset_span ⟨(a, l), rfl⟩
    · rw [Submodule.span_le]; rintro _ ⟨⟨a, l⟩, rfl⟩
      exact le_iSup (fun a' : α => rowSpace (M a')) a (Submodule.subset_span ⟨l, rfl⟩)
  rw [hspan, finrank_span_eq_card hli, Fintype.card_prod, Fintype.card_fin]

/-- Helper: if `z ↦ M *ᵥ z` is surjective onto `Fin L → Fq`, then `finrank (rowSpace M) = L`. -/
private lemma finrank_rowSpace_of_surj {Fq : Type*} [Field Fq] {L R : ℕ}
    (M : Matrix (Fin L) (Fin R) Fq)
    (hsurj : Function.Surjective (fun z : Fin R → Fq => M *ᵥ z)) :
    Module.finrank Fq (rowSpace M) = L := by
  have h := finrank_iSup_rowSpace_of_surj (fun _ : Unit => M) (fun y => by
    obtain ⟨z, hz⟩ := hsurj (y ())
    exact ⟨z, funext fun () => hz⟩)
  have hsup : (⨆ _ : Unit, rowSpace M : Submodule Fq (Fin R → Fq)) = rowSpace M := iSup_const
  rw [hsup] at h; simpa using h

/-- **Theorem 8 (Full `Scheme.IsValid` + `IsKeyLinearScheme` converse)**:
    Over ANY finite field `Fq` (including `𝔽₂`), every valid announcement-adaptive key-linear
    scheme `S : Scheme U 2 V 1 0` with `U ≥ 3, V ≥ 2`, `1 ≤ m ≤ (U - 1) * V - 1`,
    blocklength `S.L = 2 * m`, and Round-2 user dimension `d2 = m` (`x = 1/2`) satisfies:
    1. `((V + 2 : ℕ) : ℝ) / 2 ≤ S.R_Z`, and
    2. `max (U : ℝ) ((V : ℝ) + 1 / 2) ≤ S.R_Sigma`. -/
theorem thm_fd_v01_scheme {U V m : ℕ} (hU : 3 ≤ U) (hV : 2 ≤ V)
    (hm1 : 1 ≤ m) (hm_ub : m ≤ (U - 1) * V - 1)
    (S : Scheme U 2 V 1 0) (hval : S.IsValid)
    (kl : IsKeyLinearScheme S m) (hL : S.L = 2 * m) :
    ((V + 2 : ℕ) : ℝ) / 2 ≤ S.R_Z ∧
    max (U : ℝ) ((V : ℝ) + 1 / 2) ≤ S.R_Sigma := by
  classical
  have hadm : Admissible U 2 V 1 0 := ⟨by omega, by omega, by omega, by omega, by omega⟩
  -- Cast S to blocklength 2 * m for KeyLinearScheme
  let eL : Fin S.L ≃ Fin (2 * m) := finCongr hL
  let KLS : KeyLinearScheme U 2 V 0 S.Fq (2 * m) m :=
    { R := kl.R
      K := fun i => rowSpace (kl.Kmat i)
      N := fun i l c => kl.N i (eL.symm l) c
      hN_mem := fun i l => kl.hN_mem i (eL.symm l)
      M2 := kl.M2
      hM2_mem := kl.hM2_mem
      Y2Type := S.Y2Type
      g2 := fun u i A x => S.g2 u {i.2} A (fun _ => kl.eX2.symm x)
      dec := fun B hB A_u hAu D hDB hD i_u hiu => by
        obtain ⟨dec0, hdec0⟩ := (kl.toKeyLinearScheme hval (by omega)).dec B hB A_u hAu D hDB hD i_u hiu
        refine ⟨fun y1 y2 l => dec0 (fun u l' => y1 u (eL l')) y2 (eL.symm l), fun W z => ?_⟩
        funext l
        have hW := congrFun (hdec0 (fun i l' => W i (eL l')) z) (eL.symm l)
        simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply, Matrix.mulVec, dotProduct,
          IsKeyLinearScheme.toKeyLinearScheme] at hW ⊢
        exact hW }
  let i₀ : User U V := (⟨0, by omega⟩, ⟨0, by omega⟩)
  -- Helper: canonical admissible pattern with all users surviving
  let P_all : AdmissiblePattern U 2 V 1 :=
    { A_u := fun _ => Finset.univ
      hA := fun _ => by rw [Finset.card_univ, Fintype.card_fin]; omega
      B := Finset.univ
      hB := by rw [Finset.card_univ, Fintype.card_fin]; omega
      C_u := fun _ => Finset.univ
      hC_sub := fun _ _ => Finset.Subset.refl _
      hC_card := fun _ _ => by rw [Finset.card_univ, Fintype.card_fin]; omega
      D := Finset.univ
      hD_sub := Finset.Subset.refl _
      hD_card := by rw [Finset.card_univ, Fintype.card_fin]; omega }
  -- 1. Relay-i₀.1 local pad full rank 2*m*V via hval.rel_priv
  have hrel_dim : Module.finrank S.Fq
      (⨆ v : Fin V, rowSpace (KLS.N (i₀.1, v)) : Submodule S.Fq (Fin KLS.R → S.Fq)) = 2 * m * V := by
    have hsurj : Function.Surjective (fun z : Fin kl.R → S.Fq => fun v : Fin V => KLS.N (i₀.1, v) *ᵥ z) := by
      intro y
      let W₁ : User U V → Fin S.L → S.Fq := fun i l => if i.1 = i₀.1 then y i.2 (eL l) else 0
      let ω₁ : S.Ω := (W₁, kl.eZSigma.symm 0)
      let ω₂ : S.Ω := (0, kl.eZSigma.symm 0)
      obtain ⟨ω₃, hW₃, hobs₃, _⟩ := kl_indep_support S.dist (kl_dist_pos kl)
        S.W_all (fun ω => (S.X1_cluster i₀.1 ω, S.X2_cluster i₀.1 P_all.A_set ω)) (S.K_T ∅)
        (hval.rel_priv P_all i₀.1 ∅ (by simp)) ω₁ ω₂
        (Prod.ext (funext fun ⟨_, h⟩ => absurd h (Finset.notMem_empty _))
          (funext fun ⟨_, h⟩ => absurd h (Finset.notMem_empty _)))
      refine ⟨-(kl.eZSigma ω₃.2), funext fun v => funext fun l => ?_⟩
      have hX1 := congrArg kl.eX1 (congrFun (Prod.mk.inj hobs₃).1 v)
      have hW_v : ω₃.1 (i₀.1, v) = W₁ (i₀.1, v) := congrFun hW₃ (i₀.1, v)
      change kl.eX1 (S.f1 (i₀.1, v) (ω₃.1 (i₀.1, v)) (S.keyAssign (i₀.1, v) ω₃.2)) =
        kl.eX1 (S.f1 (i₀.1, v) 0 (S.keyAssign (i₀.1, v) (kl.eZSigma.symm 0))) at hX1
      rw [kl.hf1, kl.hf1, Equiv.apply_symm_apply, Matrix.mulVec_zero, add_zero, hW_v] at hX1
      have hl := congrFun hX1 (eL.symm l)
      simp only [W₁, ↓reduceIte, Pi.add_apply, Equiv.apply_symm_apply, Pi.zero_apply] at hl
      change (kl.N (i₀.1, v) *ᵥ (-(kl.eZSigma ω₃.2))) (eL.symm l) = y v l
      rw [Matrix.mulVec_neg, Pi.neg_apply]
      exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact hl)
    have h := finrank_iSup_rowSpace_of_surj (fun v : Fin V => KLS.N (i₀.1, v)) hsurj
    rw [Fintype.card_fin] at h; linarith
  -- 2. Relay-i₀.1 Round-2 privacy via hval.rel_priv
  have hrel_r2 : ∀ j_out : User U V, j_out.1 ≠ i₀.1 →
      rowSpace (KLS.M2 i₀ {i₀, j_out}) ⊓
        (⨆ v : Fin V, rowSpace (KLS.N (i₀.1, v))) = ⊥ := by
    intro j_out hj_ne
    rw [Submodule.eq_bot_iff]
    intro Λ hΛ
    rcases Submodule.mem_inf.mp hΛ with ⟨hΛ_M2, hΛ_N⟩
    have hzero : ∀ z₀ : Fin kl.R → S.Fq, dotProduct Λ z₀ = 0 := by
      intro z₀
      let P : AdmissiblePattern U 2 V 1 :=
        { A_u := fun u => if u = i₀.1 then {i₀.2} else if u = j_out.1 then {j_out.2} else Finset.univ
          hA := fun u => by
            split_ifs
            · simp
            · simp
            · rw [Finset.card_univ, Fintype.card_fin]; omega
          B := {i₀.1, j_out.1}
          hB := by rw [Finset.card_pair (Ne.symm hj_ne)]
          C_u := fun u => if u = i₀.1 then {i₀.2} else if u = j_out.1 then {j_out.2} else Finset.univ
          hC_sub := fun _ _ => Finset.Subset.refl _
          hC_card := fun u _ => by
            split_ifs
            · simp
            · simp
            · rw [Finset.card_univ, Fintype.card_fin]; omega
          D := {i₀.1, j_out.1}
          hD_sub := Finset.Subset.refl _
          hD_card := by rw [Finset.card_pair (Ne.symm hj_ne)] }
      have hPA : P.A_set = {i₀, j_out} := by
        ext i; simp only [AdmissiblePattern.A_set, P, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · rw [if_pos h1, Finset.mem_singleton] at h2; left; exact Prod.ext h1 h2
          · rw [if_neg (h1 ▸ hj_ne), if_pos h1, Finset.mem_singleton] at h2
            right; exact Prod.ext h1 h2
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, by simp⟩
          · exact ⟨Or.inr rfl, by simp [hj_ne]⟩
      let W₁ : User U V → Fin S.L → S.Fq := fun i =>
        if i.1 = i₀.1 then -(kl.N i *ᵥ z₀) else 0
      let ω₁ : S.Ω := (W₁, kl.eZSigma.symm 0)
      let ω₂ : S.Ω := (0, kl.eZSigma.symm 0)
      obtain ⟨ω₃, hW₃, hobs₃, _⟩ := kl_indep_support S.dist (kl_dist_pos kl)
        S.W_all (fun ω => (S.X1_cluster i₀.1 ω, S.X2_cluster i₀.1 P.A_set ω)) (S.K_T ∅)
        (hval.rel_priv P i₀.1 ∅ (by simp)) ω₁ ω₂
        (Prod.ext (funext fun ⟨_, h⟩ => absurd h (Finset.notMem_empty _))
          (funext fun ⟨_, h⟩ => absurd h (Finset.notMem_empty _)))
      let z₃ : Fin kl.R → S.Fq := kl.eZSigma ω₃.2
      -- From X1_cluster: N (i₀.1, v) *ᵥ (z₃ - z₀) = 0 for all v
      have hN_diff : ∀ v : Fin V, KLS.N (i₀.1, v) *ᵥ (z₃ - z₀) = 0 := by
        intro v
        have hX1 := congrArg kl.eX1 (congrFun (Prod.mk.inj hobs₃).1 v)
        have hW_v : ω₃.1 (i₀.1, v) = -(kl.N (i₀.1, v) *ᵥ z₀) := by
          have h1 : ω₃.1 (i₀.1, v) = W₁ (i₀.1, v) := congrFun hW₃ (i₀.1, v)
          rw [h1]; simp [W₁]
        change kl.eX1 (S.f1 (i₀.1, v) (ω₃.1 (i₀.1, v)) (S.keyAssign (i₀.1, v) ω₃.2)) =
          kl.eX1 (S.f1 (i₀.1, v) 0 (S.keyAssign (i₀.1, v) (kl.eZSigma.symm 0))) at hX1
        rw [kl.hf1, kl.hf1, Equiv.apply_symm_apply, Matrix.mulVec_zero, add_zero, hW_v] at hX1
        funext l
        have hl := congrFun hX1 (eL.symm l)
        change (kl.N (i₀.1, v) *ᵥ (z₃ - z₀)) (eL.symm l) = 0
        rw [Matrix.mulVec_sub, Pi.sub_apply]
        simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hl
        exact sub_eq_zero.mpr (eq_of_neg_add_eq_zero hl).symm
      -- From X2_cluster: M2 i₀ {i₀, j_out} *ᵥ z₃ = 0
      have hM2_z3 : kl.M2 i₀ {i₀, j_out} *ᵥ z₃ = 0 := by
        have hi0_mem : i₀.2 ∈ Finset.univ.filter (fun v : Fin V => (i₀.1, v) ∈ P.A_set) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPA ▸ Finset.mem_insert_self _ _⟩
        have hX2 := congrArg kl.eX2 (congrFun (Prod.mk.inj hobs₃).2 ⟨i₀.2, hi0_mem⟩)
        change kl.eX2 (S.f2 i₀ (ω₃.1 i₀) (S.keyAssign i₀ ω₃.2) P.A_set) =
          kl.eX2 (S.f2 i₀ 0 (S.keyAssign i₀ (kl.eZSigma.symm 0)) P.A_set) at hX2
        rw [kl.hf2, kl.hf2, Equiv.apply_symm_apply, Matrix.mulVec_zero, hPA] at hX2
        exact hX2
      have hΛ_z3 : dotProduct Λ z₃ = 0 := by
        refine Submodule.span_induction (p := fun w _ => dotProduct w z₃ = 0)
          (fun w hw => by rcases hw with ⟨r, rfl⟩; exact congrFun hM2_z3 r)
          (zero_dotProduct z₃)
          (fun x y _ _ hx hy => by rw [add_dotProduct, hx, hy, add_zero])
          (fun c x _ hx => by rw [smul_dotProduct, hx, smul_zero])
          hΛ_M2
      have hΛ_diff : dotProduct Λ (z₃ - z₀) = 0 := by
        let kerSub : Submodule S.Fq (Fin kl.R → S.Fq) :=
          { carrier := { w | dotProduct w (z₃ - z₀) = 0 }
            zero_mem' := zero_dotProduct _
            add_mem' := fun ha hb => by change dotProduct (_ + _) _ = 0; rw [add_dotProduct, ha, hb, add_zero]
            smul_mem' := fun c _ ha => by change dotProduct (_ • _) _ = 0; rw [smul_dotProduct, ha, smul_zero] }
        have hle : (⨆ v : Fin V, rowSpace (KLS.N (i₀.1, v)) : Submodule S.Fq (Fin kl.R → S.Fq)) ≤ kerSub := by
          refine iSup_le fun v => ?_
          rw [rowSpace, Submodule.span_le]; rintro _ ⟨l, rfl⟩
          exact congrFun (hN_diff v) l
        exact hle hΛ_N
      rw [dotProduct_sub, hΛ_z3, zero_sub, neg_eq_zero] at hΛ_diff
      exact hΛ_diff
    funext c
    simpa [dotProduct, Pi.single_apply] using hzero (Pi.single c 1)
  -- 3. Round-1 server privacy: every admissible A has full pad rank 2*m
  have hr1_rank : ∀ (A : Finset (User U V)),
      (∃ u₁ u₂ : Fin U, u₁ ≠ u₂ ∧ (∃ v₁, (u₁, v₁) ∈ A) ∧ (∃ v₂, (u₂, v₂) ∈ A)) →
      Module.finrank S.Fq (rowSpace (KLS.N_sum A)) = 2 * m := by
    intro A ⟨u₁, u₂, hu12, ⟨v₁, hv1⟩, ⟨v₂, hv2⟩⟩
    refine finrank_rowSpace_of_surj (KLS.N_sum A) fun y => ?_
    let B : Finset (Fin U) := A.image Prod.fst
    let Au : Fin U → Finset (Fin V) := fun u => Finset.univ.filter fun v => (u, v) ∈ A
    have hAu_ne : ∀ u ∈ B, (Au u).Nonempty := by
      intro u hu; rcases Finset.mem_image.mp hu with ⟨i, hiA, rfl⟩
      exact ⟨i.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiA⟩⟩
    -- Pick a different size-2 relay subset B' and a user i_drop ∈ A with i_drop.1 ∉ B'
    have hex_P' : ∃ (B' : Finset (Fin U)) (i_drop : User U V),
        B'.card = 2 ∧ i_drop ∈ A ∧ i_drop.1 ∉ B' := by
      by_cases hall : B = Finset.univ
      · have hex3 : ∃ u₃ : Fin U, u₃ ≠ u₁ ∧ u₃ ≠ u₂ := by
          have hcard : 1 ≤ ((Finset.univ : Finset (Fin U)) \ {u₁, u₂}).card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
              Finset.card_univ, Fintype.card_fin, Finset.card_pair hu12]; omega
          obtain ⟨u₃, hu₃⟩ := Finset.card_pos.mp hcard
          have hnot := (Finset.mem_sdiff.mp hu₃).2
          exact ⟨u₃, fun h => hnot (Finset.mem_insert.mpr (Or.inl h)),
            fun h => hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))⟩
        obtain ⟨u₃, hu31, hu32⟩ := hex3
        obtain ⟨v₃, hv₃⟩ := hAu_ne u₃ (hall ▸ Finset.mem_univ u₃)
        exact ⟨{u₁, u₂}, (u₃, v₃), Finset.card_pair hu12, (Finset.mem_filter.mp hv₃).2,
          by simp [hu31, hu32]⟩
      · have hex3 : ∃ u₃ : Fin U, u₃ ∉ B := by
          by_contra h; push Not at h; apply hall; ext u; simp [h u]
        obtain ⟨u₃, hu₃⟩ := hex3
        have hu13 : u₁ ≠ u₃ := fun h => hu₃ (h ▸ Finset.mem_image.mpr ⟨(u₁, v₁), hv1, rfl⟩)
        have hu2_not : u₂ ∉ ({u₁, u₃} : Finset (Fin U)) := by
          have hu23 : u₂ ≠ u₃ := fun h => hu₃ (h ▸ Finset.mem_image.mpr ⟨(u₂, v₂), hv2, rfl⟩)
          simp [Ne.symm hu12, hu23]
        exact ⟨{u₁, u₃}, (u₂, v₂), Finset.card_pair hu13, hv2, hu2_not⟩
    obtain ⟨B', i_drop, hB'card, hi_dropA, hi_drop_notB'⟩ := hex_P'
    let P' : AdmissiblePattern U 2 V 1 :=
      { A_u := fun u => if u ∈ B then Au u else Finset.univ
        hA := fun u => by
          by_cases hu : u ∈ B
          · rw [if_pos hu]; exact Finset.one_le_card.mpr (hAu_ne u hu)
          · rw [if_neg hu, Finset.card_univ, Fintype.card_fin]; omega
        B := B'
        hB := by omega
        C_u := fun u => if u ∈ B then Au u else Finset.univ
        hC_sub := fun _ _ => Finset.Subset.refl _
        hC_card := fun u _ => by
          by_cases hu : u ∈ B
          · rw [if_pos hu]; exact Finset.one_le_card.mpr (hAu_ne u hu)
          · rw [if_neg hu, Finset.card_univ, Fintype.card_fin]; omega
        D := B'
        hD_sub := Finset.Subset.refl _
        hD_card := by omega }
    let W₁ : User U V → Fin S.L → S.Fq := fun i l => if i = i_drop then y (eL l) else 0
    let ω₁ : S.Ω := (W₁, kl.eZSigma.symm 0)
    let ω₂ : S.Ω := (0, kl.eZSigma.symm 0)
    have hsum_eq : S.sumSet P'.A_set ω₁ = S.sumSet P'.A_set ω₂ := by
      funext l
      change ∑ i ∈ P'.A_set, W₁ i l = ∑ i ∈ P'.A_set, (0 : S.Fq)
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ i_drop := fun h => hi_drop_notB' (h ▸ (Finset.mem_filter.mp hi).2.1)
      simp [W₁, hne]
    obtain ⟨ω₃, hW₃, hobs₃, _⟩ := kl_indep_support S.dist (kl_dist_pos kl)
      S.W_all (fun ω => (S.Y1_all P' ω, S.Y2_B P' ω))
      (fun ω => (S.sumSet P'.A_set ω, S.K_T ∅ ω))
      (hval.srv_priv P' ∅ (by simp)) ω₁ ω₂
      (Prod.ext hsum_eq (Prod.ext (funext fun ⟨_, h⟩ => absurd h (Finset.notMem_empty _))
        (funext fun ⟨_, h⟩ => absurd h (Finset.notMem_empty _))))
    refine ⟨-(kl.eZSigma ω₃.2), funext fun l => ?_⟩
    -- Sum Y1_all P' ω₃ over u ∈ B: equals y l + (N_sum A *ᵥ z₃) l = 0!
    have hY1_u : ∀ u ∈ B, ∑ v ∈ Au u, (W₁ (u, v) (eL.symm l) + (kl.N (u, v) *ᵥ kl.eZSigma ω₃.2) (eL.symm l)) = 0 := by
      intro u hu
      have hY := congrArg kl.eY1 (congrFun (Prod.mk.inj hobs₃).1 u)
      have hl' := congrFun hY (eL.symm l)
      change kl.eY1 (S.g1 u (P'.A_u u) (fun v => S.f1 (u, v.1) (ω₃.1 (u, v.1)) (S.keyAssign (u, v.1) ω₃.2))) (eL.symm l) =
        kl.eY1 (S.g1 u (P'.A_u u) (fun v => S.f1 (u, v.1) 0 (S.keyAssign (u, v.1) (kl.eZSigma.symm 0)))) (eL.symm l) at hl'
      rw [kl.hg1, kl.hg1] at hl'
      simp_rw [kl.hf1, Equiv.apply_symm_apply, Matrix.mulVec_zero, add_zero, Pi.zero_apply,
        Finset.sum_const_zero] at hl'
      have hW_eq : ∀ v : P'.A_u u, ω₃.1 (u, v.1) = W₁ (u, v.1) := fun v => congrFun hW₃ (u, v.1)
      simp_rw [hW_eq] at hl'
      rw [Finset.sum_coe_sort (P'.A_u u) (fun v => (W₁ (u, v) + kl.N (u, v) *ᵥ kl.eZSigma ω₃.2) (eL.symm l))] at hl'
      simpa only [P', if_pos hu, Pi.add_apply] using hl'
    have htot : ∑ i ∈ A, (W₁ i (eL.symm l) + (kl.N i *ᵥ kl.eZSigma ω₃.2) (eL.symm l)) = 0 := by
      have hpart : ∑ u ∈ B, ∑ v ∈ Au u, (W₁ (u, v) (eL.symm l) + (kl.N (u, v) *ᵥ kl.eZSigma ω₃.2) (eL.symm l)) = 0 :=
        Finset.sum_eq_zero hY1_u
      rw [← hpart]
      symm
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => (p.1, p.2))
        (fun p hp => (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2)
        (fun p₁ _ p₂ _ h => Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2))
        (fun i hi => ⟨⟨i.1, i.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨i, hi, rfl⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [Finset.sum_add_distrib] at htot
    have hWsum : ∑ i ∈ A, W₁ i (eL.symm l) = y l := by
      rw [Finset.sum_eq_single i_drop]
      · simp [W₁]
      · intro i _ hne; simp [W₁, hne]
      · intro h; exact absurd hi_dropA h
    have hNsum : ∑ i ∈ A, (kl.N i *ᵥ kl.eZSigma ω₃.2) (eL.symm l) =
        (KLS.N_sum A *ᵥ kl.eZSigma ω₃.2) l := by
      rw [KeyLinearScheme.N_sum, Matrix.sum_mulVec, Finset.sum_apply]; rfl
    rw [hWsum, hNsum] at htot
    change (KLS.N_sum A *ᵥ (-(kl.eZSigma ω₃.2))) l = y l
    rw [Matrix.mulVec_neg, Pi.neg_apply]
    exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact htot)
  -- Apply Theorem 8 algebraic converse + finrank_K_le_R_Z + Theorem 2 Part 2!
  have hdim := KeyLinearScheme.thm_fd_v01_converse hU hV hm1 hm_ub KLS i₀ hrel_dim hrel_r2 hr1_rank
  have hRZ_le := kl.finrank_K_le_R_Z i₀
  have hRZ : ((V + 2 : ℕ) : ℝ) / 2 ≤ S.R_Z := by
    have hdimR : ((V + 2 : ℕ) : ℝ) * (m : ℝ) ≤ (Module.finrank S.Fq (rowSpace (kl.Kmat i₀)) : ℝ) := by
      exact_mod_cast hdim
    have hLR : (S.L : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hL
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hLR] at hRZ_le
    nlinarith
  have hRS : max (U : ℝ) ((V : ℝ) + 1 / 2) ≤ S.R_Sigma := by
    have hmem : S.rateTuple ∈ R_star U 2 V 1 0 :=
      subset_closure ⟨S.rateTuple, ⟨S, hval, rfl⟩, fun _ => le_rfl⟩
    have h2 := (thm_cluster_mi_part2 hadm S.rateTuple hmem kl.R_X1_eq_one).2
    have hk : kParam 2 1 0 = 2 := by unfold kParam; norm_num
    simp only [Scheme.rateTuple, hk, Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero, ↓reduceIte,
      max_le_iff] at h2
    exact max_le h2.1.1 h2.1.2
  exact ⟨hRZ, hRS⟩

/-- **Theorem 7 (Full `Scheme.IsValid` + `IsKeyLinearScheme` converse)**:
    Over ANY finite field `Fq` (arbitrary characteristic), every valid announcement-adaptive
    key-linear scheme `S : Scheme U U₀ V 1 1` with `3 ≤ U₀ < U`, `2 ≤ V`, blocklength
    `S.L = U₀ - 1`, and Round-2 user dimension `d2 = 1` (`x = 1 / (U₀ - 1)`) satisfies:
    1. `1 + ((U + 1 : ℕ) : ℝ) / ((U₀ - 1 : ℕ) : ℝ) ≤ S.R_Z`, and
    2. `max (U : ℝ) ((V : ℝ) + 1 / ((U₀ - 1 : ℕ) : ℝ)) + (1 + ((U + 1 : ℕ) : ℝ) / ((U₀ - 1 : ℕ) : ℝ)) ≤ S.R_Sigma`. -/
theorem thm_linear_t1_scheme {U U₀ V : ℕ} (hU0 : 3 ≤ U₀) (hUU0 : U₀ < U) (hV : 2 ≤ V)
    (S : Scheme U U₀ V 1 1) (hval : S.IsValid)
    (kl : IsKeyLinearScheme S 1) (hL : S.L = U₀ - 1) :
    1 + ((U + 1 : ℕ) : ℝ) / ((U₀ - 1 : ℕ) : ℝ) ≤ S.R_Z ∧
    max (U : ℝ) ((V : ℝ) + 1 / ((U₀ - 1 : ℕ) : ℝ)) +
      (1 + ((U + 1 : ℕ) : ℝ) / ((U₀ - 1 : ℕ) : ℝ)) ≤ S.R_Sigma := by
  classical
  have hadm : Admissible U U₀ V 1 1 := ⟨by omega, hUU0, by omega, by omega, by omega⟩
  let eL : Fin S.L ≃ Fin (U₀ - 1) := finCongr hL
  let KLS : KeyLinearScheme U U₀ V 1 S.Fq (U₀ - 1) 1 :=
    { R := kl.R
      K := fun i => rowSpace (kl.Kmat i)
      N := fun i l c => kl.N i (eL.symm l) c
      hN_mem := fun i l => kl.hN_mem i (eL.symm l)
      M2 := kl.M2
      hM2_mem := kl.hM2_mem
      Y2Type := S.Y2Type
      g2 := fun u i A x => S.g2 u {i.2} A (fun _ => kl.eX2.symm x)
      dec := fun B hB A_u hAu D hDB hD i_u hiu => by
        obtain ⟨dec0, hdec0⟩ := (kl.toKeyLinearScheme hval (by omega)).dec B hB A_u hAu D hDB hD i_u hiu
        refine ⟨fun y1 y2 l => dec0 (fun u l' => y1 u (eL l')) y2 (eL.symm l), fun W z => ?_⟩
        funext l
        have hW := congrFun (hdec0 (fun i l' => W i (eL l')) z) (eL.symm l)
        simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply, Matrix.mulVec, dotProduct,
          IsKeyLinearScheme.toKeyLinearScheme] at hW ⊢
        exact hW }
  -- Helper: given (B, A_u) and an optional colluder i_c (with i_c.1 ∈ B or not), pick B' ≠ B and u_drop ∈ B \ B'
  -- with u_drop ≠ u_keep!
  have hex_drop : ∀ (B : Finset (Fin U)) (_ : U₀ ≤ B.card) (u_keep : Fin U),
      ∃ (B' : Finset (Fin U)) (u_drop : Fin U),
        U₀ ≤ B'.card ∧ u_drop ∈ B ∧ u_drop ∉ B' ∧ u_drop ≠ u_keep := by
    intro B hB u_keep
    have hBe_ne : (B.erase u_keep).Nonempty := Finset.card_pos.mp
      (by have := Finset.card_erase_le (s := B) (a := u_keep); by_cases h : u_keep ∈ B
          · rw [Finset.card_erase_of_mem h]; omega
          · rw [Finset.erase_eq_of_notMem h]; omega)
    obtain ⟨u_drop, hu_drop⟩ := hBe_ne
    have hu_drop_ne : u_drop ≠ u_keep := (Finset.mem_erase.mp hu_drop).1
    have hu_drop_B : u_drop ∈ B := (Finset.mem_erase.mp hu_drop).2
    by_cases hall : B = Finset.univ
    · refine ⟨B.erase u_drop, u_drop, ?_, hu_drop_B, Finset.notMem_erase _ _, hu_drop_ne⟩
      rw [Finset.card_erase_of_mem hu_drop_B, hall, Finset.card_univ, Fintype.card_fin]; omega
    · have hex_out : ∃ u_out : Fin U, u_out ∉ B := by
        by_contra h; push Not at h; apply hall; ext u; simp [h u]
      obtain ⟨u_out, hu_out⟩ := hex_out
      have hu_out_er : u_out ∉ B.erase u_drop := fun h => hu_out (Finset.erase_subset _ _ h)
      refine ⟨insert u_out (B.erase u_drop), u_drop, ?_, hu_drop_B, ?_, hu_drop_ne⟩
      · rw [Finset.card_insert_of_notMem hu_out_er, Finset.card_erase_of_mem hu_drop_B]; omega
      · intro h; rcases Finset.mem_insert.mp h with h1 | h1
        · exact hu_out (h1 ▸ hu_drop_B)
        · exact (Finset.mem_erase.mp h1).1 rfl
  -- 1. hrank: every admissible A has full pad rank U₀ - 1
  have hrank : ∀ (B : Finset (Fin U)) (_ : U₀ ≤ B.card)
      (A_u : Fin U → Finset (Fin V)) (_ : ∀ u ∈ B, (A_u u).Nonempty),
      Module.finrank S.Fq
        (rowSpace (KLS.N_sum (Finset.univ.filter fun i => i.1 ∈ B ∧ i.2 ∈ A_u i.1))) = U₀ - 1 := by
    intro B hB A_u hAu
    refine finrank_rowSpace_of_surj _ fun y => ?_
    obtain ⟨B', u_drop, hB', hu_drop_B, hu_drop_notB', _⟩ := hex_drop B hB ⟨0, by omega⟩
    obtain ⟨v_drop, hv_drop⟩ := hAu u_drop hu_drop_B
    let P' : AdmissiblePattern U U₀ V 1 :=
      { A_u := fun u => if u ∈ B then A_u u else Finset.univ
        hA := fun u => by
          by_cases hu : u ∈ B
          · rw [if_pos hu]; exact Finset.one_le_card.mpr (hAu u hu)
          · rw [if_neg hu, Finset.card_univ, Fintype.card_fin]; omega
        B := B', hB := hB'
        C_u := fun u => if u ∈ B then A_u u else Finset.univ
        hC_sub := fun _ _ => Finset.Subset.refl _
        hC_card := fun u _ => by
          by_cases hu : u ∈ B
          · rw [if_pos hu]; exact Finset.one_le_card.mpr (hAu u hu)
          · rw [if_neg hu, Finset.card_univ, Fintype.card_fin]; omega
        D := B', hD_sub := Finset.Subset.refl _, hD_card := hB' }
    let i_drop : User U V := (u_drop, v_drop)
    let W₁ : User U V → Fin S.L → S.Fq := fun i l => if i = i_drop then y (eL l) else 0
    let ω₁ : S.Ω := (W₁, kl.eZSigma.symm 0)
    let ω₂ : S.Ω := (0, kl.eZSigma.symm 0)
    have hsum_eq : S.sumSet P'.A_set ω₁ = S.sumSet P'.A_set ω₂ := by
      funext l
      change ∑ i ∈ P'.A_set, W₁ i l = ∑ i ∈ P'.A_set, (0 : S.Fq)
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ i_drop := fun h => hu_drop_notB' (by rw [← (Prod.mk.inj h).1]; exact (Finset.mem_filter.mp hi).2.1)
      simp [W₁, hne]
    obtain ⟨ω₃, hW₃, hobs₃, _⟩ := kl_indep_support S.dist (kl_dist_pos kl)
      S.W_all (fun ω => (S.Y1_all P' ω, S.Y2_B P' ω))
      (fun ω => (S.sumSet P'.A_set ω, S.K_T ∅ ω))
      (hval.srv_priv P' ∅ (by simp)) ω₁ ω₂
      (Prod.ext hsum_eq (Prod.ext (funext fun ⟨_, h⟩ => absurd h (Finset.notMem_empty _))
        (funext fun ⟨_, h⟩ => absurd h (Finset.notMem_empty _))))
    refine ⟨-(kl.eZSigma ω₃.2), funext fun l => ?_⟩
    let A := Finset.univ.filter fun i : User U V => i.1 ∈ B ∧ i.2 ∈ A_u i.1
    have hY1_u : ∀ u ∈ B, ∑ v ∈ A_u u, (W₁ (u, v) (eL.symm l) + (kl.N (u, v) *ᵥ kl.eZSigma ω₃.2) (eL.symm l)) = 0 := by
      intro u hu
      have hY := congrArg kl.eY1 (congrFun (Prod.mk.inj hobs₃).1 u)
      have hl' := congrFun hY (eL.symm l)
      change kl.eY1 (S.g1 u (P'.A_u u) (fun v => S.f1 (u, v.1) (ω₃.1 (u, v.1)) (S.keyAssign (u, v.1) ω₃.2))) (eL.symm l) =
        kl.eY1 (S.g1 u (P'.A_u u) (fun v => S.f1 (u, v.1) 0 (S.keyAssign (u, v.1) (kl.eZSigma.symm 0)))) (eL.symm l) at hl'
      rw [kl.hg1, kl.hg1] at hl'
      simp_rw [kl.hf1, Equiv.apply_symm_apply, Matrix.mulVec_zero, add_zero, Pi.zero_apply,
        Finset.sum_const_zero] at hl'
      have hW_eq : ∀ v : P'.A_u u, ω₃.1 (u, v.1) = W₁ (u, v.1) := fun v => congrFun hW₃ (u, v.1)
      simp_rw [hW_eq] at hl'
      rw [Finset.sum_coe_sort (P'.A_u u) (fun v => (W₁ (u, v) + kl.N (u, v) *ᵥ kl.eZSigma ω₃.2) (eL.symm l))] at hl'
      simpa only [P', if_pos hu, Pi.add_apply] using hl'
    have htot : ∑ i ∈ A, (W₁ i (eL.symm l) + (kl.N i *ᵥ kl.eZSigma ω₃.2) (eL.symm l)) = 0 := by
      have hpart : ∑ u ∈ B, ∑ v ∈ A_u u, (W₁ (u, v) (eL.symm l) + (kl.N (u, v) *ᵥ kl.eZSigma ω₃.2) (eL.symm l)) = 0 :=
        Finset.sum_eq_zero hY1_u
      rw [← hpart]; symm; rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => (p.1, p.2))
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sigma.mp hp⟩)
        (fun p₁ _ p₂ _ h => Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2))
        (fun i hi => ⟨⟨i.1, i.2⟩, Finset.mem_sigma.mpr (Finset.mem_filter.mp hi).2, rfl⟩)
        (fun _ _ => rfl)
    rw [Finset.sum_add_distrib] at htot
    have hi_dropA : i_drop ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_drop_B, hv_drop⟩
    have hWsum : ∑ i ∈ A, W₁ i (eL.symm l) = y l := by
      rw [Finset.sum_eq_single i_drop]
      · simp [W₁]
      · intro i _ hne; simp [W₁, hne]
      · intro h; exact absurd hi_dropA h
    have hNsum : ∑ i ∈ A, (kl.N i *ᵥ kl.eZSigma ω₃.2) (eL.symm l) =
        (KLS.N_sum A *ᵥ kl.eZSigma ω₃.2) l := by
      rw [KeyLinearScheme.N_sum, Matrix.sum_mulVec, Finset.sum_apply]; rfl
    rw [hWsum, hNsum] at htot
    change (KLS.N_sum A *ᵥ (-(kl.eZSigma ω₃.2))) l = y l
    rw [Matrix.mulVec_neg, Pi.neg_apply]
    exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact htot)
  -- 2. hno_leak: no active user's nonzero Round-2 scalar row lies in row(N_A)
  have hno_leak : ∀ (B : Finset (Fin U)) (_ : U₀ ≤ B.card)
      (A_u : Fin U → Finset (Fin V)) (_ : ∀ u ∈ B, (A_u u).Nonempty)
      (u : B) (v : Fin V) (_ : v ∈ A_u u.1),
      let A := Finset.univ.filter fun i => i.1 ∈ B ∧ i.2 ∈ A_u i.1
      KLS.M2 (u.1, v) A 0 ∈ rowSpace (KLS.N_sum A) → KLS.M2 (u.1, v) A 0 = 0 := by
    intro B hB A_u hAu u v hv A hmem
    -- Write M2 (u.1, v) A 0 = ∑ l, c l • N_sum A l
    have hcomb : ∃ c : Fin (U₀ - 1) → S.Fq,
        KLS.M2 (u.1, v) A 0 = ∑ l : Fin (U₀ - 1), c l • KLS.N_sum A l := by
      rw [rowSpace, Submodule.mem_span_range_iff_exists_fun (R := S.Fq) (v := fun l => KLS.N_sum A l)] at hmem
      obtain ⟨c, hc⟩ := hmem
      exact ⟨c, hc.symm⟩
    obtain ⟨c, hc⟩ := hcomb
    suffices hc0 : ∀ l : Fin (U₀ - 1), c l = 0 by
      rw [hc]; simp [hc0]
    intro l₀
    obtain ⟨B', u_drop, hB', hu_drop_B, hu_drop_notB', hu_drop_ne⟩ := hex_drop B hB u.1
    obtain ⟨v_drop, hv_drop⟩ := hAu u_drop hu_drop_B
    let P' : AdmissiblePattern U U₀ V 1 :=
      { A_u := fun w => if w ∈ B then A_u w else Finset.univ
        hA := fun w => by
          by_cases hw : w ∈ B
          · rw [if_pos hw]; exact Finset.one_le_card.mpr (hAu w hw)
          · rw [if_neg hw, Finset.card_univ, Fintype.card_fin]; omega
        B := B', hB := hB'
        C_u := fun w => if w ∈ B then A_u w else Finset.univ
        hC_sub := fun _ _ => Finset.Subset.refl _
        hC_card := fun w _ => by
          by_cases hw : w ∈ B
          · rw [if_pos hw]; exact Finset.one_le_card.mpr (hAu w hw)
          · rw [if_neg hw, Finset.card_univ, Fintype.card_fin]; omega
        D := B', hD_sub := Finset.Subset.refl _, hD_card := hB' }
    let i_drop : User U V := (u_drop, v_drop)
    let i_coll : User U V := (u.1, v)
    have hi_ne : i_coll ≠ i_drop := fun h => hu_drop_ne (congrArg Prod.fst h).symm
    let y : Fin (U₀ - 1) → S.Fq := Pi.single l₀ 1
    let W₁ : User U V → Fin S.L → S.Fq := fun i l => if i = i_drop then y (eL l) else 0
    let ω₁ : S.Ω := (W₁, kl.eZSigma.symm 0)
    let ω₂ : S.Ω := (0, kl.eZSigma.symm 0)
    have hsum_eq : S.sumSet P'.A_set ω₁ = S.sumSet P'.A_set ω₂ := by
      funext l
      change ∑ i ∈ P'.A_set, W₁ i l = ∑ i ∈ P'.A_set, (0 : S.Fq)
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne : i ≠ i_drop := fun h => hu_drop_notB' (by rw [← (Prod.mk.inj h).1]; exact (Finset.mem_filter.mp hi).2.1)
      simp [W₁, hne]
    have hKT_eq : S.K_T {i_coll} ω₁ = S.K_T {i_coll} ω₂ := by
      refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) (funext fun ⟨i, hi⟩ => rfl)
      have hieq : i = i_coll := Finset.mem_singleton.mp hi
      subst hieq; funext l; change W₁ i_coll l = 0; simp [W₁, hi_ne]
    obtain ⟨ω₃, hW₃, hobs₃, hcond₃⟩ := kl_indep_support S.dist (kl_dist_pos kl)
      S.W_all (fun ω => (S.Y1_all P' ω, S.Y2_B P' ω))
      (fun ω => (S.sumSet P'.A_set ω, S.K_T {i_coll} ω))
      (hval.srv_priv P' {i_coll} (by simp)) ω₁ ω₂ (Prod.ext hsum_eq hKT_eq)
    let z₃ : Fin kl.R → S.Fq := kl.eZSigma ω₃.2
    -- From K_T {i_coll}: Kmat i_coll *ᵥ z₃ = 0, hence dotProduct (M2 i_coll A 0) z₃ = 0
    have hK_z3 : kl.Kmat i_coll *ᵥ z₃ = 0 := by
      have hZ := congrArg (kl.eZ i_coll) (congrFun (Prod.mk.inj (Prod.mk.inj hcond₃).2).2
        ⟨i_coll, Finset.mem_singleton_self _⟩)
      change kl.eZ i_coll (S.keyAssign i_coll ω₃.2) =
        kl.eZ i_coll (S.keyAssign i_coll (kl.eZSigma.symm 0)) at hZ
      rw [kl.hkeyAssign, kl.hkeyAssign, Equiv.apply_symm_apply, Matrix.mulVec_zero] at hZ
      exact hZ
    have hM2_z3 : dotProduct (KLS.M2 i_coll A 0) z₃ = 0 := by
      refine Submodule.span_induction (p := fun w _ => dotProduct w z₃ = 0)
        (fun w hw => by rcases hw with ⟨r, rfl⟩; exact congrFun hK_z3 r)
        (zero_dotProduct z₃)
        (fun a b _ _ ha hb => by rw [add_dotProduct, ha, hb, add_zero])
        (fun s a _ ha => by rw [smul_dotProduct, ha, smul_zero])
        (kl.hM2_mem i_coll A 0)
    -- From Y1_all P': N_sum A *ᵥ z₃ = -y
    have hNA_z3 : KLS.N_sum A *ᵥ z₃ = -y := by
      funext l
      have hY1_u : ∀ w ∈ B, ∑ v' ∈ A_u w, (W₁ (w, v') (eL.symm l) + (kl.N (w, v') *ᵥ z₃) (eL.symm l)) = 0 := by
        intro w hw
        have hY := congrArg kl.eY1 (congrFun (Prod.mk.inj hobs₃).1 w)
        have hl' := congrFun hY (eL.symm l)
        change kl.eY1 (S.g1 w (P'.A_u w) (fun v' => S.f1 (w, v'.1) (ω₃.1 (w, v'.1)) (S.keyAssign (w, v'.1) ω₃.2))) (eL.symm l) =
          kl.eY1 (S.g1 w (P'.A_u w) (fun v' => S.f1 (w, v'.1) 0 (S.keyAssign (w, v'.1) (kl.eZSigma.symm 0)))) (eL.symm l) at hl'
        rw [kl.hg1, kl.hg1] at hl'
        simp_rw [kl.hf1, Equiv.apply_symm_apply, Matrix.mulVec_zero, add_zero, Pi.zero_apply,
          Finset.sum_const_zero] at hl'
        have hW_eq : ∀ v' : P'.A_u w, ω₃.1 (w, v'.1) = W₁ (w, v'.1) := fun v' => congrFun hW₃ (w, v'.1)
        simp_rw [hW_eq] at hl'
        rw [Finset.sum_coe_sort (P'.A_u w) (fun v' => (W₁ (w, v') + kl.N (w, v') *ᵥ z₃) (eL.symm l))] at hl'
        simpa only [P', if_pos hw, Pi.add_apply] using hl'
      have htot : ∑ i ∈ A, (W₁ i (eL.symm l) + (kl.N i *ᵥ z₃) (eL.symm l)) = 0 := by
        have hpart : ∑ w ∈ B, ∑ v' ∈ A_u w, (W₁ (w, v') (eL.symm l) + (kl.N (w, v') *ᵥ z₃) (eL.symm l)) = 0 :=
          Finset.sum_eq_zero hY1_u
        rw [← hpart]; symm; rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => (p.1, p.2))
          (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sigma.mp hp⟩)
          (fun p₁ _ p₂ _ h => Sigma.ext (Prod.mk.inj h).1 (heq_of_eq (Prod.mk.inj h).2))
          (fun i hi => ⟨⟨i.1, i.2⟩, Finset.mem_sigma.mpr (Finset.mem_filter.mp hi).2, rfl⟩)
          (fun _ _ => rfl)
      rw [Finset.sum_add_distrib] at htot
      have hi_dropA : i_drop ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu_drop_B, hv_drop⟩
      have hWsum : ∑ i ∈ A, W₁ i (eL.symm l) = y l := by
        rw [Finset.sum_eq_single i_drop]
        · simp [W₁]
        · intro i _ hne; simp [W₁, hne]
        · intro h; exact absurd hi_dropA h
      have hNsum : ∑ i ∈ A, (kl.N i *ᵥ z₃) (eL.symm l) = (KLS.N_sum A *ᵥ z₃) l := by
        rw [KeyLinearScheme.N_sum, Matrix.sum_mulVec, Finset.sum_apply]; rfl
      rw [hWsum, hNsum] at htot
      exact eq_neg_of_add_eq_zero_right htot
    rw [hc, sum_dotProduct] at hM2_z3
    simp_rw [smul_dotProduct, smul_eq_mul] at hM2_z3
    have hdot_NA : ∀ l, dotProduct (KLS.N_sum A l) z₃ = -(y l) := fun l => congrFun hNA_z3 l
    simp only [hdot_NA, y, Pi.single_apply, mul_neg, mul_ite, mul_one, mul_zero, neg_ite, neg_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_eq_zero] at hM2_z3
    exact hM2_z3
  -- 3. hpads_li: the (U + 1) user pads have linearly independent rows
  have hpads_li : ∀ (u_sel : Fin U → Fin V) (u₂ : Fin U) (v₂' : Fin V),
      v₂' ≠ u_sel u₂ →
      let padUsers : Finset (User U V) := insert (u₂, v₂') (Finset.univ.image fun u => (u, u_sel u))
      LinearIndependent S.Fq (fun p : padUsers × Fin (U₀ - 1) => KLS.N p.1.1 p.2) := by
    intro u_sel u₂ v₂' hv₂' padUsers
    let j₂ : User U V := (u₂, v₂')
    -- Step A: for any u* : Fin U and any w : Fin (U₀ - 1) → Fq, ∃ z with N j₂ *ᵥ z = 0
    -- and N (u, u_sel u) *ᵥ z = if u = u* then w else 0
    have hbasis_u : ∀ (u_star : Fin U) (w : Fin (U₀ - 1) → S.Fq),
        ∃ z : Fin kl.R → S.Fq, KLS.N j₂ *ᵥ z = 0 ∧
          ∀ u : Fin U, KLS.N (u, u_sel u) *ᵥ z = if u = u_star then w else 0 := by
      intro u_star w
      have hcard_er : U₀ ≤ (Finset.univ.erase u_star : Finset (Fin U)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hcard_er
      have hu_notB : u_star ∉ B := fun h => (Finset.mem_erase.mp (hB_sub h)).1 rfl
      let P : AdmissiblePattern U U₀ V 1 :=
        { A_u := fun u => {u_sel u}, hA := fun _ => by simp
          B := B, hB := by omega
          C_u := fun u => {u_sel u}, hC_sub := fun _ _ => Finset.Subset.refl _, hC_card := fun _ _ => by simp
          D := B, hD_sub := Finset.Subset.refl _, hD_card := by omega }
      let W₁ : User U V → Fin S.L → S.Fq := fun i l =>
        if i = (u_star, u_sel u_star) then w (eL l) else 0
      let ω₁ : S.Ω := (W₁, kl.eZSigma.symm 0)
      let ω₂ : S.Ω := (0, kl.eZSigma.symm 0)
      have hsum_eq : S.sumSet P.A_set ω₁ = S.sumSet P.A_set ω₂ := by
        funext l
        change ∑ i ∈ P.A_set, W₁ i l = ∑ i ∈ P.A_set, (0 : S.Fq)
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ (u_star, u_sel u_star) := fun h =>
          hu_notB (by rw [← (Prod.mk.inj h).1]; exact (Finset.mem_filter.mp hi).2.1)
        simp [W₁, hne]
      have hj2_ne : j₂ ≠ (u_star, u_sel u_star) := fun h => by
        have h1 : u₂ = u_star := (Prod.mk.inj h).1
        have h2 : v₂' = u_sel u_star := (Prod.mk.inj h).2
        exact hv₂' (h1 ▸ h2)
      have hKT_eq : S.K_T {j₂} ω₁ = S.K_T {j₂} ω₂ := by
        refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) (funext fun ⟨i, hi⟩ => rfl)
        have hieq : i = j₂ := Finset.mem_singleton.mp hi
        subst hieq; funext l; change W₁ j₂ l = 0; simp [W₁, hj2_ne]
      obtain ⟨ω₃, hW₃, hobs₃, hcond₃⟩ := kl_indep_support S.dist (kl_dist_pos kl)
        S.W_all (fun ω => (S.Y1_all P ω, S.Y2_B P ω))
        (fun ω => (S.sumSet P.A_set ω, S.K_T {j₂} ω))
        (hval.srv_priv P {j₂} (by simp)) ω₁ ω₂ (Prod.ext hsum_eq hKT_eq)
      refine ⟨-(kl.eZSigma ω₃.2), ?_, ?_⟩
      · have hZ := congrArg (kl.eZ j₂) (congrFun (Prod.mk.inj (Prod.mk.inj hcond₃).2).2
          ⟨j₂, Finset.mem_singleton_self _⟩)
        change kl.eZ j₂ (S.keyAssign j₂ ω₃.2) =
          kl.eZ j₂ (S.keyAssign j₂ (kl.eZSigma.symm 0)) at hZ
        rw [kl.hkeyAssign, kl.hkeyAssign, Equiv.apply_symm_apply, Matrix.mulVec_zero] at hZ
        funext l
        change dotProduct (kl.N j₂ (eL.symm l)) (-(kl.eZSigma ω₃.2)) = 0
        rw [dotProduct_neg, neg_eq_zero]
        refine Submodule.span_induction (p := fun r _ => dotProduct r (kl.eZSigma ω₃.2) = 0)
          (fun r hr => by rcases hr with ⟨k, rfl⟩; exact congrFun hZ k)
          (zero_dotProduct _)
          (fun a b _ _ ha hb => by rw [add_dotProduct, ha, hb, add_zero])
          (fun s a _ ha => by rw [smul_dotProduct, ha, smul_zero])
          (kl.hN_mem j₂ (eL.symm l))
      · intro u; funext l
        have hY := congrArg kl.eY1 (congrFun (Prod.mk.inj hobs₃).1 u)
        have hl' := congrFun hY (eL.symm l)
        change kl.eY1 (S.g1 u {u_sel u} (fun v => S.f1 (u, v.1) (ω₃.1 (u, v.1)) (S.keyAssign (u, v.1) ω₃.2))) (eL.symm l) =
          kl.eY1 (S.g1 u {u_sel u} (fun v => S.f1 (u, v.1) 0 (S.keyAssign (u, v.1) (kl.eZSigma.symm 0)))) (eL.symm l) at hl'
        rw [kl.hg1, kl.hg1] at hl'
        simp_rw [kl.hf1, Equiv.apply_symm_apply, Matrix.mulVec_zero, add_zero, Pi.zero_apply,
          Finset.sum_const_zero] at hl'
        have hW_u : ω₃.1 (u, u_sel u) = W₁ (u, u_sel u) := congrFun hW₃ (u, u_sel u)
        rw [Finset.sum_coe_sort ({u_sel u} : Finset (Fin V))
          (fun v => (ω₃.1 (u, v) + kl.N (u, v) *ᵥ kl.eZSigma ω₃.2) (eL.symm l)),
          Finset.sum_singleton, hW_u] at hl'
        change (kl.N (u, u_sel u) *ᵥ -(kl.eZSigma ω₃.2)) (eL.symm l) = (if u = u_star then w else 0) l
        rw [Matrix.mulVec_neg, Pi.neg_apply]
        by_cases hu : u = u_star
        · subst hu
          simp only [W₁, ↓reduceIte, Pi.add_apply, Equiv.apply_symm_apply] at hl'
          rw [if_pos rfl]
          exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact hl')
        · have hne : (u, u_sel u) ≠ (u_star, u_sel u_star) := fun h => hu (Prod.mk.inj h).1
          simp only [W₁, hne, ↓reduceIte, Pi.add_apply, zero_add] at hl'
          rw [if_neg hu, Pi.zero_apply, hl', neg_zero]
    -- Step B: for any w : Fin (U₀ - 1) → Fq, ∃ z with N j₂ *ᵥ z = w (from rel_priv at u₂)
    have hbasis_j2 : ∀ w : Fin (U₀ - 1) → S.Fq, ∃ z : Fin kl.R → S.Fq, KLS.N j₂ *ᵥ z = w := by
      intro w
      let P_all : AdmissiblePattern U U₀ V 1 :=
        { A_u := fun _ => Finset.univ, hA := fun _ => by rw [Finset.card_univ, Fintype.card_fin]; omega
          B := Finset.univ, hB := by rw [Finset.card_univ, Fintype.card_fin]; omega
          C_u := fun _ => Finset.univ, hC_sub := fun _ _ => Finset.Subset.refl _,
          hC_card := fun _ _ => by rw [Finset.card_univ, Fintype.card_fin]; omega
          D := Finset.univ, hD_sub := Finset.Subset.refl _,
          hD_card := by rw [Finset.card_univ, Fintype.card_fin]; omega }
      let W₁ : User U V → Fin S.L → S.Fq := fun i l => if i = j₂ then w (eL l) else 0
      let ω₁ : S.Ω := (W₁, kl.eZSigma.symm 0)
      let ω₂ : S.Ω := (0, kl.eZSigma.symm 0)
      obtain ⟨ω₃, hW₃, hobs₃, _⟩ := kl_indep_support S.dist (kl_dist_pos kl)
        S.W_all (fun ω => (S.X1_cluster u₂ ω, S.X2_cluster u₂ P_all.A_set ω)) (S.K_T ∅)
        (hval.rel_priv P_all u₂ ∅ (by simp)) ω₁ ω₂
        (Prod.ext (funext fun ⟨_, h⟩ => absurd h (Finset.notMem_empty _))
          (funext fun ⟨_, h⟩ => absurd h (Finset.notMem_empty _)))
      refine ⟨-(kl.eZSigma ω₃.2), funext fun l => ?_⟩
      have hX1 := congrArg kl.eX1 (congrFun (Prod.mk.inj hobs₃).1 v₂')
      have hWj2 : ω₃.1 j₂ = W₁ j₂ := congrFun hW₃ j₂
      change kl.eX1 (S.f1 j₂ (ω₃.1 j₂) (S.keyAssign j₂ ω₃.2)) =
        kl.eX1 (S.f1 j₂ 0 (S.keyAssign j₂ (kl.eZSigma.symm 0))) at hX1
      rw [kl.hf1, kl.hf1, Equiv.apply_symm_apply, Matrix.mulVec_zero, add_zero, hWj2] at hX1
      have hl' := congrFun hX1 (eL.symm l)
      simp only [W₁, ↓reduceIte, Pi.add_apply, Equiv.apply_symm_apply, Pi.zero_apply] at hl'
      change (kl.N j₂ *ᵥ -(kl.eZSigma ω₃.2)) (eL.symm l) = w l
      rw [Matrix.mulVec_neg, Pi.neg_apply]
      exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact hl')
    -- Combine Step A and Step B: z ↦ (fun i : padUsers => KLS.N i.1 *ᵥ z) is surjective!
    have hsurj_pad : Function.Surjective (fun z : Fin kl.R → S.Fq => fun i : padUsers => KLS.N i.1 *ᵥ z) := by
      intro y
      have hj2_mem : j₂ ∈ padUsers := Finset.mem_insert_self _ _
      obtain ⟨z0, hz0⟩ := hbasis_j2 (y ⟨j₂, hj2_mem⟩)
      -- For each u : Fin U, pick z_u correcting the residual on (u, u_sel u) without touching j₂
      have hu_mem : ∀ u : Fin U, (u, u_sel u) ∈ padUsers := fun u =>
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)
      choose z_u hz_u_j2 hz_u_val using fun u : Fin U =>
        hbasis_u u (y ⟨(u, u_sel u), hu_mem u⟩ - KLS.N (u, u_sel u) *ᵥ z0)
      refine ⟨z0 + ∑ u : Fin U, z_u u, funext fun ⟨i, hi⟩ => ?_⟩
      dsimp only
      rw [Matrix.mulVec_add, Matrix.mulVec_sum]
      rcases Finset.mem_insert.mp hi with rfl | himg
      · change KLS.N j₂ *ᵥ z0 + ∑ u : Fin U, KLS.N j₂ *ᵥ z_u u = y ⟨j₂, hj2_mem⟩
        simp only [hz0, hz_u_j2, Finset.sum_const_zero, add_zero]
      · rcases Finset.mem_image.mp himg with ⟨u, _, rfl⟩
        rw [Finset.sum_eq_single u]
        · simp [hz_u_val]
        · intro u' _ hne; simp [hz_u_val, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    obtain ⟨z, hz⟩ := hsurj_pad (fun i l => if i = p.1 ∧ l = p.2 then 1 else 0)
    have hdot := congrArg (fun v : Fin kl.R → S.Fq => dotProduct v z) hc
    simp only [zero_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul] at hdot
    have hrow : ∀ q : padUsers × Fin (U₀ - 1), dotProduct (KLS.N q.1.1 q.2) z = if q = p then 1 else 0 := by
      intro q
      have h1 : dotProduct (KLS.N q.1.1 q.2) z = (KLS.N q.1.1 *ᵥ z) q.2 := rfl
      have h2 : (KLS.N q.1.1 *ᵥ z) q.2 = if q.1 = p.1 ∧ q.2 = p.2 then 1 else 0 := congrFun (congrFun hz q.1) q.2
      rw [h1, h2]
      by_cases hq : q = p
      · subst hq; simp
      · have hne : ¬ (q.1 = p.1 ∧ q.2 = p.2) := fun ⟨h1, h2⟩ => hq (Prod.ext h1 h2)
        simp [hq, hne]
    simp only [hrow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hdot
    exact hdot
  -- 4. hr2_priv: delayed-packet Round-2 server privacy via hval.srv_priv + thm_linear_t1_step1
  have hr2_priv : ∀ (B : Finset (Fin U)) (_ : U₀ ≤ B.card)
      (A_u : Fin U → Finset (Fin V)) (_ : ∀ u ∈ B, (A_u u).Nonempty)
      (i_u : ∀ u : B, Fin V) (_ : ∀ u : B, i_u u ∈ A_u u.1)
      (i_c : User U V) (_ : i_c.1 ∉ B)
      (padUsers : Finset (User U V))
      (_ : ∀ i ∈ padUsers, i ≠ i_c → ∀ j ∈ padUsers, j ≠ i_c → i.1 = j.1 → i = j)
      (_ : ∀ u ∈ B, ∀ i ∈ padUsers, i.1 = u → A_u u = {i.2})
      (Λ : Fin KLS.R → S.Fq),
      let A := Finset.univ.filter fun i => i.1 ∈ B ∧ i.2 ∈ A_u i.1
      let V_A := Submodule.span S.Fq (Set.range fun u : B => KLS.M2 (u.1, i_u u) A 0)
      Λ ∈ (KLS.K i_c ⊔ V_A) →
      Λ ∈ (⨆ i ∈ padUsers, rowSpace (KLS.N i)) →
      Λ ∈ (rowSpace (KLS.N i_c) ⊔ rowSpace (KLS.N_sum A)) := by
    intro B hB A_u hAu i_u hiu i_c hi_c padUsers hpad_single hpad_B Λ A V_A hΛ_KV hΛ_pad
    -- Step 1 gives injectivity of g2 u.1 (u.1, i_u u) A for every u ∈ B!
    have hstep1 := KeyLinearScheme.thm_linear_t1_step1 hU0 KLS B hB A_u hAu i_u hiu
      (hrank B hB A_u hAu) (fun u => hno_leak B hB A_u hAu u (i_u u) (hiu u))
    have hg2_inj : ∀ u : B, Function.Injective (KLS.g2 u.1 (u.1, i_u u) A) := by
      intro u
      have hcard_er : U₀ - 1 ≤ (B.erase u.1).card := by
        rw [Finset.card_erase_of_mem u.2]; omega
      obtain ⟨D₀, hD₀_sub, hD₀_card⟩ := Finset.exists_subset_card_eq hcard_er
      have hu_notD0 : u.1 ∉ D₀ := fun h => (Finset.mem_erase.mp (hD₀_sub h)).1 rfl
      let D := insert u.1 D₀
      have hDB : D ⊆ B := Finset.insert_subset_iff.mpr ⟨u.2, hD₀_sub.trans (Finset.erase_subset _ _)⟩
      have hD_card : D.card = U₀ := by rw [Finset.card_insert_of_notMem hu_notD0, hD₀_card]; omega
      exact hstep1.2.2 D hDB hD_card ⟨u.1, Finset.mem_insert_self _ _⟩
    -- Use mem_of_ker_le: show dotProduct Λ z₀ = 0 whenever N i_c *ᵥ z₀ = 0 and N_sum A *ᵥ z₀ = 0
    refine mem_of_ker_le _ _ fun z₀ hz₀ => ?_
    have hNic_z0 : KLS.N i_c *ᵥ z₀ = 0 := by
      funext l
      exact hz₀ _ (Submodule.mem_sup_left (Submodule.subset_span ⟨l, rfl⟩))
    have hNA_z0 : KLS.N_sum A *ᵥ z₀ = 0 := by
      funext l
      exact hz₀ _ (Submodule.mem_sup_right (Submodule.subset_span ⟨l, rfl⟩))
    let P : AdmissiblePattern U U₀ V 1 :=
      { A_u := fun u =>
          if u ∈ B then A_u u
          else if h : ∃ i ∈ padUsers, i ≠ i_c ∧ i.1 = u then {(Classical.choose h).2}
          else Finset.univ
        hA := fun u => by
          by_cases hu : u ∈ B
          · rw [if_pos hu]; exact Finset.one_le_card.mpr (hAu u hu)
          · rw [if_neg hu]; split_ifs
            · simp
            · rw [Finset.card_univ, Fintype.card_fin]; omega
        B := B, hB := hB
        C_u := fun u => if h : u ∈ B then {i_u ⟨u, h⟩} else Finset.univ
        hC_sub := fun u hu => by
          simp only [hu, ↓reduceDIte, ↓reduceIte, Finset.singleton_subset_iff]
          exact hiu ⟨u, hu⟩
        hC_card := fun u hu => by simp [hu]
        D := B, hD_sub := Finset.Subset.refl _, hD_card := hB }
    have hPA : P.A_set = A := by
      ext i; simp only [AdmissiblePattern.A_set, P, A, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; rw [if_pos h1] at h2; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [if_pos h1]; exact h2⟩
    have hPAu_pad : ∀ i ∈ padUsers, i ≠ i_c → P.A_u i.1 = {i.2} := by
      intro i hi hne
      dsimp only [P]
      by_cases hu : i.1 ∈ B
      · rw [if_pos hu]; exact hpad_B i.1 hu i hi rfl
      · rw [if_neg hu]
        have hex : ∃ j ∈ padUsers, j ≠ i_c ∧ j.1 = i.1 := ⟨i, hi, hne, rfl⟩
        rw [dif_pos hex]
        obtain ⟨hj_mem, hj_ne, hj_fst⟩ := Classical.choose_spec hex
        have heq : Classical.choose hex = i := hpad_single _ hj_mem hj_ne i hi hne hj_fst
        rw [heq]
    let W₁ : User U V → Fin S.L → S.Fq := fun i => -(kl.N i *ᵥ z₀)
    let ω₁ : S.Ω := (W₁, kl.eZSigma.symm 0)
    let ω₂ : S.Ω := (0, kl.eZSigma.symm 0)
    have hsum_eq : S.sumSet P.A_set ω₁ = S.sumSet P.A_set ω₂ := by
      funext l
      rw [hPA]
      change ∑ i ∈ A, (-(kl.N i *ᵥ z₀)) l = ∑ i ∈ A, (0 : S.Fq)
      simp only [Pi.neg_apply, Finset.sum_neg_distrib, Finset.sum_const_zero, neg_eq_zero]
      have h1 : ∑ i ∈ A, (kl.N i *ᵥ z₀) l = (KLS.N_sum A *ᵥ z₀) (eL l) := by
        rw [KeyLinearScheme.N_sum, Matrix.sum_mulVec, Finset.sum_apply]
        simp [KLS, Matrix.mulVec, dotProduct]
      rw [h1, hNA_z0, Pi.zero_apply]
    have hKT_eq : S.K_T {i_c} ω₁ = S.K_T {i_c} ω₂ := by
      refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) (funext fun ⟨i, hi⟩ => rfl)
      have hieq : i = i_c := Finset.mem_singleton.mp hi
      funext l
      change (-(kl.N i *ᵥ z₀)) l = 0
      rw [hieq, Pi.neg_apply, neg_eq_zero]
      have h1 : (kl.N i_c *ᵥ z₀) l = (KLS.N i_c *ᵥ z₀) (eL l) := by
        simp [KLS, Matrix.mulVec, dotProduct]
      rw [h1, hNic_z0, Pi.zero_apply]
    obtain ⟨ω₃, hW₃, hobs₃, hcond₃⟩ := kl_indep_support S.dist (kl_dist_pos kl)
      S.W_all (fun ω => (S.Y1_all P ω, S.Y2_B P ω))
      (fun ω => (S.sumSet P.A_set ω, S.K_T {i_c} ω))
      (hval.srv_priv P {i_c} (by simp)) ω₁ ω₂ (Prod.ext hsum_eq hKT_eq)
    let z₃ : Fin kl.R → S.Fq := kl.eZSigma ω₃.2
    -- From K_T {i_c}: Kmat i_c *ᵥ z₃ = 0
    have hKic_z3 : kl.Kmat i_c *ᵥ z₃ = 0 := by
      have hZ := congrArg (kl.eZ i_c) (congrFun (Prod.mk.inj (Prod.mk.inj hcond₃).2).2
        ⟨i_c, Finset.mem_singleton_self _⟩)
      change kl.eZ i_c (S.keyAssign i_c ω₃.2) =
        kl.eZ i_c (S.keyAssign i_c (kl.eZSigma.symm 0)) at hZ
      rw [kl.hkeyAssign, kl.hkeyAssign, Equiv.apply_symm_apply, Matrix.mulVec_zero] at hZ
      exact hZ
    -- From Y2_B P and injectivity of g2: M2 (u.1, i_u u) A *ᵥ z₃ = 0 for all u : B
    have hM2_z3 : ∀ u : B, KLS.M2 (u.1, i_u u) A *ᵥ z₃ = 0 := by
      intro u
      have hY2 := congrFun (Prod.mk.inj hobs₃).2 u
      have hCu : P.C_u u.1 = {i_u u} := dif_pos u.2
      have h1 : S.Y2_B P ω₃ u = KLS.g2 u.1 (u.1, i_u u) A (KLS.M2 (u.1, i_u u) A *ᵥ z₃) := by
        change S.g2 u.1 (P.C_u u.1) P.A_set (fun v => S.f2 (u.1, v.1) (ω₃.1 (u.1, v.1))
          (S.keyAssign (u.1, v.1) ω₃.2) P.A_set) = _
        have hf2_eq : ∀ v : Fin V, S.f2 (u.1, v) (ω₃.1 (u.1, v))
            (S.keyAssign (u.1, v) ω₃.2) P.A_set =
            kl.eX2.symm (kl.M2 (u.1, v) P.A_set *ᵥ z₃) := fun v => by
          apply kl.eX2.injective; rw [Equiv.apply_symm_apply, kl.hf2]
        simp_rw [hf2_eq]
        revert hCu hPA; generalize P.C_u u.1 = Cu; generalize P.A_set = Aset
        rintro rfl rfl; congr 1; funext ⟨v, hv⟩
        have hveq : v = i_u u := Finset.mem_singleton.mp hv
        subst hveq; rfl
      have h2 : S.Y2_B P ω₂ u = KLS.g2 u.1 (u.1, i_u u) A 0 := by
        change S.g2 u.1 (P.C_u u.1) P.A_set (fun v => S.f2 (u.1, v.1) 0
          (S.keyAssign (u.1, v.1) (kl.eZSigma.symm 0)) P.A_set) = _
        have hf2_eq : ∀ v : Fin V, S.f2 (u.1, v) 0
            (S.keyAssign (u.1, v) (kl.eZSigma.symm 0)) P.A_set =
            kl.eX2.symm 0 := fun v => by
          apply kl.eX2.injective; rw [Equiv.apply_symm_apply, kl.hf2, Equiv.apply_symm_apply, Matrix.mulVec_zero]
        simp_rw [hf2_eq]
        revert hCu hPA; generalize P.C_u u.1 = Cu; generalize P.A_set = Aset
        rintro rfl rfl; rfl
      rw [h1, h2] at hY2
      exact hg2_inj u hY2
    -- Hence dotProduct Λ z₃ = 0 since Λ ∈ K i_c ⊔ V_A
    have hΛ_z3 : dotProduct Λ z₃ = 0 := by
      rcases Submodule.mem_sup.mp hΛ_KV with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
      rw [add_dotProduct]
      have h1 : dotProduct v₁ z₃ = 0 :=
        Submodule.span_induction (p := fun w _ => dotProduct w z₃ = 0)
          (fun w hw => by rcases hw with ⟨r, rfl⟩; exact congrFun hKic_z3 r)
          (zero_dotProduct _)
          (fun a b _ _ ha hb => by rw [add_dotProduct, ha, hb, add_zero])
          (fun s a _ ha => by rw [smul_dotProduct, ha, smul_zero]) hv₁
      have h2 : dotProduct v₂ z₃ = 0 :=
        Submodule.span_induction (p := fun w _ => dotProduct w z₃ = 0)
          (fun w hw => by rcases hw with ⟨u, rfl⟩; exact congrFun (hM2_z3 u) 0)
          (zero_dotProduct _)
          (fun a b _ _ ha hb => by rw [add_dotProduct, ha, hb, add_zero])
          (fun s a _ ha => by rw [smul_dotProduct, ha, smul_zero]) hv₂
      rw [h1, h2, add_zero]
    -- Meanwhile for every i ∈ padUsers, KLS.N i *ᵥ (z₃ - z₀) = 0!
    have hNpad_diff : ∀ i ∈ padUsers, KLS.N i *ᵥ (z₃ - z₀) = 0 := by
      intro i hi
      by_cases hic : i = i_c
      · rw [hic]
        funext l
        rw [Matrix.mulVec_sub, Pi.sub_apply, hNic_z0, Pi.zero_apply, sub_zero]
        have hN_ic : dotProduct (KLS.N i_c l) z₃ = 0 :=
          Submodule.span_induction (p := fun w _ => dotProduct w z₃ = 0)
            (fun w hw => by rcases hw with ⟨r, rfl⟩; exact congrFun hKic_z3 r)
            (zero_dotProduct _)
            (fun a b _ _ ha hb => by rw [add_dotProduct, ha, hb, add_zero])
            (fun s a _ ha => by rw [smul_dotProduct, ha, smul_zero])
            (kl.hN_mem i_c (eL.symm l))
        exact hN_ic
      · have hAu_i := hPAu_pad i hi hic
        have hY := congrArg kl.eY1 (congrFun (Prod.mk.inj hobs₃).1 i.1)
        funext l
        have hl' := congrFun hY (eL.symm l)
        change kl.eY1 (S.g1 i.1 (P.A_u i.1) (fun v => S.f1 (i.1, v.1) (ω₃.1 (i.1, v.1)) (S.keyAssign (i.1, v.1) ω₃.2))) (eL.symm l) =
          kl.eY1 (S.g1 i.1 (P.A_u i.1) (fun v => S.f1 (i.1, v.1) 0 (S.keyAssign (i.1, v.1) (kl.eZSigma.symm 0)))) (eL.symm l) at hl'
        rw [kl.hg1, kl.hg1] at hl'
        simp_rw [kl.hf1, Equiv.apply_symm_apply, Matrix.mulVec_zero, add_zero, Pi.zero_apply,
          Finset.sum_const_zero] at hl'
        have hWi : ω₃.1 i = W₁ i := congrFun hW₃ i
        rw [Finset.sum_coe_sort (P.A_u i.1) (fun v => (ω₃.1 (i.1, v) + kl.N (i.1, v) *ᵥ z₃) (eL.symm l)),
          hAu_i, Finset.sum_singleton, hWi] at hl'
        change (kl.N i *ᵥ (z₃ - z₀)) (eL.symm l) = 0
        rw [Matrix.mulVec_sub, Pi.sub_apply]
        simp only [W₁, Pi.add_apply, Pi.neg_apply] at hl'
        exact sub_eq_zero.mpr (eq_of_neg_add_eq_zero hl').symm
    have hΛ_diff : dotProduct Λ (z₃ - z₀) = 0 := by
      let kerSub : Submodule S.Fq (Fin kl.R → S.Fq) :=
        { carrier := { w | dotProduct w (z₃ - z₀) = 0 }
          zero_mem' := zero_dotProduct _
          add_mem' := fun ha hb => by change dotProduct (_ + _) _ = 0; rw [add_dotProduct, ha, hb, add_zero]
          smul_mem' := fun c _ ha => by change dotProduct (_ • _) _ = 0; rw [smul_dotProduct, ha, smul_zero] }
      have hle : (⨆ i ∈ padUsers, rowSpace (KLS.N i) : Submodule S.Fq (Fin kl.R → S.Fq)) ≤ kerSub := by
        refine iSup₂_le fun i hi => ?_
        rw [rowSpace, Submodule.span_le]; rintro _ ⟨l, rfl⟩
        exact congrFun (hNpad_diff i hi) l
      exact hle hΛ_pad
    rw [dotProduct_sub, hΛ_z3, zero_sub, neg_eq_zero] at hΛ_diff
    exact hΛ_diff
  -- Apply Theorem 7 algebraic converse + finrank_K_le_R_Z + Theorem 2 Part 3!
  let i₀ : User U V := (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hdim := KeyLinearScheme.thm_linear_t1_converse hU0 hUU0 hV KLS i₀ hrank hno_leak hpads_li hr2_priv
  have hRZ_le := kl.finrank_K_le_R_Z i₀
  have hk_pos : (0 : ℝ) < ((U₀ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hRZ : 1 + ((U + 1 : ℕ) : ℝ) / ((U₀ - 1 : ℕ) : ℝ) ≤ S.R_Z := by
    have hdimR : ((U₀ - 1 : ℕ) : ℝ) + ((U + 1 : ℕ) : ℝ) ≤
        (Module.finrank S.Fq (rowSpace (kl.Kmat i₀)) : ℝ) := by
      exact_mod_cast (show (U₀ - 1) + (U + 1) ≤ Module.finrank S.Fq (rowSpace (kl.Kmat i₀)) by omega)
    have hLR : (S.L : ℝ) = ((U₀ - 1 : ℕ) : ℝ) := by exact_mod_cast hL
    rw [hLR] at hRZ_le
    rw [← mul_le_mul_iff_left₀ hk_pos]
    field_simp [ne_of_gt hk_pos]
    linarith
  have hRS : max (U : ℝ) ((V : ℝ) + 1 / ((U₀ - 1 : ℕ) : ℝ)) +
      (1 + ((U + 1 : ℕ) : ℝ) / ((U₀ - 1 : ℕ) : ℝ)) ≤ S.R_Sigma := by
    have hmem : S.rateTuple ∈ R_real_cl U U₀ V 1 1 := subset_closure ⟨S, hval, rfl⟩
    have h3 := thm_cluster_mi_part3_real_cl hadm S.rateTuple hmem kl.R_X1_eq_one
    have hr0 : rParam 1 1 = 0 := by unfold rParam; simp
    have hh : hParam U₀ 1 1 = U₀ - 1 := by unfold hParam aParam; simp
    have hrec_ge : max (U : ℝ) ((V : ℝ) + 1 / ((U₀ - 1 : ℕ) : ℝ)) ≤
        recII U U₀ V 1 1 S.xRate S.yRate := by
      unfold recII
      dsimp only
      rw [hh]
      exact max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    simp only [Scheme.rateTuple] at h3
    linarith
  exact ⟨hRZ, hRS⟩

end IsKeyLinearScheme

end SchemeBridge

end InfoTheory.PaperProofs.HierarchicalSecureAggregationDropouts
