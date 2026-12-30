import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.CitedInputs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Combinatorics.Pigeonhole

/-!
# Theorem 2: finite-`N` equivalence and function-field reduction

Points of the affine bi-cone are functions `p : (Fin p₁ × Fin p₂) ⊕ (Fin p₂ × Fin p₃) → K`,
i.e. pairs `(X, Y)` of block-coefficient matrices.  The only external input is the refined
Bézout bound `SegreLinearSectionComponents K` (cited input 3): the bi-cone over
`Σ ∩ P(L)` is covered by at most `Δ = binom(m+n-2, m-1)` subsets with prime vanishing ideals.

* `exists_component`: pigeonhole over the components (Theorem 2, first step).
* `exists_generic_scheme`: general-position sampling inside a component (prime vanishing ideal).
* `theorem_2a_finite_equivalence`: `K*_K ≤ k ↔ K*_K(·; (k-1)Δ+1) ≤ k`.
* `theorem_2b_function_field_reduction`: subspaces `V₁, V₂` of a field containing the
  coordinate ring `K[Z]` with `dim V₁ = m`, `dim V₂ = n`, `dim V₁V₂ = dim span(Z) ≤ K`, and
  `𝒲 ⊆ im(μ*)`; `functionFieldReduction_of_segre` repackages it in the form used by Theorem 4.
-/

namespace InfoTheory.PaperProofs.CodedMatrixMultRecoveryThreshold

open MvPolynomial Module

universe u

section Points

variable {K : Type*} [Field K] {p1 p2 p3 : ℕ}

/-- Index type of the coordinates of a point `(X, Y)` of `U × V`. -/
abbrev PtIdx (p1 p2 p3 : ℕ) := (Fin p1 × Fin p2) ⊕ (Fin p2 × Fin p3)

/-- The rank-`≤ 1` tensor `X ⊗ Y` of a point `p = (X, Y)`. -/
def ptTensor (p : PtIdx p1 p2 p3 → K) : Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K :=
  Matrix.of fun a b => p (.inl a) * p (.inr b)

/-- The point `(X, Y)` as a coordinate function. -/
def toPt (X : Matrix (Fin p1) (Fin p2) K) (Y : Matrix (Fin p2) (Fin p3) K) :
    PtIdx p1 p2 p3 → K :=
  Sum.elim (fun a => X a.1 a.2) (fun b => Y b.1 b.2)

lemma ptTensor_toPt (X : Matrix (Fin p1) (Fin p2) K) (Y : Matrix (Fin p2) (Fin p3) K) :
    ptTensor (toPt X Y) = workerTensor X Y := by
  ext a b; rfl

/-- `span(Z)`: the linear span of the tensors `X ⊗ Y`, `(X, Y) ∈ Z`. -/
def spanZ (Z : Set (PtIdx p1 p2 p3 → K)) :
    Submodule K (Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K) :=
  Submodule.span K (ptTensor '' Z)

/-- The bilinear polynomial `∑_{a,b} Φ_{ab} x_a y_b`. -/
noncomputable def bilinPoly (Φ : Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K) :
    MvPolynomial (PtIdx p1 p2 p3) K :=
  ∑ a, ∑ b, Φ a b • (X (.inl a) * X (.inr b))

lemma eval_bilinPoly (Φ : Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K)
    (p : PtIdx p1 p2 p3 → K) :
    eval p (bilinPoly Φ) = frobPairing Φ (ptTensor p) := by
  simp [bilinPoly, frobPairing, ptTensor, map_sum, smul_eq_mul]

/-- `bilinPoly` as a linear map. -/
noncomputable def bilinPolyL :
    Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K →ₗ[K] MvPolynomial (PtIdx p1 p2 p3) K where
  toFun := bilinPoly
  map_add' Φ Ψ := by
    simp only [bilinPoly, Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c Φ := by
    simp only [bilinPoly, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
      RingHom.id_apply]

/-- Every linear functional is a Frobenius pairing. -/
lemma dual_eq_frob (φ : Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K →ₗ[K] K)
    (M : Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K) :
    φ M = frobPairing (Matrix.of fun a b => φ (Matrix.single a b 1)) M := by
  classical
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum, frobPairing, Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [show Matrix.single a b (M a b) = M a b • Matrix.single a b (1 : K) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]

/-- The Frobenius pairing as a linear map into the dual. -/
noncomputable def frobDual :
    Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K →ₗ[K]
      Module.Dual K (Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K) where
  toFun Φ :=
    { toFun := frobPairing Φ
      map_add' M N := by
        simp only [frobPairing, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' c M := by
        simp only [frobPairing, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
          RingHom.id_apply]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring }
  map_add' Φ Ψ := by
    ext M
    show frobPairing (Φ + Ψ) M = frobPairing Φ M + frobPairing Ψ M
    simp only [frobPairing, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c Φ := by
    ext M
    show frobPairing (c • Φ) M = c * frobPairing Φ M
    simp only [frobPairing, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma frobDual_apply (Φ M : Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K) :
    frobDual Φ M = frobPairing Φ M := rfl

/-- `∑_{x,y} (E_{ab})_{xy} • f(x, y) = f(a, b)`. -/
lemma sum_single_smul {M : Type*} [AddCommMonoid M] [Module K M] {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (f : ι → κ → M) (a : ι) (b : κ) :
    ∑ x, ∑ y, (Matrix.single a b (1 : K) x y) • f x y = f a b := by
  rw [Fintype.sum_eq_single a]
  · rw [Fintype.sum_eq_single b]
    · rw [Matrix.single_apply, if_pos ⟨rfl, rfl⟩, one_smul]
    · intro y hy; rw [Matrix.single_apply, if_neg (fun h => hy h.2.symm), zero_smul]
  · intro x hx
    exact Finset.sum_eq_zero fun y _ => by
      rw [Matrix.single_apply, if_neg (fun h => hx h.1.symm), zero_smul]

lemma frobPairing_single (Φ : Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K) a b :
    frobPairing Φ (Matrix.single a b 1) = Φ a b := by
  classical
  have := sum_single_smul (K := K) (fun x y => Φ x y) a b
  simp only [smul_eq_mul] at this
  rw [← this, frobPairing]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => mul_comm _ _

lemma frobPairing_single_left (M : Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K) a b :
    frobPairing (Matrix.single a b 1) M = M a b := by
  classical
  have := sum_single_smul (K := K) (fun x y => M x y) a b
  simp only [smul_eq_mul] at this
  rw [← this, frobPairing]

lemma frobDual_injective :
    Function.Injective (frobDual (K := K) (p1 := p1) (p2 := p2) (p3 := p3)) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro Φ hΦ
  rw [LinearMap.mem_ker] at hΦ
  rw [Submodule.mem_bot]
  ext a b
  have := congr_arg (fun f => f (Matrix.single a b 1)) hΦ
  simpa [frobDual_apply, frobPairing_single] using this

lemma frobDual_bijective :
    Function.Bijective (frobDual (K := K) (p1 := p1) (p2 := p2) (p3 := p3)) := by
  refine ⟨frobDual_injective, ?_⟩
  have h : finrank K (Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K) =
      finrank K (Module.Dual K (Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K)) :=
    (Subspace.dual_finrank_eq).symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp frobDual_injective

/-- The Frobenius pairing identifies the tensor space with its dual. -/
noncomputable def frobEquiv :
    Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K ≃ₗ[K]
      Module.Dual K (Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K) :=
  LinearEquiv.ofBijective frobDual frobDual_bijective

lemma frobEquiv_apply (Φ M : Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K) :
    frobEquiv Φ M = frobPairing Φ M := rfl

end Points

section Sampling

variable {K : Type*} [Field K] {p1 p2 p3 : ℕ}

/-- **General-position step.** If `I(Z)` is prime, then for finitely many subspaces `P_j`, none
containing `span(Z)`, some point of `Z` has its tensor outside every `P_j`. -/
lemma exists_pt_avoid (Z : Set (PtIdx p1 p2 p3 → K)) (hZ : (vanishingIdeal K Z).IsPrime)
    {ι : Type*} [Fintype ι]
    (P : ι → Submodule K (Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K))
    (hP : ∀ j, ¬ spanZ Z ≤ P j) :
    ∃ p ∈ Z, ∀ j, ptTensor p ∉ P j := by
  classical
  have hq : ∀ j, ∃ q ∈ Z, ptTensor q ∉ P j := by
    intro j
    by_contra h
    push Not at h
    exact hP j (Submodule.span_le.mpr (by rintro _ ⟨q, hq, rfl⟩; exact h q hq))
  choose q hqZ hqP using hq
  have hφ : ∀ j, ∃ φ : Module.Dual K (Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K),
      φ (ptTensor (q j)) ≠ 0 ∧ (P j).map φ = ⊥ := fun j =>
    Submodule.exists_dual_map_eq_bot_of_notMem (hqP j) inferInstance
  choose φ hφq hφP using hφ
  let Φ : ι → Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K := fun j =>
    Matrix.of fun a b => φ j (Matrix.single a b 1)
  have hevalΦ : ∀ j (p : PtIdx p1 p2 p3 → K),
      eval p (bilinPoly (Φ j)) = φ j (ptTensor p) := fun j p => by
    rw [eval_bilinPoly, dual_eq_frob (φ j)]
  have hnot : ∏ j, bilinPoly (Φ j) ∉ vanishingIdeal K Z := by
    intro hmem
    obtain ⟨j, -, hj⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hZ)).mp hmem
    exact hφq j (by rw [← hevalΦ]; exact hj (q j) (hqZ j))
  rw [mem_vanishingIdeal_iff] at hnot
  push Not at hnot
  obtain ⟨p, hpZ, hp⟩ := hnot
  refine ⟨p, hpZ, fun j hj => ?_⟩
  have hp' : eval p (∏ j, bilinPoly (Φ j)) ≠ 0 := hp
  rw [map_prod, Finset.prod_ne_zero_iff] at hp'
  apply hp' j (Finset.mem_univ _)
  rw [hevalΦ]
  have : φ j (ptTensor p) ∈ (P j).map (φ j) := ⟨_, hj, rfl⟩
  rw [hφP j] at this
  exact (Submodule.mem_bot K).mp this

/-- **General-position sequence.** For every `N` there are `q₁, …, q_N ∈ Z` such that every
`J ⊆ [N]` spans a subspace of dimension `≥ min(|J|, dim span(Z))`. -/
lemma exists_generic_seq (Z : Set (PtIdx p1 p2 p3 → K)) (hZ : (vanishingIdeal K Z).IsPrime)
    (N : ℕ) :
    ∃ q : Fin N → (PtIdx p1 p2 p3 → K), (∀ j, q j ∈ Z) ∧
      ∀ J : Finset (Fin N),
        min J.card (finrank K (spanZ Z)) ≤
          finrank K (Submodule.span K ((fun j => ptTensor (q j)) '' (J : Set (Fin N)))) := by
  classical
  set d := finrank K (spanZ Z) with hd
  induction N with
  | zero =>
    refine ⟨Fin.elim0, fun j => j.elim0, fun J => ?_⟩
    have : J = ∅ := Finset.eq_empty_of_forall_notMem fun j => j.elim0
    simp [this]
  | succ N ih =>
    obtain ⟨q, hqZ, hq⟩ := ih
    let ι := {I : Finset (Fin N) // I.card < d}
    let P : ι → Submodule K (Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K) := fun I =>
      Submodule.span K ((fun j => ptTensor (q j)) '' (I.1 : Set (Fin N)))
    have hPfin : ∀ I : ι, finrank K (P I) ≤ I.1.card := fun I => by
      have h := finrank_span_finset_le_card (R := K) (I.1.image fun j => ptTensor (q j))
      have h' : P I = Submodule.span K
          (((I.1.image fun j => ptTensor (q j)) : Finset _) : Set _) := by
        simp only [P, Finset.coe_image]
      rw [h']
      exact h.trans Finset.card_image_le
    have hP : ∀ I : ι, ¬ spanZ Z ≤ P I := fun I hle => by
      have := Submodule.finrank_mono hle
      have := hPfin I
      have := I.2
      omega
    obtain ⟨p, hpZ, hpP⟩ := exists_pt_avoid Z hZ P hP
    let q' : Fin (N + 1) → (PtIdx p1 p2 p3 → K) := Fin.snoc (α := fun _ => _) q p
    have hq'c : ∀ i : Fin N, q' i.castSucc = q i := fun i => by simp [q']
    have hq'l : q' (Fin.last N) = p := by simp [q']
    refine ⟨q', fun j => ?_, fun J => ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [hq'l]; exact hpZ
      · rw [hq'c]; exact hqZ i
    · let J0 : Finset (Fin N) := Finset.univ.filter fun i => i.castSucc ∈ J
      have himg0 : (fun j => ptTensor (q' j)) '' ((J0.map Fin.castSuccEmb : Finset _) : Set _) =
          (fun j => ptTensor (q j)) '' (J0 : Set (Fin N)) := by
        ext M
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Fin.coe_castSuccEmb]
        constructor
        · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨i, hi, by rw [hq'c]⟩
        · rintro ⟨i, hi, rfl⟩; exact ⟨i.castSucc, ⟨i, hi, rfl⟩, by rw [hq'c]⟩
      have hcard0 : (J0.map Fin.castSuccEmb).card = J0.card := Finset.card_map _
      by_cases hl : Fin.last N ∈ J
      · have hJ : J = insert (Fin.last N) (J0.map Fin.castSuccEmb) := by
          ext x
          refine Fin.lastCases ?_ (fun i => ?_) x
          · simp [hl]
          · simp [J0, Fin.castSucc_ne_last]
        have hnm : Fin.last N ∉ J0.map Fin.castSuccEmb := by
          simp [Fin.castSucc_ne_last]
        rw [hJ, Finset.card_insert_of_notMem hnm, hcard0, Finset.coe_insert, Set.image_insert_eq,
          himg0, hq'l, Submodule.span_insert]
        set S0 := Submodule.span K ((fun j => ptTensor (q j)) '' (J0 : Set (Fin N)))
        have hS0 : min J0.card d ≤ finrank K S0 := hq J0
        have hmono : S0 ≤ K ∙ ptTensor p ⊔ S0 := le_sup_right
        by_cases hsmall : J0.card < d
        · have hnotin : ptTensor p ∉ S0 := hpP ⟨J0, hsmall⟩
          have hlt : S0 < K ∙ ptTensor p ⊔ S0 :=
            lt_of_le_of_ne hmono fun heq =>
              hnotin (heq ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
          have := Submodule.finrank_lt_finrank_of_lt hlt
          omega
        · have := Submodule.finrank_mono hmono
          omega
      · have hJ : J = J0.map Fin.castSuccEmb := by
          ext x
          refine Fin.lastCases ?_ (fun i => ?_) x
          · simp [hl, Fin.castSucc_ne_last]
          · simp [J0]
        rw [hJ, hcard0, himg0]
        exact hq J0

/-- **General-position scheme.** If `I(Z)` is prime, `𝒲 ⊆ span(Z)` and `dim span(Z) ≤ k`, then for
every `N ≥ k` there is an `N`-worker scheme of threshold `k` with all workers in `Z`. -/
lemma exists_generic_scheme (Z : Set (PtIdx p1 p2 p3 → K)) (hZ : (vanishingIdeal K Z).IsPrime)
    (hW : targetSubspace K p1 p2 p3 ≤ spanZ Z) {k : ℕ} (hk : finrank K (spanZ Z) ≤ k)
    {N : ℕ} (hN : k ≤ N) :
    ∃ S : LinearCodedScheme K p1 p2 p3 N, S.HasRecoveryThreshold k := by
  classical
  obtain ⟨q, hqZ, hq⟩ := exists_generic_seq Z hZ N
  let S : LinearCodedScheme K p1 p2 p3 N :=
    { X := fun j u v => q j (.inl (u, v)), Y := fun j v w => q j (.inr (v, w)) }
  have htens : ∀ j, S.tensor j = ptTensor (q j) := fun j => by ext a b; rfl
  refine ⟨S, hN, fun T hT => ?_⟩
  have himg : S.tensor '' (T : Set (Fin N)) = (fun j => ptTensor (q j)) '' (T : Set (Fin N)) := by
    ext M; simp [htens]
  have hle : S.subsetSpan T ≤ spanZ Z := by
    rw [LinearCodedScheme.subsetSpan, himg, Submodule.span_le]
    rintro _ ⟨j, -, rfl⟩
    exact Submodule.subset_span ⟨q j, hqZ j, rfl⟩
  have hge := hq T
  rw [hT, min_eq_right hk, ← himg] at hge
  have heq : S.subsetSpan T = spanZ Z := Submodule.eq_of_le_of_finrank_le hle hge
  rw [heq]; exact hW

end Sampling

section Component

variable {K : Type*} [Field K] [IsAlgClosed K] {p1 p2 p3 : ℕ}

lemma segreDegree_pos {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : 0 < segreDegree m n :=
  Nat.choose_pos (by omega)

lemma targetSubspace_ne_bot (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) :
    targetSubspace K p1 p2 p3 ≠ ⊥ := by
  intro h
  have := finrank_targetSubspace (F := K) (p1 := p1) (p3 := p3) hp2
  rw [h, finrank_bot] at this
  have : 0 < p1 * p3 := Nat.mul_pos hp1 hp3
  omega

/-- **Theorem 2, pigeonhole step.**  A scheme of threshold `K₀` with
`N ≥ (K₀ - 1)Δ + 1` workers has a component `Z ⊆ Σ̂_L` (prime vanishing ideal) with
`𝒲 ⊆ span(Z)` and `dim span(Z) ≤ K₀`. -/
theorem exists_component (hB : SegreLinearSectionComponents K)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) {N K0 : ℕ}
    (S : LinearCodedScheme K p1 p2 p3 N) (hS : S.HasRecoveryThreshold K0)
    (hN : (K0 - 1) * segreDegree (p1 * p2) (p2 * p3) + 1 ≤ N) :
    ∃ Z : Set (PtIdx p1 p2 p3 → K), (vanishingIdeal K Z).IsPrime ∧
      Z ⊆ segreSection S.globalSpan ∧ targetSubspace K p1 p2 p3 ≤ spanZ Z ∧
      finrank K (spanZ Z) ≤ K0 := by
  classical
  obtain ⟨r, Zs, hr, hprime, hsub, hcover⟩ :=
    hB (Fin p1 × Fin p2) (Fin p2 × Fin p3) S.globalSpan
  simp only [Fintype.card_prod, Fintype.card_fin] at hr
  have hWne := targetSubspace_ne_bot (K := K) hp1 hp2 hp3
  -- workers off the bi-cone have zero tensor
  have hoff : ∀ j, toPt (S.X j) (S.Y j) ∉ segreSection S.globalSpan → S.tensor j = 0 := by
    intro j hj
    have hmemL : workerTensor (S.X j) (S.Y j) ∈ S.globalSpan := Submodule.subset_span ⟨j, rfl⟩
    by_cases hX : S.X j = 0
    · ext a b; simp [LinearCodedScheme.tensor, workerTensor, hX]
    by_cases hY : S.Y j = 0
    · ext a b; simp [LinearCodedScheme.tensor, workerTensor, hY]
    exfalso; apply hj
    refine ⟨fun h => hX ?_, fun h => hY ?_, ?_⟩
    · ext u v; exact congr_fun h (u, v)
    · ext v w; exact congr_fun h (v, w)
    · have : Matrix.of (fun a b => toPt (S.X j) (S.Y j) (.inl a) * toPt (S.X j) (S.Y j) (.inr b))
          = workerTensor (S.X j) (S.Y j) := by ext a b; rfl
      rw [this]; exact hmemL
  have hK0pos : 1 ≤ K0 := by
    by_contra h0
    have h0' : K0 = 0 := by omega
    apply hWne
    have := hS.2 ∅ (by simp [h0'])
    simpa [LinearCodedScheme.subsetSpan] using this
  have hrpos : 0 < r := by
    by_contra hr0
    have hr0' : r = 0 := by omega
    apply hWne
    obtain ⟨T, -, hT⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N)))
      (by simpa using hS.1)
    have h := hS.2 T hT
    rw [eq_bot_iff]
    refine h.trans ?_
    rw [LinearCodedScheme.subsetSpan, Submodule.span_le]
    rintro _ ⟨j, -, rfl⟩
    have : toPt (S.X j) (S.Y j) ∉ segreSection S.globalSpan := by
      intro hm
      obtain ⟨i, -⟩ := Set.mem_iUnion.mp (hcover hm)
      exact (Fin.elim0 (hr0' ▸ i))
    rw [hoff j this]; exact Submodule.zero_mem _
  -- class of each worker
  have hcls : ∀ j, toPt (S.X j) (S.Y j) ∈ segreSection S.globalSpan →
      ∃ i, toPt (S.X j) (S.Y j) ∈ Zs i := fun j hj => Set.mem_iUnion.mp (hcover hj)
  let cls : Fin N → Fin r := fun j =>
    if hj : toPt (S.X j) (S.Y j) ∈ segreSection S.globalSpan then (hcls j hj).choose
    else ⟨0, hrpos⟩
  have hΔ := segreDegree_pos (m := p1 * p2) (n := p2 * p3) (Nat.mul_pos hp1 hp2)
    (Nat.mul_pos hp2 hp3)
  have hpig : (Finset.univ : Finset (Fin r)).card * (K0 - 1) < (Finset.univ : Finset (Fin N)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]
    have : r * (K0 - 1) ≤ segreDegree (p1 * p2) (p2 * p3) * (K0 - 1) := Nat.mul_le_mul_right _ hr
    nlinarith
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := Finset.univ) (t := Finset.univ) (f := cls) (fun _ _ => Finset.mem_univ _) hpig
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter fun x => cls x = i)
    (show K0 ≤ (Finset.univ.filter fun x => cls x = i).card by omega)
  refine ⟨Zs i, hprime i, hsub i, ?_, ?_⟩
  · refine (hS.2 T hTcard).trans ?_
    rw [LinearCodedScheme.subsetSpan, Submodule.span_le]
    rintro _ ⟨j, hjT, rfl⟩
    have hjcls : cls j = i := (Finset.mem_filter.mp (hTsub hjT)).2
    by_cases hj : toPt (S.X j) (S.Y j) ∈ segreSection S.globalSpan
    · have hmem : toPt (S.X j) (S.Y j) ∈ Zs i := by
        have h1 := (hcls j hj).choose_spec
        have h2 : (hcls j hj).choose = i := by
          simpa [cls, hj] using hjcls
        rwa [h2] at h1
      refine Submodule.subset_span ⟨_, hmem, ?_⟩
      rw [ptTensor_toPt]; rfl
    · rw [hoff j hj]; exact Submodule.zero_mem _
  · have hle : spanZ (Zs i) ≤ S.globalSpan := by
      rw [spanZ, Submodule.span_le]
      rintro _ ⟨z, hz, rfl⟩
      exact (hsub i hz).2.2
    exact (Submodule.finrank_mono hle).trans (lemma_1a_dim_collapse hp1 hp2 hp3 S hS)

/-- **Theorem 2(a) (Finite-`N` equivalence).**  Over an algebraically closed field `K`, for every
`k ≥ 1`: `K*_K(p₁,p₂,p₃) ≤ k ↔ K*_K(p₁,p₂,p₃; (k-1)Δ+1) ≤ k`, `Δ = binom(m+n-2, m-1)`. -/
theorem theorem_2a_finite_equivalence (hB : SegreLinearSectionComponents K)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) {k : ℕ} (hk : 1 ≤ k) :
    optThreshold K p1 p2 p3 ≤ k ↔
      optThresholdFinite K p1 p2 p3 ((k - 1) * segreDegree (p1 * p2) (p2 * p3) + 1) ≤ k := by
  have hΔ := segreDegree_pos (m := p1 * p2) (n := p2 * p3) (Nat.mul_pos hp1 hp2)
    (Nat.mul_pos hp2 hp3)
  set N0 := (k - 1) * segreDegree (p1 * p2) (p2 * p3) + 1
  have hkN0 : k ≤ N0 := by
    have : (k - 1) * 1 ≤ (k - 1) * segreDegree (p1 * p2) (p2 * p3) := Nat.mul_le_mul_left _ hΔ
    omega
  constructor
  · intro h
    have hlt : optThreshold K p1 p2 p3 < ((k + 1 : ℕ) : ℕ∞) :=
      lt_of_le_of_lt h (by exact_mod_cast Nat.lt_succ_self k)
    rw [optThreshold, sInf_lt_iff] at hlt
    obtain ⟨_, ⟨K', -, rfl, hK'⟩, hK'lt⟩ := hlt
    have hK'k : K' ≤ k := Nat.lt_succ_iff.mp (by exact_mod_cast hK'lt)
    exact (hK' N0 (hK'k.trans hkN0)).trans (by exact_mod_cast hK'k)
  · intro h
    have hlt : optThresholdFinite K p1 p2 p3 N0 < ((k + 1 : ℕ) : ℕ∞) :=
      lt_of_le_of_lt h (by exact_mod_cast Nat.lt_succ_self k)
    rw [optThresholdFinite, sInf_lt_iff] at hlt
    obtain ⟨_, ⟨K', rfl, S, hS⟩, hK'lt⟩ := hlt
    have hK'k : K' ≤ k := Nat.lt_succ_iff.mp (by exact_mod_cast hK'lt)
    have hSk : S.HasRecoveryThreshold k := hS.mono_K hK'k hkN0
    obtain ⟨Z, hZ, -, hW, hdim⟩ := exists_component hB hp1 hp2 hp3 S hSk le_rfl
    exact optThreshold_le_of_forall hk fun N hN => exists_generic_scheme Z hZ hW hdim hN

end Component

section FunctionField

variable {K : Type u} [Field K] {p1 p2 p3 : ℕ}

/-- The algebra map `K[x, y] → Frac(K[x, y] / I(Z))`, with kernel exactly `I(Z)`. -/
lemma exists_coordRing_field (Z : Set (PtIdx p1 p2 p3 → K)) (hZ : (vanishingIdeal K Z).IsPrime) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L)
      (ev : MvPolynomial (PtIdx p1 p2 p3) K →ₐ[K] L),
      ∀ f, ev f = 0 ↔ f ∈ vanishingIdeal K Z := by
  haveI := hZ
  let A := MvPolynomial (PtIdx p1 p2 p3) K ⧸ vanishingIdeal K Z
  haveI : IsDomain A := Ideal.Quotient.isDomain _
  refine ⟨FractionRing A, inferInstance, inferInstance,
    (IsScalarTower.toAlgHom K A (FractionRing A)).comp (Ideal.Quotient.mkₐ K _), fun f => ?_⟩
  simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', Ideal.Quotient.mkₐ_eq_mk]
  rw [show (0 : FractionRing A) = algebraMap A (FractionRing A) 0 from (map_zero _).symm,
    (IsFractionRing.injective A (FractionRing A)).eq_iff]
  exact Ideal.Quotient.eq_zero_iff_mem

/-- **Theorem 2(b), algebraic core.**  Let `Z` have prime vanishing ideal and `𝒲 ⊆ span(Z)`, and
let `ev : K[x, y] → L` be a `K`-algebra map into a field with kernel `I(Z)`.  Put
`x_a := ev(X_a)`, `y_b := ev(Y_b)`, `V₁ := span{x_a}`, `V₂ := span{y_b}`.  Then the `x_a` and the
`y_b` are linearly independent, `dim(V₁V₂) = dim span(Z)`, and for each `(u, w)` there is a
functional `ψ_{uw}` on `V₁V₂` with `ψ_{uw}(x_{u'v} y_{v'w'}) = δ_{uu'}δ_{vv'}δ_{ww'}`. -/
theorem functionField_core (hp1 : 0 < p1) (hp3 : 0 < p3)
    (Z : Set (PtIdx p1 p2 p3 → K)) (hW : targetSubspace K p1 p2 p3 ≤ spanZ Z)
    {L : Type u} [Field L] [Algebra K L] (ev : MvPolynomial (PtIdx p1 p2 p3) K →ₐ[K] L)
    (hev : ∀ f, ev f = 0 ↔ f ∈ vanishingIdeal K Z) :
    let xs : Fin p1 × Fin p2 → L := fun a => ev (X (.inl a))
    let ys : Fin p2 × Fin p3 → L := fun b => ev (X (.inr b))
    LinearIndependent K xs ∧ LinearIndependent K ys ∧
      finrank K ↥(Submodule.span K (Set.range xs) * Submodule.span K (Set.range ys)) =
        finrank K (spanZ Z) ∧
      ∀ (u : Fin p1) (w : Fin p3),
        ∃ ψ : ↥(Submodule.span K (Set.range xs) * Submodule.span K (Set.range ys)) →ₗ[K] K,
          ∀ (u' : Fin p1) (v v' : Fin p2) (w' : Fin p3),
            ψ ⟨xs (u', v) * ys (v', w'),
              Submodule.mul_mem_mul (Submodule.subset_span ⟨_, rfl⟩)
                (Submodule.subset_span ⟨_, rfl⟩)⟩ =
              if u = u' ∧ v = v' ∧ w = w' then 1 else 0 := by
  classical
  intro xs ys
  -- vanishing of a bilinear polynomial on `Z` ↔ `Φ ⊥ span(Z)`
  have hker_iff : ∀ Φ : Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K,
      ev (bilinPoly Φ) = 0 ↔ ∀ M ∈ spanZ Z, frobPairing Φ M = 0 := by
    intro Φ
    rw [hev, mem_vanishingIdeal_iff]
    constructor
    · intro h M hM
      have hle : spanZ Z ≤ LinearMap.ker (frobDual Φ) := by
        rw [spanZ, Submodule.span_le]
        rintro _ ⟨p, hp, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, frobDual_apply, ← eval_bilinPoly]
        exact h p hp
      exact hle hM
    · intro h p hp
      change eval p (bilinPoly Φ) = 0
      rw [eval_bilinPoly]
      exact h _ (Submodule.subset_span ⟨p, hp, rfl⟩)
  -- target tensors are orthogonal to every `Φ` vanishing on `span(Z)`
  have htarget : ∀ Φ : Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K,
      ev (bilinPoly Φ) = 0 → ∀ u w, frobPairing Φ (targetTensor u w) = 0 := fun Φ hΦ u w =>
    (hker_iff Φ).mp hΦ _ (hW (targetTensor_mem_targetSubspace u w))
  have hev_bil : ∀ Φ : Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K,
      ev (bilinPoly Φ) = ∑ a, ∑ b, Φ a b • (xs a * ys b) := by
    intro Φ; simp [bilinPoly, map_sum, map_smul, map_mul, xs, ys]
  have hevs : ∀ a b, ev (bilinPoly (Matrix.single a b (1 : K))) = xs a * ys b := by
    intro a b; rw [hev_bil, sum_single_smul]
  have hlin : ∀ {ι' : Type} [Fintype ι'] (c : ι' → K)
      (Φs : ι' → Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K),
      ev (bilinPoly (∑ i, c i • Φs i)) = ∑ i, c i • ev (bilinPoly (Φs i)) := by
    intro ι' _ c Φs
    change ev (bilinPolyL (∑ i, c i • Φs i)) = ∑ i, c i • ev (bilinPolyL (Φs i))
    rw [map_sum, map_sum]
    simp only [map_smul]
  have hfrob_lin : ∀ {ι' : Type} [Fintype ι'] (c : ι' → K)
      (Φs : ι' → Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K) (M),
      frobPairing (∑ i, c i • Φs i) M = ∑ i, c i * frobPairing (Φs i) M := by
    intro ι' _ c Φs M
    rw [← frobDual_apply, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, frobDual_apply, smul_eq_mul]
  let w0 : Fin p3 := ⟨0, hp3⟩
  let u0 : Fin p1 := ⟨0, hp1⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `x_a` independent
    rw [Fintype.linearIndependent_iff]
    intro c hc a1
    let Φ : Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K :=
      ∑ a, c a • Matrix.single a (a1.2, w0) 1
    have hΦ : ev (bilinPoly Φ) = 0 := by
      rw [hlin]
      simp only [hevs]
      rw [show (∑ a, c a • (xs a * ys (a1.2, w0))) = (∑ a, c a • xs a) * ys (a1.2, w0) by
        rw [Finset.sum_mul]; simp only [smul_mul_assoc], hc, zero_mul]
    have h := htarget Φ hΦ a1.1 w0
    rw [hfrob_lin] at h
    simp only [frobPairing_single_left, targetTensor, Matrix.of_apply] at h
    rw [Fintype.sum_eq_single a1] at h
    · simpa using h
    · intro a ha
      have : ¬ (a.1 = a1.1 ∧ True ∧ a.2 = a1.2) := fun h' => ha (Prod.ext h'.1 h'.2.2)
      rw [if_neg this, mul_zero]
  · -- `y_b` independent
    rw [Fintype.linearIndependent_iff]
    intro c hc b1
    let Φ : Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K :=
      ∑ b, c b • Matrix.single (u0, b1.1) b 1
    have hΦ : ev (bilinPoly Φ) = 0 := by
      rw [hlin]
      simp only [hevs]
      rw [show (∑ b, c b • (xs (u0, b1.1) * ys b)) = xs (u0, b1.1) * (∑ b, c b • ys b) by
        rw [Finset.mul_sum]; simp only [mul_smul_comm], hc, mul_zero]
    have h := htarget Φ hΦ u0 b1.2
    rw [hfrob_lin] at h
    simp only [frobPairing_single_left, targetTensor, Matrix.of_apply] at h
    rw [Fintype.sum_eq_single b1] at h
    · simpa using h
    · intro b hb
      have : ¬ (True ∧ b.2 = b1.2 ∧ b1.1 = b.1) := fun h' =>
        hb (Prod.ext h'.2.2.symm h'.2.1)
      rw [if_neg this, mul_zero]
  · -- `dim V₁V₂ = dim span(Z)`
    let μ : Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K →ₗ[K] L :=
      ev.toLinearMap ∘ₗ bilinPolyL
    have hμ : ∀ Φ, μ Φ = ev (bilinPoly Φ) := fun _ => rfl
    have hrange : Submodule.span K (Set.range xs) * Submodule.span K (Set.range ys) =
        LinearMap.range μ := by
      rw [Submodule.span_mul_span]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
        exact ⟨Matrix.single a b 1, hevs a b⟩
      · rintro _ ⟨Φ, rfl⟩
        rw [hμ, hev_bil]
        exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mul_mem_mul ⟨a, rfl⟩ ⟨b, rfl⟩))
    have hkerμ : LinearMap.ker μ = (spanZ Z).dualAnnihilator.comap frobEquiv.toLinearMap := by
      ext Φ
      rw [LinearMap.mem_ker, hμ, hker_iff, Submodule.mem_comap, Submodule.mem_dualAnnihilator]
      simp only [LinearEquiv.coe_coe, frobEquiv_apply]
    have h1 := LinearMap.finrank_range_add_finrank_ker μ
    have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (spanZ Z)
    have h3 : finrank K ↥((spanZ Z).dualAnnihilator.comap frobEquiv.toLinearMap) =
        finrank K ↥(spanZ Z).dualAnnihilator := by
      rw [Submodule.comap_equiv_eq_map_symm]
      exact LinearEquiv.finrank_map_eq _ _
    have h4 : finrank K (Module.Dual K (Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K)) =
        finrank K (Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K) := Subspace.dual_finrank_eq
    rw [hrange]
    rw [hkerμ, h3] at h1
    omega
  · -- the decoding functionals `ψ_{uw}`
    intro u w
    let μ : Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K →ₗ[K] L :=
      ev.toLinearMap ∘ₗ bilinPolyL
    have hμ : ∀ Φ, μ Φ = ev (bilinPoly Φ) := fun _ => rfl
    have hμsingle : ∀ a b, μ (Matrix.single a b 1) = xs a * ys b := hevs
    have hrange : Submodule.span K (Set.range xs) * Submodule.span K (Set.range ys) =
        LinearMap.range μ := by
      rw [Submodule.span_mul_span]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
        exact ⟨Matrix.single a b 1, hμsingle a b⟩
      · rintro _ ⟨Φ, rfl⟩
        rw [hμ, hev_bil]
        exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mul_mem_mul ⟨a, rfl⟩ ⟨b, rfl⟩))
    let g : Matrix (Fin p1 × Fin p2) (Fin p2 × Fin p3) K →ₗ[K] K :=
      (LinearMap.applyₗ (targetTensor (F := K) (p2 := p2) u w)) ∘ₗ frobDual
    have hg : ∀ Φ, g Φ = frobPairing Φ (targetTensor u w) := fun _ => rfl
    have hgker : LinearMap.ker μ ≤ LinearMap.ker g := by
      intro Φ hΦ
      rw [LinearMap.mem_ker] at hΦ ⊢
      rw [hg]; exact htarget Φ hΦ u w
    let ψ0 : ↥(LinearMap.range μ) →ₗ[K] K :=
      ((LinearMap.ker μ).liftQ g hgker) ∘ₗ μ.quotKerEquivRange.symm.toLinearMap
    have hψ0 : ∀ Φ (h : μ Φ ∈ LinearMap.range μ), ψ0 ⟨μ Φ, h⟩ = g Φ := by
      intro Φ h
      simp only [ψ0, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
        LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply,
        Submodule.liftQ_apply]
    refine ⟨ψ0 ∘ₗ (LinearEquiv.ofEq _ _ hrange).toLinearMap, fun u' v v' w' => ?_⟩
    have hmem : μ (Matrix.single (u', v) (v', w') 1) ∈ LinearMap.range μ := ⟨_, rfl⟩
    have hval : (LinearEquiv.ofEq _ _ hrange)
        ⟨xs (u', v) * ys (v', w'), Submodule.mul_mem_mul (Submodule.subset_span ⟨_, rfl⟩)
          (Submodule.subset_span ⟨_, rfl⟩)⟩ = ⟨μ (Matrix.single (u', v) (v', w') 1), hmem⟩ := by
      ext; simp [hμsingle]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    rw [hval, hψ0, hg, frobPairing_single_left]
    simp only [targetTensor, Matrix.of_apply]
    by_cases h : u = u' ∧ v = v' ∧ w = w'
    · obtain ⟨rfl, rfl, rfl⟩ := h; simp
    · rw [if_neg h, if_neg]
      rintro ⟨h1, h2, h3⟩; exact h ⟨h1.symm, h3, h2.symm⟩

/-- **Theorem 2(b) (Function-field reduction).**  Over an algebraically closed field `K`, if an
`N`-worker scheme has recovery threshold `K₀` and `N ≥ (K₀ - 1)Δ + 1`, then there are a subset
`Z ⊆ Σ̂_L` with prime vanishing ideal, `𝒲 ⊆ span(Z)`, `dim span(Z) ≤ K₀`, and a field
`L ⊇ K[Z]` in which `V₁ = span{x_{uv}}`, `V₂ = span{y_{vw}}` have dimensions `p₁p₂`, `p₂p₃`,
`dim(V₁V₂) = dim span(Z) ≤ K₀`, and `𝒲 ⊆ im(μ*)`. -/
theorem theorem_2b_function_field_reduction [IsAlgClosed K]
    (hB : SegreLinearSectionComponents K)
    (hp1 : 0 < p1) (hp2 : 0 < p2) (hp3 : 0 < p3) {N K0 : ℕ}
    (S : LinearCodedScheme K p1 p2 p3 N) (hS : S.HasRecoveryThreshold K0)
    (hN : (K0 - 1) * segreDegree (p1 * p2) (p2 * p3) + 1 ≤ N) :
    ∃ Z : Set (PtIdx p1 p2 p3 → K), (vanishingIdeal K Z).IsPrime ∧
      Z ⊆ segreSection S.globalSpan ∧ targetSubspace K p1 p2 p3 ≤ spanZ Z ∧
      finrank K (spanZ Z) ≤ K0 ∧
      ∃ (L : Type u) (_ : Field L) (_ : Algebra K L)
        (ev : MvPolynomial (PtIdx p1 p2 p3) K →ₐ[K] L),
        (∀ f, ev f = 0 ↔ f ∈ vanishingIdeal K Z) ∧
        LinearIndependent K (fun a : Fin p1 × Fin p2 => ev (X (.inl a))) ∧
        LinearIndependent K (fun b : Fin p2 × Fin p3 => ev (X (.inr b))) ∧
        finrank K ↥(Submodule.span K (Set.range fun a : Fin p1 × Fin p2 => ev (X (.inl a))) *
            Submodule.span K (Set.range fun b : Fin p2 × Fin p3 => ev (X (.inr b)))) =
          finrank K (spanZ Z) ∧
        ∀ (u : Fin p1) (w : Fin p3),
          ∃ ψ : ↥(Submodule.span K (Set.range fun a : Fin p1 × Fin p2 => ev (X (.inl a))) *
              Submodule.span K (Set.range fun b : Fin p2 × Fin p3 => ev (X (.inr b)))) →ₗ[K] K,
            ∀ (u' : Fin p1) (v v' : Fin p2) (w' : Fin p3),
              ψ ⟨ev (X (.inl (u', v))) * ev (X (.inr (v', w'))),
                Submodule.mul_mem_mul (Submodule.subset_span ⟨_, rfl⟩)
                  (Submodule.subset_span ⟨_, rfl⟩)⟩ =
                if u = u' ∧ v = v' ∧ w = w' then 1 else 0 := by
  obtain ⟨Z, hZ, hsub, hW, hdim⟩ := exists_component hB hp1 hp2 hp3 S hS hN
  obtain ⟨L, _, _, ev, hev⟩ := exists_coordRing_field Z hZ
  obtain ⟨h1, h2, h3, h4⟩ := functionField_core hp1 hp3 Z hW ev hev
  exact ⟨Z, hZ, hsub, hW, hdim, L, inferInstance, inferInstance, ev, hev, h1, h2, h3, h4⟩

end FunctionField

end InfoTheory.PaperProofs.CodedMatrixMultRecoveryThreshold
