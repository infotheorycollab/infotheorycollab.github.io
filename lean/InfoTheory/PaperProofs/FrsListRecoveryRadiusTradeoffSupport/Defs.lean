import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Core Definitions for Folded Reed–Solomon List-Recovery Radius Tradeoffs

Defines:
- Valid Folded Reed–Solomon (FRS) code parameters, encoding, and `(ρ, ℓ, L)`-list-recoverability
  (`paper/frs-list-recovery-radius-tradeoff/main.tex`, eqs. (1)–(2)).
- The Chen–Zhang target curve `Φ_{ℓ,a}(R)` and asymptotic worst-case optimal radius `ρ*(R, ℓ, a)`
  (eqs. (3)–(4)).
- Truncated top-`ℓ` collision excess `Δ_ℓ(S mod K)` and total collision excess `Δ_∞(S mod K)`
  (eq. (5)).
- Brascamp–Lieb (BL) feasibility, `C_BL(ℓ, S)`, `C_BL(ℓ, m; d₀)`, `C_BL(ℓ, m)`, and weak LP duality
  (eqs. (7)–(8)).
- Affine dimension `d₀`, affine redundancy `r`, and affine-relation spaces `R(S)`, `R_K(S)`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff

open Finset Module Polynomial

/-! ### 1. Folded Reed–Solomon Codes and List Recovery -/

/-- Valid parameters for a folded Reed–Solomon code `FRS_{q, γ, s}[n, k]` over a finite field `F`:
`s, n ≥ 1`, `1 ≤ k ≤ s * n`, `|F| > s * n`, `γ` generates `Fˣ` (order `|F| - 1`), and the
`s * n` evaluation points `{γ^j * α_i}` are pairwise distinct and nonzero. -/
structure ValidFRS (F : Type) [Field F] [Fintype F]
    (s n k : ℕ) (γ : F) (α : Fin n → F) : Prop where
  hs : 1 ≤ s
  hn : 1 ≤ n
  hk_pos : 1 ≤ k
  hk_le : k ≤ s * n
  hq : s * n < Fintype.card F
  hγ_ne : γ ≠ 0
  hγ_gen : orderOf γ = Fintype.card F - 1
  hα_ne : ∀ i : Fin n, α i ≠ 0
  hdistinct : Function.Injective (fun p : Fin n × Fin s => γ ^ p.2.val * α p.1)

/-- Folded Reed–Solomon encoding of `f ∈ F[X]` at block `i` and fold coordinate `j`. -/
def frsCodeword {F : Type} [Field F] {s n : ℕ} (γ : F) (α : Fin n → F) (f : Polynomial F) :
    Fin n → (Fin s → F) :=
  fun i j => f.eval (γ ^ j.val * α i)

/-- Number of blocks `i ∈ Fin n` where codeword `c` misses input list `S i`. -/
def frsMissCount {F : Type} [DecidableEq F] {s n : ℕ}
    (c : Fin n → Fin s → F) (S : Fin n → Finset (Fin s → F)) : ℕ :=
  (Finset.univ.filter fun i => c i ∉ S i).card

/-- Number of blocks `i ∈ Fin n` where codeword `c` hits input list `S i`. -/
def frsHitCount {F : Type} [DecidableEq F] {s n : ℕ}
    (c : Fin n → Fin s → F) (S : Fin n → Finset (Fin s → F)) : ℕ :=
  (Finset.univ.filter fun i => c i ∈ S i).card

lemma frsMissCount_add_frsHitCount {F : Type} [DecidableEq F] {s n : ℕ}
    (c : Fin n → Fin s → F) (S : Fin n → Finset (Fin s → F)) :
    frsMissCount c S + frsHitCount c S = n := by
  unfold frsMissCount frsHitCount
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i => c i ∈ S i)
  simpa [Nat.add_comm] using h

/-- Distinct polynomials in `F[X]_{<k}` have distinct FRS codewords for valid parameters. -/
lemma frsCodeword_injective {F : Type} [Field F] [Fintype F] {s n k : ℕ}
    {γ : F} {α : Fin n → F} (hV : ValidFRS F s n k γ α) :
    Set.InjOn (frsCodeword (s := s) γ α) {f : Polynomial F | f ∈ Polynomial.degreeLT F k} := by
  intro f hf g hg hfg
  by_contra hne
  have hsub_ne : f - g ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (f - g).degree < k := by
    have hmem : f - g ∈ Polynomial.degreeLT F k := (Polynomial.degreeLT F k).sub_mem hf hg
    exact (Polynomial.mem_degreeLT.mp hmem)
  have hnatdeg : (f - g).natDegree < k := by
    rw [Polynomial.degree_eq_natDegree hsub_ne] at hdeg
    exact_mod_cast hdeg
  have hroot : ∀ p : Fin n × Fin s, (f - g).IsRoot (γ ^ p.2.val * α p.1) := by
    intro p
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, sub_eq_zero]
    exact congrFun (congrFun hfg p.1) p.2
  classical
  let pts : Finset F := Finset.univ.image (fun p : Fin n × Fin s => γ ^ p.2.val * α p.1)
  have hcard_pts : pts.card = s * n := by
    rw [Finset.card_image_of_injective _ hV.hdistinct, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
  have hsub_roots : pts.val ⊆ (f - g).roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    rcases hx with ⟨p, _, rfl⟩
    exact (Polynomial.mem_roots hsub_ne).mpr (hroot p)
  have hle : pts.card ≤ (f - g).roots.card := by
    have := Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub_roots)
    simpa using this
  have hroots_le : (f - g).roots.card ≤ (f - g).natDegree := Polynomial.card_roots' (f - g)
  have hk_le := hV.hk_le
  omega

/-- A valid FRS code `FRS_{q, γ, s}[n, k]` is `(ρ, ℓ, L)`-list-recoverable if for every tuple of
input lists `S_1, ..., S_n ⊆ F^s` of size at most `ℓ`, at most `L` codewords of degree `< k`
miss at most `ρ * n` blocks. -/
def IsFRSListRecoverable (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (s n k : ℕ) (γ : F) (α : Fin n → F) (ρ : ℝ) (ℓ L : ℕ) : Prop :=
  ∀ S : Fin n → Finset (Fin s → F), (∀ i, (S i).card ≤ ℓ) →
    ∀ Mset : Finset (Polynomial F),
      (∀ f ∈ Mset, f ∈ Polynomial.degreeLT F k) →
      (∀ f ∈ Mset, (frsMissCount (frsCodeword γ α f) S : ℝ) ≤ ρ * n) →
      Mset.card ≤ L

/-- The Chen–Zhang conjectured formula `Φ_{ℓ,a}(R) = (1 - ℓ / ℓ^a) * (1 - a * R / (a - 1))`. -/
def Phi (ℓ a : ℕ) (R : ℝ) : ℝ :=
  (1 - (ℓ : ℝ) / ((ℓ ^ a : ℕ) : ℝ)) * (1 - (a : ℝ) * R / ((a : ℝ) - 1))

/-- The set of asymptotically achievable list-recovery radii in `[0, 1)` for rate `R` and `(ℓ, a)`. -/
def AchievableRadii (R : ℝ) (ℓ a : ℕ) : Set ℝ :=
  {ρ : ℝ | 0 ≤ ρ ∧ ρ < 1 ∧
    ∃ s₀ : ℕ, ∀ s ≥ s₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (γ : F) (α : Fin n → F),
        ValidFRS F s n ⌊R * (s : ℝ) * (n : ℝ)⌋₊ γ α →
        IsFRSListRecoverable F s n ⌊R * (s : ℝ) * (n : ℝ)⌋₊ γ α ρ ℓ (ℓ ^ a - 1)}

/-- Asymptotic worst-case optimal list-recovery radius `ρ*(R, ℓ, a)` (eq. (4)). -/
def rhoStar (R : ℝ) (ℓ a : ℕ) : ℝ :=
  sSup (AchievableRadii R ℓ a)

lemma achievableRadii_bddAbove (R : ℝ) (ℓ a : ℕ) : BddAbove (AchievableRadii R ℓ a) :=
  ⟨1, fun _ h => le_of_lt h.2.1⟩

lemma achievableRadii_downward {R : ℝ} {ℓ a : ℕ} {ρ₁ ρ₂ : ℝ}
    (h1 : 0 ≤ ρ₁) (hle : ρ₁ ≤ ρ₂) (h2 : ρ₂ ∈ AchievableRadii R ℓ a) :
    ρ₁ ∈ AchievableRadii R ℓ a := by
  refine ⟨h1, lt_of_le_of_lt hle h2.2.1, ?_⟩
  rcases h2.2.2 with ⟨s₀, hs₀⟩
  refine ⟨s₀, fun s hs => ?_⟩
  rcases hs₀ s hs with ⟨n₀, hn₀⟩
  refine ⟨n₀, fun n hn F _ _ _ γ α hV S hS Mset hM hmiss => ?_⟩
  refine hn₀ n hn F γ α hV S hS Mset hM (fun f hf => ?_)
  exact le_trans (hmiss f hf) (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg n))

lemma le_rhoStar_of_forall_lt {R : ℝ} {ℓ a : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ ρ, 0 ≤ ρ → ρ < B → ρ < 1 → ρ ∈ AchievableRadii R ℓ a) :
    min B 1 ≤ rhoStar R ℓ a := by
  by_cases hB0 : B = 0
  · subst hB0
    have h0 : (0 : ℝ) ∈ AchievableRadii R ℓ a → 0 ≤ rhoStar R ℓ a := fun hm =>
      le_csSup (achievableRadii_bddAbove R ℓ a) hm
    simp only [min_eq_left (zero_le_one : (0 : ℝ) ≤ 1)]
    by_cases hne : (AchievableRadii R ℓ a).Nonempty
    · obtain ⟨x, hx⟩ := hne
      exact le_trans hx.1 (le_csSup (achievableRadii_bddAbove R ℓ a) hx)
    · rw [rhoStar, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
  · have hBpos : 0 < B := lt_of_le_of_ne hB (Ne.symm hB0)
    have hmin_pos : 0 < min B 1 := lt_min hBpos zero_lt_one
    apply le_of_forall_pos_le_add
    intro ε hε
    let ρ := max 0 (min B 1 - ε / 2)
    have hρ0 : 0 ≤ ρ := le_max_left _ _
    have hρlt_min : ρ < min B 1 := by
      apply max_lt hmin_pos
      linarith
    have hρmem : ρ ∈ AchievableRadii R ℓ a :=
      h ρ hρ0 (lt_of_lt_of_le hρlt_min (min_le_left _ _))
        (lt_of_lt_of_le hρlt_min (min_le_right _ _))
    have hle : ρ ≤ rhoStar R ℓ a := le_csSup (achievableRadii_bddAbove R ℓ a) hρmem
    have h1 : min B 1 - ε / 2 ≤ ρ := le_max_right _ _
    linarith

lemma rhoStar_le_of_not_achievable {R : ℝ} {ℓ a : ℕ} {U : ℝ} (hU : 0 ≤ U)
    (h : ∀ ρ, U < ρ → ρ < 1 → ρ ∉ AchievableRadii R ℓ a) :
    rhoStar R ℓ a ≤ U := by
  by_cases hne : (AchievableRadii R ℓ a).Nonempty
  · apply csSup_le hne
    intro ρ hρ
    by_contra hgt
    push Not at hgt
    exact h ρ hgt hρ.2.1 hρ
  · rw [rhoStar, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact hU

/-! ### 2. Collision Excess `Δ_ℓ` and `Δ_∞` -/

section CollisionExcess

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Total collision excess `Δ_∞(S mod K) = |S| - |S mod K|`. -/
def deltaInf (S : Finset V) (K : Submodule F V) : ℕ :=
  letI := Classical.decEq (V ⧸ K)
  S.card - (S.image K.mkQ).card

/-- Fiber size of `S` at coset `q ∈ V ⧸ K`. -/
def fiberCard (S : Finset V) (K : Submodule F V) (q : V ⧸ K) : ℕ :=
  letI := Classical.decEq (V ⧸ K)
  (S.filter fun p => K.mkQ p = q).card

/-- Truncated top-`ℓ` collision excess `Δ_ℓ(S mod K)` (eq. (5)), defined equivalently as the
maximum of `∑_{q ∈ T} (f_q - 1)` over all subsets `T ⊆ S mod K` of size at most `ℓ`. -/
def deltaEll (ℓ : ℕ) (S : Finset V) (K : Submodule F V) : ℕ :=
  letI := Classical.decEq (V ⧸ K)
  ((S.image K.mkQ).powerset.filter fun T => T.card ≤ ℓ).sup
    fun T => ∑ q ∈ T, (fiberCard S K q - 1)

lemma fiberCard_pos {S : Finset V} {K : Submodule F V} {q : V ⧸ K}
    (hq : letI := Classical.decEq (V ⧸ K); q ∈ S.image K.mkQ) :
    1 ≤ fiberCard S K q := by
  classical
  rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
  exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩

lemma sum_fiberCard_eq_card (S : Finset V) (K : Submodule F V) :
    letI := Classical.decEq (V ⧸ K)
    ∑ q ∈ S.image K.mkQ, fiberCard S K q = S.card := by
  classical
  unfold fiberCard
  exact (Finset.card_eq_sum_card_image K.mkQ S).symm

lemma sum_fiberCard_sub_one_eq_deltaInf (S : Finset V) (K : Submodule F V) :
    letI := Classical.decEq (V ⧸ K)
    ∑ q ∈ S.image K.mkQ, (fiberCard S K q - 1) = deltaInf S K := by
  classical
  have hle : ∀ q ∈ S.image K.mkQ, 1 ≤ fiberCard S K q := fun q hq => fiberCard_pos hq
  have hsum : ∑ q ∈ S.image K.mkQ, (fiberCard S K q - 1) + (S.image K.mkQ).card = S.card := by
    have h1 : ∑ q ∈ S.image K.mkQ, (fiberCard S K q - 1) + ∑ _q ∈ S.image K.mkQ, 1 =
        ∑ q ∈ S.image K.mkQ, fiberCard S K q := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q hq => ?_
      exact Nat.sub_add_cancel (hle q hq)
    simpa [sum_fiberCard_eq_card] using h1
  unfold deltaInf
  omega

lemma le_deltaEll_of_subset {ℓ : ℕ} {S : Finset V} {K : Submodule F V}
    (T : Finset (V ⧸ K))
    (hT_sub : letI := Classical.decEq (V ⧸ K); T ⊆ S.image K.mkQ)
    (hT_card : T.card ≤ ℓ) :
    ∑ q ∈ T, (fiberCard S K q - 1) ≤ deltaEll ℓ S K := by
  classical
  unfold deltaEll
  exact Finset.le_sup (f := fun T => ∑ q ∈ T, (fiberCard S K q - 1))
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT_sub, hT_card⟩)

lemma deltaEll_le_iff {ℓ : ℕ} {S : Finset V} {K : Submodule F V} {B : ℕ} :
    deltaEll ℓ S K ≤ B ↔
      ∀ T : Finset (V ⧸ K),
        (letI := Classical.decEq (V ⧸ K); T ⊆ S.image K.mkQ) →
        T.card ≤ ℓ →
        ∑ q ∈ T, (fiberCard S K q - 1) ≤ B := by
  classical
  unfold deltaEll
  rw [Finset.sup_le_iff]
  constructor
  · intro h T hsub hcard
    exact h T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hcard⟩)
  · intro h T hT
    rcases Finset.mem_filter.mp hT with ⟨hpow, hcard⟩
    exact h T (Finset.mem_powerset.mp hpow) hcard

lemma deltaEll_le_deltaInf (ℓ : ℕ) (S : Finset V) (K : Submodule F V) :
    deltaEll ℓ S K ≤ deltaInf S K := by
  classical
  rw [deltaEll_le_iff]
  intro T hsub _
  rw [← sum_fiberCard_sub_one_eq_deltaInf]
  exact Finset.sum_le_sum_of_subset hsub

lemma deltaEll_le_card_sub_one (ℓ : ℕ) (S : Finset V) (K : Submodule F V) :
    deltaEll ℓ S K ≤ S.card - 1 := by
  classical
  by_cases hS : S.Nonempty
  · have hpos : 1 ≤ (S.image K.mkQ).card := Finset.card_pos.mpr (hS.image K.mkQ)
    have h1 := deltaEll_le_deltaInf ℓ S K
    unfold deltaInf at h1
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    have h1 := deltaEll_le_deltaInf ℓ ∅ K
    unfold deltaInf at h1
    simpa using h1

lemma deltaEll_mono {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) (S : Finset V) (K : Submodule F V) :
    deltaEll ℓ₁ S K ≤ deltaEll ℓ₂ S K := by
  classical
  rw [deltaEll_le_iff]
  intro T hsub hcard
  exact le_deltaEll_of_subset T hsub (le_trans hcard h)

lemma deltaEll_zero (S : Finset V) (K : Submodule F V) :
    deltaEll 0 S K = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  rw [deltaEll_le_iff]
  intro T _ hcard
  have hT : T = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
  simp [hT]

/-- Translation invariance of `Δ_∞`. -/
lemma deltaInf_translate (S : Finset V) (K : Submodule F V) (v : V) :
    letI := Classical.decEq V
    deltaInf (S.image (· + v)) K = deltaInf S K := by
  classical
  unfold deltaInf
  have h1 : (S.image (· + v)).card = S.card :=
    Finset.card_image_of_injective _ (add_left_injective v)
  have h2 : ((S.image (· + v)).image K.mkQ).card = (S.image K.mkQ).card := by
    rw [Finset.image_image]
    have hcomp : (K.mkQ ∘ (· + v)) = ((· + K.mkQ v) ∘ K.mkQ) := by
      ext x; simp [map_add]
    rw [hcomp, ← Finset.image_image]
    exact Finset.card_image_of_injective _ (add_left_injective (K.mkQ v))
  rw [h1, h2]

/-- Translation invariance of `Δ_ℓ`. -/
lemma deltaEll_translate (ℓ : ℕ) (S : Finset V) (K : Submodule F V) (v : V) :
    letI := Classical.decEq V
    deltaEll ℓ (S.image (· + v)) K = deltaEll ℓ S K := by
  classical
  have hfib : ∀ q : V ⧸ K,
      fiberCard (S.image (· + v)) K (q + K.mkQ v) = fiberCard S K q := by
    intro q
    unfold fiberCard
    have hfilt : (S.image (· + v)).filter (fun p => K.mkQ p = q + K.mkQ v) =
        (S.filter (fun p => K.mkQ p = q)).image (· + v) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hq⟩
        refine ⟨p, ⟨hp, ?_⟩, rfl⟩
        rw [map_add] at hq
        exact add_right_cancel hq
      · rintro ⟨p, ⟨hp, hq⟩, rfl⟩
        exact ⟨⟨p, hp, rfl⟩, by rw [map_add, hq]⟩
    rw [hfilt, Finset.card_image_of_injective _ (add_left_injective v)]
  apply le_antisymm
  · rw [deltaEll_le_iff]
    intro T hsub hcard
    let T' : Finset (V ⧸ K) := T.image (· - K.mkQ v)
    have hT'_sub : T' ⊆ S.image K.mkQ := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
      have := hsub hq'
      rcases Finset.mem_image.mp this with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      exact Finset.mem_image.mpr ⟨p, hp, by simp [map_add]⟩
    have hT'_card : T'.card ≤ ℓ := le_trans Finset.card_image_le hcard
    have hsum : ∑ q ∈ T, (fiberCard (S.image (· + v)) K q - 1) =
        ∑ q' ∈ T', (fiberCard S K q' - 1) := by
      rw [Finset.sum_image (fun a _ b _ h => sub_left_injective h)]
      refine Finset.sum_congr rfl fun q _ => ?_
      have := hfib (q - K.mkQ v)
      simpa [sub_add_cancel] using congrArg (· - 1) this
    rw [hsum]
    exact le_deltaEll_of_subset T' hT'_sub hT'_card
  · rw [deltaEll_le_iff]
    intro T hsub hcard
    let T' : Finset (V ⧸ K) := T.image (· + K.mkQ v)
    have hT'_sub : T' ⊆ (S.image (· + v)).image K.mkQ := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
      rcases Finset.mem_image.mp (hsub hq') with ⟨p, hp, rfl⟩
      exact Finset.mem_image.mpr ⟨p + v, Finset.mem_image.mpr ⟨p, hp, rfl⟩, by simp [map_add]⟩
    have hT'_card : T'.card ≤ ℓ := le_trans Finset.card_image_le hcard
    have hsum : ∑ q ∈ T, (fiberCard S K q - 1) =
        ∑ q' ∈ T', (fiberCard (S.image (· + v)) K q' - 1) := by
      rw [Finset.sum_image (fun a _ b _ h => add_left_injective _ h)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hfib q]
    rw [hsum]
    exact le_deltaEll_of_subset T' hT'_sub hT'_card

end CollisionExcess

/-! ### 3. Brascamp–Lieb Feasibility, `C_BL`, and Weak LP Duality -/

section BrascampLieb

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- A finite weighted system of subspaces `(K_i, w_i)_{i ∈ ι}` on `V` is Brascamp–Lieb feasible
if `w_i ≥ 0` and `∑_i w_i * dim(K_i ∩ U) ≤ dim(U)` for every subspace `U ≤ V`. -/
def BLFeasible {ι : Type*} [Fintype ι] (K : ι → Submodule F V) (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧
  ∀ U : Submodule F V, ∑ i : ι, w i * (finrank F ↥(K i ⊓ U) : ℝ) ≤ (finrank F U : ℝ)

/-- Affine span of `S - S` inside `V`. -/
def affDiffSpan (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (S : Finset V) : Submodule F V :=
  Submodule.span F {v : V | ∃ p ∈ S, ∃ q ∈ S, v = p - q}

/-- Affine dimension `d₀(S) = dim(span(S - S))`. -/
def affDim (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (S : Finset V) : ℕ :=
  finrank F (affDiffSpan F S)

/-- Affine redundancy `r(S) = |S| - 1 - d₀(S)`. -/
def affRedundancy (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (S : Finset V) : ℕ :=
  S.card - 1 - affDim F S

/-- `C_BL(ℓ, S)`: supremum of `∑_i w_i Δ_ℓ(S mod K_i)` over all BL-feasible systems on `V`. -/
def CBLSet (ℓ : ℕ) (S : Finset V) : Set ℝ :=
  {x : ℝ | ∃ (N : ℕ) (K : Fin N → Submodule F V) (w : Fin N → ℝ),
    BLFeasible K w ∧ x = ∑ i : Fin N, w i * (deltaEll ℓ S (K i) : ℝ)}

def CBLInfSet (S : Finset V) : Set ℝ :=
  {x : ℝ | ∃ (N : ℕ) (K : Fin N → Submodule F V) (w : Fin N → ℝ),
    BLFeasible K w ∧ x = ∑ i : Fin N, w i * (deltaInf S (K i) : ℝ)}

/-- Supremum `C_BL(ℓ, S)` over all finite BL-feasible systems on `V`. -/
def CBL (ℓ : ℕ) (S : Finset V) : ℝ :=
  sSup (CBLSet (F := F) ℓ S)

/-- Supremum `C_BL(∞, S)` over all finite BL-feasible systems on `V`. -/
def CBLInf (S : Finset V) : ℝ :=
  sSup (CBLInfSet (F := F) S)

omit [FiniteDimensional F V] in
lemma cblSet_nonempty (ℓ : ℕ) (S : Finset V) : (CBLSet (F := F) ℓ S).Nonempty := by
  refine ⟨0, 0, Fin.elim0, Fin.elim0, ⟨fun i => i.elim0, fun U => ?_⟩, by simp⟩
  simp

omit [FiniteDimensional F V] in
lemma cblInfSet_nonempty (S : Finset V) : (CBLInfSet (F := F) S).Nonempty := by
  refine ⟨0, 0, Fin.elim0, Fin.elim0, ⟨fun i => i.elim0, fun U => ?_⟩, by simp⟩
  simp

/-- A dual certificate for `Δ_ℓ(S mod ·)` on `V` (eq. (7)). -/
structure DualCert (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (ℓ : ℕ) (S : Finset V) where
  J : ℕ
  U : Fin J → Submodule F V
  lam : Fin J → ℝ
  hlam_nonneg : ∀ j, 0 ≤ lam j
  hcover : ∀ K : Submodule F V,
    (deltaEll ℓ S K : ℝ) ≤ ∑ j : Fin J, lam j * (finrank F ↥(K ⊓ U j) : ℝ)

/-- A dual certificate for `Δ_∞(S mod ·)` on `V`. -/
structure DualCertInf (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (S : Finset V) where
  J : ℕ
  U : Fin J → Submodule F V
  lam : Fin J → ℝ
  hlam_nonneg : ∀ j, 0 ≤ lam j
  hcover : ∀ K : Submodule F V,
    (deltaInf S K : ℝ) ≤ ∑ j : Fin J, lam j * (finrank F ↥(K ⊓ U j) : ℝ)

def DualCert.cost {ℓ : ℕ} {S : Finset V} (D : DualCert F ℓ S) : ℝ :=
  ∑ j : Fin D.J, D.lam j * (finrank F (D.U j) : ℝ)

def DualCertInf.cost {S : Finset V} (D : DualCertInf F S) : ℝ :=
  ∑ j : Fin D.J, D.lam j * (finrank F (D.U j) : ℝ)

/-- Weak BL LP duality (eq. (8)) for `Δ_ℓ`. -/
theorem weak_duality {ℓ : ℕ} {S : Finset V} (D : DualCert F ℓ S)
    {ι : Type*} [Fintype ι] {K : ι → Submodule F V} {w : ι → ℝ} (hBL : BLFeasible K w) :
    ∑ i : ι, w i * (deltaEll ℓ S (K i) : ℝ) ≤ D.cost := by
  calc
    ∑ i : ι, w i * (deltaEll ℓ S (K i) : ℝ)
        ≤ ∑ i : ι, w i * (∑ j : Fin D.J, D.lam j * (finrank F ↥(K i ⊓ D.U j) : ℝ)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left (D.hcover (K i)) (hBL.1 i)
    _ = ∑ j : Fin D.J, D.lam j * (∑ i : ι, w i * (finrank F ↥(K i ⊓ D.U j) : ℝ)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ j : Fin D.J, D.lam j * (finrank F (D.U j) : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left (hBL.2 (D.U j)) (D.hlam_nonneg j)

/-- Weak BL LP duality for `Δ_∞`. -/
theorem weak_duality_inf {S : Finset V} (D : DualCertInf F S)
    {ι : Type*} [Fintype ι] {K : ι → Submodule F V} {w : ι → ℝ} (hBL : BLFeasible K w) :
    ∑ i : ι, w i * (deltaInf S (K i) : ℝ) ≤ D.cost := by
  calc
    ∑ i : ι, w i * (deltaInf S (K i) : ℝ)
        ≤ ∑ i : ι, w i * (∑ j : Fin D.J, D.lam j * (finrank F ↥(K i ⊓ D.U j) : ℝ)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left (D.hcover (K i)) (hBL.1 i)
    _ = ∑ j : Fin D.J, D.lam j * (∑ i : ι, w i * (finrank F ↥(K i ⊓ D.U j) : ℝ)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ j : Fin D.J, D.lam j * (finrank F (D.U j) : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          exact mul_le_mul_of_nonneg_left (hBL.2 (D.U j)) (D.hlam_nonneg j)

lemma cbl_le_of_dual {ℓ : ℕ} {S : Finset V} (D : DualCert F ℓ S) :
    CBL (F := F) ℓ S ≤ D.cost := by
  apply csSup_le (cblSet_nonempty ℓ S)
  rintro x ⟨N, K, w, hBL, rfl⟩
  exact weak_duality D hBL

lemma cblInf_le_of_dual {S : Finset V} (D : DualCertInf F S) :
    CBLInf (F := F) S ≤ D.cost := by
  apply csSup_le (cblInfSet_nonempty S)
  rintro x ⟨N, K, w, hBL, rfl⟩
  exact weak_duality_inf D hBL

omit [FiniteDimensional F V] in
lemma cbl_le_cblInf (ℓ : ℕ) (S : Finset V) (hBdd : BddAbove (CBLInfSet (F := F) S)) :
    CBL (F := F) ℓ S ≤ CBLInf (F := F) S := by
  apply csSup_le (cblSet_nonempty ℓ S)
  rintro x ⟨N, K, w, hBL, rfl⟩
  have hle : ∑ i : Fin N, w i * (deltaEll ℓ S (K i) : ℝ) ≤
      ∑ i : Fin N, w i * (deltaInf S (K i) : ℝ) := by
    refine Finset.sum_le_sum fun i _ => ?_
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (deltaEll_le_deltaInf ℓ S (K i))) (hBL.1 i)
  exact le_trans hle (le_csSup hBdd ⟨N, K, w, hBL, rfl⟩)

omit [FiniteDimensional F V] in
lemma cbl_le_of_bound {ℓ : ℕ} {S : Finset V} {B : ℝ}
    (h : ∀ (N : ℕ) (K : Fin N → Submodule F V) (w : Fin N → ℝ),
      BLFeasible K w → ∑ i : Fin N, w i * (deltaEll ℓ S (K i) : ℝ) ≤ B) :
    CBL (F := F) ℓ S ≤ B := by
  apply csSup_le (cblSet_nonempty ℓ S)
  rintro x ⟨N, K, w, hBL, rfl⟩
  exact h N K w hBL

omit [FiniteDimensional F V] in
lemma cbl_bddAbove_of_bound {ℓ : ℕ} {S : Finset V} {B : ℝ}
    (h : ∀ (N : ℕ) (K : Fin N → Submodule F V) (w : Fin N → ℝ),
      BLFeasible K w → ∑ i : Fin N, w i * (deltaEll ℓ S (K i) : ℝ) ≤ B) :
    BddAbove (CBLSet (F := F) ℓ S) := by
  refine ⟨B, ?_⟩
  rintro x ⟨N, K, w, hBL, rfl⟩
  exact h N K w hBL

end BrascampLieb

end InfoTheory.PaperProofs.FrsListRecoveryRadiusTradeoff
