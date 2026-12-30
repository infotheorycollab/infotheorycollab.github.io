import InfoTheory.PaperProofs.SphericalCodeEntropyBarriersSupport.CitedInputs
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Integral

/-!
# Proposition 1: Exact Conflict-Probability Variational Identity

We prove Proposition 1 from first principles (zero cited inputs):
- Every spherical code `C ⊂ S^{n-1}` with pairwise inner products `≤ s < 1` has cardinality
  uniformly bounded by a finite constant depending only on `(n, s)` (via compactness of `S^{n-1}`).
- The Caro–Wei inequality `∑_i 1 / (1 + deg(i)) ≤ α(G)` for every finite simple graph on `Fin N`.
- For every Borel probability measure `P` on `S^{n-1}`, `p_s(P) ≥ 1 / M(n, s) > 0`.
- Attainment by `Unif(C)` for any maximum-size spherical code `C`, yielding
  `log M(n, s) = sSup {-log p_s(P) | P ∈ P(S^{n-1})}`.
-/

namespace InfoTheory.PaperProofs.SphericalCodeEntropyBarriers

open MeasureTheory MeasureTheory.Measure Set Real Filter Finset
open scoped ENNReal InnerProductSpace BigOperators

/-- A finite spherical code in `Euc n` with inner-product threshold `s`. -/
def IsSphericalCode (n : ℕ) (s : ℝ) (C : Finset (Euc n)) : Prop :=
  (∀ x ∈ C, ‖x‖ = 1) ∧ (∀ x ∈ C, ∀ y ∈ C, x ≠ y → ⟪x, y⟫_ℝ ≤ s)

/-- Distinct points of a spherical code at threshold `s < 1` have Euclidean distance at least
`√(2(1 - s))`. -/
theorem sphericalCode_dist_ge {n : ℕ} {s : ℝ} {C : Finset (Euc n)}
    (hC : IsSphericalCode n s C) {x y : Euc n} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    Real.sqrt (2 * (1 - s)) ≤ dist x y := by
  rw [dist_eq_norm]
  have h1 : ‖x‖ = 1 := hC.1 x hx
  have h2 : ‖y‖ = 1 := hC.1 y hy
  have h3 : ⟪x, y⟫_ℝ ≤ s := hC.2 x hx y hy hxy
  have hsq : 2 * (1 - s) ≤ ‖x - y‖ ^ 2 := by
    rw [norm_sub_sq_real, h1, h2]
    linarith
  exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hsq⟩

/-- Compactness of the unit sphere `S^{n-1}` implies a uniform finite upper bound on the
cardinality of any spherical code with threshold `s < 1`. -/
theorem sphericalCode_card_bounded (n : ℕ) {s : ℝ} (hs : s < 1) :
    ∃ B : ℕ, ∀ C : Finset (Euc n), IsSphericalCode n s C → C.card ≤ B := by
  let r : ℝ := Real.sqrt (2 * (1 - s)) / 2
  have hr : 0 < r := by
    dsimp [r]
    exact div_pos (Real.sqrt_pos.mpr (by linarith)) two_pos
  have hcomp : IsCompact (Metric.sphere (0 : Euc n) 1) := isCompact_sphere 0 1
  obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover (fun x : Euc n => Metric.ball x r)
    (fun _ => Metric.isOpen_ball) (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr⟩)
  refine ⟨F.card, fun C hC => ?_⟩
  have hex : ∀ x ∈ C, ∃ y ∈ F, x ∈ Metric.ball y r := by
    intro x hx
    have hxs : x ∈ Metric.sphere (0 : Euc n) 1 := by
      simp [Metric.mem_sphere, hC.1 x hx]
    have hxF := hF hxs
    simp only [Set.mem_iUnion, exists_prop] at hxF
    exact hxF
  choose f hfF hfx using hex
  refine Finset.card_le_card_of_injOn (fun x => if hx : x ∈ C then f x hx else 0)
    (fun x hx => by
      simp only [Finset.mem_coe] at hx ⊢
      simp [hx, hfF x hx]) ?_
  intro x₁ hx₁ x₂ hx₂ heq
  simp only [Finset.mem_coe] at hx₁ hx₂
  simp only [hx₁, hx₂, ↓reduceDIte] at heq
  by_contra hne
  have hdist := sphericalCode_dist_ge hC hx₁ hx₂ hne
  have h1 : dist x₁ (f x₁ hx₁) < r := Metric.mem_ball.mp (hfx x₁ hx₁)
  have h2 : dist x₂ (f x₁ hx₁) < r := by rw [heq]; exact Metric.mem_ball.mp (hfx x₂ hx₂)
  have htri : dist x₁ x₂ ≤ dist x₁ (f x₁ hx₁) + dist (f x₁ hx₁) x₂ := dist_triangle _ _ _
  rw [dist_comm (f x₁ hx₁) x₂] at htri
  dsimp [r] at h1 h2
  linarith

/-- For `n ≥ 1`, there exists at least a 1-element spherical code. -/
theorem exists_nonempty_sphericalCode {n : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    ∃ C : Finset (Euc n), IsSphericalCode n s C ∧ C.card = 1 := by
  let e0 : Euc n := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  refine ⟨{e0}, ⟨?_, ?_⟩, Finset.card_singleton e0⟩
  · intro x hx
    rw [Finset.mem_singleton.mp hx]
    simp [e0]
  · intro x hx y hy hne
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hne
    exact absurd rfl hne

/-- The maximum cardinality `M(n, s)` of a spherical code on `S^{n-1}` at threshold `s`. -/
noncomputable def maxCodeSize (n : ℕ) (s : ℝ) : ℕ :=
  sSup {k : ℕ | ∃ C : Finset (Euc n), IsSphericalCode n s C ∧ C.card = k}

theorem maxCodeSize_ge_card {n : ℕ} {s : ℝ} (hs : s < 1) {C : Finset (Euc n)}
    (hC : IsSphericalCode n s C) : C.card ≤ maxCodeSize n s := by
  obtain ⟨B, hB⟩ := sphericalCode_card_bounded n hs
  have hbdd : BddAbove {k : ℕ | ∃ C : Finset (Euc n), IsSphericalCode n s C ∧ C.card = k} :=
    ⟨B, by rintro k ⟨C', hC', rfl⟩; exact hB C' hC'⟩
  exact le_csSup hbdd ⟨C, hC, rfl⟩

theorem exists_max_sphericalCode {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s < 1) :
    ∃ C : Finset (Euc n), IsSphericalCode n s C ∧ C.card = maxCodeSize n s := by
  obtain ⟨B, hB⟩ := sphericalCode_card_bounded n hs
  have hbdd : BddAbove {k : ℕ | ∃ C : Finset (Euc n), IsSphericalCode n s C ∧ C.card = k} :=
    ⟨B, by rintro k ⟨C', hC', rfl⟩; exact hB C' hC'⟩
  have hne : ({k : ℕ | ∃ C : Finset (Euc n), IsSphericalCode n s C ∧ C.card = k}).Nonempty := by
    obtain ⟨C, hC, hcard⟩ := exists_nonempty_sphericalCode hn s
    exact ⟨1, C, hC, hcard⟩
  exact Nat.sSup_mem hne hbdd

theorem maxCodeSize_pos {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : s < 1) :
    0 < maxCodeSize n s := by
  obtain ⟨C, hC, hcard⟩ := exists_nonempty_sphericalCode hn s
  have h1 := maxCodeSize_ge_card hs hC
  omega

/-! ### Self-contained proof of the Caro–Wei inequality -/

/-- A subset `S ⊆ Fin N` is independent for a symmetric irreflexive relation `adj`. -/
def IsIndepSet {N : ℕ} (adj : Fin N → Fin N → Prop) (S : Finset (Fin N)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ¬ adj i j

/-- For a permutation `σ` of `Fin N`, the set of vertices preceding all their neighbors in `σ`. -/
def permIndepSet {N : ℕ} (adj : Fin N → Fin N → Prop) [DecidableRel adj]
    (σ : Equiv.Perm (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter fun i => ∀ j : Fin N, adj i j → σ i < σ j

theorem permIndepSet_isIndep {N : ℕ} {adj : Fin N → Fin N → Prop} [DecidableRel adj]
    (hsym : ∀ i j, adj i j → adj j i) (σ : Equiv.Perm (Fin N)) :
    IsIndepSet adj (permIndepSet adj σ) := by
  intro i hi j hj hadj
  have hi' := (Finset.mem_filter.mp hi).2 j hadj
  have hj' := (Finset.mem_filter.mp hj).2 i (hsym i j hadj)
  exact lt_asymm hi' hj'

/-- Counting lemma: for any nonempty `A ⊆ Fin N` and `i ∈ A`, the number of permutations
`σ : Equiv.Perm (Fin N)` for which `σ i` is minimal on `A` equals `N! / |A|`. -/
private theorem card_perm_min_on {N : ℕ} (A : Finset (Fin N)) (i : Fin N) (hi : i ∈ A) :
    A.card * (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => ∀ j ∈ A, j ≠ i → σ i < σ j).card =
      Fintype.card (Equiv.Perm (Fin N)) := by
  let S (k : Fin N) : Finset (Equiv.Perm (Fin N)) :=
    Finset.univ.filter fun σ => ∀ j ∈ A, j ≠ k → σ k < σ j
  have hsame : ∀ k ∈ A, (S k).card = (S i).card := by
    intro k hk
    let τ : Equiv.Perm (Fin N) := Equiv.swap i k
    refine Finset.card_bij (fun σ _ => σ * τ) ?_ ?_ ?_
    · intro σ hσ
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      intro j hj hji
      have hτi : τ i = k := Equiv.swap_apply_left i k
      have hτj_mem : τ j ∈ A := by
        by_cases hjk : j = k
        · subst hjk; simpa [τ] using hi
        · by_cases hji' : j = i
          · exact absurd hji' hji
          · rwa [Equiv.swap_apply_of_ne_of_ne hji' hjk]
      have hτj_ne : τ j ≠ k := by
        intro heq
        exact hji (τ.injective (heq.trans hτi.symm))
      simpa [Equiv.Perm.mul_apply, hτi] using hσ (τ j) hτj_mem hτj_ne
    · intro σ₁ _ σ₂ _ h; exact mul_right_cancel h
    · intro σ hσ
      refine ⟨σ * τ, ?_, by simp [mul_assoc, τ]⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      intro j hj hjk
      have hτk : τ k = i := Equiv.swap_apply_right i k
      have hτj_mem : τ j ∈ A := by
        by_cases hji : j = i
        · subst hji; simpa [τ] using hk
        · by_cases hjk' : j = k
          · exact absurd hjk' hjk
          · rwa [Equiv.swap_apply_of_ne_of_ne hji hjk']
      have hτj_ne : τ j ≠ i := by
        intro heq
        exact hjk (τ.injective (heq.trans hτk.symm))
      simpa [Equiv.Perm.mul_apply, hτk] using hσ (τ j) hτj_mem hτj_ne
  have hdisj : Set.PairwiseDisjoint (A : Set (Fin N)) S := by
    intro k₁ hk₁ k₂ hk₂ hne
    change Disjoint (S k₁) (S k₂)
    rw [Finset.disjoint_left]
    intro σ h₁ h₂
    have c1 := (Finset.mem_filter.mp h₁).2 k₂ hk₂ hne.symm
    have c2 := (Finset.mem_filter.mp h₂).2 k₁ hk₁ hne
    exact lt_asymm c1 c2
  have hunion : A.biUnion S = Finset.univ := by
    ext σ
    simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
    obtain ⟨m, hm_mem, hm_le⟩ := Finset.exists_min_image A σ ⟨i, hi⟩
    refine ⟨m, hm_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj hjm => ?_⟩⟩
    exact lt_of_le_of_ne (hm_le j hj) (fun heq => hjm (σ.injective heq).symm)
  calc
    A.card * (S i).card = ∑ k ∈ A, (S k).card := by
      rw [Finset.sum_congr rfl hsame, Finset.sum_const, smul_eq_mul]
    _ = (A.biUnion S).card := (Finset.card_biUnion hdisj).symm
    _ = Fintype.card (Equiv.Perm (Fin N)) := by rw [hunion, Finset.card_univ]

/-- The Caro–Wei inequality: for any symmetric irreflexive relation `adj` on `Fin N` whose
independent sets all have cardinality `≤ M`, `∑ i, (1 + deg(i))⁻¹ ≤ M`. -/
theorem caro_wei {N M : ℕ} (adj : Fin N → Fin N → Prop) [DecidableRel adj]
    (hirr : ∀ i, ¬ adj i i) (hsym : ∀ i j, adj i j → adj j i)
    (hM : ∀ S : Finset (Fin N), IsIndepSet adj S → S.card ≤ M) :
    ∑ i : Fin N, (1 + ((Finset.univ.filter fun j => adj i j).card : ℝ))⁻¹ ≤ (M : ℝ) := by
  let P := Fintype.card (Equiv.Perm (Fin N))
  have hP : (0 : ℝ) < (P : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩
  have hcount : ∀ i : Fin N,
      (P : ℝ) * (1 + ((Finset.univ.filter fun j => adj i j).card : ℝ))⁻¹ =
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin N) => i ∈ permIndepSet adj σ).card : ℝ) := by
    intro i
    let A : Finset (Fin N) := insert i (Finset.univ.filter fun j => adj i j)
    have hiA : i ∈ A := Finset.mem_insert_self i _
    have hnot : i ∉ Finset.univ.filter (fun j => adj i j) := by simp [hirr i]
    have hAcard : (A.card : ℝ) = 1 + ((Finset.univ.filter fun j => adj i j).card : ℝ) := by
      rw [Finset.card_insert_of_notMem hnot]; push_cast; ring
    have hApos : (0 : ℝ) < (A.card : ℝ) := by rw [hAcard]; positivity
    have hfilt : (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => i ∈ permIndepSet adj σ) =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => ∀ j ∈ A, j ≠ i → σ i < σ j) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, permIndepSet, A, Finset.mem_insert]
      constructor
      · intro h j hj hji
        rcases hj with rfl | hj
        · exact absurd rfl hji
        · exact h j hj
      · intro h j hadj
        exact h j (Or.inr hadj) (fun hji => hirr i (hji ▸ hadj))
    rw [hfilt, ← hAcard]
    have hc := card_perm_min_on A i hiA
    have hcR : (A.card : ℝ) *
        ((Finset.univ.filter fun σ : Equiv.Perm (Fin N) => ∀ j ∈ A, j ≠ i → σ i < σ j).card : ℝ) =
        (P : ℝ) := by exact_mod_cast hc
    rw [mul_inv_eq_iff_eq_mul₀ hApos.ne', mul_comm, hcR]
  have hsum : (P : ℝ) * ∑ i : Fin N, (1 + ((Finset.univ.filter fun j => adj i j).card : ℝ))⁻¹ =
      ∑ σ : Equiv.Perm (Fin N), ((permIndepSet adj σ).card : ℝ) := by
    rw [Finset.mul_sum]
    simp_rw [hcount]
    have hswap :
        ∑ i : Fin N,
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin N) => i ∈ permIndepSet adj σ).card : ℝ) =
        ∑ σ : Equiv.Perm (Fin N), ((permIndepSet adj σ).card : ℝ) := by
      simp_rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
      rw [Finset.sum_comm]
      congr 1; ext σ
      simp [Finset.sum_boole]
    exact hswap
  have hbound : ∑ σ : Equiv.Perm (Fin N), ((permIndepSet adj σ).card : ℝ) ≤ (P : ℝ) * (M : ℝ) := by
    calc
      ∑ σ : Equiv.Perm (Fin N), ((permIndepSet adj σ).card : ℝ)
        ≤ ∑ _σ : Equiv.Perm (Fin N), (M : ℝ) := by
          apply Finset.sum_le_sum
          intro σ _
          exact_mod_cast hM _ (permIndepSet_isIndep hsym σ)
      _ = (P : ℝ) * (M : ℝ) := by simp [P]
  rw [← hsum] at hbound
  exact le_of_mul_le_mul_left hbound hP

/-! ### Applying Caro–Wei + Jensen to i.i.d. draws from any sphere law -/

/-- For any Borel probability measure `P` on `S^{n-1}`, the conflict probability satisfies
`1 / M(n, s) ≤ p_s(P)`. -/
theorem inv_maxCodeSize_le_conflict_prob {n : ℕ} (hn : 1 ≤ n) {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1)
    (P : Measure (Euc n)) [IsProbabilityMeasure P] (hP : ∀ᵐ x ∂P, ‖x‖ = 1) :
    (1 : ℝ) / (maxCodeSize n s : ℝ) ≤ (P.prod P (conflict s)).toReal := by
  let p : ℝ := (P.prod P (conflict s)).toReal
  have hp_pos : 0 < p := by
    have hpos := conflict_pos_of_unit P hs₀.le hs₁ hP
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)
  have hMpos : (0 : ℝ) < (maxCodeSize n s : ℝ) := by exact_mod_cast maxCodeSize_pos hn hs₁
  -- For every N ≥ 1, show N / (1 + (N - 1) * p) ≤ M(n, s).
  have hNbound : ∀ N : ℕ, 1 ≤ N → (N : ℝ) / (1 + ((N : ℝ) - 1) * p) ≤ (maxCodeSize n s : ℝ) := by
    intro N hN
    let μ : Measure (Fin N → Euc n) := Measure.pi (fun _ : Fin N => P)
    haveI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
    let deg : Fin N → (Fin N → Euc n) → ℝ := fun i X =>
      ∑ j ∈ Finset.univ.erase i, Set.indicator (conflict s) (fun _ => (1 : ℝ)) (X i, X j)
    -- Every coordinate X i has norm 1 a.e. under μ.
    have hXunit : ∀ᵐ X ∂μ, ∀ i : Fin N, ‖X i‖ = 1 := by
      rw [ae_all_iff]
      intro i
      have hmp : MeasurePreserving (Function.eval i) μ P :=
        measurePreserving_eval (fun _ : Fin N => P) i
      exact hmp.quasiMeasurePreserving.ae hP
    -- Pointwise Caro–Wei bound on the unit-norm event.
    have hcw_ae : ∀ᵐ X ∂μ,
        ∑ i : Fin N, (1 + deg i X)⁻¹ ≤ (maxCodeSize n s : ℝ) := by
      filter_upwards [hXunit] with X hX
      classical
      let adj : Fin N → Fin N → Prop := fun i j => i ≠ j ∧ s < ⟪X i, X j⟫_ℝ
      have hirr : ∀ i, ¬ adj i i := fun i h => h.1 rfl
      have hsym : ∀ i j, adj i j → adj j i := fun i j ⟨hne, hlt⟩ =>
        ⟨hne.symm, by rwa [real_inner_comm]⟩
      have hM : ∀ S : Finset (Fin N), IsIndepSet adj S → S.card ≤ maxCodeSize n s := by
        intro S hS
        have hinj : Set.InjOn X (S : Set (Fin N)) := by
          intro i hi j hj heq
          by_contra hne
          have hbad : adj i j := ⟨hne, by rw [heq, real_inner_self_eq_norm_sq, hX j]; linarith⟩
          exact hS i hi j hj hbad
        have hcode : IsSphericalCode n s (S.image X) := by
          refine ⟨?_, ?_⟩
          · intro x hx
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
            exact hX i
          · intro x hx y hy hxy
            obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
            have hne : i ≠ j := fun h => hxy (congrArg X h)
            by_contra hgt
            push_neg at hgt
            exact hS i hi j hj ⟨hne, hgt⟩
        calc
          S.card = (S.image X).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ maxCodeSize n s := maxCodeSize_ge_card hs₁ hcode
      have hcw := caro_wei adj hirr hsym hM
      refine le_trans (le_of_eq ?_) hcw
      congr 1; ext i
      congr 1; congr 1
      dsimp [deg]
      have hcard : ((Finset.univ.filter fun j => adj i j).card : ℝ) =
          ∑ j ∈ Finset.univ.erase i, Set.indicator (conflict s) (fun _ => (1 : ℝ)) (X i, X j) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hi0 : (if adj i i then (1 : ℝ) else 0) = 0 := if_neg (hirr i)
        rw [hi0, zero_add]
        apply Finset.sum_congr rfl
        intro j hj
        have hji : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        by_cases hlt : s < ⟪X i, X j⟫_ℝ
        · simp [adj, hji, hlt, Set.indicator, conflict]
        · simp [adj, hji, hlt, Set.indicator, conflict]
      exact hcard.symm
    -- Measurability and integrability of deg i and (1 + deg i)⁻¹.
    have hconf_meas : MeasurableSet (conflict (E := Euc n) s) :=
      (continuous_inner : Continuous (fun z : Euc n × Euc n => ⟪z.1, z.2⟫_ℝ)).measurable
        measurableSet_Ioi
    have hdeg_meas : ∀ i, Measurable (deg i) := by
      intro i
      apply Finset.measurable_sum
      intro j _
      exact (measurable_const.indicator hconf_meas).comp
        ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    have hdeg_nonneg : ∀ i X, 0 ≤ deg i X := by
      intro i X
      apply Finset.sum_nonneg
      intro j _
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hdeg_le : ∀ i X, deg i X ≤ (N : ℝ) := by
      intro i X
      calc
        deg i X ≤ ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => Set.indicator_le_self' (fun _ _ => zero_le_one) _
        _ ≤ ∑ _j : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => zero_le_one)
        _ = (N : ℝ) := by simp
    have hdeg_int : ∀ i, Integrable (deg i) μ := fun i =>
      Integrable.of_bound (hdeg_meas i).aestronglyMeasurable (N : ℝ)
        (ae_of_all μ fun X => by rw [Real.norm_of_nonneg (hdeg_nonneg i X)]; exact hdeg_le i X)
    have hinv_int : ∀ i, Integrable (fun X => (1 + deg i X)⁻¹) μ := fun i =>
      Integrable.of_bound
        ((measurable_const.add (hdeg_meas i)).inv).aestronglyMeasurable 1
        (ae_of_all μ fun X => by
          have h1 : (1 : ℝ) ≤ 1 + deg i X := by linarith [hdeg_nonneg i X]
          rw [Real.norm_of_nonneg (by positivity)]
          exact inv_le_one_of_one_le₀ h1)
    -- Compute E[deg i] = (N - 1) * p.
    have hdeg_exp : ∀ i : Fin N, (∫ X, deg i X ∂μ) = ((N : ℝ) - 1) * p := by
      intro i
      dsimp [deg]
      rw [integral_finsetSum]
      · have hterm : ∀ j ∈ Finset.univ.erase i,
            (∫ X, Set.indicator (conflict s) (fun _ => (1 : ℝ)) (X i, X j) ∂μ) = p := by
          intro j hj
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hmp : MeasurePreserving (fun X : Fin N → Euc n => (X i, X j)) μ (P.prod P) := by
            have hind : ProbabilityTheory.IndepFun (fun X : Fin N → Euc n => X i)
                (fun X : Fin N → Euc n => X j) μ :=
              (ProbabilityTheory.iIndepFun_pi (fun _ => aemeasurable_id)).indepFun hji.symm
            have hmap : μ.map (fun X : Fin N → Euc n => (X i, X j)) = P.prod P := by
              rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
                (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable] at hind
              rw [hind, (measurePreserving_eval (fun _ : Fin N => P) i).map_eq,
                (measurePreserving_eval (fun _ : Fin N => P) j).map_eq]
            exact ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j), hmap⟩
          have hmap : μ.map (fun X : Fin N → Euc n => (X i, X j)) = P.prod P := hmp.map_eq
          have hind_meas : Measurable (Set.indicator (conflict (E := Euc n) s) (fun _ => (1 : ℝ))) :=
            measurable_const.indicator hconf_meas
          have heq_int : (∫ X, Set.indicator (conflict s) (fun _ => (1 : ℝ)) (X i, X j) ∂μ) =
              ∫ z, Set.indicator (conflict s) (fun _ => (1 : ℝ)) z ∂(P.prod P) := by
            rw [← hmap, integral_map ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable
              hind_meas.aestronglyMeasurable]
          rw [heq_int, integral_indicator hconf_meas, setIntegral_const, smul_eq_mul, mul_one,
            measureReal_def]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
      · intro j _
        exact Integrable.of_bound
          ((measurable_const.indicator hconf_meas).comp
            ((measurable_pi_apply i).prodMk (measurable_pi_apply j))).aestronglyMeasurable 1
          (ae_of_all μ fun X => by
            rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)]
            exact Set.indicator_le_self' (fun _ _ => zero_le_one) _)
    -- Apply Jensen's inequality to the convex function t ↦ (1 + t)⁻¹ on [0, ∞).
    have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ => (1 + t)⁻¹) := by
      refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
      have hx0 : 0 ≤ x := Set.mem_Ici.mp hx
      have hy0 : 0 ≤ y := Set.mem_Ici.mp hy
      have h1x : 0 < 1 + x := by linarith
      have h1y : 0 < 1 + y := by linarith
      have h1xy : 0 < 1 + (a * x + b * y) := by nlinarith
      simp only [smul_eq_mul]
      have hdiff : 0 ≤ a * (1 + x)⁻¹ + b * (1 + y)⁻¹ - (1 + (a * x + b * y))⁻¹ := by
        have hident : a * (1 + x)⁻¹ + b * (1 + y)⁻¹ - (1 + (a * x + b * y))⁻¹ =
            a * b * (x - y) ^ 2 / ((1 + x) * (1 + y) * (1 + (a * x + b * y))) := by
          field_simp [h1x.ne', h1y.ne', h1xy.ne']
          have hb_eq : b = 1 - a := by linarith
          rw [hb_eq]; ring
        rw [hident]
        positivity
      linarith
    have hjensen : ∀ i : Fin N, (1 + ((N : ℝ) - 1) * p)⁻¹ ≤ ∫ X, (1 + deg i X)⁻¹ ∂μ := by
      intro i
      rw [← hdeg_exp i]
      exact hconv.map_integral_le
        (continuousOn_inv₀.comp (continuous_const.add continuous_id).continuousOn
          (fun t ht => by
            simp only [Set.mem_Ici] at ht
            change 1 + t ≠ 0
            linarith))
        isClosed_Ici (ae_of_all μ (hdeg_nonneg i)) (hdeg_int i) (hinv_int i)
    -- Integrate the Caro–Wei inequality over μ.
    have hint_le : (∫ X, ∑ i : Fin N, (1 + deg i X)⁻¹ ∂μ) ≤ (maxCodeSize n s : ℝ) := by
      calc
        (∫ X, ∑ i : Fin N, (1 + deg i X)⁻¹ ∂μ)
          ≤ ∫ _X, (maxCodeSize n s : ℝ) ∂μ :=
            integral_mono_ae (integrable_finsetSum _ fun i _ => hinv_int i)
              (integrable_const _) hcw_ae
        _ = (maxCodeSize n s : ℝ) := by simp
    rw [integral_finsetSum _ fun i _ => hinv_int i] at hint_le
    calc
      (N : ℝ) / (1 + ((N : ℝ) - 1) * p)
        = ∑ _i : Fin N, (1 + ((N : ℝ) - 1) * p)⁻¹ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ ∑ i : Fin N, ∫ X, (1 + deg i X)⁻¹ ∂μ := Finset.sum_le_sum fun i _ => hjensen i
      _ ≤ (maxCodeSize n s : ℝ) := hint_le
  -- Let N → ∞ to obtain 1 / p ≤ M(n, s), i.e., 1 / M(n, s) ≤ p.
  have h1p : 1 / p ≤ (maxCodeSize n s : ℝ) := by
    by_contra hlt
    push_neg at hlt
    have hgap : 0 < 1 - (maxCodeSize n s : ℝ) * p := by
      have := (lt_div_iff₀ hp_pos).mp hlt
      linarith
    obtain ⟨N, hN⟩ := exists_nat_gt ((maxCodeSize n s : ℝ) * (1 - p) / (1 - (maxCodeSize n s : ℝ) * p))
    let N' := max N 1
    have hN1 : 1 ≤ N' := le_max_right N 1
    have hN' : (maxCodeSize n s : ℝ) * (1 - p) / (1 - (maxCodeSize n s : ℝ) * p) < (N' : ℝ) :=
      lt_of_lt_of_le hN (by exact_mod_cast le_max_left N 1)
    have hden : 0 < 1 + ((N' : ℝ) - 1) * p := by
      have h1N : (1 : ℝ) ≤ (N' : ℝ) := by exact_mod_cast hN1
      nlinarith
    have hbound := hNbound N' hN1
    rw [div_le_iff₀ hden] at hbound
    have hmul := (div_lt_iff₀ hgap).mp hN'
    nlinarith
  rw [div_le_iff₀ hMpos]
  have := (div_le_iff₀ hp_pos).mp h1p
  linarith

theorem finset_sum_apply_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Measure.add_apply, ih, Finset.sum_insert ha]

/-- Uniform distribution on a nonempty finite set `C ⊂ Euc n`. -/
noncomputable def uniformOnCode {n : ℕ} (C : Finset (Euc n)) : Measure (Euc n) :=
  ((C.card : ℝ≥0∞)⁻¹) • ∑ x ∈ C, Measure.dirac x

theorem uniformOnCode_isProb {n : ℕ} {C : Finset (Euc n)} (hC : C.Nonempty) :
    IsProbabilityMeasure (uniformOnCode C) := by
  refine ⟨?_⟩
  have hpos : (C.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.card_pos.ne'
  have htop : (C.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simp [uniformOnCode, finset_sum_apply_measure, ENNReal.inv_mul_cancel hpos htop]

theorem uniformOnCode_ae_unit {n : ℕ} {s : ℝ} {C : Finset (Euc n)}
    (hC : IsSphericalCode n s C) :
    ∀ᵐ x ∂(uniformOnCode C), ‖x‖ = 1 := by
  rw [ae_iff]
  simp only [uniformOnCode, smul_apply, finset_sum_apply_measure, smul_eq_mul]
  have h0 : ∑ x ∈ C, Measure.dirac x {a : Euc n | ¬‖a‖ = 1} = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    have hm : MeasurableSet {a : Euc n | ¬‖a‖ = 1} :=
      (isClosed_eq continuous_norm continuous_const).measurableSet.compl
    rw [Measure.dirac_apply' _ hm]
    simp [hC.1 x hx]
  rw [h0, mul_zero]

theorem finset_sum_prod_measure {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (μ : ι → Measure α) (ν : Measure β) [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure ν] :
    (∑ i ∈ s, μ i).prod ν = ∑ i ∈ s, (μ i).prod ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Measure.add_prod, ih, Finset.sum_insert ha]

theorem prod_finset_sum_measure {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (s : Finset ι) (ν : ι → Measure β) [IsFiniteMeasure μ] [∀ i, IsFiniteMeasure (ν i)] :
    μ.prod (∑ i ∈ s, ν i) = ∑ i ∈ s, μ.prod (ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Measure.prod_add, ih, Finset.sum_insert ha]

/-- For a nonempty spherical code `C`, the conflict probability of `Unif(C)` equals `1 / |C|`. -/
theorem uniformOnCode_conflict_prob {n : ℕ} {s : ℝ} (hs₁ : s < 1)
    {C : Finset (Euc n)} (hC : IsSphericalCode n s C) (hne : C.Nonempty) :
    ((uniformOnCode C).prod (uniformOnCode C) (conflict s)).toReal = 1 / (C.card : ℝ) := by
  have : IsProbabilityMeasure (uniformOnCode C) := uniformOnCode_isProb hne
  have hconf_meas : MeasurableSet (conflict (E := Euc n) s) :=
    (continuous_inner : Continuous (fun z : Euc n × Euc n => ⟪z.1, z.2⟫_ℝ)).measurable
      measurableSet_Ioi
  have hprod : (uniformOnCode C).prod (uniformOnCode C) =
      ((C.card : ℝ≥0∞)⁻¹ * (C.card : ℝ≥0∞)⁻¹) •
        ∑ x ∈ C, ∑ y ∈ C, Measure.dirac (x, y) := by
    dsimp [uniformOnCode]
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
    congr 1
    rw [finset_sum_prod_measure]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [prod_finset_sum_measure]
    exact Finset.sum_congr rfl fun y _ => Measure.dirac_prod_dirac
  rw [hprod, smul_apply, finset_sum_apply_measure]
  have hsum : ∑ x ∈ C, (∑ y ∈ C, Measure.dirac (x, y)) (conflict s) = (C.card : ℝ≥0∞) := by
    calc
      ∑ x ∈ C, (∑ y ∈ C, Measure.dirac (x, y)) (conflict s)
        = ∑ x ∈ C, ∑ y ∈ C, Measure.dirac (x, y) (conflict s) := by
          congr 1; ext x; rw [finset_sum_apply_measure]
      _ = ∑ x ∈ C, (1 : ℝ≥0∞) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [← Finset.add_sum_erase _ _ hx]
          have hdiag : Measure.dirac (x, x) (conflict s) = 1 := by
            rw [Measure.dirac_apply' _ hconf_meas]
            simp [conflict, real_inner_self_eq_norm_sq, hC.1 x hx, hs₁]
          have hoff : ∑ y ∈ C.erase x, Measure.dirac (x, y) (conflict s) = 0 := by
            apply Finset.sum_eq_zero
            intro y hy
            have hne' : x ≠ y := (Finset.mem_erase.mp hy).1.symm
            have hle : ⟪x, y⟫_ℝ ≤ s := hC.2 x hx y (Finset.mem_of_mem_erase hy) hne'
            rw [Measure.dirac_apply' _ hconf_meas]
            simp [conflict, not_lt.mpr hle]
          rw [hdiag, hoff, add_zero]
      _ = (C.card : ℝ≥0∞) := by simp
  rw [hsum, smul_eq_mul, mul_assoc, ENNReal.inv_mul_cancel
    (by exact_mod_cast hne.card_pos.ne') (ENNReal.natCast_ne_top _), mul_one,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

/-- **Proposition 1 (Conflict-Probability Identity):**
For every integer `n ≥ 2` and `s ∈ (0, 1)`,
`log M(n, s) = sSup { -log p_s(P) | P ∈ P(S^{n-1}) }`,
where `p_s(P) > 0` for every sphere law `P`, and the supremum is attained by `Unif(C)` for any
spherical code `C` of maximum cardinality `M(n, s)`. -/
theorem proposition_1_conflict_identity {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) :
    (∀ P : Measure (Euc n), IsProbabilityMeasure P → (∀ᵐ x ∂P, ‖x‖ = 1) →
      0 < P.prod P (conflict s)) ∧
    Real.log (maxCodeSize n s : ℝ) =
      sSup {v : ℝ | ∃ P : Measure (Euc n), IsProbabilityMeasure P ∧ (∀ᵐ x ∂P, ‖x‖ = 1) ∧
        v = -Real.log ((P.prod P (conflict s)).toReal)} ∧
    (∀ C : Finset (Euc n), IsSphericalCode n s C → C.card = maxCodeSize n s →
      IsProbabilityMeasure (uniformOnCode C) ∧
      (∀ᵐ x ∂(uniformOnCode C), ‖x‖ = 1) ∧
      -Real.log (((uniformOnCode C).prod (uniformOnCode C) (conflict s)).toReal) =
        Real.log (maxCodeSize n s : ℝ)) := by
  have hn1 : 1 ≤ n := by omega
  have hMpos : (0 : ℝ) < (maxCodeSize n s : ℝ) := by exact_mod_cast maxCodeSize_pos hn1 hs₁
  let S : Set ℝ := {v : ℝ | ∃ P : Measure (Euc n), IsProbabilityMeasure P ∧ (∀ᵐ x ∂P, ‖x‖ = 1) ∧
    v = -Real.log ((P.prod P (conflict s)).toReal)}
  have hupper : ∀ v ∈ S, v ≤ Real.log (maxCodeSize n s : ℝ) := by
    rintro v ⟨P, hPprob, hPunit, rfl⟩
    have hinv := inv_maxCodeSize_le_conflict_prob hn1 hs₀ hs₁ P hPunit
    have hpos : 0 < (1 : ℝ) / (maxCodeSize n s : ℝ) := by positivity
    have hlog := Real.log_le_log hpos hinv
    rw [Real.log_div one_ne_zero hMpos.ne', Real.log_one, zero_sub] at hlog
    linarith
  have hattain : ∀ C : Finset (Euc n), IsSphericalCode n s C → C.card = maxCodeSize n s →
      IsProbabilityMeasure (uniformOnCode C) ∧
      (∀ᵐ x ∂(uniformOnCode C), ‖x‖ = 1) ∧
      -Real.log (((uniformOnCode C).prod (uniformOnCode C) (conflict s)).toReal) =
        Real.log (maxCodeSize n s : ℝ) := by
    intro C hC hcard
    have hne : C.Nonempty := Finset.card_pos.mp (hcard.symm ▸ maxCodeSize_pos hn1 hs₁)
    refine ⟨uniformOnCode_isProb hne, uniformOnCode_ae_unit hC, ?_⟩
    rw [uniformOnCode_conflict_prob hs₁ hC hne, hcard, one_div, Real.log_inv, neg_neg]
  obtain ⟨Cmax, hCmax, hCcard⟩ := exists_max_sphericalCode hn1 hs₁
  obtain ⟨hPmax, hUmax, hVmax⟩ := hattain Cmax hCmax hCcard
  have hmem : Real.log (maxCodeSize n s : ℝ) ∈ S :=
    ⟨uniformOnCode Cmax, hPmax, hUmax, hVmax.symm⟩
  refine ⟨fun P hP hU => conflict_pos_of_unit P hs₀.le hs₁ hU, ?_, hattain⟩
  exact le_antisymm (le_csSup ⟨Real.log (maxCodeSize n s : ℝ), hupper⟩ hmem)
    (csSup_le ⟨_, hmem⟩ hupper)

end InfoTheory.PaperProofs.SphericalCodeEntropyBarriers
