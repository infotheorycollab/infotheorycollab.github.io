import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.ExpanderConvexity
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.AbelExpanders
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.HgpAbelConfinement

/-!
# Theorem 6(c) (`ConfigModelExpander`): Finite Configuration-Model Pairing Measure & Union Bound

Formalizes the finite `(d_v, d_c)`-biregular configuration model on `E = d_v * n_0 = d_c * m_0`
half-edges (`Equiv.Perm (Fin E)`), completing Theorem 6(c) (`thm:abel-expanders`):
1. **Exact pairing count (`card_perm_mapsTo`):**
   For any `A_sub, B_sub : Finset (Fin E)` with `|A_sub| = k`, `|B_sub| = m` (`k ≤ m`), the
   exact number of permutations `π : Equiv.Perm (Fin E)` mapping `A_sub` into `B_sub` is
   `m.choose k * k.factorial * (E - k).factorial`, so the exact uniform probability is
   `(m.choose k : ℝ) / (E.choose k : ℝ)`.
2. **Exact hypergeometric ratio bound (`choose_div_choose_le_pow`):**
   For `0 ≤ k ≤ m ≤ E` (`0 < E`), `(m.choose k : ℝ) / (E.choose k : ℝ) ≤ (m / E) ^ k`.
3. **Exact Stirling & binary-entropy binomial bounds:**
   - `choose_le_exp_mul_div_pow`: `(N.choose k : ℝ) ≤ (e * N / k) ^ k` (`1 ≤ k ≤ N`),
   - `choose_le_exp_hnat`: `(N.choose k : ℝ) ≤ exp(N * hnat(k / N))` (`0 < k < N`),
   - `exp_hnat_div_le_choose`: `exp(N * hnat(k / N)) / (N + 1) ≤ (N.choose k : ℝ)` (`0 < k < N`).
4. **Configuration-model union bound (`config_model_bad_A_prob_le`):**
   Under the uniform pairing measure on `Equiv.Perm (Fin E)`, the fraction of pairings failing
   the `A`-side `(γ_A, δ_A)`-expansion condition on sizes `2 ≤ s ≤ ⌊γ_A n_0⌋` is bounded above by
   `∑_{s=2}^{⌊γ_A n_0⌋} C(n_0, s) * C(m_0, t_s) * C(d_c t_s, d_v s) / C(E, d_v s)`.
-/

noncomputable section

open scoped BigOperators
open Real Finset

namespace InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.ConfigModelExpander

open InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.ExpanderConvexity
open InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.AbelExpanders

/-! ### 1. Exact Pairing Count on `Equiv.Perm (Fin E)` -/

/-- Exact number of permutations `π : Equiv.Perm (Fin E)` that map a fixed subset `A ⊆ Fin E`
(`|A| = k`) into a fixed subset `B ⊆ Fin E` (`|B| = m`):
`#{π : Equiv.Perm (Fin E) | ∀ x ∈ A, π x ∈ B} = m.choose k * k! * (E - k)!`. -/
theorem card_perm_mapsTo {E : ℕ} (A B : Finset (Fin E)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin E) => ∀ x ∈ A, σ x ∈ B).card =
      B.card.choose A.card * A.card.factorial * (E - A.card).factorial := by
  classical
  -- Partition by the image `I = A.image σ ∈ B.powersetCard A.card`
  have hfiber :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin E) => ∀ x ∈ A, σ x ∈ B).card =
      ∑ I ∈ B.powersetCard A.card,
        (Finset.univ.filter fun σ : Equiv.Perm (Fin E) => A.image σ = I).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_powersetCard]
      constructor
      · intro h
        refine ⟨A.image σ, ⟨?_, Finset.card_image_of_injective A σ.injective⟩, rfl⟩
        intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact h x hx
      · rintro ⟨I, ⟨hIB, _⟩, hEq⟩ x hx
        exact hIB (hEq ▸ Finset.mem_image_of_mem σ hx)
    · intro I1 _ I2 _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro σ h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hfiber]
  -- For each `I ∈ B.powersetCard A.card`, the permutations mapping `A` onto `I` are in bijection
  -- with `(↥A ≃ ↥I) × (↥(univ \ A) ≃ ↥(univ \ I))`, of cardinality `A.card! * (E - A.card)!`!
  have hconst : ∀ I ∈ B.powersetCard A.card,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin E) => A.image σ = I).card =
        A.card.factorial * (E - A.card).factorial := by
    intro I hI
    have hIcard : I.card = A.card := (Finset.mem_powersetCard.mp hI).2
    have hcomp_card : (Finset.univ \ A).card = E - A.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
    have hcompI_card : (Finset.univ \ I).card = E - A.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin, hIcard]
    -- Bijection between `{σ | A.image σ = I}` and `(↥A ≃ ↥I) × (↥(univ \ A) ≃ ↥(univ \ I))`
    let F := Finset.univ.filter fun σ : Equiv.Perm (Fin E) => A.image σ = I
    let G := (Finset.univ : Finset (↥A ≃ ↥I)) ×ˢ (Finset.univ : Finset (↥(Finset.univ \ A) ≃ ↥(Finset.univ \ I)))
    have hbij : F.card = G.card := by
      refine Finset.card_bij
        (fun σ hσ =>
          have hEq : A.image σ = I := (Finset.mem_filter.mp hσ).2
          have hmapA : ∀ x : ↥A, σ x.1 ∈ I := fun x => hEq ▸ Finset.mem_image_of_mem σ x.2
          have hmapAc : ∀ x : ↥(Finset.univ \ A), σ x.1 ∈ Finset.univ \ I := fun x => by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
            rw [← hEq] at hmem
            obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp hmem
            exact (Finset.mem_sdiff.mp x.2).2 (σ.injective haeq ▸ ha)
          (Equiv.ofBijective (fun x : ↥A => ⟨σ x.1, hmapA x⟩)
            ((Fintype.bijective_iff_injective_and_card _).mpr
              ⟨fun x1 x2 h => Subtype.ext (σ.injective (congrArg Subtype.val h)), by simp [hIcard]⟩),
           Equiv.ofBijective (fun x : ↥(Finset.univ \ A) => ⟨σ x.1, hmapAc x⟩)
            ((Fintype.bijective_iff_injective_and_card _).mpr
              ⟨fun x1 x2 h => Subtype.ext (σ.injective (congrArg Subtype.val h)),
               by simp [hIcard]⟩)))
        (fun _ _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
        ?_ ?_
      · intro σ1 _ σ2 _ heq
        apply Equiv.ext; intro x
        by_cases hx : x ∈ A
        · have h1 := congrArg (fun p => (p.1 ⟨x, hx⟩).1) heq
          simpa using h1
        · have hxc : x ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
          have h1 := congrArg (fun p => (p.2 ⟨x, hxc⟩).1) heq
          simpa using h1
      · rintro ⟨e1, e2⟩ _
        let f : Fin E → Fin E := fun x =>
          if hx : x ∈ A then (e1 ⟨x, hx⟩).1
          else (e2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1
        have hf_inj : Function.Injective f := by
          intro x1 x2 heq
          by_cases h1 : x1 ∈ A <;> by_cases h2 : x2 ∈ A
          · simp only [f, h1, h2, ↓reduceDIte] at heq
            exact congrArg Subtype.val (e1.injective (Subtype.ext heq))
          · exfalso
            simp only [f, h1, h2, ↓reduceDIte] at heq
            have hmem1 : (e1 ⟨x1, h1⟩).1 ∈ I := (e1 ⟨x1, h1⟩).2
            have hmem2 : (e2 ⟨x2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩⟩).1 ∉ I :=
              (Finset.mem_sdiff.mp (e2 _).2).2
            exact hmem2 (heq ▸ hmem1)
          · exfalso
            simp only [f, h1, h2, ↓reduceDIte] at heq
            have hmem2 : (e1 ⟨x2, h2⟩).1 ∈ I := (e1 ⟨x2, h2⟩).2
            have hmem1 : (e2 ⟨x1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩⟩).1 ∉ I :=
              (Finset.mem_sdiff.mp (e2 _).2).2
            exact hmem1 (heq.symm ▸ hmem2)
          · simp only [f, h1, h2, ↓reduceDIte] at heq
            exact congrArg Subtype.val (e2.injective (Subtype.ext heq))
        let σ : Equiv.Perm (Fin E) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
        refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · ext y
          simp only [Finset.mem_image, σ, Equiv.ofBijective_apply, f]
          constructor
          · rintro ⟨x, hx, rfl⟩; simp only [hx, ↓reduceDIte]; exact (e1 ⟨x, hx⟩).2
          · intro hy
            exact ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, by simp⟩
        · ext x
          · simp [σ, f]
          · have hnx : x.1 ∉ A := (Finset.mem_sdiff.mp x.2).2
            simp [σ, f, hnx]
    rw [hbij, Finset.card_product, Finset.card_univ, Finset.card_univ]
    have hc1 : Fintype.card (↥A ≃ ↥I) = A.card.factorial := by
      rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hIcard])), Fintype.card_coe]
    have hc2 : Fintype.card (↥(Finset.univ \ A) ≃ ↥(Finset.univ \ I)) = (E - A.card).factorial := by
      rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hIcard])),
        Fintype.card_coe, hcomp_card]
    rw [hc1, hc2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul, mul_assoc]

/-- Exact uniform pairing probability on `Equiv.Perm (Fin E)`:
`#{σ | ∀ x ∈ A, σ x ∈ B} / E! = C(|B|, |A|) / C(E, |A|)`. -/
theorem perm_mapsTo_prob {E : ℕ} (A B : Finset (Fin E)) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin E) => ∀ x ∈ A, σ x ∈ B).card : ℝ) /
      (Fintype.card (Equiv.Perm (Fin E)) : ℝ) =
      ((B.card.choose A.card : ℕ) : ℝ) / ((E.choose A.card : ℕ) : ℝ) := by
  rw [card_perm_mapsTo, Fintype.card_perm, Fintype.card_fin]
  have hAle : A.card ≤ E := (Finset.card_le_card (Finset.subset_univ A)).trans_eq (by simp)
  have hchoose := Nat.choose_mul_factorial_mul_factorial hAle
  have hfac_pos : (0 : ℝ) < (A.card.factorial : ℝ) * ((E - A.card).factorial : ℝ) := by
    positivity
  have hEfac_pos : (0 : ℝ) < (E.factorial : ℝ) := by positivity
  have hch_pos : (0 : ℝ) < (E.choose A.card : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hAle)
  rw [div_eq_div_iff hEfac_pos.ne' hch_pos.ne']
  have hcast : ((E.choose A.card : ℕ) : ℝ) * (A.card.factorial : ℝ) * ((E - A.card).factorial : ℝ) =
      (E.factorial : ℝ) := by exact_mod_cast hchoose
  push_cast
  nlinarith

/-! ### 2. Exact Hypergeometric & Entropy Binomial Bounds -/

/-- Exact hypergeometric ratio bound (Theorem 6(c)):
for `k ≤ m ≤ E` (`0 < E`), `C(m, k) / C(E, k) ≤ (m / E) ^ k`. -/
theorem choose_div_choose_le_pow {k m E : ℕ} (hkm : k ≤ m) (hmE : m ≤ E) (hE : 0 < E) :
    ((m.choose k : ℕ) : ℝ) / ((E.choose k : ℕ) : ℝ) ≤ ((m : ℝ) / (E : ℝ)) ^ k := by
  -- Prove by induction on `k` using `(k + 1) * C(n, k + 1) = (n - k) * C(n, k)`!
  induction k with
  | zero => simp
  | succ k ih =>
    have hkm' : k ≤ m := by omega
    have ih' := ih hkm'
    have hE_pos : (0 : ℝ) < (E : ℝ) := Nat.cast_pos.mpr hE
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hch1 : (0 : ℝ) < ((E.choose k : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hch2 : (0 : ℝ) < ((E.choose (k + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hrec_m : ((m.choose (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        ((m.choose k : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq m k
    have hrec_E : ((E.choose (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        ((E.choose k : ℕ) : ℝ) * ((E - k : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq E k
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hEk_pos : (0 : ℝ) < ((E - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hratio : ((m.choose (k + 1) : ℕ) : ℝ) / ((E.choose (k + 1) : ℕ) : ℝ) =
        (((m.choose k : ℕ) : ℝ) / ((E.choose k : ℕ) : ℝ)) * (((m - k : ℕ) : ℝ) / ((E - k : ℕ) : ℝ)) := by
      have hm_eq : ((m.choose (k + 1) : ℕ) : ℝ) =
          ((m.choose k : ℕ) : ℝ) * ((m - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) :=
        eq_div_of_mul_eq hk1_pos.ne' hrec_m
      have hE_eq : ((E.choose (k + 1) : ℕ) : ℝ) =
          ((E.choose k : ℕ) : ℝ) * ((E - k : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) :=
        eq_div_of_mul_eq hk1_pos.ne' hrec_E
      rw [hm_eq, hE_eq]
      field_simp [hk1_pos.ne', hch1.ne', hEk_pos.ne']
    have hstep : ((m - k : ℕ) : ℝ) / ((E - k : ℕ) : ℝ) ≤ (m : ℝ) / (E : ℝ) := by
      rw [div_le_div_iff₀ hEk_pos hE_pos, Nat.cast_sub hkm', Nat.cast_sub (by omega : k ≤ E)]
      have hmE_R : (m : ℝ) ≤ (E : ℝ) := by exact_mod_cast hmE
      nlinarith
    rw [hratio, pow_succ]
    exact mul_le_mul ih' hstep (by positivity) (by positivity)

/-- Upper binary-entropy binomial bound: for `0 < k < N`,
`C(N, k) ≤ exp(N * hnat(k / N))`. -/
theorem choose_le_exp_hnat {N k : ℕ} (hk0 : 0 < k) (hkN : k < N) :
    ((N.choose k : ℕ) : ℝ) ≤ Real.exp ((N : ℝ) * hnat ((k : ℝ) / (N : ℝ))) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  set p : ℝ := (k : ℝ) / (N : ℝ)
  have hp0 : 0 < p := div_pos hk_pos hN_pos
  have hp1 : p < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast hkN)
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  have hterm_le1 : ((N.choose k : ℕ) : ℝ) * p ^ k * (1 - p) ^ (N - k) ≤ 1 := by
    have hsum : ∑ j ∈ Finset.range (N + 1),
        ((N.choose j : ℕ) : ℝ) * p ^ j * (1 - p) ^ (N - j) = 1 := by
      have hbin := add_pow p (1 - p) N
      rw [add_sub_cancel, one_pow] at hbin
      conv_rhs => rw [hbin]
      refine Finset.sum_congr rfl fun j _ => by ring
    calc ((N.choose k : ℕ) : ℝ) * p ^ k * (1 - p) ^ (N - k)
        ≤ ∑ j ∈ Finset.range (N + 1), ((N.choose j : ℕ) : ℝ) * p ^ j * (1 - p) ^ (N - j) :=
          Finset.single_le_sum
            (f := fun j => ((N.choose j : ℕ) : ℝ) * p ^ j * (1 - p) ^ (N - j))
            (fun j _ => by positivity) (Finset.mem_range.mpr (by omega))
      _ = 1 := hsum
  have hprod_eq : p ^ k * (1 - p) ^ (N - k) = Real.exp (-((N : ℝ) * hnat p)) := by
    have h1 : p ^ k = Real.exp ((k : ℝ) * Real.log p) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hp0, Real.rpow_natCast]
    have h2 : (1 - p) ^ (N - k) = Real.exp (((N - k : ℕ) : ℝ) * Real.log (1 - p)) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log h1mp, Real.rpow_natCast]
    rw [h1, h2, ← Real.exp_add]
    congr 1
    rw [Nat.cast_sub (by omega : k ≤ N)]
    unfold hnat
    have hk_eq : (k : ℝ) = (N : ℝ) * p := by simp only [p]; field_simp [hN_pos.ne']
    rw [hk_eq]; ring
  rw [mul_assoc, hprod_eq] at hterm_le1
  have hmul := mul_le_mul_of_nonneg_right hterm_le1 (Real.exp_pos ((N : ℝ) * hnat p)).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hmul
  exact hmul

/-- The same bound with `k = N` allowed. -/
theorem choose_le_exp_hnat_of_le {N k : ℕ} (hk0 : 0 < k) (hkN : k ≤ N) :
    ((N.choose k : ℕ) : ℝ) ≤ Real.exp ((N : ℝ) * hnat ((k : ℝ) / (N : ℝ))) := by
  rcases hkN.lt_or_eq with h | rfl
  · exact choose_le_exp_hnat hk0 h
  · have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0.ne'
    simp [hnat, div_self hk]

/-- Lower binary-entropy binomial bound: for `0 < k < N`,
`exp(N * hnat(k / N)) / (N + 1) ≤ C(N, k)` (from maximality of the `k`-th term in
`((k/N) + (1 - k/N))^N = 1`). -/
theorem exp_hnat_div_le_choose {N k : ℕ} (hk0 : 0 < k) (hkN : k < N) :
    Real.exp ((N : ℝ) * hnat ((k : ℝ) / (N : ℝ))) / ((N : ℝ) + 1) ≤ ((N.choose k : ℕ) : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  set p : ℝ := (k : ℝ) / (N : ℝ)
  have hp0 : 0 < p := div_pos hk_pos hN_pos
  have hp1 : p < 1 := (div_lt_one hN_pos).mpr (by exact_mod_cast hkN)
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  let term (j : ℕ) : ℝ := ((N.choose j : ℕ) : ℝ) * p ^ j * (1 - p) ^ (N - j)
  -- Show `term j ≤ term k` for all `j ≤ N`: `term (j + 1) ≥ term j` for `j < k` and `≤` for `j ≥ k`!
  have hstep_up : ∀ j < k, term j ≤ term (j + 1) := by
    intro j hj
    dsimp only [term]
    have hjN : j < N := lt_trans hj hkN
    have hrec : ((N.choose (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        ((N.choose j : ℕ) : ℝ) * ((N - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq N j
    have hpow1 : p ^ (j + 1) = p ^ j * p := pow_succ p j
    have hpow2 : (1 - p) ^ (N - j) = (1 - p) ^ (N - (j + 1)) * (1 - p) := by
      rw [← pow_succ, show N - (j + 1) + 1 = N - j by omega]
    rw [hpow1, hpow2]
    have hratio : ((j + 1 : ℕ) : ℝ) * (1 - p) ≤ ((N - j : ℕ) : ℝ) * p := by
      rw [Nat.cast_sub (by omega : j ≤ N)]
      simp only [p]
      have hjk : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ k)
      have hsub : 1 - (k : ℝ) / (N : ℝ) = ((N : ℝ) - (k : ℝ)) / (N : ℝ) := by field_simp [hN_pos.ne']
      rw [hsub, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hN_pos]
      push_cast at hjk ⊢
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hratio (show 0 ≤ ((N.choose j : ℕ) : ℝ) * p ^ j * (1 - p) ^ (N - (j + 1)) by positivity)
    have hjlhs : ((j + 1 : ℕ) : ℝ) * (((N.choose j : ℕ) : ℝ) * p ^ j * ((1 - p) ^ (N - (j + 1)) * (1 - p))) ≤
        ((j + 1 : ℕ) : ℝ) * (((N.choose (j + 1) : ℕ) : ℝ) * (p ^ j * p) * (1 - p) ^ (N - (j + 1))) := by
      have h1 : ((j + 1 : ℕ) : ℝ) * (((N.choose (j + 1) : ℕ) : ℝ) * (p ^ j * p) * (1 - p) ^ (N - (j + 1))) =
          (((N - j : ℕ) : ℝ) * p) * (((N.choose j : ℕ) : ℝ) * p ^ j * (1 - p) ^ (N - (j + 1))) := by
        calc ((j + 1 : ℕ) : ℝ) * (((N.choose (j + 1) : ℕ) : ℝ) * (p ^ j * p) * (1 - p) ^ (N - (j + 1)))
            = (((N.choose (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) * (p ^ j * p * (1 - p) ^ (N - (j + 1))) := by ring
          _ = (((N.choose j : ℕ) : ℝ) * ((N - j : ℕ) : ℝ)) * (p ^ j * p * (1 - p) ^ (N - (j + 1))) := by rw [hrec]
          _ = (((N - j : ℕ) : ℝ) * p) * (((N.choose j : ℕ) : ℝ) * p ^ j * (1 - p) ^ (N - (j + 1))) := by ring
      have h2 : ((j + 1 : ℕ) : ℝ) * (((N.choose j : ℕ) : ℝ) * p ^ j * ((1 - p) ^ (N - (j + 1)) * (1 - p))) =
          (((j + 1 : ℕ) : ℝ) * (1 - p)) * (((N.choose j : ℕ) : ℝ) * p ^ j * (1 - p) ^ (N - (j + 1))) := by ring
      rw [h1, h2]; exact hmul
    exact le_of_mul_le_mul_left hjlhs (by positivity)
  have hstep_dn : ∀ j, k ≤ j → j < N → term (j + 1) ≤ term j := by
    intro j hkj hjN
    dsimp only [term]
    have hrec : ((N.choose (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        ((N.choose j : ℕ) : ℝ) * ((N - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_succ_right_eq N j
    have hpow1 : p ^ (j + 1) = p ^ j * p := pow_succ p j
    have hpow2 : (1 - p) ^ (N - j) = (1 - p) ^ (N - (j + 1)) * (1 - p) := by
      rw [← pow_succ, show N - (j + 1) + 1 = N - j by omega]
    rw [hpow1, hpow2]
    have hratio : ((N - j : ℕ) : ℝ) * p ≤ ((j + 1 : ℕ) : ℝ) * (1 - p) := by
      rw [Nat.cast_sub (by omega : j ≤ N)]
      simp only [p]
      have hjk : (k : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hkj
      have hsub : 1 - (k : ℝ) / (N : ℝ) = ((N : ℝ) - (k : ℝ)) / (N : ℝ) := by field_simp [hN_pos.ne']
      rw [hsub, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff_of_pos_right hN_pos]
      push_cast
      have hkN_r : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN.le
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hratio (show 0 ≤ ((N.choose j : ℕ) : ℝ) * p ^ j * (1 - p) ^ (N - (j + 1)) by positivity)
    have hjlhs : ((j + 1 : ℕ) : ℝ) * (((N.choose (j + 1) : ℕ) : ℝ) * (p ^ j * p) * (1 - p) ^ (N - (j + 1))) ≤
        ((j + 1 : ℕ) : ℝ) * (((N.choose j : ℕ) : ℝ) * p ^ j * ((1 - p) ^ (N - (j + 1)) * (1 - p))) := by
      have h1 : ((j + 1 : ℕ) : ℝ) * (((N.choose (j + 1) : ℕ) : ℝ) * (p ^ j * p) * (1 - p) ^ (N - (j + 1))) =
          (((N - j : ℕ) : ℝ) * p) * (((N.choose j : ℕ) : ℝ) * p ^ j * (1 - p) ^ (N - (j + 1))) := by
        calc ((j + 1 : ℕ) : ℝ) * (((N.choose (j + 1) : ℕ) : ℝ) * (p ^ j * p) * (1 - p) ^ (N - (j + 1)))
            = (((N.choose (j + 1) : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) * (p ^ j * p * (1 - p) ^ (N - (j + 1))) := by ring
          _ = (((N.choose j : ℕ) : ℝ) * ((N - j : ℕ) : ℝ)) * (p ^ j * p * (1 - p) ^ (N - (j + 1))) := by rw [hrec]
          _ = (((N - j : ℕ) : ℝ) * p) * (((N.choose j : ℕ) : ℝ) * p ^ j * (1 - p) ^ (N - (j + 1))) := by ring
      have h2 : ((j + 1 : ℕ) : ℝ) * (((N.choose j : ℕ) : ℝ) * p ^ j * ((1 - p) ^ (N - (j + 1)) * (1 - p))) =
          (((j + 1 : ℕ) : ℝ) * (1 - p)) * (((N.choose j : ℕ) : ℝ) * p ^ j * (1 - p) ^ (N - (j + 1))) := by ring
      rw [h1, h2]; exact hmul
    exact le_of_mul_le_mul_left hjlhs (by positivity)
  have hmax : ∀ j ≤ N, term j ≤ term k := by
    intro j hjN
    rcases le_total j k with hjk | hkj
    · -- Induct upward from `j` to `k`
      have hup : ∀ d, j + d ≤ k → term j ≤ term (j + d) := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ihd =>
          intro hd
          exact (ihd (by omega)).trans (hstep_up (j + d) (by omega))
      simpa [Nat.add_sub_cancel' hjk] using hup (k - j) (by omega)
    · -- Induct downward from `k` to `j`
      have hdn : ∀ d, k + d ≤ N → term (k + d) ≤ term k := by
        intro d
        induction d with
        | zero => intro _; simp
        | succ d ihd =>
          intro hd
          exact (hstep_dn (k + d) (by omega) (by omega)).trans (ihd (by omega))
      simpa [Nat.add_sub_cancel' hkj] using hdn (j - k) (by omega)
  have hsum1 : 1 ≤ ((N : ℝ) + 1) * term k := by
    have hsum : ∑ j ∈ Finset.range (N + 1), term j = 1 := by
      have hbin := add_pow p (1 - p) N
      rw [add_sub_cancel, one_pow] at hbin
      conv_rhs => rw [hbin]
      refine Finset.sum_congr rfl fun j _ => by dsimp only [term]; ring
    calc (1 : ℝ) = ∑ j ∈ Finset.range (N + 1), term j := hsum.symm
      _ ≤ ∑ _j ∈ Finset.range (N + 1), term k :=
          Finset.sum_le_sum fun j hj => hmax j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = ((N + 1 : ℕ) : ℝ) * term k := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ((N : ℝ) + 1) * term k := by push_cast; rfl
  have hprod_eq : p ^ k * (1 - p) ^ (N - k) = Real.exp (-((N : ℝ) * hnat p)) := by
    have h1 : p ^ k = Real.exp ((k : ℝ) * Real.log p) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hp0, Real.rpow_natCast]
    have h2 : (1 - p) ^ (N - k) = Real.exp (((N - k : ℕ) : ℝ) * Real.log (1 - p)) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log h1mp, Real.rpow_natCast]
    rw [h1, h2, ← Real.exp_add]
    congr 1
    rw [Nat.cast_sub (by omega : k ≤ N)]
    unfold hnat
    have hk_eq : (k : ℝ) = (N : ℝ) * p := by simp only [p]; field_simp [hN_pos.ne']
    rw [hk_eq]; ring
  rw [div_le_iff₀ (by positivity : 0 < (N : ℝ) + 1)]
  dsimp only [term] at hsum1
  rw [mul_assoc, hprod_eq] at hsum1
  have hmul := mul_le_mul_of_nonneg_right hsum1 (Real.exp_pos ((N : ℝ) * hnat p)).le
  rw [one_mul, mul_assoc, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  linarith

/-! ### 3. Configuration-Model Union Bound on `Equiv.Perm (Fin E)` -/

/-- Half-edge subset owned by a vertex subset `S ⊆ Fin n_0` in the configuration model
(`E = d * n_0`): vertex `a` owns stubs `d * a + j`. -/
def stubs {d n0 E : ℕ} (hE : d * n0 = E) (S : Finset (Fin n0)) : Finset (Fin E) :=
  Finset.univ.filter fun e : Fin E => ⟨e.val / d, Nat.div_lt_of_lt_mul (hE.symm ▸ e.isLt)⟩ ∈ S

lemma card_stubs {d n0 E : ℕ} (hd : 0 < d) (hE : d * n0 = E) (S : Finset (Fin n0)) :
    (stubs hE S).card = d * S.card := by
  have hbij : (stubs hE S).card = (S ×ˢ (Finset.univ : Finset (Fin d))).card := by
    refine Finset.card_bij
      (fun e _ => (⟨e.val / d, Nat.div_lt_of_lt_mul (hE.symm ▸ e.isLt)⟩,
                    ⟨e.val % d, Nat.mod_lt _ hd⟩))
      (fun e he => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp he).2, Finset.mem_univ _⟩)
      ?_ ?_
    · intro e1 _ e2 _ heq
      have h1 : e1.val / d = e2.val / d := congrArg (fun p : Fin n0 × Fin d => p.1.val) heq
      have h2 : e1.val % d = e2.val % d := congrArg (fun p : Fin n0 × Fin d => p.2.val) heq
      exact Fin.ext (by
        have d1 := Nat.div_add_mod e1.val d
        have d2 := Nat.div_add_mod e2.val d
        rw [h1, h2] at d1; linarith)
    · rintro ⟨a, r⟩ hmem
      obtain ⟨haS, _⟩ := Finset.mem_product.mp hmem
      have hlt : d * a.val + r.val < E := by
        have ha : a.val + 1 ≤ n0 := a.isLt
        have hr : r.val < d := r.isLt
        rw [← hE]
        calc d * a.val + r.val < d * a.val + d := Nat.add_lt_add_left hr _
          _ = d * (a.val + 1) := by ring
          _ ≤ d * n0 := Nat.mul_le_mul_left d ha
      refine ⟨⟨d * a.val + r.val, hlt⟩, ?_, ?_⟩
      · simp only [stubs, Finset.mem_filter, Finset.mem_univ, true_and]
        have hdiv : (d * a.val + r.val) / d = a.val := by
          rw [Nat.mul_add_div hd, Nat.div_eq_of_lt r.isLt, add_zero]
        convert haS using 1
        exact Fin.ext hdiv
      · apply Prod.ext
        · exact Fin.ext (by dsimp only; rw [Nat.mul_add_div hd, Nat.div_eq_of_lt r.isLt, add_zero])
        · exact Fin.ext (by dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt])
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- **Theorem 6(c) Exact Finite Configuration-Model Union Bound:**
In the uniform `(d_v, d_c)`-biregular configuration model on `Equiv.Perm (Fin E)`
(`E = d_v * n_0 = d_c * m_0`), the probability that there exists a set `S ⊆ Fin n_0` of size
`s` (`2 ≤ s ≤ kMax`) whose `B`-neighborhood is contained in some `T ⊆ Fin m_0` of size
`t_s = ⌊(1 - δ_A) d_v s⌋` is at most
`∑_{s = 2}^{kMax} C(n_0, s) * C(m_0, t_s) * C(d_c t_s, d_v s) / C(E, d_v s)`. -/
theorem config_model_bad_A_prob_le {dv dc n0 m0 E kMax : ℕ} {δA : ℝ}
    (hdv : 0 < dv) (hdc : 0 < dc)
    (hEA : dv * n0 = E) (hEB : dc * m0 = E) :
    let tOf (s : ℕ) : ℕ := Nat.floor ((1 - δA) * (dv : ℝ) * (s : ℝ))
    let Bad : Finset (Equiv.Perm (Fin E)) :=
      Finset.univ.filter fun σ =>
        ∃ s ∈ Finset.Icc 2 kMax,
          ∃ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n0)),
            ∃ T ∈ Finset.powersetCard (tOf s) (Finset.univ : Finset (Fin m0)),
              ∀ e ∈ stubs hEA S, σ e ∈ stubs hEB T
    (Bad.card : ℝ) / (Fintype.card (Equiv.Perm (Fin E)) : ℝ) ≤
      ∑ s ∈ Finset.Icc 2 kMax,
        ((n0.choose s : ℕ) : ℝ) * ((m0.choose (tOf s) : ℕ) : ℝ) *
          (((dc * tOf s).choose (dv * s) : ℕ) : ℝ) / ((E.choose (dv * s) : ℕ) : ℝ) := by
  classical
  intro tOf Bad
  have hEfac_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin E)) : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]; positivity
  -- Union bound over `s`, `S`, `T`
  have hsub : Bad ⊆ (Finset.Icc 2 kMax).biUnion fun s =>
      (Finset.powersetCard s (Finset.univ : Finset (Fin n0))).biUnion fun S =>
        (Finset.powersetCard (tOf s) (Finset.univ : Finset (Fin m0))).biUnion fun T =>
          Finset.univ.filter fun σ : Equiv.Perm (Fin E) => ∀ e ∈ stubs hEA S, σ e ∈ stubs hEB T := by
    intro σ hσ
    obtain ⟨s, hs, S, hS, T, hT, hmap⟩ := (Finset.mem_filter.mp hσ).2
    exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_biUnion.mpr ⟨S, hS,
      Finset.mem_biUnion.mpr ⟨T, hT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmap⟩⟩⟩⟩
  have hcard : (Bad.card : ℝ) ≤
      ∑ s ∈ Finset.Icc 2 kMax,
        ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n0)),
          ∑ T ∈ Finset.powersetCard (tOf s) (Finset.univ : Finset (Fin m0)),
            ((Finset.univ.filter fun σ : Equiv.Perm (Fin E) => ∀ e ∈ stubs hEA S, σ e ∈ stubs hEB T).card : ℝ) := by
    have hnat : Bad.card ≤ ∑ s ∈ Finset.Icc 2 kMax,
        ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n0)),
          ∑ T ∈ Finset.powersetCard (tOf s) (Finset.univ : Finset (Fin m0)),
            (Finset.univ.filter fun σ : Equiv.Perm (Fin E) => ∀ e ∈ stubs hEA S, σ e ∈ stubs hEB T).card := by
      calc Bad.card ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ s ∈ Finset.Icc 2 kMax, _ := Finset.card_biUnion_le
        _ ≤ ∑ s ∈ Finset.Icc 2 kMax, ∑ S ∈ Finset.powersetCard s Finset.univ, _ :=
            Finset.sum_le_sum fun s _ => Finset.card_biUnion_le
        _ ≤ _ := Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun S _ => Finset.card_biUnion_le
    exact_mod_cast hnat
  calc (Bad.card : ℝ) / (Fintype.card (Equiv.Perm (Fin E)) : ℝ)
      ≤ (∑ s ∈ Finset.Icc 2 kMax,
          ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n0)),
            ∑ T ∈ Finset.powersetCard (tOf s) (Finset.univ : Finset (Fin m0)),
              ((Finset.univ.filter fun σ : Equiv.Perm (Fin E) => ∀ e ∈ stubs hEA S, σ e ∈ stubs hEB T).card : ℝ)) /
        (Fintype.card (Equiv.Perm (Fin E)) : ℝ) :=
        div_le_div_of_nonneg_right hcard hEfac_pos.le
    _ = ∑ s ∈ Finset.Icc 2 kMax,
          ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n0)),
            ∑ T ∈ Finset.powersetCard (tOf s) (Finset.univ : Finset (Fin m0)),
              (((Finset.univ.filter fun σ : Equiv.Perm (Fin E) => ∀ e ∈ stubs hEA S, σ e ∈ stubs hEB T).card : ℝ) /
                (Fintype.card (Equiv.Perm (Fin E)) : ℝ)) := by
        simp_rw [div_eq_mul_inv, Finset.sum_mul]
    _ = ∑ s ∈ Finset.Icc 2 kMax,
          ((n0.choose s : ℕ) : ℝ) * ((m0.choose (tOf s) : ℕ) : ℝ) *
            (((dc * tOf s).choose (dv * s) : ℕ) : ℝ) / ((E.choose (dv * s) : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        have hinner : ∀ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n0)),
            ∀ T ∈ Finset.powersetCard (tOf s) (Finset.univ : Finset (Fin m0)),
              ((Finset.univ.filter fun σ : Equiv.Perm (Fin E) => ∀ e ∈ stubs hEA S, σ e ∈ stubs hEB T).card : ℝ) /
                (Fintype.card (Equiv.Perm (Fin E)) : ℝ) =
              (((dc * tOf s).choose (dv * s) : ℕ) : ℝ) / ((E.choose (dv * s) : ℕ) : ℝ) := by
          intro S hS T hT
          rw [perm_mapsTo_prob, card_stubs hdv hEA S, card_stubs hdc hEB T,
            (Finset.mem_powersetCard.mp hS).2, (Finset.mem_powersetCard.mp hT).2]
        have h1 : ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n0)),
            ∑ T ∈ Finset.powersetCard (tOf s) (Finset.univ : Finset (Fin m0)),
              (((Finset.univ.filter fun σ : Equiv.Perm (Fin E) => ∀ e ∈ stubs hEA S, σ e ∈ stubs hEB T).card : ℝ) /
                (Fintype.card (Equiv.Perm (Fin E)) : ℝ)) =
            ∑ _S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n0)),
              ∑ _T ∈ Finset.powersetCard (tOf s) (Finset.univ : Finset (Fin m0)),
                (((dc * tOf s).choose (dv * s) : ℕ) : ℝ) / ((E.choose (dv * s) : ℕ) : ℝ) :=
          Finset.sum_congr rfl fun S hS => Finset.sum_congr rfl fun T hT => hinner S hS T hT
        rw [h1]
        simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring

/-! ### 4. Linear-Size Entropy Bound & Simple Expander Existence (Theorem 6(c)) -/

/-- Two-variable configuration-model exponent `g(d1, d2, α, y)`:
`g(α, y) = h_nat(α) + (d1/d2) h_nat(y) + d1 y h_nat(α/y) - d1 h_nat(α)`.
At `y = (1 - δ) d2 α`, `g(d1, d2, α, y) = fExp d1 d2 δ α`. -/
def gExp (d1 d2 α y : ℝ) : ℝ :=
  hnat α + (d1 / d2) * hnat y + d1 * y * hnat (α / y) - d1 * hnat α

lemma gExp_eq_fExp (d1 d2 δ α : ℝ) :
    gExp d1 d2 α ((1 - δ) * d2 * α) = fExp d1 d2 δ α := rfl

/-- **Linear-Size Entropy Bound (Theorem 6(c), second bullet):**
For `n_0 = d_c u`, `m_0 = d_v u`, `E = d_v n_0 = d_c m_0`, `0 < s < n_0`, `0 < t < m_0`, and
`d_v s ≤ d_c t`, setting `α = s / n_0` and `y_t = t / m_0`, the exact configuration-model term
satisfies
`C(n_0, s) * C(m_0, t) * C(d_c t, d_v s) / C(E, d_v s) ≤ (E + 1) * exp(n_0 * gExp(d_v, d_c, α, y_t))`. -/
theorem config_model_linear_size_term_le {dv dc n0 m0 E s t : ℕ}
    (hdv : 0 < dv) (hdc : 0 < dc)
    (hEA : dv * n0 = E) (hEB : dc * m0 = E)
    (hs0 : 0 < s) (hsn : s < n0) (ht0 : 0 < t) (htm : t < m0) (hst : dv * s ≤ dc * t) :
    let α : ℝ := (s : ℝ) / (n0 : ℝ)
    let yt : ℝ := (t : ℝ) / (m0 : ℝ)
    ((n0.choose s : ℕ) : ℝ) * ((m0.choose t : ℕ) : ℝ) *
        (((dc * t).choose (dv * s) : ℕ) : ℝ) / ((E.choose (dv * s) : ℕ) : ℝ) ≤
      ((E : ℝ) + 1) * Real.exp ((n0 : ℝ) * gExp (dv : ℝ) (dc : ℝ) α yt) := by
  intro α yt
  have hdv_pos : (0 : ℝ) < (dv : ℝ) := Nat.cast_pos.mpr hdv
  have hdc_pos : (0 : ℝ) < (dc : ℝ) := Nat.cast_pos.mpr hdc
  have hn0_pos : (0 : ℝ) < (n0 : ℝ) := Nat.cast_pos.mpr (lt_trans hs0 hsn)
  have hm0_pos : (0 : ℝ) < (m0 : ℝ) := Nat.cast_pos.mpr (lt_trans ht0 htm)
  have hE_pos : (0 : ℝ) < (E : ℝ) := by
    have : 0 < E := by rw [← hEA]; exact Nat.mul_pos hdv (lt_trans hs0 hsn)
    exact Nat.cast_pos.mpr this
  have hEA_r : (dv : ℝ) * (n0 : ℝ) = (E : ℝ) := by exact_mod_cast hEA
  have hEB_r : (dc : ℝ) * (m0 : ℝ) = (E : ℝ) := by exact_mod_cast hEB
  have h1 := choose_le_exp_hnat hs0 hsn
  have h2 := choose_le_exp_hnat ht0 htm
  have h3 := choose_le_exp_hnat_of_le (Nat.mul_pos hdv hs0) hst
  have h4 := exp_hnat_div_le_choose (Nat.mul_pos hdv hs0)
    (show dv * s < E by rw [← hEA]; exact Nat.mul_lt_mul_of_pos_left hsn hdv)
  have hchE_pos : (0 : ℝ) < ((E.choose (dv * s) : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by rw [← hEA]; exact Nat.mul_le_mul_left dv hsn.le))
  -- Exact ratio identities: `(dv * s) / E = α` and `(dv * s) / (dc * t) = α / yt`
  have hrE : ((dv * s : ℕ) : ℝ) / (E : ℝ) = α := by
    push_cast; rw [← hEA_r]; simp only [α]; field_simp [hdv_pos.ne', hn0_pos.ne']
  have hrt : ((dv * s : ℕ) : ℝ) / ((dc * t : ℕ) : ℝ) = α / yt := by
    push_cast; simp only [α, yt]
    have hbal : (dv : ℝ) * (n0 : ℝ) = (dc : ℝ) * (m0 : ℝ) := hEA_r.trans hEB_r.symm
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht0
    field_simp [hdc_pos.ne', ht_pos.ne', hn0_pos.ne', hm0_pos.ne']
    nlinarith [hbal]
  have hm0_eq : (m0 : ℝ) = (n0 : ℝ) * ((dv : ℝ) / (dc : ℝ)) := by
    field_simp [hdc_pos.ne']; linarith [hEA_r.trans hEB_r.symm]
  have hdct_eq : ((dc * t : ℕ) : ℝ) = (n0 : ℝ) * ((dv : ℝ) * yt) := by
    push_cast; simp only [yt]
    have hbal : (dv : ℝ) * (n0 : ℝ) = (dc : ℝ) * (m0 : ℝ) := hEA_r.trans hEB_r.symm
    field_simp [hm0_pos.ne']; nlinarith [hbal]
  rw [hrt, hdct_eq] at h3
  rw [hrE] at h4
  have hnum : ((n0.choose s : ℕ) : ℝ) * ((m0.choose t : ℕ) : ℝ) *
      (((dc * t).choose (dv * s) : ℕ) : ℝ) ≤
      Real.exp ((n0 : ℝ) * hnat α) * Real.exp ((m0 : ℝ) * hnat yt) *
        Real.exp ((n0 : ℝ) * ((dv : ℝ) * yt) * hnat (α / yt)) := by
    exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
      (by positivity) (by positivity)
  have hden_pos : (0 : ℝ) < Real.exp ((E : ℝ) * hnat α) / ((E : ℝ) + 1) := by positivity
  calc ((n0.choose s : ℕ) : ℝ) * ((m0.choose t : ℕ) : ℝ) *
        (((dc * t).choose (dv * s) : ℕ) : ℝ) / ((E.choose (dv * s) : ℕ) : ℝ)
      ≤ (Real.exp ((n0 : ℝ) * hnat α) * Real.exp ((m0 : ℝ) * hnat yt) *
          Real.exp ((n0 : ℝ) * ((dv : ℝ) * yt) * hnat (α / yt))) /
        (Real.exp ((E : ℝ) * hnat α) / ((E : ℝ) + 1)) := by
        exact div_le_div₀ (by positivity) hnum hden_pos h4
    _ = ((E : ℝ) + 1) * Real.exp ((n0 : ℝ) * gExp (dv : ℝ) (dc : ℝ) α yt) := by
        rw [div_div_eq_mul_div, mul_comm _ ((E : ℝ) + 1), mul_div_assoc]
        congr 1
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
        congr 1
        unfold gExp
        rw [hm0_eq, ← hEA_r]
        ring

/-- **Existence of a Simple Good Configuration-Model Pairing (Theorem 6(c) Assembly):**
If the simple-pairing probability `|Simple| / E!` strictly exceeds the sum of the two
bad-expansion probabilities `|BadA| / E! + |BadB| / E!` (e.g. `|BadA|/E! + |BadB|/E! → 0`
while `|Simple|/E! → exp(-(dv-1)(dc-1)/2) > 0` by Bollobás–McKay), then there EXISTS a
simple pairing `σ ∈ Simple` avoiding both `BadA` and `BadB`! -/
theorem exists_simple_good_pairing {E : ℕ}
    (Simple BadA BadB : Finset (Equiv.Perm (Fin E)))
    (hprob : (BadA.card : ℝ) / (Fintype.card (Equiv.Perm (Fin E)) : ℝ) +
             (BadB.card : ℝ) / (Fintype.card (Equiv.Perm (Fin E)) : ℝ) <
             (Simple.card : ℝ) / (Fintype.card (Equiv.Perm (Fin E)) : ℝ)) :
    ∃ σ ∈ Simple, σ ∉ BadA ∧ σ ∉ BadB := by
  have hEfac_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin E)) : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]; positivity
  have hlt : BadA.card + BadB.card < Simple.card := by
    have h1 : ((BadA.card : ℝ) + (BadB.card : ℝ)) / (Fintype.card (Equiv.Perm (Fin E)) : ℝ) <
        (Simple.card : ℝ) / (Fintype.card (Equiv.Perm (Fin E)) : ℝ) := by
      rwa [add_div]
    have h2 : (BadA.card : ℝ) + (BadB.card : ℝ) < (Simple.card : ℝ) :=
      (div_lt_div_iff_of_pos_right hEfac_pos).mp h1
    exact_mod_cast h2
  by_contra hnone
  push Not at hnone
  have hsub : Simple ⊆ BadA ∪ BadB := by
    intro σ hσ
    by_cases hA : σ ∈ BadA
    · exact Finset.mem_union_left _ hA
    · exact Finset.mem_union_right _ (hnone σ hσ hA)
  have hle : Simple.card ≤ BadA.card + BadB.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le BadA BadB)
  omega

/-- A configuration-model pairing `σ : Equiv.Perm (Fin E)` (`E = dv * n0 = dc * m0`) is *simple*
if no two stubs of the same `A`-vertex map to stubs of the same `B`-vertex. -/
def IsSimplePairing {dv dc n0 m0 E : ℕ} (_hEA : dv * n0 = E) (_hEB : dc * m0 = E)
    (σ : Equiv.Perm (Fin E)) : Prop :=
  ∀ e1 e2 : Fin E, e1.val / dv = e2.val / dv → (σ e1).val / dc = (σ e2).val / dc → e1 = e2

/-- Adjacency relation induced by a configuration-model pairing `σ : Equiv.Perm (Fin E)`:
`a ∈ Fin n0` is adjacent to `b ∈ Fin m0` iff some stub of `a` pairs with a stub of `b`. -/
def pairingAdj {dv dc n0 m0 E : ℕ} (_hEA : dv * n0 = E) (_hEB : dc * m0 = E)
    (σ : Equiv.Perm (Fin E)) (a : Fin n0) (b : Fin m0) : Prop :=
  ∃ e : Fin E, e.val / dv = a.val ∧ (σ e).val / dc = b.val

/-- **Constructing an Actual `BipartiteExpander (Fin n0) (Fin m0)` from a Simple Good Pairing:**
Any simple pairing `σ : Equiv.Perm (Fin E)` that avoids `BadA` and `BadB` (where `σ⁻¹` avoids
the symmetric `B`-side bad event) directly yields a `HgpAbelConfinement.BipartiteExpander (Fin n0) (Fin m0)`
usable as the exact input to Theorem 6(a) (`hgp_abel_linear_confinement`) and
Theorem 6(b) (`hgp_abel_noisy_ssf_termination`)! -/
def simplePairingToExpander {dv dc n0 m0 E : ℕ} {γA δA γB δB : ℝ}
    (hdv : 0 < dv) (hdc : 0 < dc)
    (hEA : dv * n0 = E) (hEB : dc * m0 = E)
    (hδA0 : 0 ≤ δA) (hδB0 : 0 ≤ δB)
    (hγA_le : ∀ s : ℕ, (s : ℝ) ≤ γA * (n0 : ℝ) → Nat.floor ((1 - δA) * (dv : ℝ) * (s : ℝ)) ≤ m0)
    (hγB_le : ∀ s : ℕ, (s : ℝ) ≤ γB * (m0 : ℝ) → Nat.floor ((1 - δB) * (dc : ℝ) * (s : ℝ)) ≤ n0)
    (σ : Equiv.Perm (Fin E))
    (hsimp : IsSimplePairing hEA hEB σ)
    (hgoodA : ∀ s : ℕ, 2 ≤ s → (s : ℝ) ≤ γA * (n0 : ℝ) →
      ∀ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin n0)),
      ∀ T ∈ Finset.powersetCard (Nat.floor ((1 - δA) * (dv : ℝ) * (s : ℝ))) (Finset.univ : Finset (Fin m0)),
      ¬ (∀ e ∈ stubs hEA S, σ e ∈ stubs hEB T))
    (hgoodB : ∀ s : ℕ, 2 ≤ s → (s : ℝ) ≤ γB * (m0 : ℝ) →
      ∀ T ∈ Finset.powersetCard s (Finset.univ : Finset (Fin m0)),
      ∀ S ∈ Finset.powersetCard (Nat.floor ((1 - δB) * (dc : ℝ) * (s : ℝ))) (Finset.univ : Finset (Fin n0)),
      ¬ (∀ e ∈ stubs hEB T, σ.symm e ∈ stubs hEA S)) :
    HgpAbelConfinement.BipartiteExpander (Fin n0) (Fin m0) := by
  classical
  have hregA : ∀ a : Fin n0, (Finset.univ.filter fun b : Fin m0 => pairingAdj hEA hEB σ a b).card = dv := by
    intro a
    have hcard : (stubs hEA {a}).card = dv := by
      rw [card_stubs hdv hEA {a}, Finset.card_singleton, mul_one]
    refine Eq.trans ?_ hcard
    symm
    refine Finset.card_bij
      (fun e _ => ⟨(σ e).val / dc, Nat.div_lt_of_lt_mul (hEB.symm ▸ (σ e).isLt)⟩)
      (fun e he => ?_) ?_ ?_
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have ha : e.val / dv = a.val := by
        have hmem := (Finset.mem_filter.mp he).2
        rw [Finset.mem_singleton] at hmem
        exact congrArg Fin.val hmem
      exact ⟨e, ha, rfl⟩
    · intro e1 he1 e2 he2 heq
      have h1 : e1.val / dv = a.val := congrArg Fin.val (Finset.mem_singleton.mp (Finset.mem_filter.mp he1).2)
      have h2 : e2.val / dv = a.val := congrArg Fin.val (Finset.mem_singleton.mp (Finset.mem_filter.mp he2).2)
      exact hsimp e1 e2 (h1.trans h2.symm) (congrArg Fin.val heq)
    · intro b hb
      obtain ⟨e, ha, hbe⟩ := (Finset.mem_filter.mp hb).2
      refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton.mpr (Fin.ext ha)⟩,
        Fin.ext hbe⟩
  have hregB : ∀ b : Fin m0, (Finset.univ.filter fun a : Fin n0 => pairingAdj hEA hEB σ a b).card = dc := by
    intro b
    have hcard : (stubs hEB {b}).card = dc := by
      rw [card_stubs hdc hEB {b}, Finset.card_singleton, mul_one]
    refine Eq.trans ?_ hcard
    symm
    refine Finset.card_bij
      (fun e _ => ⟨(σ.symm e).val / dv, Nat.div_lt_of_lt_mul (hEA.symm ▸ (σ.symm e).isLt)⟩)
      (fun e he => ?_) ?_ ?_
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hb : e.val / dc = b.val := congrArg Fin.val (Finset.mem_singleton.mp (Finset.mem_filter.mp he).2)
      exact ⟨σ.symm e, rfl, by simpa using hb⟩
    · intro e1 he1 e2 he2 heq
      have h1 : e1.val / dc = b.val := congrArg Fin.val (Finset.mem_singleton.mp (Finset.mem_filter.mp he1).2)
      have h2 : e2.val / dc = b.val := congrArg Fin.val (Finset.mem_singleton.mp (Finset.mem_filter.mp he2).2)
      have hinv := hsimp (σ.symm e1) (σ.symm e2) (congrArg Fin.val heq) (by simpa using h1.trans h2.symm)
      exact σ.symm.injective hinv
    · intro a ha
      obtain ⟨e, hae, hbe⟩ := (Finset.mem_filter.mp ha).2
      refine ⟨σ e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton.mpr (Fin.ext hbe)⟩,
        Fin.ext (by simpa using hae)⟩
  refine
    { adj := pairingAdj hEA hEB σ
      decAdj := inferInstance
      dv := dv
      dc := dc
      γA := γA
      δA := δA
      γB := γB
      δB := δB
      regA := hregA
      regB := hregB
      expA := ?_
      expB := ?_ }
  · intro S hS
    set N := S.biUnion fun a => Finset.univ.filter fun b : Fin m0 => pairingAdj hEA hEB σ a b
    by_cases hS0 : S.card = 0
    · simp [hS0]
    · by_cases hS1 : S.card = 1
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS1
        have hNcard : N.card = dv := by
          simp only [N, Finset.singleton_biUnion]
          exact hregA a
        rw [hNcard, Finset.card_singleton]; push_cast
        have hdv_nn : (0 : ℝ) ≤ (dv : ℝ) := Nat.cast_nonneg dv
        nlinarith
      · have hS2 : 2 ≤ S.card := by omega
        by_contra hlt
        push Not at hlt
        set t := Nat.floor ((1 - δA) * (dv : ℝ) * (S.card : ℝ))
        have hN_le_t : N.card ≤ t := Nat.le_floor hlt.le
        have ht_le_m0 : t ≤ m0 := hγA_le S.card (by simpa [Fintype.card_fin] using hS)
        obtain ⟨T, hNT, hTcard⟩ := Finset.exists_superset_card_eq hN_le_t
          (by simpa [Fintype.card_fin] using ht_le_m0)
        apply hgoodA S.card hS2 (by simpa [Fintype.card_fin] using hS)
          S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩)
          T (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTcard⟩)
        intro e he
        have haS : ⟨e.val / dv, Nat.div_lt_of_lt_mul (hEA.symm ▸ e.isLt)⟩ ∈ S := (Finset.mem_filter.mp he).2
        have hbN : ⟨(σ e).val / dc, Nat.div_lt_of_lt_mul (hEB.symm ▸ (σ e).isLt)⟩ ∈ N :=
          Finset.mem_biUnion.mpr ⟨_, haS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e, rfl, rfl⟩⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNT hbN⟩
  · intro T hT
    set N := T.biUnion fun b => Finset.univ.filter fun a : Fin n0 => pairingAdj hEA hEB σ a b
    by_cases hT0 : T.card = 0
    · simp [hT0]
    · by_cases hT1 : T.card = 1
      · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hT1
        have hNcard : N.card = dc := by
          simp only [N, Finset.singleton_biUnion]
          exact hregB b
        rw [hNcard, Finset.card_singleton]; push_cast
        have hdc_nn : (0 : ℝ) ≤ (dc : ℝ) := Nat.cast_nonneg dc
        nlinarith
      · have hT2 : 2 ≤ T.card := by omega
        by_contra hlt
        push Not at hlt
        set s := Nat.floor ((1 - δB) * (dc : ℝ) * (T.card : ℝ))
        have hN_le_s : N.card ≤ s := Nat.le_floor hlt.le
        have hs_le_n0 : s ≤ n0 := hγB_le T.card (by simpa [Fintype.card_fin] using hT)
        obtain ⟨S, hNS, hScard⟩ := Finset.exists_superset_card_eq hN_le_s
          (by simpa [Fintype.card_fin] using hs_le_n0)
        apply hgoodB T.card hT2 (by simpa [Fintype.card_fin] using hT)
          T (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩)
          S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩)
        intro e he
        have hbT : ⟨e.val / dc, Nat.div_lt_of_lt_mul (hEB.symm ▸ e.isLt)⟩ ∈ T := (Finset.mem_filter.mp he).2
        have haN : ⟨(σ.symm e).val / dv, Nat.div_lt_of_lt_mul (hEA.symm ▸ (σ.symm e).isLt)⟩ ∈ N :=
          Finset.mem_biUnion.mpr ⟨_, hbT, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨σ.symm e, rfl, by simp⟩⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNS haN⟩

end InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.ConfigModelExpander
