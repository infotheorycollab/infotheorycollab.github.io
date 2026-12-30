import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.SingleClass

/-!
# Theorem 3(2): reduction to the minimum admissible group order `m_n`
-/

open Finset Real

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds

/-- Some finite abelian group of order `m` carries an admissible tuple of length `n`. -/
def AdmOrder (n m : ℕ) : Prop :=
  ∃ (ι G : Type) (_ : DecidableEq ι) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G)
    (a : ι → G) (U : Finset ι), U.card = n ∧ Fintype.card G = m ∧ Admissible a U

/-- The minimum admissible group order `m_n`. -/
noncomputable def minOrder (n : ℕ) : ℕ := sInf {m | AdmOrder n m}

theorem admOrder_nonempty (n : ℕ) : ∃ m, AdmOrder n m := by
  obtain ⟨q, hqn, hq⟩ := Nat.exists_infinite_primes (n + 3)
  haveI : Fact q.Prime := ⟨hq⟩
  refine ⟨Fintype.card (ZMod q × ZMod q), ℕ, ZMod q × ZMod q, inferInstance, inferInstance,
    inferInstance, inferInstance, parab q, Icc 1 n, by simp, rfl,
    parab_admissible q (by omega) n (by omega)⟩

theorem minOrder_mem (n : ℕ) : AdmOrder n (minOrder n) :=
  Nat.sInf_mem (s := {m | AdmOrder n m}) (admOrder_nonempty n)

theorem minOrder_le {n m : ℕ} (h : AdmOrder n m) : minOrder n ≤ m := Nat.sInf_le h

variable {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The subgroup `K = ⟨a_i⟩` carries an admissible tuple, so `m_n ≤ |K|`. -/
theorem minOrder_le_card_genSet {a : ι → G} {U : Finset ι} (hadm : Admissible a U) :
    minOrder U.card ≤ (genSet a U).card := by
  classical
  set K := AddSubgroup.closure (a '' (U : Set ι)) with hKdef
  let a' : ι → K := fun i => if h : a i ∈ K then ⟨a i, h⟩ else 0
  have hcoe : ∀ x ⊆ U, ((syn a' x : K) : G) = syn a x := by
    intro x hx
    unfold syn
    rw [AddSubgroup.val_finsetSum]
    refine sum_congr rfl fun i hi => ?_
    have : a i ∈ K := AddSubgroup.subset_closure ⟨i, hx hi, rfl⟩
    simp [a', this]
  have hadm' : Admissible a' U := by
    intro A hA B hB hAc hBc h
    apply hadm A hA B hB hAc hBc
    rw [← hcoe A hA, ← hcoe B hB, h]
  haveI : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = (genSet a U).card := by
    rw [Fintype.card_subtype]
    unfold genSet
    congr 1
  refine (minOrder_le ⟨ι, K, inferInstance, inferInstance, inferInstance, inferInstance, a', U,
    rfl, rfl, hadm'⟩).trans hcard.le

/-- **Theorem 3(2), finite parts.** `1 + n + C(n,2) ≤ m_n`, and some group of order `m_n` carries
an admissible tuple with a class of size at least `2^n/m_n`. -/
theorem thm3_minOrder_finite (n : ℕ) :
    1 + n + n.choose 2 ≤ minOrder n ∧
    ∃ (ι G : Type) (_ : DecidableEq ι) (_ : AddCommGroup G) (_ : Fintype G) (_ : DecidableEq G)
      (a : ι → G) (U : Finset ι), U.card = n ∧ Fintype.card G = minOrder n ∧ Admissible a U ∧
      ∃ s, 2 ^ n ≤ minOrder n * (fiber a U s).card := by
  obtain ⟨ι, G, _, _, _, _, a, U, hU, hG, hadm⟩ := minOrder_mem n
  refine ⟨?_, ι, G, inferInstance, inferInstance, inferInstance, inferInstance, a, U, hU, hG,
    hadm, ?_⟩
  · have := hadm.card_ge; rw [hU, hG] at this; exact this
  · obtain ⟨s, hs⟩ := exists_large_fiber a U
    refine ⟨s, ?_⟩
    rw [hG] at hs
    simpa [hU] using hs

/-- **Theorem 3(2), asymptotics** (assuming primes in short intervals). For every `ε > 0` and all
large `n`: `m_n ≤ (1 + ε) n^2`, and every admissible tuple of length `n` over every finite abelian
group has `m_n P_*(a) ≤ 1 + ε`. Together with the finite parts, `M_all(n) = (1 + o(1)) 2^n/m_n`
and `(1/2 - o(1)) n^2 ≤ m_n ≤ (1 + o(1)) n^2`. -/
theorem thm3_minOrder_asymp (hP : ShortIntervalPrimes) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ,
    ∀ n : ℕ, N0 ≤ n → (minOrder n : ℝ) ≤ (1 + ε) * (n : ℝ) ^ 2 ∧
      ∀ {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]
        (a : ι → G) (U : Finset ι) (s : G), Admissible a U → U.card = n →
        (minOrder n : ℝ) * mu a U s ≤ 1 + ε := by
  set η := min ε 1 with hηdef
  have hη0 : 0 < η := lt_min hε one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηε : η ≤ ε := min_le_left _ _
  set t := η / 8 with htdef
  have ht : 0 < t := by positivity
  obtain ⟨N1, hN1⟩ := prime_setup hP t ht
  obtain ⟨N2, hN2⟩ := exists_N0 (t / 6300) (max (10 ^ 4) (2 / t)) (by positivity)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  obtain ⟨q, hF, hq2, hq1, hqle, hpa, hpodd, -⟩ := hN1 n ((le_max_left _ _).trans hn)
  obtain ⟨hB, h1, hz⟩ := hN2 n ((le_max_right _ _).trans hn)
  have hB1 : (10 : ℝ) ^ 4 ≤ n := (le_max_left _ _).trans hB
  have hB2 : 2 / t ≤ (n : ℝ) := (le_max_right _ _).trans hB
  have hn0 : (0 : ℝ) < n := by linarith
  have h7 : (1 + t) ^ 3 ≤ 1 + η := by
    have : t ≤ 1 / 8 := by rw [htdef]; linarith
    nlinarith [mul_pos ht ht]
  have hmn : (minOrder n : ℝ) ≤ (1 + t) ^ 2 * (n : ℝ) ^ 2 := by
    have hle := minOrder_le (n := n) (m := Fintype.card (ZMod q × ZMod q))
      ⟨ℕ, ZMod q × ZMod q, inferInstance, inferInstance, inferInstance, inferInstance, parab q,
        Icc 1 n, by simp, rfl, hpa⟩
    rw [Fintype.card_prod, ZMod.card] at hle
    have : (minOrder n : ℝ) ≤ (q : ℝ) * q := by exact_mod_cast hle
    have hq0 : (0 : ℝ) ≤ q := by positivity
    nlinarith [mul_le_mul hqle hqle hq0 (by positivity)]
  have hm0 : (0 : ℝ) ≤ minOrder n := by positivity
  refine ⟨?_, fun a U s hadm hU => ?_⟩
  · refine hmn.trans ?_
    have : (1 + t) ^ 2 ≤ 1 + ε := by nlinarith [mul_pos ht ht]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  · subst hU
    have hm4 : 10 ^ 4 ≤ U.card := by exact_mod_cast hB1
    rcases adm_dichotomy hadm hm4 (lam := 2) (by norm_num) (by norm_num)
      (energy_le_lam hadm (Or.inl rfl)) with hA | hBq
    · have h := hA s
      have hz' : 6300 * (log (U.card : ℝ) / U.card) ≤ t := by
        have := mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 6300)
        rw [mul_div_cancel₀ _ (by norm_num)] at this; exact this
      have hmu0 := mu_nonneg (a := a) (U := U) s
      have h2 : (U.card : ℝ) ^ 2 * mu a U s ≤ 1 + t := by
        calc (U.card : ℝ) ^ 2 * mu a U s ≤ (U.card : ℝ) ^ 2 *
              (2 / 2 * (1 + 6300 * (log U.card / U.card)) / (U.card : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left h (by positivity)
          _ = 1 + 6300 * (log U.card / U.card) := by field_simp
          _ ≤ 1 + t := by linarith
      calc (minOrder U.card : ℝ) * mu a U s ≤ (1 + t) ^ 2 * (U.card : ℝ) ^ 2 * mu a U s :=
            mul_le_mul_of_nonneg_right hmn hmu0
        _ = (1 + t) ^ 2 * ((U.card : ℝ) ^ 2 * mu a U s) := by ring
        _ ≤ (1 + t) ^ 2 * (1 + t) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = (1 + t) ^ 3 := by ring
        _ ≤ 1 + ε := by linarith
    · have hPK := Pstar_le_of_equi hBq (by positivity)
      have hmu := (mu_le_Pstar (a := a) (U := U) s).trans hPK
      have hK : (minOrder U.card : ℝ) ≤ (genSet a U).card := by
        exact_mod_cast minOrder_le_card_genSet hadm
      have hKpos : (0 : ℝ) < (genSet a U).card := by
        exact_mod_cast card_pos.2 ⟨0, mem_genSet.2 (zero_mem _)⟩
      have h1' : (minOrder U.card : ℝ) * ((genSet a U).card : ℝ)⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one hKpos]; exact hK
      have h2' : (minOrder U.card : ℝ) * ((U.card : ℝ) ^ 4)⁻¹ ≤ ε := by
        have hn2 : (1 + t) ^ 2 ≤ 2 := by nlinarith
        have : (minOrder U.card : ℝ) ≤ 2 * (U.card : ℝ) ^ 2 :=
          hmn.trans (mul_le_mul_of_nonneg_right hn2 (by positivity))
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        have hn2' : 2 ≤ ε * (U.card : ℝ) ^ 2 := by
          have : 2 / t ≤ (U.card : ℝ) := hB2
          have h3 := (div_le_iff₀ ht).1 this
          have h4 : t ≤ ε := by rw [htdef]; linarith
          have h5 : (1 : ℝ) ≤ U.card := by linarith
          nlinarith [mul_le_mul_of_nonneg_right h4 (by positivity : (0 : ℝ) ≤ (U.card : ℝ))]
        nlinarith
      calc (minOrder U.card : ℝ) * mu a U s ≤ (minOrder U.card : ℝ) *
            (((genSet a U).card : ℝ)⁻¹ + ((U.card : ℝ) ^ 4)⁻¹) := mul_le_mul_of_nonneg_left hmu hm0
        _ ≤ 1 + ε := by rw [mul_add]; linarith

end InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds
