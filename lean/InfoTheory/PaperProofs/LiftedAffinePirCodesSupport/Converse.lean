import InfoTheory.PaperProofs.LiftedAffinePirCodesSupport.LiftedAG
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# Section III: Sharp Restricted Converse for Single-Parity Recoveries (Theorem 2)

Formalizes Theorem 2 (`thm:converse`):
- For any `q ≥ 2` and any systematic binary generator matrix `G = [I_s | P]` of dimension `s` and
  redundancy `r` where every message bit `i` admits `q` pairwise disjoint single-parity recovery
  sets (each disjoint from `{i}`), `Nat.choose q 2 * s ≤ Nat.choose r 2` and
  `⌈√(q(q - 1) s + 1/4) + 1/2⌉₊ ≤ r`.
- Defining `r_pir_sp s (q + 2)` as the minimum redundancy over systematic `(q + 2)`-PIR codes
  with singleton recovery and `q` single-parity recoveries per bit, for every prime power `q ≥ 3`,
  `r_pir_sp s (q + 2) / √s → √(q(q - 1))` as `s → ∞`.
-/

open Finset BigOperators

namespace InfoTheory.PaperProofs.LiftedAffinePirCodes

/-- Theorem 2 (Converse inequality): If a systematic binary parity matrix `P` of size `s × r`
supplies `q ≥ 2` pairwise disjoint single-parity recoveries per bit, then
`Nat.choose q 2 * s ≤ Nat.choose r 2` and (when `s ≥ 1`)
`⌈√(q(q - 1) s + 1/4) + 1/2⌉₊ ≤ r`. -/
theorem theorem2_single_parity_converse {s r q : ℕ} (hq : 2 ≤ q)
    (P : Matrix (Fin s) (Fin r) (ZMod 2)) (hP : HasSingletonAndSingleParities P q) :
    Nat.choose q 2 * s ≤ Nat.choose r 2 ∧
    (1 ≤ s → Nat.ceil (Real.sqrt ((q * (q - 1) * s : ℕ) + (1 : ℝ) / 4) + 1 / 2) ≤ r) := by
  choose j S hnotmem hdisj hsum using hP
  -- Support of parity column `j i a` is `insert i (S i a)`.
  have hsupp : ∀ i : Fin s, ∀ a : Fin q, ∀ ℓ : Fin s,
      P ℓ (j i a) = 1 ↔ ℓ = i ∨ ℓ ∈ S i a := by
    intro i a ℓ
    have h := congrFun (hsum i a) ℓ
    simp only [Pi.add_apply, colVec, Finset.sum_apply, Pi.single_apply] at h
    rw [Finset.sum_ite_eq] at h
    by_cases hℓi : ℓ = i
    · subst hℓi
      rw [if_neg (hnotmem ℓ a), if_pos rfl, add_zero] at h
      simp [h]
    · rw [if_neg hℓi] at h
      by_cases hℓS : ℓ ∈ S i a
      · rw [if_pos hℓS] at h
        have h1 : P ℓ (j i a) = 1 := by
          have hc : P ℓ (j i a) = 0 ∨ P ℓ (j i a) = 1 :=
            (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (P ℓ (j i a))
          rcases hc with h0 | h1
          · rw [h0, zero_add] at h; exact absurd h (by decide)
          · exact h1
        simp [h1, hℓS]
      · rw [if_neg hℓS, add_zero] at h
        simp [h, hℓi, hℓS]
  -- Each bit `i` owns the `Nat.choose q 2` unordered pairs `{j i a, j i b}` (`a ≠ b`) in `powersetCard 2 univ`.
  let pairSet : Fin s → Finset (Finset (Fin r)) := fun i =>
    ((Finset.univ : Finset (Fin q)).image (j i)).powersetCard 2
  have hcard_pairSet : ∀ i : Fin s, (pairSet i).card = Nat.choose q 2 := by
    intro i
    simp only [pairSet, Finset.card_powersetCard, Finset.card_image_of_injective _ (j i).injective,
      Finset.card_univ, Fintype.card_fin]
  -- Any two distinct bits `i₁ ≠ i₂` have disjoint `pairSet`.
  have hdisj_pairs : Set.PairwiseDisjoint (Finset.univ : Finset (Fin s)) pairSet := by
    intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [pairSet, Finset.mem_powersetCard] at he1 he2
    rcases Finset.card_eq_two.mp he1.2 with ⟨p₁, p₂, hpne, rfl⟩
    have hp1_1 : p₁ ∈ Finset.univ.image (j i₁) := he1.1 (by simp)
    have hp2_1 : p₂ ∈ Finset.univ.image (j i₁) := he1.1 (by simp)
    have hp1_2 : p₁ ∈ Finset.univ.image (j i₂) := he2.1 (by simp)
    have hp2_2 : p₂ ∈ Finset.univ.image (j i₂) := he2.1 (by simp)
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp1_1 hp2_1 hp1_2 hp2_2
    rcases hp1_1 with ⟨a₁, rfl⟩
    rcases hp2_1 with ⟨b₁, rfl⟩
    rcases hp1_2 with ⟨a₂, ha₂⟩
    rcases hp2_2 with ⟨b₂, hb₂⟩
    have hab1 : a₁ ≠ b₁ := fun h => hpne (congrArg (j i₁) h)
    -- `i₂` lies in the support of both `j i₁ a₁` (= `j i₂ a₂`) and `j i₁ b₁` (= `j i₂ b₂`).
    have hi2_1 : P i₂ (j i₁ a₁) = 1 := by
      rw [← ha₂, hsupp i₂ a₂ i₂]; exact Or.inl rfl
    have hi2_2 : P i₂ (j i₁ b₁) = 1 := by
      rw [← hb₂, hsupp i₂ b₂ i₂]; exact Or.inl rfl
    have hmem1 : i₂ ∈ S i₁ a₁ := by
      rcases (hsupp i₁ a₁ i₂).mp hi2_1 with heq | hmem
      · exact absurd heq.symm hne
      · exact hmem
    have hmem2 : i₂ ∈ S i₁ b₁ := by
      rcases (hsupp i₁ b₁ i₂).mp hi2_2 with heq | hmem
      · exact absurd heq.symm hne
      · exact hmem
    exact Finset.disjoint_left.mp (hdisj i₁ hab1) hmem1 hmem2
  -- Count pairs in `(Finset.univ : Finset (Fin r)).powersetCard 2`.
  have hsub : (Finset.univ : Finset (Fin s)).biUnion pairSet ⊆
      (Finset.univ : Finset (Fin r)).powersetCard 2 := by
    intro e he
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, pairSet, Finset.mem_powersetCard] at he ⊢
    rcases he with ⟨i, _, hcard⟩
    exact ⟨Finset.subset_univ _, hcard⟩
  have hcount : Nat.choose q 2 * s ≤ Nat.choose r 2 := by
    have hle := Finset.card_le_card hsub
    rw [Finset.card_biUnion hdisj_pairs, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hle
    simp_rw [hcard_pairSet] at hle
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm] at hle
    exact hle
  refine ⟨hcount, fun hs1 => ?_⟩
  have hmul : q * (q - 1) * s ≤ r * (r - 1) := by
    rw [Nat.choose_two_right, Nat.choose_two_right] at hcount
    have hq_even : 2 ∣ q * (q - 1) := Nat.even_mul_pred_self q |>.two_dvd
    have hr_even : 2 ∣ r * (r - 1) := Nat.even_mul_pred_self r |>.two_dvd
    have h2 : 2 * (q * (q - 1) / 2 * s) ≤ 2 * (r * (r - 1) / 2) := Nat.mul_le_mul_left 2 hcount
    rw [← mul_assoc, Nat.mul_div_cancel' hq_even, Nat.mul_div_cancel' hr_even] at h2
    exact h2
  have hr1 : 1 ≤ r := by
    by_contra hr0
    have h0 : r = 0 := by omega
    subst h0
    have hpos : 0 < q * (q - 1) * s := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hs1
    simp at hmul
    omega
  exact nat_ceil_sqrt_le_of_mul_pred hr1 hmul

/-- Existence of a systematic `(q + 2)`-PIR code with singleton + `q` single-parity recoveries
for any prime power `q ≥ 3` and `s ≥ 1` (via Theorem 1 with `d = 1` and sufficiently large `m`). -/
lemma exists_sp_pirCode {q : ℕ} (hq_pp : IsPrimePow q) (hq : 3 ≤ q) {s : ℕ} (hs : 1 ≤ s) :
    ∃ r : ℕ, ∃ P : Matrix (Fin s) (Fin r) (ZMod 2),
      IsPirCode s (s + r) (q + 2) (sysMatrix P) ∧ HasSingletonAndSingleParities P q := by
  rcases lemma1_infinitely_many_primes hq s with ⟨p, hp, hsp, hmod⟩
  have hm_pos : 1 ≤ p := hp.pos
  have hm_primes : ∀ p' : ℕ, Nat.Prime p' → p' ∣ p → p' ≡ 1 [MOD q - 1] := fun p' hp' hd => by
    rwa [(Nat.prime_dvd_prime_iff_eq hp' hp).mp hd]
  have hs_le : s ≤ sMax q 1 p := by
    unfold sMax
    simp only [pow_one]
    have hq_pos : 0 < q * (q - 1) := Nat.mul_pos (by omega) (by omega)
    rw [Nat.div_self hq_pos, one_mul]
    nlinarith
  rcases theorem1_finite hq_pp hq (d := 1) (m := p) le_rfl hm_pos hm_primes hs hs_le with ⟨P, hpir, hsp'⟩
  exact ⟨q ^ 1 * p + 1, P, hpir, hsp'⟩

/-- Minimum redundancy `r_PIR^sp(s, q + 2)` over systematic `(q + 2)`-PIR codes with singleton
recovery and `q` single-parity recoveries per bit (for prime powers `q ≥ 3` and `s ≥ 1`). -/
noncomputable def r_pir_sp (q : ℕ) (hq_pp : IsPrimePow q) (hq : 3 ≤ q) (s : ℕ) : ℕ :=
  if hs : 1 ≤ s then
    @Nat.find (fun r => ∃ P : Matrix (Fin s) (Fin r) (ZMod 2),
      IsPirCode s (s + r) (q + 2) (sysMatrix P) ∧ HasSingletonAndSingleParities P q)
      (Classical.decPred _) (exists_sp_pirCode hq_pp hq hs)
  else 0

/-- Shared asymptotic upper bound for any redundancy function `f` bounded by `q^d * m + 1`
whenever `1 ≤ s ≤ sMax q d m` for admissible `m`. -/
private lemma eventually_upper_of_le_lifted {q : ℕ} (hq : 3 ≤ q) (f : ℕ → ℕ)
    (hf : ∀ d m s : ℕ, 1 ≤ d → 1 ≤ m →
      (∀ p : ℕ, Nat.Prime p → p ∣ m → p ≡ 1 [MOD q - 1]) →
      1 ≤ s → s ≤ sMax q d m → f s ≤ q ^ d * m + 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℕ in Filter.atTop,
      (f s : ℝ) / Real.sqrt s < Real.sqrt ((q * (q - 1) : ℕ) : ℝ) + ε := by
  have hq_pos : 0 < Real.sqrt ((q * (q - 1) : ℕ) : ℝ) := by
    apply Real.sqrt_pos.mpr
    have : 0 < q * (q - 1) := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  let δ := ε / (2 * Real.sqrt ((q * (q - 1) : ℕ) : ℝ))
  have hδ : 0 < δ := by positivity
  set ε' : ℝ := min δ (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hδ (by norm_num)
  have hε'_le_δ : ε' ≤ δ := min_le_left _ _
  have hε'_le_half : ε' ≤ 1 / 2 := min_le_right _ _
  have hex_d : ∃ d : ℕ, 1 ≤ d ∧ Real.sqrt ((q ^ d : ℝ) / ((q ^ d : ℝ) - 1)) < 1 + ε' / 3 := by
    let target : ℝ := 1 + ε' / 3
    have ht_gt : 1 < target := by dsimp only [target]; linarith
    have htsq_gt : 1 < target ^ 2 := by nlinarith
    let B : ℕ := Nat.ceil (target ^ 2 / (target ^ 2 - 1)) + 1
    let d : ℕ := max 1 B
    refine ⟨d, le_max_left _ _, ?_⟩
    have hqd_ge : (d : ℝ) < (q : ℝ) ^ d := by
      have hnat : d < q ^ d := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by omega) d)
      exact_mod_cast hnat
    have hB_le : (B : ℝ) ≤ (d : ℝ) := by exact_mod_cast (le_max_right 1 B)
    have hqd_gt : target ^ 2 / (target ^ 2 - 1) < (q : ℝ) ^ d := by
      have hceil := Nat.le_ceil (target ^ 2 / (target ^ 2 - 1))
      have : (B : ℝ) = (Nat.ceil (target ^ 2 / (target ^ 2 - 1)) : ℝ) + 1 := by simp [B]
      linarith
    have hqd_gt1 : (1 : ℝ) < (q : ℝ) ^ d := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (le_max_left 1 B)
      linarith
    have hratio : (q : ℝ) ^ d / ((q : ℝ) ^ d - 1) < target ^ 2 := by
      rw [div_lt_iff₀ (by linarith : 0 < (q : ℝ) ^ d - 1)]
      rw [div_lt_iff₀ (by linarith : 0 < target ^ 2 - 1)] at hqd_gt
      nlinarith
    calc Real.sqrt ((q ^ d : ℝ) / ((q ^ d : ℝ) - 1))
        < Real.sqrt (target ^ 2) := Real.sqrt_lt_sqrt (div_nonneg (by positivity) (by linarith)) hratio
      _ = target := Real.sqrt_sq (by linarith)
  rcases hex_d with ⟨d, hd, hsqrt_d⟩
  rcases lemma1_two_distinct_primes hq with ⟨p₁, p₂, hp₁, hp₂, hne_p, hmod₁, hmod₂⟩
  rcases lemma2_two_prime_density hp₁ hp₂ hne_p (by linarith : 0 < ε' / 3) with ⟨x₀, hx₀_pos, hdens⟩
  have hq_nat_pos : (0 : ℝ) < ((q * (q - 1) : ℕ) : ℝ) := by
    have : 0 < q * (q - 1) := Nat.mul_pos (by omega) (by omega); exact_mod_cast this
  have hqd_ge3 : 3 ≤ q ^ d := le_trans hq (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q) hd)
  have hQ_pos : (0 : ℝ) < ((q ^ d * (q ^ d - 1) : ℕ) : ℝ) := by
    have : 0 < q ^ d * (q ^ d - 1) := Nat.mul_pos (by omega) (by omega); exact_mod_cast this
  let c_err : ℝ := (2 / 9) * ε' * Real.sqrt ((q * (q - 1) : ℕ) : ℝ)
  have hc_pos : 0 < c_err := by positivity
  let S₁ : ℕ := Nat.ceil (x₀ ^ 2 * ((q ^ d * (q ^ d - 1) : ℕ) : ℝ) / ((q * (q - 1) : ℕ) : ℝ)) + 1
  let S₂ : ℕ := Nat.ceil ((1 / c_err) ^ 2) + 1
  rw [Filter.eventually_atTop]
  refine ⟨max 1 (max S₁ S₂), fun s hs => ?_⟩
  have hs1 : 1 ≤ s := le_trans (le_max_left _ _) hs
  have hsS1 : S₁ ≤ s := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hs
  have hsS2 : S₂ ≤ s := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hs
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
  let x : ℝ := Real.sqrt (((q * (q - 1) : ℕ) : ℝ) * (s : ℝ) / ((q ^ d * (q ^ d - 1) : ℕ) : ℝ))
  have hx_ge : x₀ ≤ x := by
    have hsq : x₀ ^ 2 ≤ ((q * (q - 1) : ℕ) : ℝ) * (s : ℝ) / ((q ^ d * (q ^ d - 1) : ℕ) : ℝ) := by
      have h1 : x₀ ^ 2 * ((q ^ d * (q ^ d - 1) : ℕ) : ℝ) / ((q * (q - 1) : ℕ) : ℝ) ≤ (s : ℝ) := by
        have hceil := Nat.le_ceil (x₀ ^ 2 * ((q ^ d * (q ^ d - 1) : ℕ) : ℝ) / ((q * (q - 1) : ℕ) : ℝ))
        have hs1r : (S₁ : ℝ) ≤ (s : ℝ) := by exact_mod_cast hsS1
        have : (S₁ : ℝ) = (Nat.ceil (x₀ ^ 2 * ((q ^ d * (q ^ d - 1) : ℕ) : ℝ) / ((q * (q - 1) : ℕ) : ℝ)) : ℝ) + 1 := by simp [S₁]
        linarith
      rw [div_le_iff₀ hq_nat_pos] at h1
      rw [le_div_iff₀ hQ_pos]
      linarith
    calc x₀ = Real.sqrt (x₀ ^ 2) := (Real.sqrt_sq (le_of_lt hx₀_pos)).symm
      _ ≤ x := Real.sqrt_le_sqrt hsq
  rcases hdens x hx_ge with ⟨a, b, hlo, hhi⟩
  let m : ℕ := p₁ ^ a * p₂ ^ b
  have hm_pos : 1 ≤ m := Nat.mul_pos (pow_pos hp₁.pos a) (pow_pos hp₂.pos b)
  have hm_real : (m : ℝ) = (p₁ : ℝ) ^ a * (p₂ : ℝ) ^ b := by simp [m]
  have hm_primes : ∀ p : ℕ, Nat.Prime p → p ∣ m → p ≡ 1 [MOD q - 1] := by
    intro p hp hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · rwa [(Nat.prime_dvd_prime_iff_eq hp hp₁).mp (hp.dvd_of_dvd_pow h1)]
    · rwa [(Nat.prime_dvd_prime_iff_eq hp hp₂).mp (hp.dvd_of_dvd_pow h2)]
  have hs_le_sMax : s ≤ sMax q d m := by
    have hlines_eq : (q * (q - 1)) ∣ (q ^ d * (q ^ d - 1)) :=
      mul_dvd_mul (dvd_pow_self q (by omega)) (by simpa using Nat.sub_dvd_pow_sub_pow q 1 d)
    have hsMax_mul : sMax q d m * (q * (q - 1)) = q ^ d * (q ^ d - 1) * m ^ 2 := by
      unfold sMax; rw [mul_right_comm, Nat.div_mul_cancel hlines_eq]
    have hreal_ineq : ((q * (q - 1) : ℕ) : ℝ) * (s : ℝ) ≤
        ((q ^ d * (q ^ d - 1) : ℕ) : ℝ) * (m : ℝ) ^ 2 := by
      have hxsq : x ^ 2 = ((q * (q - 1) : ℕ) : ℝ) * (s : ℝ) / ((q ^ d * (q ^ d - 1) : ℕ) : ℝ) :=
        Real.sq_sqrt (by positivity)
      have hxm : x ^ 2 ≤ (m : ℝ) ^ 2 := by
        rw [hm_real]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hlo 2
      rw [hxsq, div_le_iff₀ hQ_pos] at hxm; linarith
    have hnat_ineq : q * (q - 1) * s ≤ q ^ d * (q ^ d - 1) * m ^ 2 := by exact_mod_cast hreal_ineq
    rw [← hsMax_mul] at hnat_ineq
    have hqq_pos : 0 < q * (q - 1) := Nat.mul_pos (by omega) (by omega)
    have hle_mul : q * (q - 1) * s ≤ q * (q - 1) * sMax q d m := by
      simpa [mul_comm (sMax q d m)] using hnat_ineq
    exact Nat.le_of_mul_le_mul_left hle_mul hqq_pos
  have hr_le : f s ≤ q ^ d * m + 1 := hf d m s hd hm_pos hm_primes hs1 hs_le_sMax
  have hr_real : (f s : ℝ) ≤ (q : ℝ) ^ d * (m : ℝ) + 1 := by exact_mod_cast hr_le
  have hqd_sub : ((q ^ d - 1 : ℕ) : ℝ) = (q : ℝ) ^ d - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q ^ d), Nat.cast_pow, Nat.cast_one]
  have hqdm : (q : ℝ) ^ d * (m : ℝ) ≤ (1 + ε' / 3) ^ 2 * Real.sqrt ((q * (q - 1) : ℕ) : ℝ) * Real.sqrt (s : ℝ) := by
    have hx_eq : (q : ℝ) ^ d * x =
        Real.sqrt ((q : ℝ) ^ d / ((q : ℝ) ^ d - 1)) * Real.sqrt ((q * (q - 1) : ℕ) : ℝ) * Real.sqrt (s : ℝ) := by
      have hqd_pos : (0 : ℝ) < (q : ℝ) ^ d := by positivity
      have hqd1_pos : (0 : ℝ) < (q : ℝ) ^ d - 1 := by
        have h3 : (3 : ℝ) ≤ (q : ℝ) ^ d := by exact_mod_cast hqd_ge3
        linarith
      have hQ_cast : ((q ^ d * (q ^ d - 1) : ℕ) : ℝ) = (q : ℝ) ^ d * ((q : ℝ) ^ d - 1) := by
        rw [Nat.cast_mul, Nat.cast_pow, hqd_sub]
      rw [← Real.sqrt_mul (div_nonneg (le_of_lt hqd_pos) (le_of_lt hqd1_pos)),
          ← Real.sqrt_mul (by positivity)]
      have hlhs : (q : ℝ) ^ d * x = Real.sqrt (((q : ℝ) ^ d) ^ 2 *
          (((q * (q - 1) : ℕ) : ℝ) * (s : ℝ) / ((q ^ d * (q ^ d - 1) : ℕ) : ℝ))) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (le_of_lt hqd_pos)]
      rw [hlhs, hQ_cast]; congr 1; field_simp
    calc (q : ℝ) ^ d * (m : ℝ)
        ≤ (q : ℝ) ^ d * ((1 + ε' / 3) * x) := by
          rw [hm_real]; exact mul_le_mul_of_nonneg_left hhi (by positivity)
      _ = (1 + ε' / 3) * ((q : ℝ) ^ d * x) := by ring
      _ = (1 + ε' / 3) * (Real.sqrt ((q : ℝ) ^ d / ((q : ℝ) ^ d - 1)) *
            Real.sqrt ((q * (q - 1) : ℕ) : ℝ) * Real.sqrt (s : ℝ)) := by rw [hx_eq]
      _ ≤ (1 + ε' / 3) * ((1 + ε' / 3) *
            Real.sqrt ((q * (q - 1) : ℕ) : ℝ) * Real.sqrt (s : ℝ)) := by
          have h1 := le_of_lt hsqrt_d
          have h2 : Real.sqrt ((q : ℝ) ^ d / ((q : ℝ) ^ d - 1)) * Real.sqrt ((q * (q - 1) : ℕ) : ℝ) * Real.sqrt (s : ℝ) ≤
              (1 + ε' / 3) * Real.sqrt ((q * (q - 1) : ℕ) : ℝ) * Real.sqrt (s : ℝ) := by
            rw [mul_assoc, mul_assoc]
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = (1 + ε' / 3) ^ 2 * Real.sqrt ((q * (q - 1) : ℕ) : ℝ) * Real.sqrt (s : ℝ) := by ring
  have h1_div : 1 / Real.sqrt (s : ℝ) ≤ c_err := by
    have hsq : (1 / c_err) ^ 2 ≤ (s : ℝ) := by
      have hceil := Nat.le_ceil ((1 / c_err) ^ 2)
      have hs2r : (S₂ : ℝ) ≤ (s : ℝ) := by exact_mod_cast hsS2
      have : (S₂ : ℝ) = (Nat.ceil ((1 / c_err) ^ 2) : ℝ) + 1 := by simp [S₂]
      linarith
    have hsqrt_le : 1 / c_err ≤ Real.sqrt (s : ℝ) := by
      calc 1 / c_err = Real.sqrt ((1 / c_err) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (s : ℝ) := Real.sqrt_le_sqrt hsq
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hs_pos)]
    rw [div_le_iff₀ hc_pos] at hsqrt_le
    linarith
  have hsq_bound : (1 + ε' / 3) ^ 2 + (2 / 9) * ε' ≤ 1 + ε' := by nlinarith
  have hsqrt_s_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs_pos
  have hle_δ : (f s : ℝ) / Real.sqrt (s : ℝ) ≤
      (1 + δ) * Real.sqrt ((q * (q - 1) : ℕ) : ℝ) := by
    calc (f s : ℝ) / Real.sqrt (s : ℝ)
        ≤ ((q : ℝ) ^ d * (m : ℝ) + 1) / Real.sqrt (s : ℝ) :=
          div_le_div_of_nonneg_right hr_real (le_of_lt hsqrt_s_pos)
      _ = ((q : ℝ) ^ d * (m : ℝ)) / Real.sqrt (s : ℝ) + 1 / Real.sqrt (s : ℝ) := add_div _ _ _
      _ ≤ (1 + ε' / 3) ^ 2 * Real.sqrt ((q * (q - 1) : ℕ) : ℝ) + c_err := by
          have hdiv : ((q : ℝ) ^ d * (m : ℝ)) / Real.sqrt (s : ℝ) ≤
              (1 + ε' / 3) ^ 2 * Real.sqrt ((q * (q - 1) : ℕ) : ℝ) := by
            rw [div_le_iff₀ hsqrt_s_pos]; exact hqdm
          linarith
      _ = ((1 + ε' / 3) ^ 2 + (2 / 9) * ε') * Real.sqrt ((q * (q - 1) : ℕ) : ℝ) := by
          simp only [c_err]; ring
      _ ≤ (1 + ε') * Real.sqrt ((q * (q - 1) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right hsq_bound (Real.sqrt_nonneg _)
      _ ≤ (1 + δ) * Real.sqrt ((q * (q - 1) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  have hδ_val : (1 + δ) * Real.sqrt ((q * (q - 1) : ℕ) : ℝ) =
      Real.sqrt ((q * (q - 1) : ℕ) : ℝ) + ε / 2 := by
    simp only [δ]; field_simp
  linarith

/-- Theorem 2 (Exact asymptotic limit): For every prime power `q ≥ 3`,
`lim_{s → ∞} r_PIR^sp(s, q + 2) / √s = √(q(q - 1))`. -/
theorem theorem2_exact_sp_limit {q : ℕ} (hq_pp : IsPrimePow q) (hq : 3 ≤ q) :
    Filter.Tendsto (fun s : ℕ => (r_pir_sp q hq_pp hq s : ℝ) / Real.sqrt s)
      Filter.atTop (nhds (Real.sqrt ((q * (q - 1) : ℕ) : ℝ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hup := eventually_upper_of_le_lifted hq (r_pir_sp q hq_pp hq) (fun d m s hd hm hprimes hs1 hs_le => by
    rcases theorem1_finite hq_pp hq hd hm hprimes hs1 hs_le with ⟨P, hpir, hsp⟩
    simp only [r_pir_sp, hs1, ↓reduceDIte]
    exact @Nat.find_min' (fun r => ∃ P : Matrix (Fin s) (Fin r) (ZMod 2),
      IsPirCode s (s + r) (q + 2) (sysMatrix P) ∧ HasSingletonAndSingleParities P q)
      (Classical.decPred _) (exists_sp_pirCode hq_pp hq hs1) (q ^ d * m + 1) ⟨P, hpir, hsp⟩) hε
  rw [Filter.eventually_atTop] at hup
  rcases hup with ⟨N, hN⟩
  refine ⟨max 1 N, fun s hs => ?_⟩
  have hs1 : 1 ≤ s := le_trans (le_max_left _ _) hs
  have hsN : N ≤ s := le_trans (le_max_right _ _) hs
  have hup_s := hN s hsN
  have hlo_s : Real.sqrt ((q * (q - 1) : ℕ) : ℝ) ≤ (r_pir_sp q hq_pp hq s : ℝ) / Real.sqrt s := by
    have hr_def : r_pir_sp q hq_pp hq s =
        @Nat.find (fun r => ∃ P : Matrix (Fin s) (Fin r) (ZMod 2),
          IsPirCode s (s + r) (q + 2) (sysMatrix P) ∧ HasSingletonAndSingleParities P q)
          (Classical.decPred _) (exists_sp_pirCode hq_pp hq hs1) := dif_pos hs1
    have hspec : ∃ P : Matrix (Fin s) (Fin (r_pir_sp q hq_pp hq s)) (ZMod 2),
        IsPirCode s (s + r_pir_sp q hq_pp hq s) (q + 2) (sysMatrix P) ∧
        HasSingletonAndSingleParities P q := by
      rw [hr_def]
      exact @Nat.find_spec (fun r => ∃ P : Matrix (Fin s) (Fin r) (ZMod 2),
        IsPirCode s (s + r) (q + 2) (sysMatrix P) ∧ HasSingletonAndSingleParities P q)
        (Classical.decPred _) (exists_sp_pirCode hq_pp hq hs1)
    rcases hspec with ⟨P, _, hsp⟩
    have hceil := (theorem2_single_parity_converse (by omega) P hsp).2 hs1
    have hr_ge : Real.sqrt ((q * (q - 1) * s : ℕ) + (1 : ℝ) / 4) + 1 / 2 ≤
        (r_pir_sp q hq_pp hq s : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
    have hsqrt_le : Real.sqrt ((q * (q - 1) : ℕ) : ℝ) * Real.sqrt (s : ℝ) ≤
        Real.sqrt ((q * (q - 1) * s : ℕ) + (1 : ℝ) / 4) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      apply Real.sqrt_le_sqrt
      push_cast
      linarith
    have hsqrt_s_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hs1)
    rw [le_div_iff₀ hsqrt_s_pos]
    linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo_s)]
  linarith

/-- Existence of a systematic `(q + 2)`-PIR code satisfying the joint recovery-set property
`HasJointSingleParitiesAndGlobal P q` for any prime power `q ≥ 3` and `s ≥ 1`. -/
lemma exists_sp_joint_pirCode {q : ℕ} (hq_pp : IsPrimePow q) (hq : 3 ≤ q) {s : ℕ} (hs : 1 ≤ s) :
    ∃ r : ℕ, ∃ P : Matrix (Fin s) (Fin r) (ZMod 2), HasJointSingleParitiesAndGlobal P q := by
  rcases lemma1_infinitely_many_primes hq s with ⟨p, hp, hsp, hmod⟩
  have hm_pos : 1 ≤ p := hp.pos
  have hm_primes : ∀ p' : ℕ, Nat.Prime p' → p' ∣ p → p' ≡ 1 [MOD q - 1] := fun p' hp' hd => by
    rwa [(Nat.prime_dvd_prime_iff_eq hp' hp).mp hd]
  have hs_le : s ≤ sMax q 1 p := by
    unfold sMax
    simp only [pow_one]
    have hq_pos : 0 < q * (q - 1) := Nat.mul_pos (by omega) (by omega)
    rw [Nat.div_self hq_pos, one_mul]
    nlinarith
  rcases theorem1_finite_joint hq_pp hq (d := 1) (m := p) le_rfl hm_pos hm_primes hs hs_le with ⟨P, hjoint⟩
  exact ⟨q ^ 1 * p + 1, P, hjoint⟩

/-- Minimum redundancy over systematic `(q + 2)`-PIR codes where the `q` single-parity sets belong
to the `q + 2` pairwise disjoint recovery sets (with singleton and global-parity sets). -/
noncomputable def r_pir_sp_joint (q : ℕ) (hq_pp : IsPrimePow q) (hq : 3 ≤ q) (s : ℕ) : ℕ :=
  if hs : 1 ≤ s then
    @Nat.find (fun r => ∃ P : Matrix (Fin s) (Fin r) (ZMod 2), HasJointSingleParitiesAndGlobal P q)
      (Classical.decPred _) (exists_sp_joint_pirCode hq_pp hq hs)
  else 0

/-- Exact asymptotic limit for the narrower joint class (sentence after Theorem 2):
for every prime power `q ≥ 3`, `lim_{s → ∞} r_pir_sp_joint(s, q + 2) / √s = √(q(q - 1))`. -/
theorem theorem2_exact_sp_joint_limit {q : ℕ} (hq_pp : IsPrimePow q) (hq : 3 ≤ q) :
    Filter.Tendsto (fun s : ℕ => (r_pir_sp_joint q hq_pp hq s : ℝ) / Real.sqrt s)
      Filter.atTop (nhds (Real.sqrt ((q * (q - 1) : ℕ) : ℝ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hup := eventually_upper_of_le_lifted hq (r_pir_sp_joint q hq_pp hq)
    (fun d m s hd hm hprimes hs1 hs_le => by
      rcases theorem1_finite_joint hq_pp hq hd hm hprimes hs1 hs_le with ⟨P, hjoint⟩
      simp only [r_pir_sp_joint, hs1, ↓reduceDIte]
      exact @Nat.find_min'
        (fun r => ∃ P : Matrix (Fin s) (Fin r) (ZMod 2), HasJointSingleParitiesAndGlobal P q)
        (Classical.decPred _) (exists_sp_joint_pirCode hq_pp hq hs1) (q ^ d * m + 1) ⟨P, hjoint⟩) hε
  rw [Filter.eventually_atTop] at hup
  rcases hup with ⟨N, hN⟩
  refine ⟨max 1 N, fun s hs => ?_⟩
  have hs1 : 1 ≤ s := le_trans (le_max_left _ _) hs
  have hsN : N ≤ s := le_trans (le_max_right _ _) hs
  have hup_s := hN s hsN
  have hlo_s : Real.sqrt ((q * (q - 1) : ℕ) : ℝ) ≤
      (r_pir_sp_joint q hq_pp hq s : ℝ) / Real.sqrt s := by
    have hr_def : r_pir_sp_joint q hq_pp hq s =
        @Nat.find (fun r => ∃ P : Matrix (Fin s) (Fin r) (ZMod 2), HasJointSingleParitiesAndGlobal P q)
          (Classical.decPred _) (exists_sp_joint_pirCode hq_pp hq hs1) := dif_pos hs1
    have hspec : ∃ P : Matrix (Fin s) (Fin (r_pir_sp_joint q hq_pp hq s)) (ZMod 2),
        HasJointSingleParitiesAndGlobal P q := by
      rw [hr_def]
      exact @Nat.find_spec
        (fun r => ∃ P : Matrix (Fin s) (Fin r) (ZMod 2), HasJointSingleParitiesAndGlobal P q)
        (Classical.decPred _) (exists_sp_joint_pirCode hq_pp hq hs1)
    rcases hspec with ⟨P, hjoint⟩
    have hceil := (theorem2_single_parity_converse (by omega) P hjoint.hasSingletonAndSingleParities).2 hs1
    have hr_ge : Real.sqrt ((q * (q - 1) * s : ℕ) + (1 : ℝ) / 4) + 1 / 2 ≤
        (r_pir_sp_joint q hq_pp hq s : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast hceil)
    have hsqrt_le : Real.sqrt ((q * (q - 1) : ℕ) : ℝ) * Real.sqrt (s : ℝ) ≤
        Real.sqrt ((q * (q - 1) * s : ℕ) + (1 : ℝ) / 4) := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
      apply Real.sqrt_le_sqrt
      push_cast
      linarith
    have hsqrt_s_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hs1)
    rw [le_div_iff₀ hsqrt_s_pos]
    linarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo_s)]
  linarith

end InfoTheory.PaperProofs.LiftedAffinePirCodes
