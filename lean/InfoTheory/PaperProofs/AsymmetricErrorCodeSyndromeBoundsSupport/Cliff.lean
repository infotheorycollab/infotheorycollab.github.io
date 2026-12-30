import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.CliffCore

/-!
# Theorem 4(2): the factor-of-two nonadmissibility cliff
-/

open Finset Real

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds

/-! ### Scalar facts for `n ≥ 150000` -/

theorem log_le_two_sqrt {x : ℝ} (hx : 0 < x) : log x ≤ 2 * Real.sqrt x := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  have h2 : log x = 2 * log (Real.sqrt x) := by
    rw [← Real.log_rpow (Real.sqrt_pos.2 hx)]
    congr 1
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sq_sqrt hx.le]
  linarith

theorem log_small {n : ℝ} (hn : 150000 ≤ n) : 192 * log n ≤ n := by
  have hn0 : 0 < n := by linarith
  have h1 := log_le_two_sqrt hn0
  have h2 : 384 ≤ Real.sqrt n := by
    rw [show (384 : ℝ) = Real.sqrt (384 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h3 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  nlinarith

/-- Conversion from `m ≥ n - 96 ln n` to `n`. -/
theorem convert_bound {n m lam P : ℝ} (hn : 150000 ≤ n) (hm1 : n - 96 * log n ≤ m)
    (hm2 : m ≤ n) (hl1 : 1 ≤ lam) (hl2 : lam ≤ 2)
    (hP : P ≤ lam / 2 * (1 + 6300 * (log m / m)) / m ^ 2) :
    n ^ 2 * P ≤ lam / 2 + 100000 * (log n / n) := by
  have hn0 : 0 < n := by linarith
  have h192 := log_small hn
  have hlogn : 0 ≤ log n := Real.log_nonneg (by linarith)
  set z := log n / n with hz
  have hz0 : 0 ≤ z := by positivity
  have hz1 : z ≤ 1 / 192 := by rw [hz, div_le_iff₀ hn0]; linarith
  have hm0 : n / 2 ≤ m := by linarith
  have hmpos : 0 < m := by linarith
  have hlogm : log m ≤ log n := Real.log_le_log hmpos hm2
  have hlogm0 : 0 ≤ log m := Real.log_nonneg (by linarith)
  have hYm : log m / m ≤ 2 * z := by
    rw [hz, div_le_iff₀ hmpos]
    have : 2 * (log n / n) * m ≥ 2 * (log n / n) * (n / 2) :=
      mul_le_mul_of_nonneg_left hm0 (by positivity)
    have e : 2 * (log n / n) * (n / 2) = log n := by field_simp
    linarith
  have hnm : n ≤ (1 + 192 * z) * m := by
    have e : 192 * z * n = 192 * log n := by rw [hz]; field_simp
    have : (1 + 192 * z) * (n - 96 * log n) ≥ n := by
      have h1 : 192 * z * (96 * log n) ≤ 96 * log n := by
        have := mul_le_mul_of_nonneg_right hz1 (by positivity : (0:ℝ) ≤ 96 * log n)
        linarith
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hm1 (by positivity : (0:ℝ) ≤ 1 + 192 * z)]
  have hq : n ^ 2 / m ^ 2 ≤ 1 + 576 * z := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : n ^ 2 ≤ ((1 + 192 * z) * m) ^ 2 := pow_le_pow_left₀ hn0.le hnm 2
    have h2 : (1 + 192 * z) ^ 2 ≤ 1 + 576 * z := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (by positivity : (0:ℝ) ≤ m ^ 2)]
  have hX : lam / 2 * (1 + 6300 * (log m / m)) ≤ lam / 2 * (1 + 12600 * z) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
  have hstep : n ^ 2 * P ≤ lam / 2 * (1 + 6300 * (log m / m)) * (n ^ 2 / m ^ 2) := by
    have := mul_le_mul_of_nonneg_left hP (by positivity : (0:ℝ) ≤ n ^ 2)
    calc n ^ 2 * P ≤ n ^ 2 * (lam / 2 * (1 + 6300 * (log m / m)) / m ^ 2) := this
      _ = _ := by field_simp
  have hprod := mul_le_mul hX hq (by positivity) (by positivity)
  have hzz : 7257600 * z ^ 2 ≤ 37800 * z := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hzz (by linarith : (0:ℝ) ≤ lam)]

theorem log_seven_eighths : log (7 / 8 : ℝ) < -1 / 8 := by
  have h := lemma4_seven_eighths
  have : log ((7 / 8 : ℝ) ^ 24) < log (exp (-3)) :=
    Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_exp] at this
  push_cast at this
  linarith

theorem pow_seven_eighths_le {q : ℕ} {n : ℝ} (hn : 1 ≤ n) (hq : 24 * log n ≤ q) :
    (7 / 8 : ℝ) ^ q ≤ (n ^ 3)⁻¹ := by
  have hn0 : 0 < n := by linarith
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
  have h1 : log (7 / 8 : ℝ) * q ≤ -(3 * log n) := by
    have := log_seven_eighths
    have hq0 : (0 : ℝ) ≤ q := by positivity
    nlinarith
  calc exp (log (7 / 8 : ℝ) * q) ≤ exp (-(3 * log n)) := Real.exp_le_exp.2 h1
    _ = (n ^ 3)⁻¹ := by
      rw [Real.exp_neg, show (3 : ℝ) * log n = ((3 : ℕ) : ℝ) * log n by norm_num,
        Real.exp_nat_mul, Real.exp_log hn0]

/-! ### Family support size -/

theorem famSupp_card_le {ι G : Type*} [DecidableEq ι] [AddCommGroup G] {a : ι → G}
    {U : Finset ι} : ∀ {l : List (Finset ι × Finset ι)}, IsDisjFam a U l →
    (famSupp l).card ≤ 4 * l.length
  | [], _ => by simp [famSupp]
  | p :: l, h => by
    have ih := famSupp_card_le h.2.2
    have h1 := h.1.2.2.2.2.1
    have h2 := h.1.2.2.2.2.2.1
    simp only [famSupp, List.length_cons]
    calc (p.1 ∪ p.2 ∪ famSupp l).card ≤ (p.1 ∪ p.2).card + (famSupp l).card := card_union_le _ _
      _ ≤ p.1.card + p.2.card + (famSupp l).card := by
          have := card_union_le p.1 p.2; omega
      _ ≤ 4 * (l.length + 1) := by omega

variable {ι G : Type*} [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]

set_option maxHeartbeats 1000000 in
/-- **Theorem 4(2), large `n`.** For `n ≥ 150000`, every valid class of a nonadmissible tuple
satisfies `n^2 μ_a(s) ≤ λ/2 + 10^5 ln n/n`, with `λ = 2` in general and `λ = 1` for cyclic or
odd-order groups. -/
theorem cliff_large (a : ι → G) (U : Finset ι) (s : G) (hn : 150000 ≤ U.card)
    (hna : ¬ Admissible a U) (hV : IsTwoAEC (fiber a U s)) {lam : ℝ} (hlam : LamHyp G lam) :
    (U.card : ℝ) ^ 2 * mu a U s ≤ lam / 2 + 100000 * (log U.card / U.card) := by
  obtain ⟨hl1, hl2⟩ := hlam.bounds
  set n : ℝ := (U.card : ℝ) with hndef
  have hnr : (150000 : ℝ) ≤ n := by rw [hndef]; exact_mod_cast hn
  have hn0 : 0 < n := by linarith
  have hlog9 : 9 < log n := nine_lt_log (by linarith)
  have h192 := log_small hnr
  have hz0 : 0 ≤ log n / n := by positivity
  obtain ⟨l', hl', -, -, -, hadmJ⟩ := exists_maximal_extension (a := a) (U := U) [] trivial
  obtain ⟨p, rest, hpl⟩ : ∃ p rest, l' = p :: rest := by
    rcases l' with _ | ⟨p, rest⟩
    · exfalso; apply hna; simpa [famSupp] using hadmJ
    · exact ⟨p, rest, rfl⟩
  set D := famSupp l' with hDdef
  set J := U \ D with hJdef
  have hDU : D ⊆ U := famSupp_subset hl'
  have hdel := thm4_deletion l' hl' s hV
  have hP0 := Pstar_nonneg (a := a) (U := J)
  have hP1 := Pstar_le_one (a := a) (U := J)
  have hmu0 := mu_nonneg (a := a) (U := U) s
  have h78 : (7 / 8 : ℝ) ^ l'.length ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h780 : 0 ≤ (7 / 8 : ℝ) ^ l'.length := by positivity
  have hmuJ : mu a U s ≤ Pstar a J := by
    calc mu a U s ≤ (7 / 8 : ℝ) ^ l'.length * Pstar a J := hdel
      _ ≤ 1 * Pstar a J := mul_le_mul_of_nonneg_right h78 hP0
      _ = Pstar a J := one_mul _
  by_cases hcase : 24 * log n ≤ l'.length
  · -- Case 1
    have h3 := pow_seven_eighths_le (by linarith) hcase
    have : mu a U s ≤ (n ^ 3)⁻¹ := by
      calc mu a U s ≤ (7 / 8 : ℝ) ^ l'.length * Pstar a J := hdel
        _ ≤ (7 / 8 : ℝ) ^ l'.length * 1 := mul_le_mul_of_nonneg_left hP1 h780
        _ ≤ (n ^ 3)⁻¹ := by rw [mul_one]; exact h3
    have h1 : n ^ 2 * mu a U s ≤ 1 / n := by
      calc n ^ 2 * mu a U s ≤ n ^ 2 * (n ^ 3)⁻¹ := mul_le_mul_of_nonneg_left this (by positivity)
        _ = 1 / n := by field_simp
    have h2 : 1 / n ≤ log n / n := div_le_div_of_nonneg_right (by linarith) hn0.le
    linarith
  · -- Case 2
    push Not at hcase
    have hDc : (D.card : ℝ) ≤ 4 * l'.length := by exact_mod_cast famSupp_card_le hl'
    have hJc : J.card + D.card = U.card := by
      rw [hJdef, card_sdiff_of_subset hDU]; have := card_le_card hDU; omega
    set M : ℝ := (J.card : ℝ) with hMdef
    have hJr : M + D.card = n := by rw [hMdef, hndef]; exact_mod_cast hJc
    have hm1 : n - 96 * log n ≤ M := by linarith
    have hm2 : M ≤ n := by have : (0 : ℝ) ≤ D.card := by positivity
                           linarith
    have hm4 : 10 ^ 4 ≤ J.card := by
      have : (10 : ℝ) ^ 4 ≤ M := by linarith
      rw [hMdef] at this; exact_mod_cast this
    have hMr : (10 : ℝ) ^ 4 ≤ M := by rw [hMdef]; exact_mod_cast hm4
    have hlogM : 9 < log M := nine_lt_log hMr
    have hfinal : ∀ Q : ℝ, Q ≤ lam / 2 * (1 + 6300 * (log M / M)) / M ^ 2 → mu a U s ≤ Q →
        n ^ 2 * mu a U s ≤ lam / 2 + 100000 * (log n / n) := by
      intro Q hQ hmuQ
      exact convert_bound hnr hm1 hm2 hl1 hl2 (hmuQ.trans hQ)
    have hE := energy_le_lam hadmJ hlam
    rcases adm_dichotomy hadmJ hm4 hl1 hl2 hE with hA | hB
    · -- Subcase 2a
      obtain ⟨u, hu⟩ := exists_mu_eq_Pstar (a := a) (U := J)
      exact hfinal _ (by rw [← hMdef] at hA; exact le_of_eq_of_le hu.symm (hA u)) hmuJ
    · -- Subcase 2b
      have hm4' : ((J.card : ℝ) ^ 4)⁻¹ = (M ^ 4)⁻¹ := by rw [hMdef]
      have hPK := Pstar_le_of_equi hB (by positivity)
      have hK := inv_card_K_lam hadmJ hlam (by omega)
      rw [← hMdef] at hK hPK
      have hM0 : 0 < M := by linarith
      have hsmall : 6 * lam / M + 1 / M ^ 2 ≤ lam * 6300 * (log M / M) := by
        have e1 : 1 / M ^ 2 ≤ 1 / M := by
          apply one_div_le_one_div_of_le hM0; nlinarith
        have e2 : 1 / M ≤ lam * (log M / M) := by
          rw [mul_div_assoc', div_le_div_iff_of_pos_right hM0]; nlinarith
        have e3 : 6 * lam / M ≤ lam * 6 * (log M / M) := by
          rw [show lam * 6 * (log M / M) = 6 * lam * log M / M by ring]
          exact div_le_div_of_nonneg_right (by nlinarith) hM0.le
        have e4 : 0 ≤ lam * (log M / M) := mul_nonneg (by linarith) (by positivity)
        linarith
      have hM4 : (M ^ 4)⁻¹ = (1 / M ^ 2) / M ^ 2 := by field_simp
      by_cases hout : ∃ i0 ∈ D, a i0 ∉ genSet a J
      · obtain ⟨i0, hi0, hi0K⟩ := hout
        have hhalf := mu_le_half_of_outside hDU hi0 hi0K s
        apply hfinal ((((genSet a J).card : ℝ)⁻¹ + (M ^ 4)⁻¹) / 2) _ (hhalf.trans (by linarith))
        rw [hM4]
        calc (((genSet a J).card : ℝ)⁻¹ + 1 / M ^ 2 / M ^ 2) / 2
            ≤ (lam * (1 + 6 / M) / M ^ 2 + 1 / M ^ 2 / M ^ 2) / 2 := by linarith
          _ = ((lam * (1 + 6 / M) + 1 / M ^ 2) / 2) / M ^ 2 := by ring
          _ ≤ lam / 2 * (1 + 6300 * (log M / M)) / M ^ 2 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            have e5 : lam * (1 + 6 / M) = lam + 6 * lam / M := by ring
            have e6 : lam / 2 * (1 + 6300 * (log M / M)) =
                lam / 2 + lam * 6300 * (log M / M) / 2 := by ring
            rw [e5, e6]; linarith
      · push Not at hout
        have hlabK : ∀ i ∈ U, a i ∈ genSet a J := by
          intro i hi
          by_cases hiD : i ∈ D
          · exact hout i hiD
          · exact label_mem_genSet (mem_sdiff.2 ⟨hi, hiD⟩)
        have hsynK : ∀ x ⊆ U, syn a x ∈ genSet a J := by
          intro x hx
          rw [syn]
          exact (mem_genSet (a := a) (U := J)).2
            (sum_mem fun i hi => (mem_genSet (a := a) (U := J)).1 (hlabK i (hx hi)))
        by_cases hne : (fiber a U s).Nonempty
        · obtain ⟨x0, hx0⟩ := hne
          obtain ⟨hx0U, hx0s⟩ := mem_fiber.1 hx0
          have hsK : s ∈ genSet a J := hx0s ▸ hsynK x0 hx0U
          have hpmem : p ∈ l' := by rw [hpl]; exact List.mem_cons_self
          have hc : IsCollision a U p.1 p.2 := hl'.collision_of_mem hpmem
          have hpD : p.1 ∪ p.2 ⊆ D := subset_famSupp_of_mem hpmem
          have hvK : syn a p.1 ∈ genSet a J := hsynK p.1 hc.1
          have huK : s - syn a p.1 ∈ genSet a J :=
            mem_genSet.2 (sub_mem (mem_genSet.1 hsK) (mem_genSet.1 hvK))
          by_cases hu : mu a J (s - syn a p.1) = 0
          · have hb := abs_le.1 (hB _ huK)
            rw [hu, ← hMdef] at hb
            have hKsmall : ((genSet a J).card : ℝ)⁻¹ ≤ (M ^ 4)⁻¹ := by
              rw [one_div] at hb; linarith [hb.1]
            apply hfinal (2 * (M ^ 4)⁻¹) _ (hmuJ.trans (by linarith))
            rw [hM4]
            have : 2 * (1 / M ^ 2 / M ^ 2) = (2 / M ^ 2) / M ^ 2 := by ring
            rw [this]
            apply div_le_div_of_nonneg_right _ (by positivity)
            have e1 : 2 / M ^ 2 ≤ 2 / M := by
              apply div_le_div_of_nonneg_left (by norm_num) hM0; nlinarith
            have e2 : 2 / M ≤ lam / 2 * 6300 * (log M / M) := by
              rw [show lam / 2 * 6300 * (log M / M) = lam * 3150 * log M / M by ring]
              exact div_le_div_of_nonneg_right (by nlinarith) hM0.le
            have e6 : lam / 2 * (1 + 6300 * (log M / M)) =
                lam / 2 + lam / 2 * 6300 * (log M / M) := by ring
            rw [e6]; linarith
          · exfalso
            have hpos : (fiber a J (s - syn a p.1)).Nonempty := by
              by_contra hem
              rw [not_nonempty_iff_eq_empty] at hem
              apply hu; unfold mu; rw [hem, card_empty, Nat.cast_zero, zero_div]
            obtain ⟨z, hz⟩ := hpos
            obtain ⟨hzJ, hzs⟩ := mem_fiber.1 hz
            have hzD : ∀ i ∈ z, i ∉ D := fun i hi => (mem_sdiff.1 (hzJ hi)).2
            have hdA : Disjoint z p.1 := by
              rw [disjoint_left]; intro i hi hiA
              exact hzD i hi (hpD (mem_union_left _ hiA))
            have hdB : Disjoint z p.2 := by
              rw [disjoint_left]; intro i hi hiB
              exact hzD i hi (hpD (mem_union_right _ hiB))
            have hzU : z ⊆ U := hzJ.trans sdiff_subset
            have hxmem : z ∪ p.1 ∈ fiber a U s := by
              refine mem_fiber.2 ⟨union_subset hzU hc.1, ?_⟩
              rw [syn_union hdA, hzs]; abel
            have hymem : z ∪ p.2 ∈ fiber a U s := by
              refine mem_fiber.2 ⟨union_subset hzU hc.2.1, ?_⟩
              rw [syn_union hdB, hzs, ← hc.2.2.2.2.2.2]; abel
            have hxy : z ∪ p.1 ≠ z ∪ p.2 := by
              intro h
              have hAB : p.1 = p.2 := by
                have e1 : (z ∪ p.1) ∩ D = p.1 := by
                  ext i; simp only [mem_union, mem_inter]; constructor
                  · rintro ⟨hi | hi, hiD⟩
                    · exact absurd hiD (hzD i hi)
                    · exact hi
                  · intro hi; exact ⟨Or.inr hi, hpD (mem_union_left _ hi)⟩
                have e2 : (z ∪ p.2) ∩ D = p.2 := by
                  ext i; simp only [mem_union, mem_inter]; constructor
                  · rintro ⟨hi | hi, hiD⟩
                    · exact absurd hiD (hzD i hi)
                    · exact hi
                  · intro hi; exact ⟨Or.inr hi, hpD (mem_union_right _ hi)⟩
                rw [← e1, ← e2, h]
              have hdis := hc.2.2.1
              rw [hAB, disjoint_self_iff_empty] at hdis
              have hnon := hc.2.2.2.1
              rw [hAB, hdis, union_empty] at hnon
              exact not_nonempty_empty hnon
            have h3 := hV _ hxmem _ hymem hxy
            have hs1 : (z ∪ p.1) \ (z ∪ p.2) ⊆ p.1 := by
              intro i hi
              simp only [mem_sdiff, mem_union, not_or] at hi
              rcases hi.1 with h | h
              · exact absurd h hi.2.1
              · exact h
            have hs2 : (z ∪ p.2) \ (z ∪ p.1) ⊆ p.2 := by
              intro i hi
              simp only [mem_sdiff, mem_union, not_or] at hi
              rcases hi.1 with h | h
              · exact absurd h hi.2.1
              · exact h
            have c1 := (card_le_card hs1).trans hc.2.2.2.2.1
            have c2 := (card_le_card hs2).trans hc.2.2.2.2.2.1
            unfold dA at h3
            rw [le_max_iff] at h3
            omega
        · rw [not_nonempty_iff_eq_empty] at hne
          have : mu a U s = 0 := by unfold mu; rw [hne, card_empty, Nat.cast_zero, zero_div]
          rw [this, mul_zero]; positivity

/-- **Theorem 4(2) (factor-of-two nonadmissibility cliff).** There is an absolute constant `C`
such that for all `n ≥ 2`, all finite abelian groups `G`, all nonadmissible `a ∈ G^n` and all
valid classes `C_s(a)`: `n^2 |C_s(a)|/2^n ≤ 1 + C ln n/n`, and `≤ 1/2 + C ln n/n` if `G` is
cyclic or of odd order. -/
theorem thm4_cliff :
    ∃ C : ℝ, ∀ {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]
      (a : ι → G) (U : Finset ι) (s : G), 2 ≤ U.card → ¬ Admissible a U →
      IsTwoAEC (fiber a U s) →
      (U.card : ℝ) ^ 2 * mu a U s ≤ 1 + C * (log U.card / U.card) ∧
      ((IsAddCyclic G ∨ Odd (Fintype.card G)) →
        (U.card : ℝ) ^ 2 * mu a U s ≤ 1 / 2 + C * (log U.card / U.card)) := by
  refine ⟨100000 + 2 * 150000 ^ 3, ?_⟩
  intro ι G _ _ _ _ a U s hn2 hna hV
  set n : ℝ := (U.card : ℝ) with hndef
  have hn2r : (2 : ℝ) ≤ n := by rw [hndef]; exact_mod_cast hn2
  have hn0 : 0 < n := by linarith
  have hz0 : 0 ≤ log n / n := div_nonneg (Real.log_nonneg (by linarith)) hn0.le
  have hC : 100000 * (log n / n) ≤ (100000 + 2 * 150000 ^ 3) * (log n / n) := by
    apply mul_le_mul_of_nonneg_right _ hz0; norm_num
  by_cases hbig : 150000 ≤ U.card
  · have h2 := cliff_large a U s hbig hna hV (lam := 2) (Or.inl rfl)
    refine ⟨by rw [← hndef] at h2; linarith, fun hG => ?_⟩
    have h1 := cliff_large a U s hbig hna hV (lam := 1) (Or.inr ⟨rfl, hG⟩)
    rw [← hndef] at h1; linarith
  · push Not at hbig
    have hnr : n < 150000 := by rw [hndef]; exact_mod_cast hbig
    have hmu1 : mu a U s ≤ 1 := (mu_le_Pstar s).trans Pstar_le_one
    have hmu0 := mu_nonneg (a := a) (U := U) s
    have hlog2 : 1 / 2 < log n := by
      have := Real.log_two_gt_d9
      have h := Real.log_le_log (by norm_num) hn2r
      linarith
    have hbound : n ^ 2 * mu a U s ≤ (100000 + 2 * 150000 ^ 3) * (log n / n) := by
      have e1 : n ^ 2 * mu a U s ≤ 150000 ^ 2 := by
        calc n ^ 2 * mu a U s ≤ n ^ 2 * 1 := mul_le_mul_of_nonneg_left hmu1 (by positivity)
          _ ≤ 150000 ^ 2 := by nlinarith
      have e2 : (150000 : ℝ) ^ 2 ≤ (100000 + 2 * 150000 ^ 3) * (log n / n) := by
        rw [mul_div_assoc', le_div_iff₀ hn0]
        nlinarith
      linarith
    exact ⟨by linarith, fun _ => by linarith⟩

end InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds
