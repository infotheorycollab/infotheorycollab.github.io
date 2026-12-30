import InfoTheory.PaperProofs.ShannonCapacityRandomGraphsSupport.Rect
import InfoTheory.PaperProofs.ShannonCapacityRandomGraphsSupport.BarrierFinite

/-!
# Second-moment lower bound for the independence number of `G(n,1/2)`
-/

open scoped BigOperators
open Filter

namespace InfoTheory.PaperProofs.ShannonCapacityRandomGraphs

lemma pairsIn_inter {V : Type*} [DecidableEq V] (A B : Finset V) :
    pairsIn A ∩ pairsIn B = pairsIn (A ∩ B) := by
  ext e
  induction e using Sym2.ind with
  | _ u v => simp only [Finset.mem_inter, mem_pairsIn]; tauto

/-- Number of `k`-subsets containing a given set. -/
lemma card_supersets_le {β : Type*} [DecidableEq β] (P A' : Finset β) (hA' : A' ⊆ P) (k : ℕ) :
    ((P.powersetCard k).filter fun B => A' ⊆ B).card ≤ (P.card - A'.card).choose (k - A'.card) := by
  rw [← Finset.card_sdiff_of_subset hA', ← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn (fun B => B \ A') ?_ ?_
  · intro B hB
    obtain ⟨hB, hAB⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hB)
    obtain ⟨hBP, hBc⟩ := Finset.mem_powersetCard.1 hB
    exact Finset.mem_coe.2 (Finset.mem_powersetCard.2
      ⟨Finset.sdiff_subset_sdiff hBP (le_refl _), by rw [Finset.card_sdiff_of_subset hAB, hBc]⟩)
  · intro B hB B' hB' h
    have e1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hB)).2
    have e2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hB')).2
    dsimp only at h
    rw [← Finset.sdiff_union_of_subset e1, ← Finset.sdiff_union_of_subset e2, h]

/-- Hypergeometric tail for the overlap of a random `k`-set with a fixed one. -/
lemma overlap_tail {n k i : ℕ} (hn : 0 < n) (hik : i ≤ k) (hkn : k ≤ n) {A : Finset (Fin n)}
    (hA : A.card = k) :
    ((((Finset.univ : Finset (Fin n)).powersetCard k).filter fun B => i ≤ (A ∩ B).card).card : ℝ) ≤
      n.choose k * ((k : ℝ) ^ 2 / n) ^ i := by
  classical
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (((Finset.univ : Finset (Fin n)).powersetCard k).filter fun B => i ≤ (A ∩ B).card) ⊆
      (A.powersetCard i).biUnion fun A' =>
        ((Finset.univ : Finset (Fin n)).powersetCard k).filter fun B => A' ⊆ B := by
    intro B hB
    obtain ⟨hB, hc⟩ := Finset.mem_filter.1 hB
    obtain ⟨A', hA', hAc⟩ := Finset.exists_subset_card_eq hc
    exact Finset.mem_biUnion.2 ⟨A', Finset.mem_powersetCard.2
      ⟨hA'.trans Finset.inter_subset_left, hAc⟩,
      Finset.mem_filter.2 ⟨hB, hA'.trans Finset.inter_subset_right⟩⟩
  have h2 := (Finset.card_le_card h1).trans (Finset.card_biUnion_le_card_mul _ _
    ((n - i).choose (k - i)) fun A' hA' => by
      have h := card_supersets_le (Finset.univ : Finset (Fin n)) A' (Finset.subset_univ _) k
      rwa [(Finset.mem_powersetCard.1 hA').2, Finset.card_univ, Fintype.card_fin] at h)
  rw [Finset.card_powersetCard, hA] at h2
  have h3 : (((((Finset.univ : Finset (Fin n)).powersetCard k).filter
      fun B => i ≤ (A ∩ B).card).card : ℕ) : ℝ) ≤ k.choose i * (n - i).choose (k - i) := by
    exact_mod_cast h2
  have hni : (0 : ℝ) < n.choose i := by exact_mod_cast Nat.choose_pos (hik.trans hkn)
  have h4 : (n.choose k : ℝ) * k.choose i = n.choose i * (n - i).choose (k - i) := by
    exact_mod_cast Nat.choose_mul hik
  have h5 : (k.choose i : ℝ) * (n : ℝ) ^ i ≤ n.choose i * (k : ℝ) ^ i := by
    exact_mod_cast choose_mul_pow_le hkn i
  have h6 : (k.choose i : ℝ) ≤ (k : ℝ) ^ i := by exact_mod_cast Nat.choose_le_pow k i
  refine h3.trans (le_of_mul_le_mul_right ?_ (mul_pos hni (pow_pos hn0 i)))
  calc _ = (k.choose i : ℝ) * (n : ℝ) ^ i * (n.choose i * (n - i).choose (k - i)) := by ring
    _ = (k.choose i : ℝ) * (n : ℝ) ^ i * (n.choose k * k.choose i) := by rw [h4]
    _ ≤ n.choose i * (k : ℝ) ^ i * (n.choose k * (k : ℝ) ^ i) := by gcongr
    _ = _ := by rw [div_pow]; field_simp; ring

/-- Second-moment bound: probability that there is no independent `k`-set. -/
lemma no_indep_prob {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2)
    (hx : ∀ i ≤ k, (k : ℝ) ^ 2 / n * 2 ^ (((i : ℝ) - 1) / 2) ≤ x) :
    GP (Fin n) half (fun G => ¬ ∃ A : Finset (Fin n), A.card = k ∧ IsIndepSet G A) ≤ 2 * x ^ 2 := by
  classical
  have hn : 0 < n := by omega
  have hhalf : ((half : unitInterval) : ℝ) = 1 / 2 := rfl
  set 𝒦 := (Finset.univ : Finset (Fin n)).powersetCard k with h𝒦
  have h𝒦c : (𝒦.card : ℝ) = n.choose k := by
    rw [h𝒦, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hN0 : (0 : ℝ) < 𝒦.card := by rw [h𝒦c]; exact_mod_cast Nat.choose_pos hkn
  set c := k.choose 2 with hc
  set e : ℝ := (1 / 2) ^ c with he
  have he0 : 0 < e := by positivity
  let g := pairs (Fin n)
  let J : Finset (Fin n) → Finset (Sym2 (Fin n)) → ℝ := fun A X => ind (pairsIn A ∩ X = ∅)
  have hpc : ∀ A : Finset (Fin n), (pairsIn A).card = A.card.choose 2 := fun A => by
    have h := card_pairsIn A
    rw [← Nat.cast_choose_two ℝ] at h
    exact_mod_cast h
  have hEJ : ∀ A ∈ 𝒦, Ex (1 / 2) g (J A) = e := by
    intro A hA
    have h := Pr_disjoint (p := 1 / 2) (pairsIn_subset_pairs A)
    rw [hpc, (Finset.mem_powersetCard.1 hA).2] at h
    exact h.trans (by rw [he, hc]; norm_num)
  have hEJJ : ∀ A ∈ 𝒦, ∀ B ∈ 𝒦, Ex (1 / 2) g (fun X => J A X * J B X) =
      e * e * 2 ^ (A ∩ B).card.choose 2 := by
    intro A hA B hB
    have h := Pr_disjoint (p := 1 / 2) (g := g) (S := pairsIn A ∪ pairsIn B)
      (Finset.union_subset (pairsIn_subset_pairs A) (pairsIn_subset_pairs B))
    have h1 : ∀ X, ind ((pairsIn A ∪ pairsIn B) ∩ X = ∅) = J A X * J B X := by
      intro X
      rw [← ind_and]
      refine ind_congr ?_
      rw [Finset.union_inter_distrib_right, Finset.union_eq_empty]
    have h2 : Ex (1 / 2) g (fun X => J A X * J B X) =
        (1 - 1 / 2) ^ (pairsIn A ∪ pairsIn B).card := by
      rw [← h]; unfold Pr; exact Ex_congr fun X _ => (h1 X).symm
    have h3 := Finset.card_union_add_card_inter (pairsIn A) (pairsIn B)
    rw [pairsIn_inter, hpc, hpc, hpc, (Finset.mem_powersetCard.1 hA).2,
      (Finset.mem_powersetCard.1 hB).2, ← hc] at h3
    rw [h2]
    have h4 : (1 / 2 : ℝ) ^ (pairsIn A ∪ pairsIn B).card * (1 / 2) ^ (A ∩ B).card.choose 2 =
        e * e := by rw [← pow_add, h3, pow_add]
    have h5 : (1 / 2 : ℝ) ^ (A ∩ B).card.choose 2 * 2 ^ (A ∩ B).card.choose 2 = 1 := by
      rw [← mul_pow]; norm_num
    rw [← h4, mul_assoc, h5]; norm_num
  let Nf : Finset (Sym2 (Fin n)) → ℝ := fun X => ∑ A ∈ 𝒦, J A X
  set m := (𝒦.card : ℝ) * e with hm
  have hm0 : 0 < m := by positivity
  -- Chebyshev
  have hcheb : GP (Fin n) half (fun G => ¬ ∃ A : Finset (Fin n), A.card = k ∧ IsIndepSet G A) *
      m ^ 2 ≤ Ex (1 / 2) g (fun X => (Nf X - m) ^ 2) := by
    rw [GP_eq, hhalf, mul_comm]
    unfold Pr
    rw [← Ex_const_mul]
    refine Ex_mono (by norm_num) (by norm_num) fun X _ => ?_
    by_cases h : ∃ A : Finset (Fin n), A.card = k ∧ IsIndepSet (graphOf X) A
    · rw [ind_false (fun h' => h' h), mul_zero]; positivity
    · have hz : Nf X = 0 := by
        refine Finset.sum_eq_zero fun A hA => ind_false fun hAX => h ⟨A,
          (Finset.mem_powersetCard.1 hA).2, fun u hu v hv huv => ?_⟩
        obtain ⟨h1, h2⟩ := graphOf_adj.1 huv
        have : s(u, v) ∈ pairsIn A ∩ X := Finset.mem_inter.2 ⟨mem_pairsIn.2 ⟨hu, hv, h2⟩, h1⟩
        rw [hAX] at this
        simp at this
      rw [ind_true h, hz]; exact le_of_eq (by ring)
  have hvar : Ex (1 / 2) g (fun X => (Nf X - m) ^ 2) =
      e ^ 2 * ∑ A ∈ 𝒦, ∑ B ∈ 𝒦, ((2 : ℝ) ^ (A ∩ B).card.choose 2 - 1) := by
    have h1 : Ex (1 / 2) g Nf = m := by
      simp only [Nf]
      rw [Ex_sum, Finset.sum_congr rfl hEJ, Finset.sum_const, nsmul_eq_mul]
    have h2 : Ex (1 / 2) g (fun X => Nf X * Nf X) =
        ∑ A ∈ 𝒦, ∑ B ∈ 𝒦, e * e * 2 ^ (A ∩ B).card.choose 2 := by
      have h3 : ∀ X, Nf X * Nf X = ∑ A ∈ 𝒦, ∑ B ∈ 𝒦, J A X * J B X := fun X =>
        Finset.sum_mul_sum _ _ _ _
      simp only [h3]
      rw [Ex_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      rw [Ex_sum]
      exact Finset.sum_congr rfl fun B hB => hEJJ A hA B hB
    have h4 : ∀ X, (Nf X - m) ^ 2 = Nf X * Nf X - (2 * m * Nf X - m ^ 2) := fun X => by ring
    simp only [h4]
    rw [Ex_sub, Ex_sub, Ex_const_mul, Ex_const, h1, h2]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hm]
    ring
  have hrow : ∀ A ∈ 𝒦, ∑ B ∈ 𝒦, ((2 : ℝ) ^ (A ∩ B).card.choose 2 - 1) ≤ 𝒦.card * (2 * x ^ 2) := by
    intro A hA
    have hAc := (Finset.mem_powersetCard.1 hA).2
    have h1 : ∀ B ∈ 𝒦, ((2 : ℝ) ^ (A ∩ B).card.choose 2 - 1) ≤
        ∑ i ∈ Finset.Icc 2 k, 2 ^ i.choose 2 * ind (i ≤ (A ∩ B).card) := by
      intro B _
      have hle : (A ∩ B).card ≤ k := hAc ▸ Finset.card_le_card Finset.inter_subset_left
      have hnn : ∀ i ∈ Finset.Icc 2 k, (0 : ℝ) ≤ 2 ^ i.choose 2 * ind (i ≤ (A ∩ B).card) :=
        fun i _ => mul_nonneg (by positivity) (ind_nonneg _)
      rcases Nat.lt_or_ge (A ∩ B).card 2 with h | h
      · rw [Nat.choose_eq_zero_of_lt h, pow_zero, sub_self]
        exact Finset.sum_nonneg hnn
      · refine le_trans ?_ (Finset.single_le_sum hnn (Finset.mem_Icc.2 ⟨h, hle⟩))
        rw [ind_true le_rfl]; linarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_comm]
    have h2 : ∀ i ∈ Finset.Icc 2 k, ∑ B ∈ 𝒦, (2 : ℝ) ^ i.choose 2 * ind (i ≤ (A ∩ B).card) ≤
        𝒦.card * x ^ i := by
      intro i hi
      obtain ⟨hi2, hik⟩ := Finset.mem_Icc.1 hi
      rw [← Finset.mul_sum]
      have h3 : ∑ B ∈ 𝒦, ind (i ≤ (A ∩ B).card) =
          ((𝒦.filter fun B => i ≤ (A ∩ B).card).card : ℝ) := by
        rw [Finset.card_filter]; push_cast
        exact Finset.sum_congr rfl fun B _ => by
          by_cases h : i ≤ (A ∩ B).card <;> simp [ind, h]
      rw [h3]
      have h4 := overlap_tail hn hik hkn hAc
      rw [← h𝒦, ← h𝒦c] at h4
      have h5 : (2 : ℝ) ^ i.choose 2 = (2 ^ (((i : ℝ) - 1) / 2)) ^ i := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          Nat.cast_choose_two]
        congr 1; ring
      calc _ ≤ (2 : ℝ) ^ i.choose 2 * (𝒦.card * ((k : ℝ) ^ 2 / n) ^ i) := by gcongr
        _ = 𝒦.card * ((k : ℝ) ^ 2 / n * 2 ^ (((i : ℝ) - 1) / 2)) ^ i := by
            rw [h5, mul_pow]; ring
        _ ≤ _ := by gcongr; exact hx i hik
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hN0.le
    have h6 : ∑ i ∈ Finset.Icc 2 k, x ^ i ≤ x ^ 2 * ∑ i ∈ Finset.range k, x ^ i := by
      rw [Finset.mul_sum]
      calc _ = ∑ i ∈ (Finset.range (k - 1)).image (· + 2), x ^ i := by
            congr 1; ext i
            simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
            exact ⟨fun h => ⟨i - 2, by omega, by omega⟩, fun ⟨j, hj, h⟩ => by omega⟩
        _ = ∑ i ∈ Finset.range (k - 1), x ^ 2 * x ^ i := by
            rw [Finset.sum_image fun _ _ _ _ h => by simpa using h]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_subset_range.2 (Nat.sub_le _ _)) fun _ _ _ => by positivity
    have h7 : ∑ i ∈ Finset.range k, x ^ i ≤ 2 := by
      calc _ ≤ ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ i := by gcongr
        _ ≤ 2 := sum_geometric_two_le k
    nlinarith [sq_nonneg x]
  have hfin := hcheb.trans (hvar.le.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hrow)
    (sq_nonneg e)))
  rw [Finset.sum_const, nsmul_eq_mul] at hfin
  refine le_of_mul_le_mul_right (hfin.trans (le_of_eq ?_)) (by positivity : 0 < m ^ 2)
  rw [hm]; ring

lemma ev_linear_exp : ∀ᶠ x : ℝ in atTop, 3 * x ≤ Real.exp (Real.log 2 * x) := by
  have h := ((isLittleO_rpow_exp_pos_mul_atTop 1
    (Real.log_pos (by norm_num : (1 : ℝ) < 2))).const_mul_left 3).bound one_pos
  filter_upwards [h] with x hx
  rw [one_mul, Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hx
  exact (le_abs_self _).trans hx

/-- `α(G(n,1/2)) ≥ (2-ε) log₂ n` with high probability. -/
theorem indep_lower_whp {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 2) : Whp half (fun n G =>
    (2 - ε) * lg n ≤ indepNumber G) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let xf : ℕ → ℝ := fun n => 9 * lg n ^ 2 * Real.exp (-(ε / 2 * Real.log 2 * lg n))
  have hxf : Tendsto xf atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have h2 : Tendsto (fun x : ℝ => 9 * x ^ 2 * Real.exp (-(ε / 2 * Real.log 2 * x))) atTop
        (nhds 0) := by
      set r := ε / 2 * Real.log 2 with hr
      have hr0 : 0 < r := by positivity
      have h3 := ((h1.comp (tendsto_id.const_mul_atTop hr0)).const_mul (9 / r ^ 2))
      rw [mul_zero] at h3
      refine h3.congr fun x => ?_
      simp only [Function.comp, id]
      field_simp
    exact h2.comp tendsto_lg
  have hlim : Tendsto (fun n => 2 * xf n ^ 2) atTop (nhds 0) := by
    simpa using (hxf.pow 2).const_mul 2
  refine whp_of_le _ hlim ?_
  filter_upwards [hxf.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    eventually_ge_atTop 2, tendsto_lg.eventually ev_linear_exp] with n hx1 hn hlin
  have hL := one_le_lg hn
  have hL0 : 0 < lg n := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set k := ⌈(2 - ε) * lg n⌉₊ with hk
  have hkpos : 0 < (2 - ε) * lg n := by apply mul_pos <;> linarith
  have hk1 : 1 ≤ k := Nat.ceil_pos.2 hkpos
  have hk2 : (k : ℝ) < (2 - ε) * lg n + 1 := Nat.ceil_lt_add_one hkpos.le
  have hk3 : (k : ℝ) ≤ 3 * lg n := by nlinarith
  have hkn : k ≤ n := by
    have h1 : (k : ℝ) ≤ n := by
      refine hk3.trans (hlin.trans (le_of_eq (exp_lg (by omega))))
    exact_mod_cast h1
  have hxn0 : 0 ≤ xf n := by positivity
  refine (GP_mono _ fun G hG => ?_).trans (no_indep_prob hk1 hkn hxn0 hx1 fun i hi => ?_)
  · rintro ⟨A, hA, hAi⟩
    refine hG ((Nat.le_ceil _).trans ?_)
    have h1 : A.card ≤ indepNumber G := InfoTheory.Known.card_le_indepNumber hAi
    rw [← hk, ← hA]; exact_mod_cast h1
  · have hiR : (i : ℝ) ≤ k := by exact_mod_cast hi
    have h1 : (2 : ℝ) ^ (((i : ℝ) - 1) / 2) ≤ Real.exp (Real.log 2 * ((1 - ε / 2) * lg n)) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hl2.le)
      linarith
    have h2 : (n : ℝ)⁻¹ = Real.exp (-(Real.log 2 * lg n)) := by
      rw [Real.exp_neg, exp_lg (by omega)]
    calc (k : ℝ) ^ 2 / n * 2 ^ (((i : ℝ) - 1) / 2)
        ≤ (3 * lg n) ^ 2 * (n : ℝ)⁻¹ * Real.exp (Real.log 2 * ((1 - ε / 2) * lg n)) := by
          rw [div_eq_mul_inv]; gcongr
      _ = 9 * lg n ^ 2 * (Real.exp (-(Real.log 2 * lg n)) *
            Real.exp (Real.log 2 * ((1 - ε / 2) * lg n))) := by rw [h2]; ring
      _ = xf n := by
          rw [← Real.exp_add]
          simp only [xf]
          congr 2; ring

end InfoTheory.PaperProofs.ShannonCapacityRandomGraphs
