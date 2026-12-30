import InfoTheory.PaperProofs.KneserGraphSplittingDeficitSupport.UniformDeficit
import InfoTheory.PaperProofs.KneserGraphSplittingDeficitSupport.FKS

/-!
# Theorem 2: the universal upper bound for Kneser graphs

`imp(KG(n,k)) ≤ min (k - 1 + 1/k, max (n/(2k), (1+s)/2))` with `s = min (k, n/k)`, and its three
consequences.
-/

open InfoTheory InfoTheory.Known
open InfoTheory.PaperProofs.WitsenhausenForestSubadditivity (KneserVertices kneserGraph)
open InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse (kneserGraph_nonempty)
open scoped BigOperators

namespace InfoTheory.PaperProofs.KneserGraphSplittingDeficit

variable {n k : ℕ}

/-- Two adjacent vertices form a clique, so their `QSTAB` weights sum to at most one. -/
theorem qstab_adj_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x : V → ℝ}
    (hx : x ∈ qstab G) {u v : V} (h : G.Adj u v) : x u + x v ≤ 1 := by
  have hc : G.IsClique ((({u, v} : Finset V)) : Set V) := by
    rw [Finset.coe_pair]; exact SimpleGraph.isClique_pair.2 fun _ => h
  have := hx.2 _ hc
  rwa [Finset.sum_pair h.ne] at this

/-- The star of `i` is a clique of the complement of `KG(n,k)`. -/
theorem star_isClique_compl (i : Fin n) :
    (kneserGraph n k)ᶜ.IsClique
      ((Finset.univ.filter fun B : KneserVertices n k => i ∈ B.val : Finset _) : Set _) := by
  intro B1 hB1 B2 hB2 hne
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hB1 hB2
  rw [SimpleGraph.compl_adj]
  exact ⟨hne, fun h => Finset.disjoint_left.1 h.2 hB1 hB2⟩

theorem star_sum_le {y : KneserVertices n k → ℝ} (hy : y ∈ qstab (kneserGraph n k)ᶜ)
    (i : Fin n) : ∑ B ∈ Finset.univ.filter (fun B : KneserVertices n k => i ∈ B.val), y B ≤ 1 :=
  hy.2 _ (star_isClique_compl i)

/-- Double counting: `∑_B |B ∩ A| y_B = ∑_{i ∈ A} ∑_{B ∋ i} y_B`. -/
theorem sum_card_inter_mul (y : KneserVertices n k → ℝ) (A : Finset (Fin n)) :
    ∑ B, ((B.val ∩ A).card : ℝ) * y B =
      ∑ i ∈ A, ∑ B ∈ Finset.univ.filter (fun B : KneserVertices n k => i ∈ B.val), y B := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, Finset.inter_comm]

/-- Equation (`y`-total-sum): `∑_B y_B ≤ n/k`. -/
theorem sum_le_div {y : KneserVertices n k → ℝ} (hk : 0 < k)
    (hy : y ∈ qstab (kneserGraph n k)ᶜ) : ∑ B, y B ≤ (n : ℝ) / k := by
  have h := sum_card_inter_mul y Finset.univ
  have hl : ∑ B : KneserVertices n k, ((B.val ∩ Finset.univ).card : ℝ) * y B = k * ∑ B, y B := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.inter_univ, B.property]
  have hr : ∑ i ∈ (Finset.univ : Finset (Fin n)),
      ∑ B ∈ Finset.univ.filter (fun B : KneserVertices n k => i ∈ B.val), y B ≤ n := by
    calc _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin n)), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => star_sum_le hy i
      _ = n := by simp
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ hkR]
  linarith

/-- The `y`-mass of the sets meeting `A` is at most `|A|`. -/
theorem sum_meet_le {y : KneserVertices n k → ℝ} (hy : y ∈ qstab (kneserGraph n k)ᶜ)
    (A : Finset (Fin n)) :
    ∑ B ∈ Finset.univ.filter (fun B : KneserVertices n k => ¬ Disjoint B.val A), y B ≤ A.card := by
  calc _ = ∑ B, (if ¬ Disjoint B.val A then y B else 0) := Finset.sum_filter _ _
    _ ≤ ∑ B, ((B.val ∩ A).card : ℝ) * y B := Finset.sum_le_sum fun B _ => by
        by_cases h : Disjoint B.val A
        · rw [if_neg (not_not.2 h)]
          exact mul_nonneg (Nat.cast_nonneg _) (qstab_nonneg hy B)
        · rw [if_pos h]
          rw [Finset.not_disjoint_iff_nonempty_inter] at h
          have : (1 : ℝ) ≤ (B.val ∩ A).card := by
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finset.card_pos.2 h).ne'
          nlinarith [qstab_nonneg hy B]
    _ = _ := sum_card_inter_mul y A
    _ ≤ ∑ _i ∈ A, (1 : ℝ) := Finset.sum_le_sum fun i _ => star_sum_le hy i
    _ = A.card := by simp

/-- **First inequality of Theorem 2** (star relaxation, via Appendix A). -/
theorem dot_le_fks (hk : 0 < k) {x y : KneserVertices n k → ℝ}
    (hx : x ∈ qstab (kneserGraph n k)) (hy : y ∈ qstab (kneserGraph n k)ᶜ) :
    ∑ B, x B * y B ≤ (k : ℝ) - 1 + 1 / k := by
  classical
  have hload : ∀ i : Fin n, load (fun B : KneserVertices n k => B.val) Finset.univ y i ≤ 1 :=
    fun i => star_sum_le hy i
  obtain ⟨M, -, hmat, hb⟩ := fks_local_ratio (edge := fun B : KneserVertices n k => B.val)
    (k := k) hk (fun B => B.property) Finset.univ x y (qstab_nonneg hx) (qstab_nonneg hy) hload
  have hclique : (kneserGraph n k).IsClique (M : Set (KneserVertices n k)) := by
    intro e he f hf hef
    exact ⟨hef, hmat e he f hf hef⟩
  have hM : ∑ e ∈ M, x e ≤ 1 := hx.2 M hclique
  have hα : 0 ≤ (k : ℝ) - 1 + 1 / k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : (0 : ℝ) ≤ 1 / k := by positivity
    linarith
  calc ∑ B, x B * y B = ∑ B, y B * x B := Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ ((k : ℝ) - 1 + 1 / k) * ∑ e ∈ M, x e := hb
    _ ≤ ((k : ℝ) - 1 + 1 / k) * 1 := mul_le_mul_of_nonneg_left hM hα
    _ = _ := mul_one _

/-- The parameter `s = min (k, n/k)`. -/
noncomputable def sParam (n k : ℕ) : ℝ := min (k : ℝ) ((n : ℝ) / k)

/-- **Second inequality of Theorem 2** (intersecting-family threshold bound). -/
theorem dot_le_threshold (hk : 0 < k) (hn : 2 * k ≤ n) {x y : KneserVertices n k → ℝ}
    (hx : x ∈ qstab (kneserGraph n k)) (hy : y ∈ qstab (kneserGraph n k)ᶜ) :
    ∑ B, x B * y B ≤ max ((n : ℝ) / (2 * k)) ((1 + sParam n k) / 2) := by
  classical
  have := kneserGraph_nonempty (n := n) (k := k) (by omega)
  have hY := sum_le_div hk hy
  have hy0 := qstab_nonneg hy
  have hx0 := qstab_nonneg hx
  obtain ⟨A, -, hAmax⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  set M := x A with hMdef
  have hM1 : M ≤ 1 := qstab_le_one hx A
  by_cases hM : M ≤ 1 / 2
  · have : ∑ B, x B * y B ≤ ∑ B, (1 / 2) * y B := Finset.sum_le_sum fun B _ =>
      mul_le_mul_of_nonneg_right ((hAmax B (Finset.mem_univ _)).trans hM) (hy0 B)
    refine (this.trans ?_).trans (le_max_left _ _)
    rw [← Finset.mul_sum]
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    calc 1 / 2 * ∑ B, y B ≤ 1 / 2 * ((n : ℝ) / k) := by linarith
      _ = (n : ℝ) / (2 * k) := by field_simp
  push Not at hM
  set I : Finset (KneserVertices n k) := Finset.univ.filter fun B => ¬ Disjoint B.val A.val
  set S : Finset (KneserVertices n k) := Finset.univ.filter fun B =>
    ¬ Disjoint B.val A.val ∧ 1 / 2 < x B
  have hApos : A.val.Nonempty := Finset.card_pos.1 (by rw [A.property]; exact hk)
  -- pointwise bound
  have hpt : ∀ B, x B ≤ (1 - M) + (M - 1 / 2) * (if B ∈ I then 1 else 0) +
      (M - 1 / 2) * (if B ∈ S then 1 else 0) := by
    intro B
    have hB := hAmax B (Finset.mem_univ _)
    by_cases hd : Disjoint B.val A.val
    · have hBI : B ∉ I := by simp [I, hd]
      have hBS : B ∉ S := by simp [S, hd]
      rw [if_neg hBI, if_neg hBS]
      have hne : A ≠ B := by
        rintro rfl
        rw [disjoint_self, Finset.bot_eq_empty] at hd
        exact hApos.ne_empty hd
      have := qstab_adj_le hx (show (kneserGraph n k).Adj A B from ⟨hne, hd.symm⟩)
      linarith
    · have hBI : B ∈ I := by simp [I, hd]
      rw [if_pos hBI]
      by_cases hx2 : 1 / 2 < x B
      · rw [if_pos (Finset.mem_filter.2 ⟨Finset.mem_univ _, hd, hx2⟩)]; linarith
      · rw [if_neg (fun h => hx2 (Finset.mem_filter.1 h).2.2)]; linarith
  have hsum : ∑ B, x B * y B ≤ (1 - M) * ∑ B, y B + (M - 1 / 2) * ∑ B ∈ I, y B +
      (M - 1 / 2) * ∑ B ∈ S, y B := by
    calc ∑ B, x B * y B ≤ ∑ B, ((1 - M) * y B + (M - 1 / 2) * (if B ∈ I then y B else 0) +
          (M - 1 / 2) * (if B ∈ S then y B else 0)) := Finset.sum_le_sum fun B _ => by
            have := mul_le_mul_of_nonneg_right (hpt B) (hy0 B)
            refine this.trans_eq ?_
            split_ifs <;> ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.univ_inter]
  -- the three masses
  have hYI : ∑ B ∈ I, y B ≤ sParam n k := by
    apply le_min
    · have := sum_meet_le hy A.val
      rwa [A.property] at this
    · refine le_trans ?_ hY
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun B _ _ => hy0 B
  have hYS : ∑ B ∈ S, y B ≤ 1 := by
    refine hy.2 S ?_
    intro B1 hB1 B2 hB2 hne
    simp only [S, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hB1 hB2
    rw [SimpleGraph.compl_adj]
    refine ⟨hne, fun hadj => ?_⟩
    have := qstab_adj_le hx hadj
    linarith [hB1.2, hB2.2]
  have hm1 : (n : ℝ) / (2 * k) ≤ max ((n : ℝ) / (2 * k)) ((1 + sParam n k) / 2) := le_max_left _ _
  have hm2 : (1 + sParam n k) / 2 ≤ max ((n : ℝ) / (2 * k)) ((1 + sParam n k) / 2) :=
    le_max_right _ _
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hYn : ∑ B, y B ≤ 2 * ((n : ℝ) / (2 * k)) := by
    calc ∑ B, y B ≤ (n : ℝ) / k := hY
      _ = 2 * ((n : ℝ) / (2 * k)) := by field_simp
  have t1 : (1 - M) * ∑ B, y B ≤ (1 - M) * (2 * ((n : ℝ) / (2 * k))) :=
    mul_le_mul_of_nonneg_left hYn (by linarith)
  have t2 : (M - 1 / 2) * ∑ B ∈ I, y B + (M - 1 / 2) * ∑ B ∈ S, y B ≤
      (M - 1 / 2) * (2 * ((1 + sParam n k) / 2)) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  set m := max ((n : ℝ) / (2 * k)) ((1 + sParam n k) / 2)
  have t3 : (1 - M) * (2 * ((n : ℝ) / (2 * k))) ≤ (1 - M) * (2 * m) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have t4 : (M - 1 / 2) * (2 * ((1 + sParam n k) / 2)) ≤ (M - 1 / 2) * (2 * m) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

/-- The right-hand side of (`universal-ub`). -/
noncomputable def kneserUpper (n k : ℕ) : ℝ :=
  min ((k : ℝ) - 1 + 1 / k) (max ((n : ℝ) / (2 * k)) ((1 + sParam n k) / 2))

/-- **Theorem 2 (universal upper bound), imperfection-ratio form.** -/
theorem impRatio_kneser_le (hk : 0 < k) (hn : 2 * k ≤ n) :
    impRatio (kneserGraph n k) ≤ kneserUpper n k :=
  impRatio_le_of_forall fun _ hx _ hy =>
    le_min (dot_le_fks hk hx hy) (dot_le_threshold hk hn hx hy)

/-- **Theorem 2, item 1.** For `n ≥ 2k ≥ 4` the bound is strictly below `s`. -/
theorem kneserUpper_lt_s (hk : 2 ≤ k) (hn : 2 * k ≤ n) : kneserUpper n k < sParam n k := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hnR : (2 * k : ℝ) ≤ n := by exact_mod_cast hn
  unfold kneserUpper sParam
  by_cases hcase : (k : ℝ) ≤ (n : ℝ) / k
  · rw [min_eq_left hcase]
    refine (min_le_left _ _).trans_lt ?_
    have : (0 : ℝ) < 1 - 1 / k := by
      rw [sub_pos, div_lt_one hk0]; linarith
    linarith
  · push Not at hcase
    rw [min_eq_right hcase.le]
    refine (min_le_right _ _).trans_lt ?_
    have hs2 : (2 : ℝ) ≤ (n : ℝ) / k := by rw [le_div_iff₀ hk0]; linarith
    have e : (n : ℝ) / (2 * k) = (n : ℝ) / k / 2 := by field_simp
    rw [e, max_lt_iff]
    constructor <;> linarith

/-- **Theorem 2, item 2.** Throughout `2k ≤ n ≤ k²`, `imp ≤ (n + k)/(2k)`. -/
theorem kneserUpper_le_item2 (hk : 0 < k) (hn2 : n ≤ k ^ 2) :
    kneserUpper n k ≤ ((n : ℝ) + k) / (2 * k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hnR : (n : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hn2
  have hs : sParam n k = (n : ℝ) / k := by
    unfold sParam; apply min_eq_right
    rw [div_le_iff₀ hk0]; nlinarith
  unfold kneserUpper
  refine (min_le_right _ _).trans ?_
  rw [hs, max_le_iff]
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  constructor
  · rw [div_le_div_iff_of_pos_right (by positivity)]; linarith
  · rw [show (1 + (n : ℝ) / k) / 2 = ((n : ℝ) + k) / (2 * k) by field_simp; ring]

/-- **Theorem 2, item 3.** Along `k² ≤ n ≤ k² + k`, `imp ≤ (k+1)/2`. -/
theorem kneserUpper_le_item3 (hk : 0 < k) (hn1 : k ^ 2 ≤ n) (hn2 : n ≤ k ^ 2 + k) :
    kneserUpper n k ≤ ((k : ℝ) + 1) / 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn1R : (k : ℝ) ^ 2 ≤ n := by exact_mod_cast hn1
  have hn2R : (n : ℝ) ≤ (k : ℝ) ^ 2 + k := by exact_mod_cast hn2
  have hs : sParam n k = k := by
    unfold sParam; apply min_eq_left
    rw [le_div_iff₀ hk0]; nlinarith
  unfold kneserUpper
  refine (min_le_right _ _).trans ?_
  rw [hs, max_le_iff]
  constructor
  · rw [div_le_iff₀ (by positivity)]; nlinarith
  · linarith

/-- The saving in item 3: `log₂ k - log₂ ((k+1)/2) = 1 - log₂ (1 + 1/k)`. -/
theorem item3_saving (hk : 0 < k) :
    log2 k - log2 (((k : ℝ) + 1) / 2) = 1 - log2 (1 + 1 / (k : ℝ)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have e : ((k : ℝ) + 1) / 2 = k * (1 + 1 / (k : ℝ)) / 2 := by field_simp
  rw [e, log2_div' (by positivity) (by norm_num), log2_mul' hk0 (by positivity)]
  have : log2 2 = 1 := by unfold log2; field_simp
  rw [this]; ring

/-- **Theorem 2, deficit form**: `2^{Δ(KG(n,k))} ≤ kneserUpper n k`, given the
Simonyi–Gerke–McDiarmid identity. -/
theorem two_rpow_deficit_kneser_le (hS : SimonyiImperfectionIdentity) (hk : 0 < k)
    (hn : 2 * k ≤ n) : (2 : ℝ) ^ splittingDeficit (kneserGraph n k) ≤ kneserUpper n k := by
  have := kneserGraph_nonempty (n := n) (k := k) (by omega)
  rw [two_rpow_splittingDeficit hS]
  exact impRatio_kneser_le hk hn

end InfoTheory.PaperProofs.KneserGraphSplittingDeficit
