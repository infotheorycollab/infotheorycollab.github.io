import InfoTheory.PaperProofs.LdpIndependenceInteractivitySupport.GeneralDefs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Finset.Powerset

/-!
# Universal Deterministic `d`-Regular Bipartite Graph Barrier (Theorem 4 & Corollary 1)

Formalizes:
- Simple `d`-regular bipartite graphs `SimpleRegularBipartite k d` and their uniform edge law `P_G`
- Exact overlap certificate `L(P_G) ≥ min(|A|, k d / |N(A)|)`
- Theorem 4:
  - Bound A (`k ≥ 6`, `2 ≤ d ≤ k`): `L(P_G) ≥ √k + √k / (4 d) - 2`
  - Bound B (`k ≥ 6`, `2 ≤ d ≤ (4/5) √k`): `L(P_G) ≥ √k + (d - 1) / 4 - 3 / 2`
  - Bound C (`k ≥ 121`, `d > (4/5) √k`): `L(P_G) ≥ max((11/10) √k - 1, d)`
- Corollary 1 (`k ≥ 121`, `2 ≤ d ≤ k`): `L(P_G) ≥ √k + (1/4) √(√k) - 2`
-/

namespace InfoTheory.PaperProofs.LdpIndependenceInteractivity

open scoped BigOperators
open InfoTheory

/-- A simple `d`-regular bipartite graph on `Fin k × Fin k`. -/
structure SimpleRegularBipartite (k d : ℕ) where
  adj : Fin k → Fin k → Bool
  row_deg : ∀ i : Fin k, (Finset.univ.filter (fun j => adj i j = true)).card = d
  col_deg : ∀ j : Fin k, (Finset.univ.filter (fun i => adj i j = true)).card = d

namespace SimpleRegularBipartite

variable {k d : ℕ} (G : SimpleRegularBipartite k d)

/-- Column neighborhood `N(A) = {j : ∃ i ∈ A, (i, j) ∈ E}`. -/
def nhbd (A : Finset (Fin k)) : Finset (Fin k) :=
  Finset.univ.filter (fun j => ∃ i ∈ A, G.adj i j = true)

/-- Row neighborhood `N_row(j) = {i : (i, j) ∈ E}` of a column `j`. -/
def colNhbd (j : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (fun i => G.adj i j = true)

/-- Column neighborhood of a single row `i`. -/
def rowNhbd (i : Fin k) : Finset (Fin k) :=
  Finset.univ.filter (fun j => G.adj i j = true)

lemma card_rowNhbd (i : Fin k) : (G.rowNhbd i).card = d := G.row_deg i

lemma card_colNhbd (j : Fin k) : (G.colNhbd j).card = d := G.col_deg j

lemma nhbd_eq_biUnion (A : Finset (Fin k)) : G.nhbd A = A.biUnion G.rowNhbd := by
  ext j
  simp [nhbd, rowNhbd]

lemma mem_nhbd_iff (A : Finset (Fin k)) (j : Fin k) :
    j ∈ G.nhbd A ↔ ∃ i ∈ A, G.adj i j = true := by
  simp [nhbd]

/-- Uniform edge distribution `P_G = (1 / (k d)) A_G` on `Fin k × Fin k`. -/
noncomputable def edgeDist (hk : 0 < k) (hd : 0 < d) : ProbDist (Fin k × Fin k) where
  pmf := fun x => if G.adj x.1 x.2 = true then 1 / ((k : ℝ) * (d : ℝ)) else 0
  nonneg := fun x => by split_ifs <;> positivity
  sum_one := by
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    rw [Fintype.sum_prod_type]
    have hrow (i : Fin k) :
        ∑ j : Fin k, (if G.adj i j = true then (1 : ℝ) / ((k : ℝ) * (d : ℝ)) else 0) =
          1 / (k : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, G.row_deg i]
      field_simp [hk0, hd0]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hk0]

/-- Exact overlap certificate: `L(P_G) ≥ min(|A|, k d / |N(A)|)` for nonempty `A`. -/
theorem overlap_cert (hk : 0 < k) (hd : 0 < d) (A : Finset (Fin k)) (hA : A.Nonempty) :
    min (A.card : ℝ) ((k : ℝ) * (d : ℝ) / ((G.nhbd A).card : ℝ)) ≤
      scaledOverlap (G.edgeDist hk hd) := by
  have hB : (G.nhbd A).Nonempty := by
    obtain ⟨i, hi⟩ := hA
    have hcard : 0 < (G.rowNhbd i).card := by rw [G.card_rowNhbd]; exact hd
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hcard
    exact ⟨j, (G.mem_nhbd_iff A j).mpr ⟨i, hi, (Finset.mem_filter.mp hj).2⟩⟩
  have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hBpos : (0 : ℝ) < ((G.nhbd A).card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let a : ProbDist (Fin k) :=
    { pmf := fun i => if i ∈ A then 1 / (A.card : ℝ) else 0
      nonneg := fun i => by split_ifs <;> positivity
      sum_one := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
        field_simp [hApos.ne'] }
  let b : ProbDist (Fin k) :=
    { pmf := fun j => if j ∈ G.nhbd A then 1 / ((G.nhbd A).card : ℝ) else 0
      nonneg := fun j => by split_ifs <;> positivity
      sum_one := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
        field_simp [hBpos.ne'] }
  have hge := scaledOverlap_ge_k_mul_prodOverlap (G.edgeDist hk hd) a b
  have hov : (A.card : ℝ) * (d : ℝ) *
      min (1 / ((k : ℝ) * (d : ℝ))) (1 / ((A.card : ℝ) * ((G.nhbd A).card : ℝ))) ≤
      prodOverlap (G.edgeDist hk hd) a b := by
    unfold prodOverlap
    rw [Fintype.sum_prod_type]
    calc (A.card : ℝ) * (d : ℝ) *
          min (1 / ((k : ℝ) * (d : ℝ))) (1 / ((A.card : ℝ) * ((G.nhbd A).card : ℝ)))
        = ∑ i ∈ A, ∑ j ∈ G.rowNhbd i,
            min (1 / ((k : ℝ) * (d : ℝ))) (1 / ((A.card : ℝ) * ((G.nhbd A).card : ℝ))) := by
          simp_rw [Finset.sum_const, G.card_rowNhbd, nsmul_eq_mul]
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ A, ∑ j : Fin k,
            min ((G.edgeDist hk hd).pmf (i, j)) ((a.prod b).pmf (i, j)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          calc ∑ j ∈ G.rowNhbd i,
                min (1 / ((k : ℝ) * (d : ℝ))) (1 / ((A.card : ℝ) * ((G.nhbd A).card : ℝ)))
              = ∑ j ∈ G.rowNhbd i,
                  min ((G.edgeDist hk hd).pmf (i, j)) ((a.prod b).pmf (i, j)) := by
                refine Finset.sum_congr rfl fun j hj => ?_
                have hadj : G.adj i j = true := (Finset.mem_filter.mp hj).2
                have hjB : j ∈ G.nhbd A := (G.mem_nhbd_iff A j).mpr ⟨i, hi, hadj⟩
                simp only [edgeDist, ProbDist.prod, a, b, hadj, hi, hjB, ↓reduceIte]
                have : (1 : ℝ) / (A.card : ℝ) * (1 / ((G.nhbd A).card : ℝ)) =
                    1 / ((A.card : ℝ) * ((G.nhbd A).card : ℝ)) := by ring
                rw [this]
            _ ≤ ∑ j : Fin k,
                  min ((G.edgeDist hk hd).pmf (i, j)) ((a.prod b).pmf (i, j)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ =>
                  le_min ((G.edgeDist hk hd).nonneg _) ((a.prod b).nonneg _))
      _ ≤ ∑ i : Fin k, ∑ j : Fin k,
            min ((G.edgeDist hk hd).pmf (i, j)) ((a.prod b).pmf (i, j)) := by
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ =>
            Finset.sum_nonneg fun j _ => le_min ((G.edgeDist hk hd).nonneg _) ((a.prod b).nonneg _))
  have hmul : min (A.card : ℝ) ((k : ℝ) * (d : ℝ) / ((G.nhbd A).card : ℝ)) =
      (k : ℝ) * ((A.card : ℝ) * (d : ℝ) *
        min (1 / ((k : ℝ) * (d : ℝ))) (1 / ((A.card : ℝ) * ((G.nhbd A).card : ℝ)))) := by
    rw [← mul_assoc, mul_min_of_nonneg _ _ (by positivity)]
    congr 1
    · field_simp [hkpos.ne', hdpos.ne']
    · field_simp [hApos.ne', hBpos.ne']
  rw [hmul]
  exact (mul_le_mul_of_nonneg_left hov hkpos.le).trans hge

/-- Trivial full-set certificate: `L(P_G) ≥ d` for `1 ≤ d ≤ k`. -/
theorem overlap_ge_deg (hk : 0 < k) (hd : 0 < d) (hdk : d ≤ k) :
    (d : ℝ) ≤ scaledOverlap (G.edgeDist hk hd) := by
  have huniv : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hcert := G.overlap_cert hk hd Finset.univ huniv
  have hnhbd : G.nhbd Finset.univ = Finset.univ := by
    ext j
    simp only [mem_nhbd_iff, Finset.mem_univ, true_and, iff_true]
    have hcard : 0 < (G.colNhbd j).card := by rw [G.card_colNhbd]; exact hd
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  rw [hnhbd, Finset.card_univ, Fintype.card_fin] at hcert
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hdiv : (k : ℝ) * (d : ℝ) / (k : ℝ) = (d : ℝ) := by field_simp [hk0]
  rw [hdiv] at hcert
  have hdkR : (d : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hdk
  rw [min_eq_right hdkR] at hcert
  exact hcert

/-! ### Bound A: Greedy Shared-Neighbor Pairing -/

/-- A valid packing of vertex-disjoint row pairs, each sharing at least one common neighbor. -/
private def IsPairPacking (M : Finset (Finset (Fin k))) : Prop :=
  (∀ e ∈ M, e.card = 2 ∧ ∃ j : Fin k, ∀ i ∈ e, G.adj i j = true) ∧
  (M : Set (Finset (Fin k))).PairwiseDisjoint id

private lemma exists_maximal_pairPacking :
    ∃ M : Finset (Finset (Fin k)), G.IsPairPacking M ∧
      ∀ M' : Finset (Finset (Fin k)), G.IsPairPacking M' → M'.card ≤ M.card := by
  classical
  let valid : Finset (Finset (Finset (Fin k))) :=
    Finset.univ.filter (fun M => G.IsPairPacking M)
  have hne : valid.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · intro e he; exact absurd he (Finset.notMem_empty e)
    · simp
  obtain ⟨M, hMmem, hMmax⟩ := Finset.exists_max_image valid Finset.card hne
  exact ⟨M, (Finset.mem_filter.mp hMmem).2, fun M' hM' =>
    hMmax M' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'⟩)⟩

private lemma pair_nhbd_card_le {e : Finset (Fin k)} (he2 : e.card = 2)
    (hshared : ∃ j : Fin k, ∀ i ∈ e, G.adj i j = true) (hd : 1 ≤ d) :
    (G.nhbd e).card ≤ 2 * d - 1 := by
  obtain ⟨r₁, r₂, hne, rfl⟩ := Finset.card_eq_two.mp he2
  obtain ⟨j₀, hj₀⟩ := hshared
  have h1 : G.adj r₁ j₀ = true := hj₀ r₁ (by simp)
  have h2 : G.adj r₂ j₀ = true := hj₀ r₂ (by simp)
  have hunion : G.nhbd {r₁, r₂} = G.rowNhbd r₁ ∪ G.rowNhbd r₂ := by
    ext j; simp [nhbd, rowNhbd]
  have hinter : (G.rowNhbd r₁ ∩ G.rowNhbd r₂).Nonempty :=
    ⟨j₀, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩⟩
  have hcard := Finset.card_union_add_card_inter (G.rowNhbd r₁) (G.rowNhbd r₂)
  rw [← hunion, G.card_rowNhbd, G.card_rowNhbd] at hcard
  have hpos : 1 ≤ (G.rowNhbd r₁ ∩ G.rowNhbd r₂).card := hinter.card_pos
  omega

/-- **Theorem 4, Bound A**: For every `k ≥ 6`, `2 ≤ d ≤ k`, and simple `d`-regular bipartite
    graph `G`, `L(P_G) ≥ √k + √k / (4 d) - 2`. -/
theorem barrier_bound_A (hk6 : 6 ≤ k) (hd2 : 2 ≤ d) (hdk : d ≤ k) :
    Real.sqrt k + Real.sqrt k / (4 * (d : ℝ)) - 2 ≤
      scaledOverlap (G.edgeDist (by omega) (by omega)) := by
  classical
  have hk : 0 < k := by omega
  have hd : 0 < d := by omega
  have hkR : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  have hdkR : (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast hdk
  obtain ⟨M, ⟨hMpair, hMdisj⟩, hMmax⟩ := G.exists_maximal_pairPacking
  let U : Finset (Fin k) := M.biUnion id
  have hUcard : U.card = 2 * M.card := by
    rw [Finset.card_biUnion hMdisj]
    calc ∑ e ∈ M, e.card = ∑ _e ∈ M, 2 := Finset.sum_congr rfl fun e he => (hMpair e he).1
      _ = M.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * M.card := mul_comm _ _
  -- Remaining rows have pairwise disjoint neighborhoods
  let R : Finset (Fin k) := Finset.univ \ U
  have hRdisj : (R : Set (Fin k)).PairwiseDisjoint G.rowNhbd := by
    intro r₁ hr₁ r₂ hr₂ hne
    change Disjoint (G.rowNhbd r₁) (G.rowNhbd r₂)
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    have hr₁U : r₁ ∉ U := (Finset.mem_sdiff.mp hr₁).2
    have hr₂U : r₂ ∉ U := (Finset.mem_sdiff.mp hr₂).2
    let e₀ : Finset (Fin k) := {r₁, r₂}
    have he₀notM : e₀ ∉ M := by
      intro hmem
      exact hr₁U (Finset.mem_biUnion.mpr ⟨e₀, hmem, by simp [e₀]⟩)
    have hM' : G.IsPairPacking (insert e₀ M) := by
      refine ⟨?_, ?_⟩
      · intro e he
        rcases Finset.mem_insert.mp he with rfl | heM
        · refine ⟨Finset.card_pair hne, j, fun i hi => ?_⟩
          rcases Finset.mem_insert.mp hi with rfl | hi2
          · exact (Finset.mem_filter.mp hj₁).2
          · rw [Finset.mem_singleton.mp hi2]; exact (Finset.mem_filter.mp hj₂).2
        · exact hMpair e heM
      · rw [Finset.coe_insert]
        refine Set.pairwiseDisjoint_insert.mpr ⟨hMdisj, fun e he _ => ?_⟩
        rw [Finset.disjoint_left]
        intro x hx₀ hxe
        have hxU : x ∈ U := Finset.mem_biUnion.mpr ⟨e, he, hxe⟩
        rcases Finset.mem_insert.mp hx₀ with rfl | hx2
        · exact hr₁U hxU
        · rw [Finset.mem_singleton.mp hx2] at hxU; exact hr₂U hxU
    have hle := hMmax (insert e₀ M) hM'
    rw [Finset.card_insert_of_notMem he₀notM] at hle
    omega
  have hRcard : R.card = k - 2 * M.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hUcard]
  have hrem_bound : (k - 2 * M.card) * d ≤ k := by
    have h1 : (R.biUnion G.rowNhbd).card = R.card * d := by
      rw [Finset.card_biUnion hRdisj]
      calc ∑ r ∈ R, (G.rowNhbd r).card = ∑ _r ∈ R, d :=
            Finset.sum_congr rfl fun r _ => G.card_rowNhbd r
        _ = R.card * d := by rw [Finset.sum_const, smul_eq_mul]
    have h2 : (R.biUnion G.rowNhbd).card ≤ k := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (R.biUnion G.rowNhbd)
    rw [← hRcard]
    exact h1.symm.trans_le h2
  have h2m0 : (k : ℝ) * (1 - 1 / (d : ℝ)) ≤ 2 * (M.card : ℝ) := by
    have hle : ((k - 2 * M.card : ℕ) : ℝ) * (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrem_bound
    have hUle : 2 * M.card ≤ k := by
      rw [← hUcard]; simpa [Fintype.card_fin] using Finset.card_le_univ U
    rw [Nat.cast_sub hUle, Nat.cast_mul, Nat.cast_ofNat] at hle
    have hd0 : (0 : ℝ) < d := by positivity
    field_simp [hd0.ne']
    nlinarith
  -- Choose t = ⌊t₀⌋₊
  let t₀ : ℝ := Real.sqrt ((k : ℝ) * (d : ℝ) / (2 * (2 * (d : ℝ) - 1)))
  have ht₀_arg_pos : 0 < (k : ℝ) * (d : ℝ) / (2 * (2 * (d : ℝ) - 1)) := by
    have : (0 : ℝ) < 2 * (d : ℝ) - 1 := by linarith
    positivity
  have ht₀_sq : t₀ ^ 2 = (k : ℝ) * (d : ℝ) / (2 * (2 * (d : ℝ) - 1)) :=
    Real.sq_sqrt ht₀_arg_pos.le
  have ht₀_gt_one : 1 < t₀ := by
    have h1 : (1 : ℝ) < (k : ℝ) * (d : ℝ) / (2 * (2 * (d : ℝ) - 1)) := by
      rw [one_lt_div (by linarith : (0 : ℝ) < 2 * (2 * (d : ℝ) - 1))]
      nlinarith
    have h2 := Real.sqrt_lt_sqrt (by norm_num) h1
    simpa [t₀] using h2
  have h2t₀_le_2m : 2 * t₀ ≤ 2 * (M.card : ℝ) := by
    have h1 : (2 * t₀) ^ 2 ≤ ((k : ℝ) / 2) ^ 2 := by
      have hden : (0 : ℝ) < 2 * (d : ℝ) - 1 := by linarith
      have h2t : (2 * t₀) ^ 2 = 2 * (k : ℝ) * (d : ℝ) / (2 * (d : ℝ) - 1) := by
        rw [mul_pow, ht₀_sq]; field_simp [hden.ne']
      rw [h2t, div_le_iff₀ hden]
      have hkd_extra : 0 ≤ ((k : ℝ) - 6) * (2 * (d : ℝ) - 1) :=
        mul_nonneg (by linarith) hden.le
      nlinarith only [hkR, hdR, hkd_extra]
    have h2 : 2 * t₀ ≤ (k : ℝ) / 2 := by
      have ht₀_nn : 0 ≤ 2 * t₀ := by positivity
      have hk2_nn : 0 ≤ (k : ℝ) / 2 := by positivity
      nlinarith [sq_nonneg (2 * t₀ - (k : ℝ) / 2)]
    have h3 : (k : ℝ) / 2 ≤ (k : ℝ) * (1 - 1 / (d : ℝ)) := by
      have hd0 : (0 : ℝ) < d := by positivity
      have : 1 / (d : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hdR
      nlinarith
    linarith
  let t : ℕ := ⌊t₀⌋₊
  have ht_pos : 1 ≤ t := Nat.le_floor ht₀_gt_one.le
  have ht_le_m : t ≤ M.card := by
    have : (t : ℝ) ≤ (M.card : ℝ) := (Nat.floor_le (by positivity)).trans (by linarith)
    exact_mod_cast this
  obtain ⟨M', hM'sub, hM'card⟩ := Finset.exists_subset_card_eq ht_le_m
  let A : Finset (Fin k) := M'.biUnion id
  have hM'disj : (M' : Set (Finset (Fin k))).PairwiseDisjoint id :=
    hMdisj.subset (Finset.coe_subset.mpr hM'sub)
  have hAcard : A.card = 2 * t := by
    rw [Finset.card_biUnion hM'disj]
    calc ∑ e ∈ M', e.card = ∑ _e ∈ M', 2 :=
          Finset.sum_congr rfl fun e he => (hMpair e (hM'sub he)).1
      _ = M'.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * t := by rw [hM'card]; ring
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hNcard : (G.nhbd A).card ≤ (2 * d - 1) * t := by
    have hsub : G.nhbd A ⊆ M'.biUnion G.nhbd := by
      intro j hj
      obtain ⟨i, hiA, hadj⟩ := (G.mem_nhbd_iff A j).mp hj
      obtain ⟨e, heM', hie⟩ := Finset.mem_biUnion.mp hiA
      exact Finset.mem_biUnion.mpr ⟨e, heM', (G.mem_nhbd_iff e j).mpr ⟨i, hie, hadj⟩⟩
    calc (G.nhbd A).card ≤ (M'.biUnion G.nhbd).card := Finset.card_le_card hsub
      _ ≤ ∑ e ∈ M', (G.nhbd e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ M', (2 * d - 1) := Finset.sum_le_sum fun e he =>
            G.pair_nhbd_card_le (hMpair e (hM'sub he)).1 (hMpair e (hM'sub he)).2 (by omega)
      _ = (2 * d - 1) * t := by rw [Finset.sum_const, smul_eq_mul, hM'card, mul_comm]
  have hcert := G.overlap_cert hk hd A hAne
  rw [hAcard] at hcert
  have hNpos : (0 : ℝ) < ((G.nhbd A).card : ℝ) := by
    obtain ⟨i, hi⟩ := hAne
    have h0 : 0 < (G.rowNhbd i).card := by rw [G.card_rowNhbd]; exact hd
    obtain ⟨j, hj⟩ := Finset.card_pos.mp h0
    have hjN : j ∈ G.nhbd A := (G.mem_nhbd_iff A j).mpr ⟨i, hi, (Finset.mem_filter.mp hj).2⟩
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j, hjN⟩)
  have hNleR : ((G.nhbd A).card : ℝ) ≤ (2 * (d : ℝ) - 1) * (t : ℝ) := by
    have h1 : ((G.nhbd A).card : ℝ) ≤ ((2 * d - 1 : ℕ) : ℝ) * (t : ℝ) := by
      exact_mod_cast hNcard
    rwa [Nat.cast_sub (by omega : 1 ≤ 2 * d), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h1
  have htRpos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have htle : (t : ℝ) ≤ t₀ := Nat.floor_le (by positivity)
  have hkd_ge : (2 * (t : ℝ)) ≤ (k : ℝ) * (d : ℝ) / ((G.nhbd A).card : ℝ) := by
    rw [le_div_iff₀ hNpos]
    calc 2 * (t : ℝ) * ((G.nhbd A).card : ℝ)
        ≤ 2 * (t : ℝ) * ((2 * (d : ℝ) - 1) * (t : ℝ)) :=
          mul_le_mul_of_nonneg_left hNleR (by positivity)
      _ = 2 * (2 * (d : ℝ) - 1) * (t : ℝ) ^ 2 := by ring
      _ ≤ 2 * (2 * (d : ℝ) - 1) * t₀ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htRpos.le htle 2) (by linarith)
      _ = (k : ℝ) * (d : ℝ) := by
          rw [ht₀_sq]; field_simp [show (2 * (d : ℝ) - 1) ≠ 0 by linarith]
  have h2t_le_L : 2 * (t : ℝ) ≤ scaledOverlap (G.edgeDist hk hd) := by
    have : ((2 * t : ℕ) : ℝ) = 2 * (t : ℝ) := by push_cast; ring
    rw [this] at hcert
    exact (le_min le_rfl hkd_ge).trans hcert
  have h2t_gt : 2 * t₀ - 2 < 2 * (t : ℝ) := by
    have := Nat.lt_floor_add_one t₀
    linarith
  -- Show 2 t₀ ≥ √k + √k / (4 d)
  have h2t₀_ge : Real.sqrt k + Real.sqrt k / (4 * (d : ℝ)) ≤ 2 * t₀ := by
    have hsqrt_pos : 0 ≤ Real.sqrt k := Real.sqrt_nonneg k
    have hsq_lhs : (Real.sqrt k + Real.sqrt k / (4 * (d : ℝ))) ^ 2 ≤ (2 * t₀) ^ 2 := by
      rw [mul_pow, ht₀_sq]
      have hsk : (Real.sqrt k) ^ 2 = (k : ℝ) := Real.sq_sqrt (by positivity)
      have hden : (0 : ℝ) < 2 * (d : ℝ) - 1 := by linarith
      have hd0 : (0 : ℝ) < d := by positivity
      calc (Real.sqrt k + Real.sqrt k / (4 * (d : ℝ))) ^ 2
          = (Real.sqrt k) ^ 2 * (1 + 1 / (4 * (d : ℝ))) ^ 2 := by ring
        _ = (k : ℝ) * (1 + 1 / (4 * (d : ℝ))) ^ 2 := by rw [hsk]
        _ ≤ 2 ^ 2 * ((k : ℝ) * (d : ℝ) / (2 * (2 * (d : ℝ) - 1))) := by
            have hrew : 2 ^ 2 * ((k : ℝ) * (d : ℝ) / (2 * (2 * (d : ℝ) - 1))) =
                (k : ℝ) * (2 * (d : ℝ) / (2 * (d : ℝ) - 1)) := by
              field_simp [hden.ne']
            rw [hrew]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [le_div_iff₀ hden]
            have hpoly : (1 + 1 / (4 * (d : ℝ))) ^ 2 * (2 * (d : ℝ) - 1) =
                2 * (d : ℝ) - 3 / (8 * (d : ℝ)) - 1 / (16 * (d : ℝ) ^ 2) := by
              field_simp [hd0.ne']; ring
            rw [hpoly]
            have h1 : (0 : ℝ) < 3 / (8 * (d : ℝ)) := by positivity
            have h2 : (0 : ℝ) < 1 / (16 * (d : ℝ) ^ 2) := by positivity
            linarith
    have hnn1 : 0 ≤ Real.sqrt k + Real.sqrt k / (4 * (d : ℝ)) := by positivity
    have hnn2 : 0 ≤ 2 * t₀ := by positivity
    nlinarith [sq_nonneg (2 * t₀ - (Real.sqrt k + Real.sqrt k / (4 * (d : ℝ))))]
  linarith

/-! ### Telescoping Hypergeometric Identity and Polynomial Remainder -/

/-- Exact telescoping identity: `1 - ∏_{i < d} (1 - x i) = ∑_{i < d} x i * ∏_{l < i} (1 - x l)`. -/
private lemma one_sub_prod_eq_sum (x : ℕ → ℝ) :
    ∀ d : ℕ, 1 - ∏ i ∈ Finset.range d, (1 - x i) =
      ∑ i ∈ Finset.range d, x i * ∏ l ∈ Finset.range i, (1 - x l)
  | 0 => by simp
  | d + 1 => by
    rw [Finset.prod_range_succ, Finset.sum_range_succ, ← one_sub_prod_eq_sum x d]
    ring

/-- Polynomial remainder inequality (no calculus needed): for all `d : ℕ` and `y ∈ [0, 1]`,
    `1 - (1 - y)^d ≤ d y - C(d,2) y^2 + C(d,3) y^3`. -/
private lemma one_sub_pow_le_cubic {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∀ d : ℕ, 1 - (1 - y) ^ d ≤
      (d : ℝ) * y - ((d : ℝ) * ((d : ℝ) - 1) / 2) * y ^ 2 +
        ((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) / 6) * y ^ 3
  | 0 => by simp
  | d + 1 => by
    have ih := one_sub_pow_le_cubic hy0 hy1 d
    have h1y : 0 ≤ 1 - y := by linarith
    have hstep : (1 - y) * (1 - (d : ℝ) * y + ((d : ℝ) * ((d : ℝ) - 1) / 2) * y ^ 2 -
        ((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) / 6) * y ^ 3) ≤ (1 - y) ^ (d + 1) := by
      rw [pow_succ' (1 - y) d]
      exact mul_le_mul_of_nonneg_left (by linarith) h1y
    have hc3_nn : 0 ≤ ((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) / 6) * y ^ 4 := by
      have hcoeff : 0 ≤ (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) := by
        rcases d with _ | _ | d'
        · simp
        · simp
        · have hd' : (0 : ℝ) ≤ (d' : ℝ) := Nat.cast_nonneg d'
          have heq : ((d' + 2 : ℕ) : ℝ) * (((d' + 2 : ℕ) : ℝ) - 1) * (((d' + 2 : ℕ) : ℝ) - 2) =
              ((d' : ℝ) + 2) * ((d' : ℝ) + 1) * (d' : ℝ) := by push_cast; ring
          rw [heq]; positivity
      exact mul_nonneg (div_nonneg hcoeff (by norm_num)) (pow_nonneg hy0 4)
    push_cast
    nlinarith

/-- Hypergeometric ratio identity:
    `((k - d).choose r : ℝ) / (k.choose r : ℝ) = ∏ i ∈ range d, (1 - r / (k - i))`
    whenever `r + d ≤ k`. -/
private lemma choose_ratio_eq_prod :
    ∀ d k r : ℕ, r + d ≤ k →
      ((Nat.choose (k - d) r : ℝ) / (Nat.choose k r : ℝ)) =
        ∏ i ∈ Finset.range d, (1 - (r : ℝ) / ((k : ℝ) - (i : ℝ)))
  | 0, k, r, h => by
    have hpos : (0 : ℝ) < (Nat.choose k r : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    simp [div_self hpos.ne']
  | d + 1, k, r, h => by
    rw [Finset.prod_range_succ, ← choose_ratio_eq_prod d k r (by omega)]
    have hkd : 1 ≤ k - d := by omega
    have hpos1 : (0 : ℝ) < (Nat.choose k r : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hpos2 : (0 : ℝ) < (Nat.choose (k - d) r : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hkd_pos : (0 : ℝ) < (k : ℝ) - (d : ℝ) := by
      have : d < k := by omega
      have : (d : ℝ) < (k : ℝ) := Nat.cast_lt.mpr this
      linarith
    -- Nat identity: (k - d) * choose (k - d - 1) r = (k - d - r) * choose (k - d) r
    have hnat : (k - d) * Nat.choose (k - (d + 1)) r = (k - d - r) * Nat.choose (k - d) r := by
      have h1 : k - (d + 1) = k - d - 1 := by omega
      rw [h1]
      set n := k - d - 1
      have hnd : k - d = n + 1 := by omega
      rw [hnd]
      have hnr : r ≤ n := by omega
      have h3 := Nat.choose_mul_factorial_mul_factorial hnr
      have h4 := Nat.choose_mul_factorial_mul_factorial (show r ≤ n + 1 by omega)
      have h5 : (n + 1 - r) * Nat.factorial (n - r) = Nat.factorial (n + 1 - r) := by
        rw [show n + 1 - r = (n - r) + 1 by omega, Nat.factorial_succ]
      have h6 : (n + 1) * Nat.factorial n = Nat.factorial (n + 1) := Nat.factorial_succ n
      have hfac_pos : 0 < Nat.factorial r * Nat.factorial (n - r) :=
        Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos (n - r))
      have hmul : (n + 1) * Nat.choose n r * (Nat.factorial r * Nat.factorial (n - r)) =
          (n + 1 - r) * Nat.choose (n + 1) r * (Nat.factorial r * Nat.factorial (n - r)) := by
        calc (n + 1) * Nat.choose n r * (Nat.factorial r * Nat.factorial (n - r))
            = (n + 1) * (Nat.choose n r * Nat.factorial r * Nat.factorial (n - r)) := by ring
          _ = (n + 1) * Nat.factorial n := by rw [h3]
          _ = Nat.factorial (n + 1) := h6
          _ = Nat.choose (n + 1) r * Nat.factorial r * Nat.factorial (n + 1 - r) := h4.symm
          _ = Nat.choose (n + 1) r * Nat.factorial r * ((n + 1 - r) * Nat.factorial (n - r)) := by
                rw [h5]
          _ = (n + 1 - r) * Nat.choose (n + 1) r * (Nat.factorial r * Nat.factorial (n - r)) := by
                ring
      exact Nat.eq_of_mul_eq_mul_right hfac_pos hmul
    have hreal : ((k : ℝ) - (d : ℝ)) * (Nat.choose (k - (d + 1)) r : ℝ) =
        ((k : ℝ) - (d : ℝ) - (r : ℝ)) * (Nat.choose (k - d) r : ℝ) := by
      have hcast : ((k - d : ℕ) : ℝ) * (Nat.choose (k - (d + 1)) r : ℝ) =
          ((k - d - r : ℕ) : ℝ) * (Nat.choose (k - d) r : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub (by omega : d ≤ k), Nat.cast_sub (by omega : r ≤ k - d),
        Nat.cast_sub (by omega : d ≤ k)] at hcast
      exact hcast
    field_simp [hpos1.ne', hkd_pos.ne']
    linarith

/-- Averaging existence lemma: for any `1 ≤ r`, `1 ≤ d` with `r + d ≤ k`, there exists
    `A ⊆ Fin k` with `|A| = r` and `|N(A)| ≤ (k^2 / (k - d + 1)) * (1 - (1 - r / k)^d)`. -/
private theorem exists_subset_nhbd_le (hk : 0 < k) (hd : 0 < d) (r : ℕ)
    (hr : 1 ≤ r) (hrd : r + d ≤ k) :
    ∃ A : Finset (Fin k), A.card = r ∧
      ((G.nhbd A).card : ℝ) ≤
        ((k : ℝ) ^ 2 / ((k : ℝ) - (d : ℝ) + 1)) * (1 - (1 - (r : ℝ) / (k : ℝ)) ^ d) := by
  classical
  let fam : Finset (Finset (Fin k)) := Finset.powersetCard r Finset.univ
  have hfam_card : fam.card = Nat.choose k r := by simp [fam]
  have hfam_pos : (0 : ℝ) < (fam.card : ℝ) := by
    rw [hfam_card]; exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  -- Double-count ∑_{A ∈ fam} |N(A)| = k * (choose k r - choose (k - d) r)
  have hsum_nhbd : ∑ A ∈ fam, (G.nhbd A).card = k * (Nat.choose k r - Nat.choose (k - d) r) := by
    calc ∑ A ∈ fam, (G.nhbd A).card
        = ∑ A ∈ fam, ∑ j : Fin k, if j ∈ G.nhbd A then 1 else 0 := by
          refine Finset.sum_congr rfl fun A _ => by simp
      _ = ∑ j : Fin k, ∑ A ∈ fam, if j ∈ G.nhbd A then 1 else 0 := Finset.sum_comm
      _ = ∑ j : Fin k, (Nat.choose k r - Nat.choose (k - d) r) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hcomp : (fam.filter (fun A => j ∉ G.nhbd A)) =
              Finset.powersetCard r (Finset.univ \ G.colNhbd j) := by
            ext A
            simp only [fam, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
              true_and, mem_nhbd_iff, not_exists, not_and]
            constructor
            · rintro ⟨hAr, hnot⟩
              refine ⟨fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, hAr⟩
              simp [colNhbd, hnot i hi]
            · rintro ⟨hsub, hAr⟩
              refine ⟨hAr, fun i hi => ?_⟩
              have := (Finset.mem_sdiff.mp (hsub hi)).2
              simpa [colNhbd] using this
          have hcard_not : (fam.filter (fun A => j ∉ G.nhbd A)).card = Nat.choose (k - d) r := by
            rw [hcomp, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ,
              Finset.card_univ, Fintype.card_fin, G.card_colNhbd]
          have hsplit : (fam.filter (fun A => j ∈ G.nhbd A)).card +
              (fam.filter (fun A => j ∉ G.nhbd A)).card = fam.card := by
            have := Finset.sum_filter_add_sum_filter_not fam (fun A => j ∈ G.nhbd A) (fun _ => (1 : ℕ))
            simpa using this
          rw [hcard_not, hfam_card] at hsplit
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          omega
      _ = k * (Nat.choose k r - Nat.choose (k - d) r) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  -- Telescoping bound on the average
  have hchoose_le : Nat.choose (k - d) r ≤ Nat.choose k r :=
    Nat.choose_le_choose r (Nat.sub_le k d)
  have havg : (∑ A ∈ fam, ((G.nhbd A).card : ℝ)) / (fam.card : ℝ) ≤
      ((k : ℝ) ^ 2 / ((k : ℝ) - (d : ℝ) + 1)) * (1 - (1 - (r : ℝ) / (k : ℝ)) ^ d) := by
    have hsumR : ∑ A ∈ fam, ((G.nhbd A).card : ℝ) =
        (k : ℝ) * ((Nat.choose k r : ℝ) - (Nat.choose (k - d) r : ℝ)) := by
      have hcast : ((∑ A ∈ fam, (G.nhbd A).card : ℕ) : ℝ) =
          ((k * (Nat.choose k r - Nat.choose (k - d) r) : ℕ) : ℝ) := by exact_mod_cast hsum_nhbd
      rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hchoose_le] at hcast
      exact hcast
    rw [hsumR, hfam_card]
    have hch_pos : (0 : ℝ) < (Nat.choose k r : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hdiv : (k : ℝ) * ((Nat.choose k r : ℝ) - (Nat.choose (k - d) r : ℝ)) /
        (Nat.choose k r : ℝ) =
        (k : ℝ) * (1 - (Nat.choose (k - d) r : ℝ) / (Nat.choose k r : ℝ)) := by
      field_simp [hch_pos.ne']
    rw [hdiv, choose_ratio_eq_prod d k r hrd, one_sub_prod_eq_sum]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hkd1_pos : (0 : ℝ) < (k : ℝ) - (d : ℝ) + 1 := by
      have : (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show d ≤ k by omega)
      linarith
    have hsum_le : ∑ i ∈ Finset.range d,
          ((r : ℝ) / ((k : ℝ) - (i : ℝ))) *
            ∏ l ∈ Finset.range i, (1 - (r : ℝ) / ((k : ℝ) - (l : ℝ))) ≤
        ((r : ℝ) / ((k : ℝ) - (d : ℝ) + 1)) *
          ∑ i ∈ Finset.range d, (1 - (r : ℝ) / (k : ℝ)) ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hid : i < d := Finset.mem_range.mp hi
      have hki_ge : (k : ℝ) - (d : ℝ) + 1 ≤ (k : ℝ) - (i : ℝ) := by
        have : (i : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hid
        linarith
      have h1 : (r : ℝ) / ((k : ℝ) - (i : ℝ)) ≤ (r : ℝ) / ((k : ℝ) - (d : ℝ) + 1) :=
        div_le_div_of_nonneg_left (by positivity) hkd1_pos hki_ge
      have h2 : ∏ l ∈ Finset.range i, (1 - (r : ℝ) / ((k : ℝ) - (l : ℝ))) ≤
          (1 - (r : ℝ) / (k : ℝ)) ^ i := by
        have hind : ∀ m ≤ i, ∏ l ∈ Finset.range m, (1 - (r : ℝ) / ((k : ℝ) - (l : ℝ))) ≤
            (1 - (r : ℝ) / (k : ℝ)) ^ m := by
          intro m; induction m with
          | zero => intro _; simp
          | succ m ihm =>
            intro hm
            rw [Finset.prod_range_succ, pow_succ]
            have hml : m < d := by omega
            have hrm : (r : ℝ) ≤ (k : ℝ) - (m : ℝ) := by
              have : r + m ≤ k := by omega
              have : (r : ℝ) + (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
              linarith
            have hkm_pos : (0 : ℝ) < (k : ℝ) - (m : ℝ) := by
              have : m < k := by omega
              have : (m : ℝ) < (k : ℝ) := by exact_mod_cast this
              linarith
            have hkm_le : (k : ℝ) - (m : ℝ) ≤ (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
            have hfac_le : 1 - (r : ℝ) / ((k : ℝ) - (m : ℝ)) ≤ 1 - (r : ℝ) / (k : ℝ) := by
              have := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (r : ℝ)) hkm_pos hkm_le
              linarith
            have hfac_nn : 0 ≤ 1 - (r : ℝ) / ((k : ℝ) - (m : ℝ)) := by
              rw [sub_nonneg, div_le_one hkm_pos]; exact hrm
            have hbase_nn : 0 ≤ 1 - (r : ℝ) / (k : ℝ) := hfac_nn.trans hfac_le
            have hprod_nn : 0 ≤ ∏ l ∈ Finset.range m, (1 - (r : ℝ) / ((k : ℝ) - (l : ℝ))) :=
              Finset.prod_nonneg fun l hl => by
                have hli : l < m := Finset.mem_range.mp hl
                have hrl : (r : ℝ) ≤ (k : ℝ) - (l : ℝ) := by
                  have : r + l ≤ k := by omega
                  have : (r : ℝ) + (l : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
                  linarith
                have hkl_pos : (0 : ℝ) < (k : ℝ) - (l : ℝ) := by
                  have : l < k := by omega
                  have : (l : ℝ) < (k : ℝ) := by exact_mod_cast this
                  linarith
                rw [sub_nonneg, div_le_one hkl_pos]; exact hrl
            exact mul_le_mul (ihm (by omega)) hfac_le hfac_nn (pow_nonneg hbase_nn m)
        exact hind i le_rfl
      have hprod_nn : 0 ≤ ∏ l ∈ Finset.range i, (1 - (r : ℝ) / ((k : ℝ) - (l : ℝ))) :=
        Finset.prod_nonneg fun l hl => by
          have hli : l < i := Finset.mem_range.mp hl
          have hrl : (r : ℝ) ≤ (k : ℝ) - (l : ℝ) := by
            have : r + l ≤ k := by omega
            have : (r : ℝ) + (l : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
            linarith
          have hkl_pos : (0 : ℝ) < (k : ℝ) - (l : ℝ) := by
            have : l < k := by omega
            have : (l : ℝ) < (k : ℝ) := by exact_mod_cast this
            linarith
          rw [sub_nonneg, div_le_one hkl_pos]
          exact hrl
      exact mul_le_mul h1 h2 hprod_nn (by positivity)
    have hgeom : ((r : ℝ) / ((k : ℝ) - (d : ℝ) + 1)) *
        ∑ i ∈ Finset.range d, (1 - (r : ℝ) / (k : ℝ)) ^ i =
        ((k : ℝ) / ((k : ℝ) - (d : ℝ) + 1)) * (1 - (1 - (r : ℝ) / (k : ℝ)) ^ d) := by
      have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hne : (1 - (r : ℝ) / (k : ℝ)) ≠ 1 := by
        intro heq
        have : (r : ℝ) / (k : ℝ) = 0 := by linarith
        exact hr0 ((div_eq_zero_iff.mp this).resolve_right hk_pos.ne')
      rw [geom_sum_eq hne]
      field_simp [hk_pos.ne', hkd1_pos.ne', hr0]
      ring
    calc (k : ℝ) * ∑ i ∈ Finset.range d,
            ((r : ℝ) / ((k : ℝ) - (i : ℝ))) *
              ∏ l ∈ Finset.range i, (1 - (r : ℝ) / ((k : ℝ) - (l : ℝ)))
        ≤ (k : ℝ) * (((r : ℝ) / ((k : ℝ) - (d : ℝ) + 1)) *
            ∑ i ∈ Finset.range d, (1 - (r : ℝ) / (k : ℝ)) ^ i) :=
          mul_le_mul_of_nonneg_left hsum_le hk_pos.le
      _ = (k : ℝ) * (((k : ℝ) / ((k : ℝ) - (d : ℝ) + 1)) * (1 - (1 - (r : ℝ) / (k : ℝ)) ^ d)) := by
          rw [hgeom]
      _ = ((k : ℝ) ^ 2 / ((k : ℝ) - (d : ℝ) + 1)) * (1 - (1 - (r : ℝ) / (k : ℝ)) ^ d) := by
          ring
  -- By averaging, some A ∈ fam achieves ≤ the average
  by_contra hall
  push Not at hall
  have hgt : (fam.card : ℝ) * (((k : ℝ) ^ 2 / ((k : ℝ) - (d : ℝ) + 1)) *
      (1 - (1 - (r : ℝ) / (k : ℝ)) ^ d)) < ∑ A ∈ fam, ((G.nhbd A).card : ℝ) := by
    have hfam_ne : fam.Nonempty := Finset.card_pos.mp (by rw [hfam_card]; exact Nat.choose_pos (by omega))
    calc (fam.card : ℝ) * (((k : ℝ) ^ 2 / ((k : ℝ) - (d : ℝ) + 1)) *
            (1 - (1 - (r : ℝ) / (k : ℝ)) ^ d))
        = ∑ _A ∈ fam, (((k : ℝ) ^ 2 / ((k : ℝ) - (d : ℝ) + 1)) *
            (1 - (1 - (r : ℝ) / (k : ℝ)) ^ d)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ < ∑ A ∈ fam, ((G.nhbd A).card : ℝ) :=
          Finset.sum_lt_sum_of_nonempty hfam_ne fun A hA =>
            hall A (Finset.mem_powersetCard.mp hA).2
  rw [div_le_iff₀ hfam_pos] at havg
  linarith

/-! ### Bound B: Uniform `r`-Subset Neighborhood Averaging -/

/-- **Theorem 4, Bound B**: For every `k ≥ 6`, `2 ≤ d ≤ (4/5) √k`, and simple `d`-regular
    bipartite graph `G`, `L(P_G) ≥ √k + (d - 1) / 4 - 3 / 2`. -/
theorem barrier_bound_B (hk6 : 6 ≤ k) (hd2 : 2 ≤ d) (hds : (d : ℝ) ≤ (4 / 5 : ℝ) * Real.sqrt k) :
    Real.sqrt k + ((d : ℝ) - 1) / 4 - 3 / 2 ≤
      scaledOverlap (G.edgeDist (by omega) (by omega)) := by
  have hk : 0 < k := by omega
  have hd : 0 < d := by omega
  have hs_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  have hsk : (Real.sqrt k) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
  -- Since 2 ≤ (4/5) √k, we have √k ≥ 5/2, so k ≥ 7
  have hs_ge : (5 / 2 : ℝ) ≤ Real.sqrt k := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    linarith
  have hk7 : 7 ≤ k := by
    have : (25 / 4 : ℝ) ≤ (k : ℝ) := by nlinarith [hsk]
    have : (6 : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast (show 6 < k by exact_mod_cast this)
  have hs_ge7 : Real.sqrt 7 ≤ Real.sqrt k := Real.sqrt_le_sqrt (by exact_mod_cast hk7)
  let Δ : ℝ := ((d : ℝ) - 1) / 4
  have hΔ_pos : 0 < Δ := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    dsimp [Δ]; linarith
  let r : ℕ := ⌊Real.sqrt k + Δ⌋₊
  have hr_le : (r : ℝ) ≤ Real.sqrt k + Δ := Nat.floor_le (by linarith)
  have hr_gt : Real.sqrt k + Δ - 1 < (r : ℝ) := by
    have := Nat.lt_floor_add_one (Real.sqrt k + Δ)
    linarith
  have hr_lt_65 : (r : ℝ) < (6 / 5 : ℝ) * Real.sqrt k := by
    dsimp [Δ] at hr_le; linarith
  have hr2 : 2 ≤ r := by
    have : (2 : ℝ) ≤ Real.sqrt k + Δ := by linarith
    exact Nat.le_floor this
  have hrd : r + d ≤ k := by
    have h1 : (r : ℝ) + (d : ℝ) < 2 * Real.sqrt k := by linarith
    have h2 : 2 * Real.sqrt k ≤ (k : ℝ) := by nlinarith [hsk]
    have : (r + d : ℕ) < k := by exact_mod_cast (show (r : ℝ) + (d : ℝ) < (k : ℝ) by linarith)
    omega
  obtain ⟨A, hAcard, hNle⟩ := G.exists_subset_nhbd_le hk hd r (by omega) hrd
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hcert := G.overlap_cert hk hd A hAne
  rw [hAcard] at hcert
  -- Apply cubic polynomial bound at y = r / k
  let y : ℝ := (r : ℝ) / (k : ℝ)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast (show r ≤ k by omega))
  have hcub := one_sub_pow_le_cubic hy0 hy1 d
  let x : ℝ := ((d : ℝ) - 1) * (r : ℝ) / (2 * (k : ℝ))
  have hx_pos : 0 < x := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    dsimp [x]; exact div_pos (mul_pos (by linarith) hr_pos) (by linarith)
  have hx_lt_half : x < 1 / 2 := by
    have h1 : ((d : ℝ) - 1) * (r : ℝ) < (4 / 5 * Real.sqrt k) * (6 / 5 * Real.sqrt k) := by
      have hd1 : (d : ℝ) - 1 < 4 / 5 * Real.sqrt k := by linarith
      have hd1_nn : 0 ≤ (d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        linarith
      exact mul_lt_mul'' hd1 hr_lt_65 hd1_nn hr_pos.le
    dsimp [x]
    rw [div_lt_iff₀ (show (0 : ℝ) < 2 * (k : ℝ) by linarith)]
    nlinarith only [h1, hsk]
  have h1y_bound : 1 - (1 - y) ^ d ≤ (d : ℝ) * y * (1 - x + (2 / 3 : ℝ) * x ^ 2) := by
    have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
    have hterm : ((d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) / 6) * y ^ 3 ≤
        (d : ℝ) * y * ((2 / 3 : ℝ) * x ^ 2) := by
      have : (d : ℝ) * y * ((2 / 3 : ℝ) * x ^ 2) =
          ((d : ℝ) * ((d : ℝ) - 1) ^ 2 / 6) * y ^ 3 := by
        dsimp [x, y]; ring
      rw [this]
      have h1 : ((d : ℝ) - 1) * ((d : ℝ) - 2) ≤ ((d : ℝ) - 1) ^ 2 := by nlinarith
      have h2 : (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) - 2) / 6 ≤
          (d : ℝ) * ((d : ℝ) - 1) ^ 2 / 6 := by nlinarith
      exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hy0 3)
    have hmid : (d : ℝ) * y - ((d : ℝ) * ((d : ℝ) - 1) / 2) * y ^ 2 =
        (d : ℝ) * y * (1 - x) := by
      dsimp [x, y]; ring
    linarith
  have hkd1_pos : (0 : ℝ) < (k : ℝ) - (d : ℝ) + 1 := by
    have : (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show d ≤ k by omega)
    linarith
  have hN_ub : ((G.nhbd A).card : ℝ) ≤
      ((k : ℝ) / ((k : ℝ) - (d : ℝ) + 1)) * (d : ℝ) * (r : ℝ) *
        (1 - x + (2 / 3 : ℝ) * x ^ 2) := by
    calc ((G.nhbd A).card : ℝ)
        ≤ ((k : ℝ) ^ 2 / ((k : ℝ) - (d : ℝ) + 1)) * (1 - (1 - y) ^ d) := hNle
      _ ≤ ((k : ℝ) ^ 2 / ((k : ℝ) - (d : ℝ) + 1)) *
            ((d : ℝ) * y * (1 - x + (2 / 3 : ℝ) * x ^ 2)) :=
          mul_le_mul_of_nonneg_left h1y_bound (by positivity)
      _ = ((k : ℝ) / ((k : ℝ) - (d : ℝ) + 1)) * (d : ℝ) * (r : ℝ) *
            (1 - x + (2 / 3 : ℝ) * x ^ 2) := by
          dsimp [y]; field_simp [hk_pos.ne', hkd1_pos.ne']
  have hN_pos : (0 : ℝ) < ((G.nhbd A).card : ℝ) := by
    obtain ⟨i, hi⟩ := hAne
    have h0 : 0 < (G.rowNhbd i).card := by rw [G.card_rowNhbd]; exact hd
    obtain ⟨j, hj⟩ := Finset.card_pos.mp h0
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr
      ⟨j, (G.mem_nhbd_iff A j).mpr ⟨i, hi, (Finset.mem_filter.mp hj).2⟩⟩)
  have hquad_pos : 0 < 1 - x + (2 / 3 : ℝ) * x ^ 2 := by nlinarith
  have hquad_inv : (1 - x + (2 / 3 : ℝ) * x ^ 2) * (1 + x) ≤ 1 := by
    have : (1 - x + (2 / 3 : ℝ) * x ^ 2) * (1 + x) = 1 - (1 / 3 : ℝ) * x ^ 2 * (1 - 2 * x) := by
      ring
    rw [this]
    have : 0 ≤ (1 / 3 : ℝ) * x ^ 2 * (1 - 2 * x) := by nlinarith [sq_nonneg x]
    linarith
  have hkd_div : ((k : ℝ) - (d : ℝ) + 1) / (r : ℝ) * (1 + x) ≤
      (k : ℝ) * (d : ℝ) / ((G.nhbd A).card : ℝ) := by
    rw [le_div_iff₀ hN_pos]
    calc ((k : ℝ) - (d : ℝ) + 1) / (r : ℝ) * (1 + x) * ((G.nhbd A).card : ℝ)
        ≤ ((k : ℝ) - (d : ℝ) + 1) / (r : ℝ) * (1 + x) *
            (((k : ℝ) / ((k : ℝ) - (d : ℝ) + 1)) * (d : ℝ) * (r : ℝ) *
              (1 - x + (2 / 3 : ℝ) * x ^ 2)) :=
          mul_le_mul_of_nonneg_left hN_ub (by positivity)
      _ = (k : ℝ) * (d : ℝ) * ((1 - x + (2 / 3 : ℝ) * x ^ 2) * (1 + x)) := by
          field_simp [hkd1_pos.ne', hr_pos.ne']
      _ ≤ (k : ℝ) * (d : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hquad_inv (by positivity)
      _ = (k : ℝ) * (d : ℝ) := mul_one _
  -- Expand ((k - d + 1) / r) * (1 + x)
  have hexpand : ((k : ℝ) - (d : ℝ) + 1) / (r : ℝ) * (1 + x) =
      (k : ℝ) / (r : ℝ) + ((d : ℝ) - 1) / 2 - ((d : ℝ) - 1) / (r : ℝ) -
        ((d : ℝ) - 1) ^ 2 / (2 * (k : ℝ)) := by
    dsimp [x]; field_simp [hk_pos.ne', hr_pos.ne']; ring
  -- k / r ≥ √k - Δ
  have hkr : Real.sqrt k - Δ ≤ (k : ℝ) / (r : ℝ) := by
    rw [le_div_iff₀ hr_pos]
    calc (Real.sqrt k - Δ) * (r : ℝ)
        ≤ (Real.sqrt k - Δ) * (Real.sqrt k + Δ) := by
          have hnn : 0 ≤ Real.sqrt k - Δ := by dsimp [Δ]; linarith
          exact mul_le_mul_of_nonneg_left hr_le hnn
      _ = (Real.sqrt k) ^ 2 - Δ ^ 2 := by ring
      _ ≤ (k : ℝ) := by rw [hsk]; linarith only [sq_nonneg Δ]
  -- r ≥ (8/11) √k for all k ≥ 7, d ≥ 2
  have hr_ge_811 : (8 / 11 : ℝ) * Real.sqrt k ≤ (r : ℝ) := by
    have hΔ_ge : (1 / 4 : ℝ) ≤ Δ := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      dsimp [Δ]; linarith
    by_cases h4 : 4 ≤ Real.sqrt k
    · linarith only [h4, hr_gt, hΔ_ge]
    · by_cases h3 : 3 ≤ Real.sqrt k
      · have hr3 : (3 : ℝ) ≤ (r : ℝ) := by
          have : 3 ≤ r := Nat.le_floor (by norm_num; linarith only [h3, hΔ_ge])
          exact_mod_cast this
        linarith only [h4, hr3]
      · by_cases h275 : (11 / 4 : ℝ) ≤ Real.sqrt k
        · have hr3 : (3 : ℝ) ≤ (r : ℝ) := by
            have : 3 ≤ r := Nat.le_floor (by norm_num; linarith only [h275, hΔ_ge])
            exact_mod_cast this
          linarith only [h3, hr3]
        · have hr2R : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
          linarith only [h275, hr2R]
  have herr1 : ((d : ℝ) - 1) / (r : ℝ) < 11 / 10 := by
    rw [div_lt_iff₀ hr_pos]
    have hd1 : (d : ℝ) - 1 < (4 / 5 : ℝ) * Real.sqrt k := by linarith only [hds]
    linarith only [hd1, hr_ge_811]
  have herr2 : ((d : ℝ) - 1) ^ 2 / (2 * (k : ℝ)) < 8 / 25 := by
    rw [div_lt_iff₀ (show (0 : ℝ) < 2 * (k : ℝ) by linarith only [hk_pos])]
    have hd1 : (d : ℝ) - 1 < (4 / 5 : ℝ) * Real.sqrt k := by linarith only [hds]
    have hd1_nn : 0 ≤ (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      linarith only [this]
    have hsq : ((d : ℝ) - 1) ^ 2 < ((4 / 5 : ℝ) * Real.sqrt k) ^ 2 :=
      pow_lt_pow_left₀ hd1 hd1_nn (by norm_num)
    nlinarith only [hsq, hsk]
  have hkd_final : Real.sqrt k + Δ - 3 / 2 ≤ (k : ℝ) * (d : ℝ) / ((G.nhbd A).card : ℝ) := by
    rw [hexpand] at hkd_div
    have hΔ_eq : ((d : ℝ) - 1) / 2 = 2 * Δ := by dsimp [Δ]; ring
    linarith only [hkd_div, hkr, herr1, herr2, hΔ_eq]
  have hr_final : Real.sqrt k + Δ - 3 / 2 ≤ (r : ℝ) := by linarith only [hr_gt]
  exact (le_min hr_final hkd_final).trans hcert

/-! ### Bound C: High-Degree Regime -/

/-- On `[0, 1/10]`, `1 - y ≥ exp(-1.06 y)`. -/
private lemma one_sub_ge_exp_neg {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 10) :
    Real.exp (-(53 / 50 : ℝ) * y) ≤ 1 - y := by
  have hpos : 0 < Real.exp ((53 / 50 : ℝ) * y) := Real.exp_pos _
  have hsum := Real.sum_le_exp_of_nonneg (x := (53 / 50 : ℝ) * y) (by positivity) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, pow_zero, pow_one, div_one, Nat.cast_one] at hsum
  norm_num at hsum
  have hmul : 1 ≤ Real.exp ((53 / 50 : ℝ) * y) * (1 - y) := by
    have hpoly : 1 ≤ (1 + (53 / 50 : ℝ) * y + ((53 / 50 : ℝ) * y) ^ 2 / 2) * (1 - y) := by
      nlinarith [sq_nonneg y]
    exact hpoly.trans (mul_le_mul_of_nonneg_right hsum (by linarith))
  have hinv : Real.exp (-(53 / 50 : ℝ) * y) = (Real.exp ((53 / 50 : ℝ) * y))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hinv]
  have h := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpos.le)
  rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, mul_one] at h
  exact h

/-- For `0 < a ≤ b`, `(1 - exp(-b)) / b ≤ (1 - exp(-a)) / a`. -/
private lemma one_sub_exp_div_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (1 - Real.exp (-b)) / b ≤ (1 - Real.exp (-a)) / a := by
  have hmono : MonotoneOn (fun u : ℝ => -((1 - Real.exp (-u)) / u)) (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · intro u hu
      exact ((((continuousAt_const.sub (Real.continuous_exp.continuousAt.comp
        continuousAt_neg)).div continuousAt_id (ne_of_gt hu)).neg).continuousWithinAt)
    · intro u hu
      have hu' : 0 < u := by simpa [interior_Ioi] using hu
      have hd1 : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) (Real.exp (-u)) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub
          ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u))
      exact ((HasDerivAt.div hd1 (hasDerivAt_id u) (ne_of_gt hu')).neg).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu' : 0 < u := by simpa [interior_Ioi] using hu
      have hd1 : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) (Real.exp (-u)) u := by
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_sub
          ((Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u))
      have hd : HasDerivAt (fun t : ℝ => -((1 - Real.exp (-t)) / t))
          (-((Real.exp (-u) * u - (1 - Real.exp (-u)) * 1) / u ^ 2)) u :=
        (HasDerivAt.div hd1 (hasDerivAt_id u) (ne_of_gt hu')).neg
      rw [hd.deriv]
      have hnum : Real.exp (-u) * u - (1 - Real.exp (-u)) * 1 ≤ 0 := by
        have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-u)).le
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
        linarith
      have hdiv : (Real.exp (-u) * u - (1 - Real.exp (-u)) * 1) / u ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg u)
      linarith
  have := hmono ha (lt_of_lt_of_le ha hab) hab
  linarith

/-- **Theorem 4, Bound C**: For every `k ≥ 121`, `(4/5) √k < d ≤ k`, and simple `d`-regular
    bipartite graph `G`, `L(P_G) ≥ max((11/10) √k - 1, d)`. -/
theorem barrier_bound_C (hk121 : 121 ≤ k) (hds : (4 / 5 : ℝ) * Real.sqrt k < (d : ℝ))
    (hdk : d ≤ k) :
    max ((11 / 10 : ℝ) * Real.sqrt k - 1) (d : ℝ) ≤
      scaledOverlap (G.edgeDist (by omega) (by
        have hs : (11 : ℝ) ≤ Real.sqrt k := by
          have : Real.sqrt 121 ≤ Real.sqrt k := Real.sqrt_le_sqrt (by exact_mod_cast hk121)
          have h121 : Real.sqrt 121 = 11 := by
            rw [show (121 : ℝ) = 11 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          linarith
        have : (0 : ℝ) < (d : ℝ) := by linarith
        exact Nat.cast_pos.mp this)) := by
  have hk : 0 < k := by omega
  have hs11 : (11 : ℝ) ≤ Real.sqrt k := by
    have h1 : Real.sqrt 121 ≤ Real.sqrt k := Real.sqrt_le_sqrt (by exact_mod_cast hk121)
    have h2 : Real.sqrt 121 = 11 := by
      rw [show (121 : ℝ) = 11 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hd : 0 < d := by
    have : (0 : ℝ) < (d : ℝ) := by linarith
    exact Nat.cast_pos.mp this
  have hge_d : (d : ℝ) ≤ scaledOverlap (G.edgeDist hk hd) := G.overlap_ge_deg hk hd hdk
  refine max_le ?_ hge_d
  by_cases hd_big : (5 / 4 : ℝ) * Real.sqrt k ≤ (d : ℝ)
  · linarith
  · push Not at hd_big
    let r : ℕ := ⌊(11 / 10 : ℝ) * Real.sqrt k⌋₊
    have hr_le : (r : ℝ) ≤ (11 / 10 : ℝ) * Real.sqrt k := Nat.floor_le (by linarith)
    have hr_gt : (11 / 10 : ℝ) * Real.sqrt k - 1 < (r : ℝ) := by
      have := Nat.lt_floor_add_one ((11 / 10 : ℝ) * Real.sqrt k)
      linarith
    have hr1 : 1 ≤ r := Nat.le_floor (by linarith)
    have hsk : (Real.sqrt k) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
    have hrd : r + d ≤ k := by
      have h1 : (r : ℝ) + (d : ℝ) < (47 / 20 : ℝ) * Real.sqrt k := by linarith
      have h2 : (47 / 20 : ℝ) * Real.sqrt k ≤ (k : ℝ) := by nlinarith [hsk]
      have : (r + d : ℕ) < k := by exact_mod_cast (show (r : ℝ) + (d : ℝ) < (k : ℝ) by linarith)
      omega
    obtain ⟨A, hAcard, hNle⟩ := G.exists_subset_nhbd_le hk hd r hr1 hrd
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hcert := G.overlap_cert hk hd A hAne
    rw [hAcard] at hcert
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    have hN_pos : (0 : ℝ) < ((G.nhbd A).card : ℝ) := by
      obtain ⟨i, hi⟩ := hAne
      have h0 : 0 < (G.rowNhbd i).card := by rw [G.card_rowNhbd]; exact hd
      obtain ⟨j, hj⟩ := Finset.card_pos.mp h0
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr
        ⟨j, (G.mem_nhbd_iff A j).mpr ⟨i, hi, (Finset.mem_filter.mp hj).2⟩⟩)
    -- Bound (1 - r/k)^d via monotonicity in d and 1 - y ≥ exp(-1.06 y)
    let y : ℝ := (r : ℝ) / (k : ℝ)
    have hy0 : 0 < y := by positivity
    have hy_le : y ≤ 1 / 10 := by
      dsimp [y]
      rw [div_le_iff₀ hk_pos]
      nlinarith [hsk]
    have h1y_pos : 0 < 1 - y := by linarith
    have h1y_lt1 : 1 - y < 1 := by linarith
    let c : ℝ := -Real.log (1 - y)
    have hc_pos : 0 < c := by
      dsimp [c]; linarith [Real.log_neg h1y_pos h1y_lt1]
    have hpow_eq : (1 - y) ^ d = Real.exp (-((d : ℝ) * c)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos h1y_pos]
      congr 1; dsimp [c]; ring
    have hanti := one_sub_exp_div_antitone (a := (4 / 5 : ℝ) * Real.sqrt k * c)
      (b := (d : ℝ) * c) (by positivity) (mul_le_mul_of_nonneg_right hds.le hc_pos.le)
    have h1y_exp : Real.exp (-(53 / 50 : ℝ) * y) ≤ 1 - y := one_sub_ge_exp_neg hy0.le hy_le
    have hc_le : c ≤ (53 / 50 : ℝ) * y := by
      have hlog := Real.log_le_log (Real.exp_pos _) h1y_exp
      rw [Real.log_exp] at hlog
      dsimp [c]; linarith
    have hu_le : (4 / 5 : ℝ) * Real.sqrt k * c ≤ 9328 / 10000 := by
      have h1 : (4 / 5 : ℝ) * Real.sqrt k * c ≤ (4 / 5 : ℝ) * Real.sqrt k * ((53 / 50 : ℝ) * y) :=
        mul_le_mul_of_nonneg_left hc_le (by positivity)
      have h2 : (4 / 5 : ℝ) * Real.sqrt k * ((53 / 50 : ℝ) * y) ≤
          (4 / 5 : ℝ) * (53 / 50 : ℝ) * (11 / 10 : ℝ) := by
        dsimp [y]
        have : (4 / 5 : ℝ) * Real.sqrt k * ((53 / 50 : ℝ) * ((r : ℝ) / (k : ℝ))) =
            (4 / 5 : ℝ) * (53 / 50 : ℝ) * ((r : ℝ) / Real.sqrt k) := by
          have hsq : Real.sqrt k * Real.sqrt k = (k : ℝ) := by rw [← sq]; exact hsk
          field_simp [hk_pos.ne', (show Real.sqrt k ≠ 0 by linarith)]
          nlinarith [hsq]
        rw [this]
        have hr_div : (r : ℝ) / Real.sqrt k ≤ 11 / 10 :=
          (div_le_iff₀ (by linarith)).mpr hr_le
        nlinarith
      linarith
    -- exp(-0.9328) > 0.393 via exp(0.9328) < 1 / 0.393 (using exp_bound)
    have hexp_gt : (393 / 1000 : ℝ) < Real.exp (-(9328 / 10000 : ℝ)) := by
      have hpos_e : 0 < Real.exp (9328 / 10000 : ℝ) := Real.exp_pos _
      -- Use Real.exp_bound with n = 5 for |x| ≤ 1: |exp x - ∑_{k<5} x^k/k!| ≤ |x|^5 * 6 / (5! * 5)
      have hbd := Real.exp_bound (x := (9328 / 10000 : ℝ)) (by norm_num) (n := 5) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial] at hbd
      have hlt : Real.exp (9328 / 10000 : ℝ) < 1000 / 393 := by
        have h1 := (abs_le.mp hbd).2
        norm_num at h1
        linarith
      rw [Real.exp_neg, inv_eq_one_div, lt_div_iff₀ hpos_e]
      linarith
    have hexp_u : (393 / 1000 : ℝ) < Real.exp (-((4 / 5 : ℝ) * Real.sqrt k * c)) :=
      lt_of_lt_of_le hexp_gt (Real.exp_le_exp.mpr (by linarith))
    have hdenom_pos : 0 < 1 - (1 - y) ^ d := by
      have : (1 - y) ^ d < 1 := pow_lt_one₀ h1y_pos.le h1y_lt1 hd.ne'
      linarith
    have hfrac_d : (4 / 5 : ℝ) * Real.sqrt k / (1 - 393 / 1000) <
        (d : ℝ) / (1 - (1 - y) ^ d) := by
      rw [hpow_eq]
      have h1 : (1 - Real.exp (-((d : ℝ) * c))) / (d : ℝ) ≤
          (1 - Real.exp (-((4 / 5 : ℝ) * Real.sqrt k * c))) / ((4 / 5 : ℝ) * Real.sqrt k) := by
        have hmul_c := mul_le_mul_of_nonneg_right hanti hc_pos.le
        have hL : (1 - Real.exp (-((d : ℝ) * c))) / ((d : ℝ) * c) * c =
            (1 - Real.exp (-((d : ℝ) * c))) / (d : ℝ) := by field_simp [hc_pos.ne']
        have hR : (1 - Real.exp (-((4 / 5 : ℝ) * Real.sqrt k * c))) /
            ((4 / 5 : ℝ) * Real.sqrt k * c) * c =
            (1 - Real.exp (-((4 / 5 : ℝ) * Real.sqrt k * c))) / ((4 / 5 : ℝ) * Real.sqrt k) := by
          field_simp [hc_pos.ne']
        linarith
      have h2 : (1 - Real.exp (-((4 / 5 : ℝ) * Real.sqrt k * c))) / ((4 / 5 : ℝ) * Real.sqrt k) <
          (1 - 393 / 1000) / ((4 / 5 : ℝ) * Real.sqrt k) :=
        div_lt_div_of_pos_right (by linarith) (by positivity)
      have h3 : (1 - Real.exp (-((d : ℝ) * c))) / (d : ℝ) <
          (1 - 393 / 1000) / ((4 / 5 : ℝ) * Real.sqrt k) := lt_of_le_of_lt h1 h2
      have hposL : 0 < (1 - Real.exp (-((d : ℝ) * c))) / (d : ℝ) := by
        rw [← hpow_eq]; exact div_pos hdenom_pos hd_pos
      rw [div_lt_div_iff₀ hd_pos (by positivity)] at h3
      rw [div_lt_div_iff₀ (by norm_num) (by rwa [← hpow_eq])]
      nlinarith
    have hkd1_pos : (0 : ℝ) < (k : ℝ) - (d : ℝ) + 1 := by
      have : (d : ℝ) ≤ (k : ℝ) := by exact_mod_cast hdk
      linarith
    have hkd_div : (r : ℝ) ≤ (k : ℝ) * (d : ℝ) / ((G.nhbd A).card : ℝ) := by
      have h1 : ((k : ℝ) - (d : ℝ) + 1) / (k : ℝ) * ((d : ℝ) / (1 - (1 - y) ^ d)) ≤
          (k : ℝ) * (d : ℝ) / ((G.nhbd A).card : ℝ) := by
        rw [le_div_iff₀ hN_pos]
        calc ((k : ℝ) - (d : ℝ) + 1) / (k : ℝ) * ((d : ℝ) / (1 - (1 - y) ^ d)) *
              ((G.nhbd A).card : ℝ)
            ≤ ((k : ℝ) - (d : ℝ) + 1) / (k : ℝ) * ((d : ℝ) / (1 - (1 - y) ^ d)) *
                (((k : ℝ) ^ 2 / ((k : ℝ) - (d : ℝ) + 1)) * (1 - (1 - y) ^ d)) :=
              mul_le_mul_of_nonneg_left hNle (by positivity)
          _ = (k : ℝ) * (d : ℝ) := by
              field_simp [hk_pos.ne', hkd1_pos.ne', hdenom_pos.ne']
      have h2 : (1 - 5 / 44 : ℝ) ≤ ((k : ℝ) - (d : ℝ) + 1) / (k : ℝ) := by
        rw [le_div_iff₀ hk_pos]
        have h544 : (5 / 4 : ℝ) * Real.sqrt k ≤ (5 / 44 : ℝ) * (k : ℝ) := by
          nlinarith only [hs11, hsk]
        linarith only [hd_big, h544]
      have h3 : (r : ℝ) < ((k : ℝ) - (d : ℝ) + 1) / (k : ℝ) * ((d : ℝ) / (1 - (1 - y) ^ d)) := by
        have h4 : (1 - 5 / 44 : ℝ) * ((4 / 5 : ℝ) * Real.sqrt k / (1 - 393 / 1000)) <
            ((k : ℝ) - (d : ℝ) + 1) / (k : ℝ) * ((d : ℝ) / (1 - (1 - y) ^ d)) :=
          mul_lt_mul' h2 hfrac_d (by positivity) (div_pos hkd1_pos hk_pos)
        have h5 : (11 / 10 : ℝ) * Real.sqrt k ≤
            (1 - 5 / 44 : ℝ) * ((4 / 5 : ℝ) * Real.sqrt k / (1 - 393 / 1000)) := by
          have hc : (11 / 10 : ℝ) ≤ (1 - 5 / 44 : ℝ) * ((4 / 5 : ℝ) / (1 - 393 / 1000)) := by
            norm_num
          have hrew : (1 - 5 / 44 : ℝ) * ((4 / 5 : ℝ) * Real.sqrt k / (1 - 393 / 1000)) =
              ((1 - 5 / 44 : ℝ) * ((4 / 5 : ℝ) / (1 - 393 / 1000))) * Real.sqrt k := by ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_right hc (by linarith only [hs11])
        linarith only [hr_le, h4, h5]
      linarith only [h1, h3]
    have hr_le_L : (r : ℝ) ≤ scaledOverlap (G.edgeDist hk hd) :=
      (le_min le_rfl hkd_div).trans hcert
    linarith

/-- **Corollary 1 (Universal Minimax `k^{1/4}` Barrier)**:
    For every `k ≥ 121`, `2 ≤ d ≤ k`, and every simple `d`-regular bipartite graph `G`,
    `L(P_G) ≥ √k + (1/4) √(√k) - 2`. -/
theorem minimax_barrier_corollary (hk121 : 121 ≤ k) (hd2 : 2 ≤ d) (hdk : d ≤ k) :
    Real.sqrt k + Real.sqrt (Real.sqrt k) / 4 - 2 ≤
      scaledOverlap (G.edgeDist (by omega) (by omega)) := by
  have hk6 : 6 ≤ k := by omega
  by_cases h1 : (d : ℝ) ≤ Real.sqrt (Real.sqrt k)
  · have hA := G.barrier_bound_A hk6 hd2 hdk
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hss_pos : 0 < Real.sqrt (Real.sqrt k) :=
      Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))
    have hsq : Real.sqrt (Real.sqrt k) ^ 2 = Real.sqrt k := Real.sq_sqrt (Real.sqrt_nonneg k)
    have hdiv : Real.sqrt (Real.sqrt k) / 4 ≤ Real.sqrt k / (4 * (d : ℝ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith
  · push Not at h1
    by_cases h2 : (d : ℝ) ≤ (4 / 5 : ℝ) * Real.sqrt k
    · have hB := G.barrier_bound_B hk6 hd2 h2
      linarith
    · push Not at h2
      have hC := G.barrier_bound_C hk121 h2 hdk
      have hC1 : (11 / 10 : ℝ) * Real.sqrt k - 1 ≤
          scaledOverlap (G.edgeDist (by omega) (by omega)) :=
        (le_max_left _ _).trans hC
      have hsq : Real.sqrt (Real.sqrt k) ^ 2 = Real.sqrt k := Real.sq_sqrt (Real.sqrt_nonneg k)
      have hquad : 0 ≤ (1 / 10 : ℝ) * (Real.sqrt (Real.sqrt k) - 5 / 4) ^ 2 + 27 / 32 := by
        positivity
      nlinarith

end SimpleRegularBipartite

end InfoTheory.PaperProofs.LdpIndependenceInteractivity
