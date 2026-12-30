import InfoTheory.PaperProofs.ShannonCapacityRandomGraphsSupport.Model
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Janson bound for arrays of words and simultaneous exclusion

`IndepArray G U` says that the rows of `U` are pairwise nonadjacent in the strong power.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityRandomGraphs

open InfoTheory InfoTheory.Known

/-- Unordered pairs of distinct row indices, listed increasingly. -/
def rowPairs (m : ℕ) : Finset (Fin m × Fin m) := Finset.univ.filter fun a => a.1 < a.2

lemma card_rowPairs (m : ℕ) : ((rowPairs m).card : ℝ) = m * (m - 1) / 2 := by
  have h1 : (Finset.univ : Finset (Fin m)).offDiag.card = 2 * (rowPairs m).card := by
    have hsplit : (Finset.univ : Finset (Fin m)).offDiag =
        rowPairs m ∪ (Finset.univ.filter fun a : Fin m × Fin m => a.2 < a.1) := by
      ext a
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, rowPairs, Finset.mem_union,
        Finset.mem_filter]
      exact ne_iff_lt_or_gt
    have hdis : Disjoint (rowPairs m) (Finset.univ.filter fun a : Fin m × Fin m => a.2 < a.1) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      simp only [rowPairs, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact lt_asymm ha hb
    have hswap : (Finset.univ.filter fun a : Fin m × Fin m => a.2 < a.1).card =
        (rowPairs m).card := by
      refine Finset.card_bij' (fun a _ => a.swap) (fun a _ => a.swap) ?_ ?_ ?_ ?_ <;>
        simp [rowPairs]
    rw [hsplit, Finset.card_union_of_disjoint hdis, hswap]; ring
  rw [Finset.offDiag_card] at h1
  simp only [Finset.card_univ, Fintype.card_fin] at h1
  have h2 : m ≤ m * m := Nat.le_mul_self m
  have h3 : ((m * m - m : ℕ) : ℝ) = 2 * ((rowPairs m).card : ℝ) := by exact_mod_cast h1
  rw [Nat.cast_sub h2] at h3
  push_cast at h3
  linarith

lemma card_rowPairs_choose (m : ℕ) : (rowPairs m).card = m.choose 2 := by
  have h := card_rowPairs m
  have h2 := Nat.cast_choose_two ℝ m
  exact_mod_cast h.trans h2.symm

section array
variable {n k m : ℕ}

/-- The rows of `U` are pairwise nonadjacent in the strong power of `G`. -/
def IndepArray (G : SimpleGraph (Fin n)) (U : Fin m → Fin k → Fin n) : Prop :=
  ∀ i j, i ≠ j → ¬ (strongPower G k).Adj (U i) (U j)

/-- Number of vertex pairs queried by both row pairs `a` and `b`. -/
def overlap (U : Fin m → Fin k → Fin n) (a b : Fin m × Fin m) : ℕ :=
  (query (U a.1) (U a.2) ∩ query (U b.1) (U b.2)).card

/-- `μ = C(m,2) p^k`. -/
noncomputable def muJ (p : ℝ) (k m : ℕ) : ℝ := (m.choose 2 : ℝ) * p ^ k

/-- `Δ`: sum of `p^(2k-h)` over ordered pairs of distinct row pairs with overlap `h > 0`. -/
noncomputable def deltaJ (p : ℝ) (U : Fin m → Fin k → Fin n) : ℝ :=
  ∑ a ∈ rowPairs m, ∑ b ∈ rowPairs m,
    ind (a ≠ b ∧ 0 < overlap U a b) * p ^ (2 * k - overlap U a b)

lemma overlap_le (U : Fin m → Fin k → Fin n) (a b : Fin m × Fin m) : overlap U a b ≤ k :=
  (Finset.card_le_card Finset.inter_subset_left).trans (card_query_le _ _)

lemma deltaJ_nonneg {p : ℝ} (h0 : 0 ≤ p) (U : Fin m → Fin k → Fin n) : 0 ≤ deltaJ p U :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (ind_nonneg _) (pow_nonneg h0 _)

/-- **Lemma 1(1).** Janson bound for a fixed array of distinct words. -/
theorem janson_array (p : unitInterval) (U : Fin m → Fin k → Fin n) (hU : Function.Injective U) :
    GP (Fin n) p (fun G => IndepArray G U) ≤
      Real.exp (-muJ p k m + deltaJ p U / 2) := by
  set c : Fin m × Fin m → ℝ := fun a => (p : ℝ) ^ (k - (query (U a.1) (U a.2)).card) with hc
  have hp0 : (0 : ℝ) ≤ p := p.2.1
  have hp1 : (p : ℝ) ≤ 1 := p.2.2
  have hJ := thinned_janson hp0 hp1 (pairs (Fin n)) (rowPairs m)
    (fun a => query (U a.1) (U a.2)) c (fun a _ => query_subset_pairs _ _)
    (fun a _ => pow_nonneg hp0 _) (fun a _ => pow_le_one₀ hp0 hp1)
  rw [GP_eq]
  refine le_trans ?_ (hJ.trans (le_of_eq ?_))
  · refine Ex_mono hp0 hp1 fun X _ => ?_
    by_cases hI : IndepArray (graphOf X) U
    · rw [ind_true hI]
      refine le_of_eq (Finset.prod_eq_one fun a ha => ?_).symm
      have hne : a.1 ≠ a.2 := by
        simp only [rowPairs, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact ha.ne
      have := hI a.1 a.2 hne
      rw [strongPower_graphOf_adj (hU.ne hne)] at this
      rw [ind_false this]; ring
    · rw [ind_false hI]
      refine Finset.prod_nonneg fun a _ => ?_
      have h1 : c a ≤ 1 := pow_le_one₀ hp0 hp1
      have h2 : 0 ≤ c a := pow_nonneg hp0 _
      nlinarith [ind_nonneg (query (U a.1) (U a.2) ⊆ X), ind_le_one (query (U a.1) (U a.2) ⊆ X)]
  · congr 2
    · rw [Finset.sum_congr rfl fun a _ => show c a * (p : ℝ) ^ (query (U a.1) (U a.2)).card =
          (p : ℝ) ^ k by rw [hc, ← pow_add, Nat.sub_add_cancel (card_query_le _ _)]]
      rw [Finset.sum_const, nsmul_eq_mul, card_rowPairs_choose, muJ]
    · congr 1
      unfold corr deltaJ
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      congr 1
      · refine ind_congr (and_congr_right' ?_)
        rw [Finset.not_disjoint_iff_nonempty_inter, overlap, Finset.card_pos]
      · rw [hc, ← pow_add, ← pow_add]
        congr 1
        have h1 := card_query_le (U a.1) (U a.2)
        have h2 := card_query_le (U b.1) (U b.2)
        have h3 := Finset.card_union_add_card_inter (query (U a.1) (U a.2))
          (query (U b.1) (U b.2))
        unfold overlap
        dsimp only
        omega

end array

/-- The number of sampled rows, `1 + ⌈16 k L q^k⌉`. -/
noncomputable def mRows (p : ℝ) (n k : ℕ) : ℕ := 1 + ⌈16 * k * lg n * p⁻¹ ^ k⌉₊

/-- The exclusion event: no low-overlap array of `mRows` distinct words is independent,
simultaneously for all blocklengths. -/
def ExclEvent (p : ℝ) (n : ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ U : Fin (mRows p n k) → Fin k → Fin n, Function.Injective U →
    deltaJ p U ≤ muJ p k (mRows p n k) → ¬ IndepArray G U

lemma sum_pow_le_geom {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (K : Finset ℕ) (hK : ∀ k ∈ K, 1 ≤ k) :
    ∑ k ∈ K, r ^ k ≤ (1 - r)⁻¹ - 1 := by
  have h := (summable_geometric_of_lt_one h0 h1).sum_le_tsum (insert 0 K)
    (fun k _ => pow_nonneg h0 k)
  rw [tsum_geometric_of_lt_one h0 h1, Finset.sum_insert fun h => by simpa using hK 0 h] at h
  simp at h; linarith

/-- **Lemma 1(2).** The exclusion event holds with high probability. -/
theorem excl_whp (p : unitInterval) (hp0 : (0 : ℝ) < p) : Whp p (fun n G => ExclEvent p n G) := by
  have hr : Filter.Tendsto (fun n : ℕ => Real.exp (-lg n)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_lg
  refine whp_of_le (fun n => (1 - Real.exp (-lg n))⁻¹ - 1) ?_ ?_
  · have := ((hr.const_sub 1).inv₀ (by norm_num)).sub_const 1
    simpa using this
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  classical
  have hL := one_le_lg hn
  set m := mRows p n with hm
  set Bad : ℕ → SimpleGraph (Fin n) → Prop := fun k G => 1 ≤ k ∧
    ∃ U : Fin (m k) → Fin k → Fin n, (Function.Injective U ∧
      deltaJ (p : ℝ) U ≤ muJ p k (m k)) ∧ IndepArray G U with hBad
  have hbad : ∀ G, ¬ ExclEvent p n G → ∃ k, Bad k G := by
    intro G hG
    unfold ExclEvent at hG
    push Not at hG
    obtain ⟨k, hk, U, hU, hd, hI⟩ := hG
    exact ⟨k, hk, U, ⟨hU, hd⟩, hI⟩
  let κ : SimpleGraph (Fin n) → ℕ := fun G => if h : ∃ k, Bad k G then h.choose else 1
  have hκ : ∀ G, 1 ≤ κ G := fun G => by
    by_cases h : ∃ k, Bad k G
    · simp only [κ, dite_eq_left h]; exact h.choose_spec.1
    · simp only [κ, dite_eq_right h]; exact le_rfl
  set K : Finset ℕ := Finset.univ.image κ with hKdef
  have hK1 : ∀ k ∈ K, 1 ≤ k := by
    intro k hk
    obtain ⟨G, -, rfl⟩ := Finset.mem_image.1 hk
    exact hκ G
  have hterm : ∀ k ∈ K, GP (Fin n) p (Bad k) ≤ Real.exp (-lg n) ^ k := by
    intro k hk
    have hk1 := hK1 k hk
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    set T := (Finset.univ : Finset (Fin (m k) → Fin k → Fin n)).filter fun U =>
      Function.Injective U ∧ deltaJ (p : ℝ) U ≤ muJ p k (m k)
    have hmR : 16 * k * lg n * (p : ℝ)⁻¹ ^ k ≤ (m k : ℝ) - 1 := by
      have := Nat.le_ceil (16 * (k : ℝ) * lg n * (p : ℝ)⁻¹ ^ k)
      simp only [hm, mRows]; push_cast; linarith
    have hm1 : (1 : ℝ) ≤ m k := by
      have : 1 ≤ m k := by simp [hm, mRows]
      exact_mod_cast this
    have hexp : ∀ U ∈ T, GP (Fin n) p (fun G => IndepArray G U) ≤
        Real.exp (-(4 * m k * k * lg n)) := by
      intro U hU
      obtain ⟨hinj, hd⟩ := (Finset.mem_filter.1 hU).2
      refine (janson_array p U hinj).trans (Real.exp_le_exp.2 ?_)
      have hmu : 8 * m k * k * lg n ≤ muJ p k (m k) := by
        unfold muJ
        rw [Nat.cast_choose_two]
        have hpk : (p : ℝ)⁻¹ ^ k * (p : ℝ) ^ k = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ hp0.ne', one_pow]
        have hpk0 : 0 < (p : ℝ) ^ k := pow_pos hp0 k
        calc 8 * (m k : ℝ) * k * lg n
            = m k * (16 * k * lg n * (p : ℝ)⁻¹ ^ k) / 2 * (p : ℝ) ^ k := by
              rw [show m k * (16 * (k : ℝ) * lg n * (p : ℝ)⁻¹ ^ k) / 2 * (p : ℝ) ^ k =
                8 * (m k : ℝ) * k * lg n * ((p : ℝ)⁻¹ ^ k * (p : ℝ) ^ k) by ring, hpk, mul_one]
          _ ≤ _ := by gcongr
      linarith
    have hcount : (T.card : ℝ) ≤ Real.exp (Real.log 2 * lg n * k * m k) := by
      have h1 : T.card ≤ (n ^ k) ^ m k := by
        refine (Finset.card_le_univ _).trans (le_of_eq ?_)
        simp
      have h2 : Real.exp (Real.log 2 * lg n * k * m k) = ((n : ℝ) ^ k) ^ m k := by
        rw [← exp_lg (by omega : 0 < n), ← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1; ring
      rw [h2]; exact_mod_cast h1
    have hle : GP (Fin n) p (Bad k) ≤ ∑ U ∈ T, GP (Fin n) p (fun G => IndepArray G U) := by
      refine le_trans (GP_mono p fun G hG => ?_) (GP_exists_le p T fun U G => IndepArray G U)
      obtain ⟨-, U, hU, hI⟩ := hG
      exact ⟨U, Finset.mem_filter.2 ⟨Finset.mem_univ _, hU⟩, hI⟩
    refine hle.trans ((Finset.sum_le_sum hexp).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← Real.exp_nat_mul]
    refine (mul_le_mul_of_nonneg_right hcount (Real.exp_nonneg _)).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hpos : 0 ≤ lg n * k * m k := by positivity
    have h3 : (k : ℝ) * lg n * 1 ≤ k * lg n * m k := by gcongr
    nlinarith
  calc GP (Fin n) p (fun G => ¬ ExclEvent p n G)
      ≤ GP (Fin n) p (fun G => ∃ k ∈ K, Bad k G) := by
        refine GP_mono p fun G hG => ?_
        have h := hbad G hG
        refine ⟨κ G, Finset.mem_image_of_mem κ (Finset.mem_univ G), ?_⟩
        simp only [κ, dite_eq_left h]; exact h.choose_spec
    _ ≤ ∑ k ∈ K, GP (Fin n) p (Bad k) := GP_exists_le p K Bad
    _ ≤ ∑ k ∈ K, Real.exp (-lg n) ^ k := Finset.sum_le_sum hterm
    _ ≤ _ := sum_pow_le_geom (Real.exp_nonneg _)
        (by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)) K hK1

end InfoTheory.PaperProofs.ShannonCapacityRandomGraphs
