import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.Criterion
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.FormulaInstance
import Mathlib.Analysis.Convex.Birkhoff

/-! An explicit divergence-to-recovery bound on graphs, for every law of the labels. The pair
statistic of two arbitrary labelings is at most a constant times the excess overlap, by
Birkhoff's theorem; no balance of the classes is needed. -/

open Finset BigOperators

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {n q : ℕ}

/-- A doubly centred matrix is controlled by its largest permutation sum. -/
theorem sum_sq_le_of_perm_sum_le (hq : 0 < q) {A : Fin q → Fin q → ℝ}
    (hr : ∀ i, ∑ j, A i j = 0) (hc : ∀ j, ∑ i, A i j = 0) {κ m : ℝ} (hκ : 0 < κ)
    (hlow : ∀ i j, -κ ≤ A i j) (hm : ∀ π : Equiv.Perm (Fin q), ∑ i, A i (π i) ≤ m) :
    ∑ i, ∑ j, A i j ^ 2 ≤ q * κ * m := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  let B : Matrix (Fin q) (Fin q) ℝ := fun i j => (κ + A i j) / (q * κ)
  have hB : B ∈ doublyStochastic ℝ (Fin q) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j => div_nonneg (by linarith [hlow i j]) (by positivity), fun i => ?_,
      fun j => ?_⟩
    · simp only [B]
      rw [← Finset.sum_div, Finset.sum_add_distrib, hr]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_zero]
      exact div_self (by positivity)
    · simp only [B]
      rw [← Finset.sum_div, Finset.sum_add_distrib, hc]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_zero]
      exact div_self (by positivity)
  obtain ⟨w, hw0, hw1, hwB⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hB
  have h1 : ∑ i, ∑ j, B i j * A i j = ∑ π, w π * ∑ i, A i (π i) := by
    have hBij (i j : Fin q) : B i j = ∑ π : Equiv.Perm (Fin q), w π * if π i = j then 1 else 0 := by
      rw [← hwB, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun π _ => ?_
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]
    simp only [hBij, Finset.sum_mul, Finset.mul_sum]
    have h2 (i : Fin q) : ∑ j, ∑ π : Equiv.Perm (Fin q), (w π * if π i = j then 1 else 0) * A i j =
        ∑ π : Equiv.Perm (Fin q), w π * A i (π i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [Finset.sum_eq_single_of_mem (π i) (mem_univ _)]
      · simp
      · intro j _ hj; rw [if_neg (Ne.symm hj)]; ring
    simp only [h2]
    rw [Finset.sum_comm]
  have h3 : ∑ i, ∑ j, B i j * A i j = (∑ i, ∑ j, A i j ^ 2) / (q * κ) := by
    have h4 (i j : Fin q) : B i j * A i j = A i j ^ 2 / (q * κ) + A i j * (κ / (q * κ)) := by
      simp only [B]; ring
    simp only [h4, Finset.sum_add_distrib, ← Finset.sum_mul, hr, ← Finset.sum_div]
    simp
  have h5 : ∑ π, w π * ∑ i, A i (π i) ≤ m := by
    calc _ ≤ ∑ π, w π * m := Finset.sum_le_sum fun π _ => mul_le_mul_of_nonneg_left (hm π) (hw0 π)
      _ = m := by rw [← Finset.sum_mul, hw1, one_mul]
  rw [← h1, h3, div_le_iff₀ (by positivity)] at h5
  linarith

theorem pairStat_two_eq (σ τ : Fin n → Fin q) :
    2 * pairStat 2 σ τ = (∑ i, ∑ j, (jointCount σ τ i j : ℝ) ^ 2) - n -
      (q : ℝ)⁻¹ * ((∑ i, (classSize σ i : ℝ) ^ 2) - n) -
        (q : ℝ)⁻¹ * ((∑ j, (classSize τ j : ℝ) ^ 2) - n) + (q : ℝ)⁻¹ ^ 2 * (n ^ 2 - n) := by
  have hp : monoFrac q 2 = (q : ℝ)⁻¹ := by simp [monoFrac]
  have hcard : ((slots n 2).card : ℝ) = n.choose 2 := by simp [slots, Finset.card_powersetCard]
  have hm (ρ : Fin n → Fin q) :
      2 * ∑ e ∈ slots n 2, (if Monochromatic ρ e then (1 : ℝ) else 0) =
        (∑ i, (classSize ρ i : ℝ) ^ 2) - n := by
    have h := mono_slots_card (d := 2) (by norm_num) ρ
    unfold monoCount at h
    rw [Finset.sum_boole, h]
    have h2 : ∑ i, (classSize ρ i : ℝ) = n := by exact_mod_cast sum_classSize ρ
    rw [← h2, ← Finset.sum_sub_distrib]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change 2 * (((classSize ρ i).choose 2 : ℕ) : ℝ) = _
    rw [Nat.cast_choose_two]; ring
  have hj : 2 * ∑ e ∈ slots n 2, (if Monochromatic σ e ∧ Monochromatic τ e then (1 : ℝ) else 0) =
      (∑ i, ∑ j, (jointCount σ τ i j : ℝ) ^ 2) - n := by
    rw [Finset.sum_boole, mono_pair_card (by norm_num) σ τ]
    have h2 : ∑ i, ∑ j, (jointCount σ τ i j : ℝ) = n := by
      have h3 : ∑ i, ∑ j, jointCount σ τ i j = n := by
        simp only [jointCount_row]; exact sum_classSize σ
      exact_mod_cast h3
    rw [← h2, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.cast_choose_two]; ring
  have hch : 2 * (n.choose 2 : ℝ) = n ^ 2 - n := by rw [Nat.cast_choose_two]; ring
  rw [← hj, ← hm σ, ← hm τ, ← hch, ← hcard]
  have hs : pairStat 2 σ τ = ∑ e ∈ slots n 2,
      ((if Monochromatic σ e ∧ Monochromatic τ e then (1 : ℝ) else 0) -
        (q : ℝ)⁻¹ * (if Monochromatic σ e then (1 : ℝ) else 0) -
        (q : ℝ)⁻¹ * (if Monochromatic τ e then (1 : ℝ) else 0) + (q : ℝ)⁻¹ ^ 2) := by
    unfold pairStat
    rw [hp]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases a : Monochromatic σ e <;> by_cases b : Monochromatic τ e <;> simp [a, b] <;> ring
  rw [hs, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Pair statistic and overlap on graphs.** The bound holds for all pairs of labelings. -/
theorem pairStat_two_le (hq : 0 < q) (hn : 0 < n) (σ τ : Fin n → Fin q) :
    pairStat 2 σ τ ≤ n ^ 2 * (1 - 1 / (2 * q)) * (overlap τ σ - 1 / q) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let r (i : Fin q) : ℝ := (classSize σ i : ℝ) / n
  let c (j : Fin q) : ℝ := (classSize τ j : ℝ) / n
  let M (i j : Fin q) : ℝ := (jointCount σ τ i j : ℝ) / n
  let A (i j : Fin q) : ℝ := M i j - r i / q - c j / q + 1 / q ^ 2
  have hrow (i) : ∑ j, M i j = r i := by
    simp only [M, r]; rw [← Finset.sum_div, ← jointCount_row σ τ i]; push_cast; rfl
  have hcol (j) : ∑ i, M i j = c j := by
    simp only [M, c]; rw [← Finset.sum_div, ← jointCount_col σ τ j]; push_cast; rfl
  have hr1 : ∑ i, r i = 1 := by
    simp only [r]; rw [← Finset.sum_div, ← Nat.cast_sum, sum_classSize, div_self hn'.ne']
  have hc1 : ∑ j, c j = 1 := by
    simp only [c]; rw [← Finset.sum_div, ← Nat.cast_sum, sum_classSize, div_self hn'.ne']
  have hle (ρ : Fin n → Fin q) (i) : (classSize ρ i : ℝ) / n ≤ 1 := by
    rw [div_le_one hn']
    unfold classSize
    exact_mod_cast (Finset.card_le_univ _).trans_eq (by simp)
  have hAr (i) : ∑ j, A i j = 0 := by
    simp only [A, Finset.sum_add_distrib, Finset.sum_sub_distrib, hrow, ← Finset.sum_div, hc1,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  have hAc (j) : ∑ i, A i j = 0 := by
    simp only [A, Finset.sum_add_distrib, Finset.sum_sub_distrib, hcol, ← Finset.sum_div, hr1,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  have hκ : (0 : ℝ) < 2 / q - 1 / q ^ 2 := by
    have : (2 : ℝ) / q - 1 / q ^ 2 = (2 * q - 1) / q ^ 2 := by field_simp
    rw [this]; exact div_pos (by linarith) (by positivity)
  have hlow (i j) : -(2 / (q : ℝ) - 1 / q ^ 2) ≤ A i j := by
    have h1 : 0 ≤ M i j := by positivity
    have h2 : r i / q ≤ 1 / q := div_le_div_of_nonneg_right (hle σ i) hq'.le
    have h3 : c j / q ≤ 1 / q := div_le_div_of_nonneg_right (hle τ j) hq'.le
    have h4 : (2 : ℝ) / q = 1 / q + 1 / q := by ring
    simp only [A]; rw [h4]; linarith
  have hperm (π : Equiv.Perm (Fin q)) : ∑ i, A i (π i) ≤ overlap τ σ - 1 / q := by
    have h1 : ∑ i, M i (π i) = (matchCount τ σ π : ℝ) / n := by
      simp only [M]; rw [← Finset.sum_div, ← jointCount_perm σ τ π]; push_cast; rfl
    have h2 : ∑ i, c (π i) = 1 := by rw [Equiv.sum_comp π c, hc1]
    simp only [A, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, h1, h2, hr1,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : (q : ℝ) * 1 / q ^ 2 = 1 / q := by field_simp
    first
      | rw [h3]
      | rw [← mul_div_assoc, h3]
    linarith [matchCount_le_overlap τ σ π]
  have hmain := sum_sq_le_of_perm_sum_le hq hAr hAc hκ hlow hperm
  have hsq : ∑ i, ∑ j, A i j ^ 2 = ∑ i, ∑ j, M i j ^ 2 - (q : ℝ)⁻¹ * ∑ i, r i ^ 2 -
      (q : ℝ)⁻¹ * ∑ j, c j ^ 2 + (q : ℝ)⁻¹ ^ 2 := by
    have h1 : ∑ i, ∑ j, A i j ^ 2 = ∑ i, ∑ j, M i j * A i j := by
      have h2 (i j) : A i j ^ 2 = M i j * A i j - (r i / q - 1 / q ^ 2) * A i j -
          A i j * (c j / q) := by simp only [A]; ring
      have h3 : ∑ i, ∑ j, A i j * (c j / q) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← Finset.sum_mul, hAc, zero_mul]
      simp only [h2, Finset.sum_sub_distrib, h3, ← Finset.mul_sum, hAr]
      simp
    rw [h1]
    have h4 (i j) : M i j * A i j = M i j ^ 2 - M i j * (r i / q) - M i j * (c j / q) +
        M i j * (1 / q ^ 2) := by simp only [A]; ring
    have h5 : ∑ i, ∑ j, M i j * (c j / q) = (q : ℝ)⁻¹ * ∑ j, c j ^ 2 := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, hcol]; ring
    have h6 : ∑ i, ∑ j, M i j * (r i / q) = (q : ℝ)⁻¹ * ∑ i, r i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, hrow]; ring
    simp only [h4, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [h5, h6]
    simp only [← Finset.sum_mul, hrow, hr1]
    ring
  have hstat : 2 * pairStat 2 σ τ = n ^ 2 * (∑ i, ∑ j, A i j ^ 2) -
      n * (1 - (q : ℝ)⁻¹) ^ 2 := by
    rw [pairStat_two_eq, hsq]
    have e1 : ∑ i, ∑ j, (jointCount σ τ i j : ℝ) ^ 2 = n ^ 2 * ∑ i, ∑ j, M i j ^ 2 := by
      simp only [Finset.mul_sum, M]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by field_simp
    have e2 : ∑ i, (classSize σ i : ℝ) ^ 2 = n ^ 2 * ∑ i, r i ^ 2 := by
      simp only [Finset.mul_sum, r]
      exact Finset.sum_congr rfl fun i _ => by field_simp
    have e3 : ∑ i, (classSize τ i : ℝ) ^ 2 = n ^ 2 * ∑ i, c i ^ 2 := by
      simp only [Finset.mul_sum, c]
      exact Finset.sum_congr rfl fun i _ => by field_simp
    rw [e1, e2, e3]; ring
  have h7 := mul_le_mul_of_nonneg_left hmain (by positivity : (0 : ℝ) ≤ n ^ 2)
  have h8 : 0 ≤ (n : ℝ) * (1 - (q : ℝ)⁻¹) ^ 2 := by positivity
  have h9 : (n : ℝ) ^ 2 * (q * (2 / q - 1 / q ^ 2) * (overlap τ σ - 1 / q)) =
      2 * (n ^ 2 * (1 - 1 / (2 * q)) * (overlap τ σ - 1 / q)) := by
    have : (q : ℝ) * (2 / q - 1 / q ^ 2) = 2 * (1 - 1 / (2 * q)) := by field_simp
    rw [this]; ring
  rw [h9] at h7
  linarith

/-! ### Labels with an arbitrary law -/

/-- Law of the hypergraph when the labels have law `w`. -/
noncomputable def priorGraphLaw (d : ℕ) (w : (Fin n → Fin q) → ℝ) (x y : ℝ) (G : Hypergraph n) :
    ℝ := ∑ σ, w σ * condLaw d x y σ G

/-- Expected overlap of an estimator when the labels have law `w`. -/
noncomputable def priorOverlap (d : ℕ) (w : (Fin n → Fin q) → ℝ) (x y : ℝ) (T : Estimator n q) :
    ℝ := ∑ G ∈ (slots n d).powerset, ∑ σ, w σ * condLaw d x y σ G * ∑ τ, T.law G τ * overlap τ σ

/-- Relative entropy of the hypergraph law to independent edges of probability `z`. -/
noncomputable def priorDivergence (d : ℕ) (w : (Fin n → Fin q) → ℝ) (x y z : ℝ) : ℝ :=
  ∑ G ∈ (slots n d).powerset, priorGraphLaw d w x y G *
    Real.log (priorGraphLaw d w x y G / edgeWeight (slots n d) (fun _ => z) G)

/-- A draw from the posterior law of the labels (uniform where the posterior is undefined). -/
noncomputable def priorDraw (d : ℕ) (hq : 0 < q) (w : (Fin n → Fin q) → ℝ) (x y : ℝ) :
    Estimator n q := by
  classical
  exact
  { law := fun G τ => if (∀ σ, 0 ≤ w σ * condLaw d x y σ G) ∧ 0 < priorGraphLaw d w x y G then
      w τ * condLaw d x y τ G / priorGraphLaw d w x y G else 1 / (q : ℝ) ^ n
    nonneg := fun G τ => by
      split_ifs with h
      · exact div_nonneg (h.1 τ) h.2.le
      · positivity
    sum_one := fun G => by
      split_ifs with h
      · rw [← Finset.sum_div]; exact div_self h.2.ne'
      · have : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
        simp [this] }

theorem priorOverlap_bounds {d : ℕ} (hq : 0 < q) (hn : 0 < n) {w : (Fin n → Fin q) → ℝ}
    (hw : ∀ σ, 0 ≤ w σ) (hw1 : ∑ σ, w σ = 1) {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) (T : Estimator n q) :
    1 / (q : ℝ) ≤ priorOverlap d w x y T ∧ priorOverlap d w x y T ≤ 1 := by
  have hc (c : ℝ) : ∑ G ∈ (slots n d).powerset, ∑ σ, w σ * condLaw d x y σ G * c = c := by
    rw [Finset.sum_comm]
    have (σ : Fin n → Fin q) : ∑ G ∈ (slots n d).powerset, w σ * condLaw d x y σ G * c =
        w σ * c := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, condLaw_sum, mul_one]
    simp only [this]
    rw [← Finset.sum_mul, hw1, one_mul]
  have havg (G : Hypergraph n) (c : ℝ) : ∑ τ, T.law G τ * c = c := by
    rw [← Finset.sum_mul, T.sum_one, one_mul]
  have hnn (σ : Fin n → Fin q) {G} (hG : G ∈ (slots n d).powerset) :
      0 ≤ w σ * condLaw d x y σ G := mul_nonneg (hw σ) (condLaw_nonneg' hx hx1 hy hy1 σ hG)
  unfold priorOverlap
  constructor
  · rw [← hc (1 / (q : ℝ))]
    refine Finset.sum_le_sum fun G hG => Finset.sum_le_sum fun σ _ =>
      mul_le_mul_of_nonneg_left ?_ (hnn σ hG)
    rw [← havg G (1 / (q : ℝ))]
    exact Finset.sum_le_sum fun τ _ =>
      mul_le_mul_of_nonneg_left (overlap_ge hq hn τ σ) (T.nonneg G τ)
  · conv_rhs => rw [← hc 1]
    refine Finset.sum_le_sum fun G hG => Finset.sum_le_sum fun σ _ =>
      mul_le_mul_of_nonneg_left ?_ (hnn σ hG)
    conv_rhs => rw [← havg G 1]
    exact Finset.sum_le_sum fun τ _ =>
      mul_le_mul_of_nonneg_left (overlap_le_one hn τ σ) (T.nonneg G τ)

/-- **Divergence and overlap on graphs, for every law of the labels.** The relative entropy to
independent edges of the same average probability is at most an explicit multiple of the excess
expected overlap of a posterior draw. -/
theorem priorDivergence_le (hq : 0 < q) (hn : 0 < n) {w : (Fin n → Fin q) → ℝ}
    (hw : ∀ σ, 0 ≤ w σ) (hw1 : ∑ σ, w σ = 1) {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) {z : ℝ} (hz : 0 < z) (hz1 : z < 1)
    (hzdef : z = (q : ℝ)⁻¹ * x + (1 - (q : ℝ)⁻¹) * y) :
    priorDivergence 2 w x y z ≤ (x - y) ^ 2 / (z * (1 - z)) *
      (n ^ 2 * (1 - 1 / (2 * q)) * (priorOverlap 2 w x y (priorDraw 2 hq w x y) - 1 / q)) := by
  classical
  have hp : monoFrac q 2 = (q : ℝ)⁻¹ := by simp [monoFrac]
  let J (G : Hypergraph n) (σ : Fin n → Fin q) : ℝ := w σ * condLaw 2 x y σ G
  let f (e : Finset (Fin n)) (σ : Fin n → Fin q) : ℝ :=
    (if Monochromatic σ e then (1 : ℝ) else 0) - (q : ℝ)⁻¹
  have hdev (e : Finset (Fin n)) (G : Hypergraph n) :
      mixDev w (fun σ => edgeProb x y σ) (fun _ => z) e (slots n 2) G =
        (x - y) * ∑ σ, J G σ * f e σ := by
    unfold mixDev
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [J, condLaw]
    rw [hzdef]
    simp only [f, edgeProb]
    split_ifs <;> ring
  have hp01 (σ : Fin n → Fin q) (e : Finset (Fin n)) := edgeProb_mem hx hx1 hy hy1 σ e
  have h := mixture_kl_le hw hw1 (P := fun σ => edgeProb x y σ) (c := fun _ => z) (slots n 2)
    (fun σ e _ => (hp01 σ e).1) (fun σ e _ => (hp01 σ e).2) (fun _ _ => hz) (fun _ _ => hz1)
  simp only [hdev] at h
  have h' : priorDivergence 2 w x y z ≤ (∑ e ∈ slots n 2, ∑ G ∈ (slots n 2).powerset,
      ((x - y) * ∑ σ, J G σ * f e σ) ^ 2 / priorGraphLaw 2 w x y G) * (1 / (z * (1 - z))) := by
    rw [Finset.sum_mul]; exact h
  refine h'.trans ?_
  clear h h'
  have hz2 : 0 < z * (1 - z) := mul_pos hz (by linarith)
  have hstep : ∑ e ∈ slots n 2, ∑ G ∈ (slots n 2).powerset,
      ((x - y) * ∑ σ, J G σ * f e σ) ^ 2 / priorGraphLaw 2 w x y G ≤ (x - y) ^ 2 *
        (n ^ 2 * (1 - 1 / (2 * q)) * (priorOverlap 2 w x y (priorDraw 2 hq w x y) - 1 / q)) := by
    have htot : ∑ G ∈ (slots n 2).powerset, ∑ σ, J G σ = 1 := by
      rw [Finset.sum_comm]
      simp only [J, ← Finset.mul_sum, condLaw_sum, mul_one, hw1]
    have hR : (x - y) ^ 2 * (n ^ 2 * (1 - 1 / (2 * q)) *
        (priorOverlap 2 w x y (priorDraw 2 hq w x y) - 1 / q)) =
        ∑ G ∈ (slots n 2).powerset, (x - y) ^ 2 * ∑ σ, J G σ * (n ^ 2 * (1 - 1 / (2 * q)) *
          (∑ τ, (priorDraw 2 hq w x y).law G τ * overlap τ σ - 1 / q)) := by
      rw [← Finset.mul_sum]
      congr 1
      have e1 (G : Hypergraph n) (σ : Fin n → Fin q) : J G σ * (n ^ 2 * (1 - 1 / (2 * q)) *
          (∑ τ, (priorDraw 2 hq w x y).law G τ * overlap τ σ - 1 / q)) =
          n ^ 2 * (1 - 1 / (2 * q)) * (J G σ * ∑ τ, (priorDraw 2 hq w x y).law G τ * overlap τ σ) -
            J G σ * (n ^ 2 * (1 - 1 / (2 * q)) * (1 / q)) := by ring
      simp only [e1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, htot]
      change _ = _ * priorOverlap 2 w x y _ - _
      ring
    rw [hR, Finset.sum_comm]
    refine Finset.sum_le_sum fun G hG => ?_
    have hJ (σ) : 0 ≤ J G σ := mul_nonneg (hw σ) (condLaw_nonneg' hx hx1 hy hy1 σ hG)
    obtain ⟨g, hg⟩ : ∃ g, g = priorGraphLaw 2 w x y G := ⟨_, rfl⟩
    have hgs : g = ∑ σ, J G σ := hg
    have hg0 : 0 ≤ g := by rw [hgs]; exact Finset.sum_nonneg fun σ _ => hJ σ
    rw [← hg]
    rcases hg0.eq_or_lt with h0 | h0
    · have hz' : ∀ σ, J G σ = 0 := fun σ =>
        (Finset.sum_eq_zero_iff_of_nonneg fun σ _ => hJ σ).mp (hgs ▸ h0.symm) σ (mem_univ _)
      simp [hz']
    have hlaw (τ : Fin n → Fin q) : (priorDraw 2 hq w x y).law G τ = J G τ / g := by
      simp only [priorDraw]
      rw [if_pos ⟨hJ, hg ▸ h0⟩, hg]
    have hsq (e : Finset (Fin n)) : ((x - y) * ∑ σ, J G σ * f e σ) ^ 2 / g =
        (x - y) ^ 2 * ∑ σ, ∑ τ, J G σ * (J G τ / g * (f e σ * f e τ)) := by
      rw [mul_pow, mul_div_assoc, sq (∑ σ, _), Finset.sum_mul_sum, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun τ _ => by ring
    simp only [hsq]
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun σ _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hJ σ)
    have hT1 := (priorDraw 2 hq w x y).sum_one G
    have hrhs : n ^ 2 * (1 - 1 / (2 * (q : ℝ))) *
        (∑ τ, (priorDraw 2 hq w x y).law G τ * overlap τ σ - 1 / q) =
        ∑ τ, (priorDraw 2 hq w x y).law G τ *
          (n ^ 2 * (1 - 1 / (2 * q)) * (overlap τ σ - 1 / q)) := by
      have e2 (τ : Fin n → Fin q) : (priorDraw 2 hq w x y).law G τ *
          (n ^ 2 * (1 - 1 / (2 * q)) * (overlap τ σ - 1 / q)) =
          n ^ 2 * (1 - 1 / (2 * q)) * ((priorDraw 2 hq w x y).law G τ * overlap τ σ) -
            (priorDraw 2 hq w x y).law G τ * (n ^ 2 * (1 - 1 / (2 * q)) * (1 / q)) := by ring
      simp only [e2, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hT1]
      ring
    rw [hrhs]
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [hlaw]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hJ τ) h0.le)
    have h1 := pairStat_two_le hq hn σ τ
    unfold pairStat at h1
    rw [hp] at h1
    exact h1
  calc _ ≤ _ := mul_le_mul_of_nonneg_right hstep (by positivity : 0 ≤ 1 / (z * (1 - z)))
    _ = _ := by ring

/-- **Golden formula.** The relative entropy is the mean divergence given the labels minus the
mutual information. -/
theorem priorDivergence_eq {d : ℕ} (w : (Fin n → Fin q) → ℝ) (hw : ∀ σ, 0 ≤ w σ) {x y z : ℝ}
    (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y) (hy1 : y < 1) (hz : 0 < z) (hz1 : z < 1) :
    priorDivergence d w x y z =
      ∑ σ, w σ * ∑ e ∈ slots n d, bernoulliKL (edgeProb x y σ e) z - sbmInfo d w x y := by
  have hp0 (σ : Fin n → Fin q) : ∀ e ∈ slots n d, 0 < edgeProb x y σ e := fun e _ => by
    unfold edgeProb; split_ifs <;> assumption
  have hp1 (σ : Fin n → Fin q) : ∀ e ∈ slots n d, edgeProb x y σ e < 1 := fun e _ => by
    unfold edgeProb; split_ifs <;> assumption
  have h1 (σ : Fin n → Fin q) : ∑ e ∈ slots n d, bernoulliKL (edgeProb x y σ e) z =
      ∑ G ∈ (slots n d).powerset, condLaw d x y σ G *
        Real.log (condLaw d x y σ G / edgeWeight (slots n d) (fun _ => z) G) :=
    (product_kl (slots n d) (hp0 σ) (hp1 σ) (fun _ _ => hz) fun _ _ => hz1).symm
  simp only [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold priorDivergence sbmInfo chanInfo
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun G hG => ?_
  have hG' := Finset.mem_powerset.mp hG
  have hQ : 0 < edgeWeight (slots n d) (fun _ => z) G :=
    edgeWeight_pos (fun _ _ => hz) (fun _ _ => hz1) hG'
  have hW (σ : Fin n → Fin q) : 0 < condLaw d x y σ G := edgeWeight_pos (hp0 σ) (hp1 σ) hG'
  change priorGraphLaw d w x y G * _ = _ - (Real.negMulLog (priorGraphLaw d w x y G) - _)
  have h2 : ∑ σ, w σ * (condLaw d x y σ G *
      Real.log (condLaw d x y σ G / edgeWeight (slots n d) (fun _ => z) G)) =
      -(∑ σ, w σ * Real.negMulLog (condLaw d x y σ G)) -
        priorGraphLaw d w x y G * Real.log (edgeWeight (slots n d) (fun _ => z) G) := by
    unfold priorGraphLaw
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Real.log_div (hW σ).ne' hQ.ne', Real.negMulLog]; ring
  rw [h2]
  have hm0 : 0 ≤ priorGraphLaw d w x y G :=
    Finset.sum_nonneg fun σ _ => mul_nonneg (hw σ) (hW σ).le
  rcases hm0.eq_or_lt with h | h
  · rw [← h]; simp
  · rw [Real.log_div h.ne' hQ.ne', Real.negMulLog]; ring

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
