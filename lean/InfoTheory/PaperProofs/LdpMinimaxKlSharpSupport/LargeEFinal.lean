import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.TernaryFinal
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.LargeEStability
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.Semiconvex

/-!
# Theorem 3(1): general-alphabet optimality, stability and uniqueness
-/

open scoped BigOperators ENNReal NNReal Matrix
open Set Filter Topology

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

variable {d : ℕ} {E : ℝ}

/-! ### Step 2: the perturbation norm `‖D_j‖_F ≤ 7 k t` -/

lemma frobNorm_rankOne (z : Fin d → ℝ) :
    frobNorm (Matrix.of fun r c => z r * z c) = ∑ r, z r ^ 2 := by
  have h : frobSq (Matrix.of fun r c => z r * z c) = (∑ r, z r ^ 2) ^ 2 := by
    simp only [frobSq, Matrix.of_apply, mul_pow]
    rw [sq, Finset.sum_mul_sum]
  rw [frobNorm, h, Real.sqrt_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- `|z_{jS}|²` equals `|S|` when `j ∉ S` and `k - |S|` when `j ∈ S`. -/
lemma sum_contrast_sq (j : Fin (d + 1)) (S : Finset (Fin (d + 1))) :
    ∑ r, vertexContrast j S r ^ 2 = if j ∈ S then (d + 1 : ℝ) - S.card else (S.card : ℝ) := by
  classical
  have h1 : (S.card : ℝ) = (if j ∈ S then 1 else 0) + ∑ r : Fin d, if j.succAbove r ∈ S then (1:ℝ) else 0 := by
    have : (S.card : ℝ) = ∑ i, if i ∈ S then (1:ℝ) else 0 := by simp
    rw [this, Fin.sum_univ_succAbove _ j]
  split_ifs with hj
  · rw [if_pos hj] at h1
    have : ∀ r, vertexContrast j S r ^ 2 = 1 - if j.succAbove r ∈ S then (1:ℝ) else 0 := by
      intro r; simp only [vertexContrast, if_pos hj]; split_ifs <;> norm_num
    simp only [this]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith
  · rw [if_neg hj, zero_add] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [vertexContrast, if_neg hj]; split_ifs <;> norm_num

lemma contrast_weight_le (hE : (d : ℝ) + 2 ≤ E) (j : Fin (d + 1)) (S : Finset (Fin (d + 1))) :
    (∑ r, vertexContrast j S r ^ 2) / staircasePattern E S j ≤ S.card := by
  have hE1 : 1 ≤ E := by have : (0:ℝ) ≤ d := Nat.cast_nonneg d; linarith
  rw [sum_contrast_sq]
  unfold staircasePattern
  split_ifs with hj
  · have h1 : (1:ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr ⟨j, hj⟩
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  · rw [div_one]

lemma vertexPrecision_eq_sum (ν : Finset (Fin (d + 1)) → ℝ) (j : Fin (d + 1)) :
    vertexPrecision d E ν j = ∑ S, ((E + d) * ν S / staircasePattern E S j) •
      (Matrix.of fun r c => vertexContrast j S r * vertexContrast j S c) := by
  ext r c
  simp only [vertexPrecision, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun S _ => by ring

/-- The singleton deviations are controlled by the non-singleton weight. -/
lemma sum_singleton_dev (hd : 1 ≤ d) (hE : (d : ℝ) + 2 ≤ E) {μ : Finset (Fin (d + 1)) → ℝ}
    (hμ : InStaircasePolytope (d + 1) E μ) :
    ∑ i : Fin (d + 1), |(E + d) * μ {i} - 1| ≤ 5 * (d + 1) * nonSingletonWeight (d + 1) E μ := by
  classical
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hE1 : 0 < E - 1 := by linarith
  set t := nonSingletonWeight (d + 1) E μ
  let P := Finset.univ.filter fun S : Finset (Fin (d + 1)) => S.card ≠ 1
  let R : Fin (d + 1) → ℝ := fun i => ∑ S ∈ P, μ S * staircasePattern E S i
  have hR0 : ∀ i, 0 ≤ R i := fun i => Finset.sum_nonneg fun S _ =>
    mul_nonneg (hμ.1 S) (stair_pos (by linarith) S i).le
  have hRsum : ∑ i, R i = (d + 1) * t := by
    simp only [R]
    rw [Finset.sum_comm, show t = _ from nonSingletonWeight_eq_sum (by omega) hμ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.mul_sum, sum_staircasePattern_eq]; push_cast; field_simp
  -- singletons part of the constraint
  let M := ∑ l : Fin (d + 1), μ {l}
  have hsing : ∀ f : Finset (Fin (d + 1)) → ℝ,
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (d + 1)) => ¬ S.card ≠ 1), f S = ∑ l, f {l} := by
    intro f
    symm
    refine Finset.sum_bij (fun l _ => {l}) (fun l _ => by simp) (fun a _ b _ h => Finset.singleton_injective h)
      (fun S hS => ?_) fun _ _ => rfl
    obtain ⟨l, hl⟩ := Finset.card_eq_one.mp (not_not.mp (Finset.mem_filter.mp hS).2)
    exact ⟨l, Finset.mem_univ _, hl.symm⟩
  have hcon : ∀ i, R i + (M + (E - 1) * μ {i}) = 1 := by
    intro i
    refine Eq.trans ?_ (hμ.2 i)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin (d + 1)) => S.card ≠ 1),
      hsing]
    congr 1
    simp only [staircasePattern_eq_one_add, Finset.mem_singleton, mul_add, mul_one]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp; ring
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  have hM : (E + d) * M = (d + 1) * (1 - t) := by
    have h1 : ∑ i : Fin (d + 1), (R i + (M + (E - 1) * μ {i})) = d + 1 := by
      simp only [hcon]; simp
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hRsum, ← Finset.mul_sum] at h1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    push_cast at h1
    have h2 : ∑ i : Fin (d + 1), μ {i} = M := rfl
    rw [h2] at h1
    linarith
  have hdev : ∀ i, (E + d) * μ {i} - 1 = ((d + 1) * t - (E + d) * R i) / (E - 1) := by
    intro i
    rw [eq_div_iff hE1.ne']
    have h1 := hcon i
    have h2 : (E - 1) * μ {i} = 1 - R i - M := by linarith
    calc ((E + d) * μ {i} - 1) * (E - 1) = (E + d) * ((E - 1) * μ {i}) - (E - 1) := by ring
      _ = (E + d) - (E + d) * R i - (E + d) * M - (E - 1) := by rw [h2]; ring
      _ = _ := by rw [hM]; ring
  have ht0 : 0 ≤ t := by
    have h1 : 0 ≤ (d + 1) * t := hRsum ▸ Finset.sum_nonneg fun i _ => hR0 i
    exact nonneg_of_mul_nonneg_right h1 (by positivity)
  calc ∑ i : Fin (d + 1), |(E + d) * μ {i} - 1|
      ≤ ∑ i : Fin (d + 1), ((d + 1) * t + (E + d) * R i) / (E - 1) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hdev, abs_div, abs_of_pos hE1]
        refine div_le_div_of_nonneg_right ?_ hE1.le
        refine (abs_sub _ _).trans (le_of_eq ?_)
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (mul_nonneg (by linarith) (hR0 i))]
    _ = (d + 1) * t * ((2 * d + 1 + E) / (E - 1)) := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum (f := R), hRsum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
    _ ≤ (d + 1) * t * 5 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [div_le_iff₀ hE1]; linarith
    _ = _ := by ring

/-- Eq. (20): `‖A_j(μ) - A₀‖_F ≤ 7 k t(μ)`. -/
theorem frobNorm_Dj_le (hd : 1 ≤ d) (hE : (d : ℝ) + 2 ≤ E) {μ : Finset (Fin (d + 1)) → ℝ}
    (hμ : InStaircasePolytope (d + 1) E μ) (j : Fin (d + 1)) :
    frobNorm (vertexPrecision d E μ j - A0 d E) ≤ 7 * (d + 1) * nonSingletonWeight (d + 1) E μ := by
  classical
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hE1 : 1 < E := by linarith
  have hEd : 0 < E + (d : ℝ) := by linarith
  let κ := kRRStaircase (d + 1) E
  have hκ : ∀ S, κ S = if S.card = 1 then 1 / (E + d) else 0 := fun S => by
    simp only [κ, kRRStaircase]; push_cast; rw [add_sub_cancel_right]
  have hdiff : vertexPrecision d E μ j - A0 d E = ∑ S, ((E + d) * (μ S - κ S) / staircasePattern E S j) •
      (Matrix.of fun r c => vertexContrast j S r * vertexContrast j S c) := by
    rw [← kRRStaircase_vertexPrecision hd hE1 j, vertexPrecision_eq_sum, vertexPrecision_eq_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← sub_smul]; congr 1; simp only [κ]; ring
  have hterm : ∀ S, frobNorm (((E + d) * (μ S - κ S) / staircasePattern E S j) •
      (Matrix.of fun r c => vertexContrast j S r * vertexContrast j S c)) ≤
      |(E + d) * (μ S - κ S)| * S.card := by
    intro S
    have hw := stair_pos hE1 S j
    rw [frobNorm_smul, frobNorm_rankOne, abs_div, abs_of_pos hw]
    calc _ = |(E + d) * (μ S - κ S)| * ((∑ r, vertexContrast j S r ^ 2) / staircasePattern E S j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (contrast_weight_le hE j S) (abs_nonneg _)
  rw [hdiff]
  refine (frobNorm_sum_le _ _).trans ((Finset.sum_le_sum fun S _ => hterm S).trans ?_)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin (d + 1)) => S.card ≠ 1)]
  have hpart1 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (d + 1)) => S.card ≠ 1),
      |(E + d) * (μ S - κ S)| * S.card ≤ 2 * (d + 1) * nonSingletonWeight (d + 1) E μ := by
    rw [nonSingletonWeight_eq_sum (by omega) hμ, Finset.mul_sum]
    refine Finset.sum_le_sum fun S hS => ?_
    have hS1 := (Finset.mem_filter.mp hS).2
    rw [hκ, if_neg hS1, sub_zero, abs_of_nonneg (mul_nonneg hEd.le (hμ.1 S))]
    have h1 : 2 * ((d : ℝ) + 1) * (μ S * (1 + (E - 1) * S.card / ((d + 1 : ℕ) : ℝ))) =
        μ S * (2 * ((d + 1) + (E - 1) * S.card)) := by push_cast; field_simp
    rw [h1]
    calc (E + d) * μ S * S.card = μ S * ((E + d) * S.card) := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (hμ.1 S)
        have hs0 : (0:ℝ) ≤ S.card := Nat.cast_nonneg _
        nlinarith
  have hpart2 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin (d + 1)) => ¬ S.card ≠ 1),
      |(E + d) * (μ S - κ S)| * S.card ≤ 5 * (d + 1) * nonSingletonWeight (d + 1) E μ := by
    refine le_trans (le_of_eq ?_) (sum_singleton_dev hd hE hμ)
    symm
    refine Finset.sum_bij (fun l _ => {l}) (fun l _ => by simp) (fun a _ b _ h => Finset.singleton_injective h)
      (fun S hS => ?_) fun l _ => ?_
    · obtain ⟨l, hl⟩ := Finset.card_eq_one.mp (not_not.mp (Finset.mem_filter.mp hS).2)
      exact ⟨l, Finset.mem_univ _, hl.symm⟩
    · rw [hκ, Finset.card_singleton, if_pos rfl]
      push_cast; rw [mul_one]; congr 1; field_simp
  linarith

/-- Average vertex trace bound: `⟨tr A_j(μ)⟩ ≤ d (1 + 1/E)(1 - η t)` for `E > E₀`. -/
theorem avg_trace_le (hd : 2 ≤ d) (hE0 : (d : ℝ) * ((d : ℝ) - 1) / 2 < E)
    {μ : Finset (Fin (d + 1)) → ℝ} (hμ : InStaircasePolytope (d + 1) E μ) :
    (1 / ((d + 1 : ℕ) : ℝ)) * ∑ j : Fin (d + 1), (vertexPrecision d E μ j).trace ≤
      d * ((1 + 1 / E) * (1 - layerGap (d + 1) E * nonSingletonWeight (d + 1) E μ)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hE1 : 1 < E := by nlinarith
  have hEpos : 0 < E := by linarith
  have hδpos : 0 < E - 1 := sub_pos.mpr hE1
  have hEd : 0 < E + (d : ℝ) := by linarith
  set η := layerGap (d + 1) E with hη
  set t := nonSingletonWeight (d + 1) E μ with ht
  rw [avg_vertex_trace_eq (by omega : 1 ≤ d) hE1 μ]
  have hF1_eq : (E + (d : ℝ)) * layerScore (d + 1) 1 E = (d : ℝ) := by
    unfold layerScore
    have hk : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
    rw [hk]
    have hden : (d : ℝ) + 1 + (E - 1) * 1 = E + (d : ℝ) := by ring
    push_cast; rw [hden]; field_simp; ring
  have hF1_pos : 0 < layerScore (d + 1) 1 E := by
    unfold layerScore; push_cast
    have : (0 : ℝ) < (d : ℝ) + 1 - 1 := by linarith
    positivity
  have hws_nn : ∀ s, 0 ≤ layerWeight (d + 1) s E μ := fun s =>
    Finset.sum_nonneg (fun S _ => mul_nonneg (hμ.1 S) (by positivity))
  have hsum_w : ∑ s ∈ Finset.Ico 1 (d + 1), layerWeight (d + 1) s E μ * layerScore (d + 1) s E ≤
      layerScore (d + 1) 1 E * (1 - η * t) := by
    have hsplit : Finset.Ico 1 (d + 1) = insert 1 (Finset.Ico 2 (d + 1)) := by
      ext s; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hrest : ∑ s ∈ Finset.Ico 2 (d + 1), layerWeight (d + 1) s E μ * layerScore (d + 1) s E ≤
        (∑ s ∈ Finset.Ico 2 (d + 1), layerWeight (d + 1) s E μ) * layerScore (d + 1) 2 E := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun s hs => ?_)
      simp only [Finset.mem_Ico] at hs
      refine mul_le_mul_of_nonneg_left ?_ (hws_nn s)
      have hE0' : (((d + 1 : ℕ) : ℝ) - 1) * (((d + 1 : ℕ) : ℝ) - 2) / 2 ≤ E := by
        push_cast; linarith
      exact layerScore_le_F2 (by omega) hs.1 hs.2 hE0'
    have hsum_rest_le : ∑ s ∈ Finset.Ico 2 (d + 1), layerWeight (d + 1) s E μ ≤ t := by
      have htot := sum_layerWeight_eq_one (by omega : 1 ≤ d + 1) hμ
      have hsub : insert 1 (Finset.Ico 2 (d + 1)) ⊆ Finset.range (d + 2) := by
        intro s hs; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_range] at hs ⊢; omega
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => hws_nn s)
      rw [Finset.sum_insert (by simp), htot] at hle
      simp only [ht, nonSingletonWeight]; linarith
    have hF2_nn : 0 ≤ layerScore (d + 1) 2 E := by
      unfold layerScore; push_cast
      have : (0 : ℝ) ≤ (d : ℝ) + 1 - 2 := by linarith
      positivity
    have hη_eq : layerScore (d + 1) 1 E * (1 - η * t) =
        (1 - t) * layerScore (d + 1) 1 E + t * layerScore (d + 1) 2 E := by
      simp only [hη, layerGap]; field_simp; ring
    have hw1_eq : layerWeight (d + 1) 1 E μ = 1 - t := by
      simp only [ht, nonSingletonWeight]; ring
    rw [hη_eq, hw1_eq]
    nlinarith
  calc _ ≤ (E + (d : ℝ)) * (1 + 1 / E) * (layerScore (d + 1) 1 E * (1 - η * t)) :=
        mul_le_mul_of_nonneg_left hsum_w (by positivity)
    _ = ((E + (d : ℝ)) * layerScore (d + 1) 1 E) * ((1 + 1 / E) * (1 - η * t)) := by ring
    _ = _ := by rw [hF1_eq]

lemma trace_A0 (d : ℕ) (E : ℝ) : (A0 d E).trace = d * (1 + 1 / E) := by
  simp only [Matrix.trace, Matrix.diag_apply, A0_diag, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

lemma nonSingletonWeight_nonneg {k : ℕ} (hk : 1 ≤ k) (hE : 1 < E) {μ : Finset (Fin k) → ℝ}
    (hμ : InStaircasePolytope k E μ) : 0 ≤ nonSingletonWeight k E μ := by
  rw [nonSingletonWeight_eq_sum hk hμ]
  exact Finset.sum_nonneg fun S _ => mul_nonneg (hμ.1 S)
    (add_nonneg zero_le_one (div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))

/-- Eq. (23): the small-`t` average bound, for `7 k t ≤ 1/2`. -/
theorem small_t_avg (hd : 2 ≤ d) (hE : 8000 * ((d + 1 : ℕ) : ℝ) ^ ((5 : ℝ) / 2) ≤ E)
    {μ : Finset (Fin (d + 1)) → ℝ} (hμ : InStaircasePolytope (d + 1) E μ)
    (ht : 7 * ((d + 1 : ℕ) : ℝ) * nonSingletonWeight (d + 1) E μ ≤ 1 / 2) :
    let k : ℝ := ((d + 1 : ℕ) : ℝ)
    let t : ℝ := nonSingletonWeight (d + 1) E μ
    t * ((1 / 2 : ℝ) * (d : ℝ) * (1 + 1 / E) * layerGap (d + 1) E -
      420 * k ^ ((5 : ℝ) / 2) / E - 39200 * (d : ℝ) * k ^ 2 * t) ≤
      ((1 / k) * ∑ j : Fin (d + 1), gR (vertexPrecision d E μ j) - gR (A0 d E)) / V1 := by
  intro k t
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hkeq : k = d + 1 := by simp only [k]; push_cast; ring
  have hk3 : (3 : ℝ) ≤ k := by linarith
  have hk0 : 0 < k := by linarith
  have hk1 : (1:ℝ) ≤ k ^ ((5 : ℝ) / 2) := Real.one_le_rpow (by linarith) (by norm_num)
  have hk52 : k ^ ((5 : ℝ) / 2) = k * k ^ ((3 : ℝ) / 2) := by
    rw [show (5 : ℝ) / 2 = 1 + 3 / 2 by norm_num, Real.rpow_add hk0, Real.rpow_one]
  have hk2 : k ^ 2 ≤ k ^ ((5 : ℝ) / 2) := by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hEk : 8000 * k ^ 2 ≤ E := by linarith
  have hE1 : 1 < E := by nlinarith
  have hEpos : 0 < E := by linarith
  have hEd2 : (d : ℝ) + 2 ≤ E := by nlinarith
  have hE0 : (d : ℝ) * ((d : ℝ) - 1) / 2 < E := by nlinarith
  have ht0 : 0 ≤ t := nonSingletonWeight_nonneg (by omega) hE1 hμ
  have hV := V1_pos
  let D : Fin (d + 1) → Matrix (Fin d) (Fin d) ℝ := fun j => vertexPrecision d E μ j - A0 d E
  have hq : ∀ j, frobNorm (D j) ≤ 7 * k * t := fun j => by
    rw [hkeq]; exact frobNorm_Dj_le (by omega) hEd2 hμ j
  have hc : 0 ≤ 60 * k ^ ((3 : ℝ) / 2) / E := by positivity
  have hsec : ∀ j, -(1 / 2 : ℝ) * (D j).trace -
      7 * k * t * (60 * k ^ ((3 : ℝ) / 2) / E + 800 * (d : ℝ) * (7 * k * t)) ≤
      (gR (vertexPrecision d E μ j) - gR (A0 d E)) / V1 := by
    intro j
    have h1 := secant_lower_bound gaussModel semiconvexProp_gaussModel hd hE (D := D j)
      ((vertexPrecision_isSymm d E μ j).sub (A0_isSymm d E)) ((hq j).trans ht)
    simp only [gaussModel_g, gaussModel_V₁] at h1
    have e : A0 d E + D j = vertexPrecision d E μ j := by simp only [D]; abel
    rw [e] at h1
    refine le_trans ?_ h1
    have hq0 : 0 ≤ frobNorm (D j) := frobNorm_nonneg _
    have h2 : frobNorm (D j) * (60 * k ^ ((3 : ℝ) / 2) / E + 800 * (d : ℝ) * frobNorm (D j)) ≤
        7 * k * t * (60 * k ^ ((3 : ℝ) / 2) / E + 800 * (d : ℝ) * (7 * k * t)) := by
      have := hq j
      gcongr
    linarith
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hsec j
  have htr := avg_trace_le hd hE0 hμ
  have hcard : ((Finset.univ : Finset (Fin (d + 1))).card : ℝ) = k := by simp [k]
  have hDtr : (1 / k) * ∑ j, (D j).trace ≤ -(d * (1 + 1 / E) * layerGap (d + 1) E * t) := by
    have h1 : ∑ j, (D j).trace = ∑ j, (vertexPrecision d E μ j).trace - k * (d * (1 + 1 / E)) := by
      simp only [D, Matrix.trace_sub, trace_A0]
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
    rw [h1, mul_sub, ← mul_assoc (1 / k) k, one_div_mul_cancel hk0.ne', one_mul]
    have h2 : (1 / k) * ∑ j, (vertexPrecision d E μ j).trace ≤
      d * ((1 + 1 / E) * (1 - layerGap (d + 1) E * t)) := htr
    linarith
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum, ← Finset.sum_div,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard] at hsum
  have hfin := mul_le_mul_of_nonneg_left hsum (one_div_nonneg.mpr hk0.le)
  have e1 : (1 / k) * ((∑ j, gR (vertexPrecision d E μ j) - k * gR (A0 d E)) / V1) =
      ((1 / k) * ∑ j : Fin (d + 1), gR (vertexPrecision d E μ j) - gR (A0 d E)) / V1 := by field_simp
  have e2 : (1 / k) * (-(1 / 2 : ℝ) * ∑ j, (D j).trace -
      k * (7 * k * t * (60 * k ^ ((3 : ℝ) / 2) / E + 800 * (d : ℝ) * (7 * k * t)))) =
      -(1 / 2 : ℝ) * ((1 / k) * ∑ j, (D j).trace) -
        t * (420 * (k * k ^ ((3 : ℝ) / 2)) / E + 39200 * d * k ^ 2 * t) := by field_simp; ring
  rw [e1, e2, ← hk52] at hfin
  have h3 : t * ((1 / 2 : ℝ) * (d : ℝ) * (1 + 1 / E) * layerGap (d + 1) E -
      420 * k ^ ((5 : ℝ) / 2) / E - 39200 * (d : ℝ) * k ^ 2 * t) =
      (1 / 2) * (d * (1 + 1 / E) * layerGap (d + 1) E * t) -
        t * (420 * k ^ ((5 : ℝ) / 2) / E + 39200 * d * k ^ 2 * t) := by ring
  rw [h3]
  linarith

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
