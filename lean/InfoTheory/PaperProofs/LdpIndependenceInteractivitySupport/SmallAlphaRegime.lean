import InfoTheory.PaperProofs.LdpIndependenceInteractivitySupport.Feasibility
import InfoTheory.PaperProofs.LdpIndependenceInteractivitySupport.SubsquareConverse

/-!
# Small-Distance Regime (Regime 1 of Theorem 2 & Regime (i) of Theorem 1)

For every `k ≥ 2` and `0 < α ≤ 1 / 6`:
- Constructs the balanced even-subsquare sign perturbation `P_{ij} = (1 + 6 α x_i x_j) / l²`
  on `[l] × [l]` where `l = 2 ⌊k / 2⌋ ≥ (2 / 3) k`.
- Proves `P ∈ ℱ(k, α)` via marginal contraction `TV(P, p ⊗ q) ≤ 3 TV(P, a ⊗ b)`.
- Proves `4 α² / k² ≤ R(k, α) ≤ 81 α² / k²` (hence `1 / R(k, α) ≍ k² / α²`).
- Proves `n_SI(k, α, ε) ≥ 2 k² / (729 (e - 1)² ε² α²)` for all `ε ∈ (0, 1]`.
-/

namespace InfoTheory.PaperProofs.LdpIndependenceInteractivity

open scoped BigOperators
open InfoTheory

/-- Balanced sign vector `x_i = +1` for `i < l / 2`, `-1` for `l / 2 ≤ i < l`. -/
def balancedSign (l : ℕ) (i : Fin l) : ℝ :=
  if i.1 < l / 2 then 1 else -1

lemma sum_balancedSign_even {m : ℕ} : ∑ i : Fin (2 * m), balancedSign (2 * m) i = 0 := by
  have hhalf : (2 * m) / 2 = m := by omega
  unfold balancedSign
  rw [hhalf, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * m) => i.1 < m)]
  have h1 : (Finset.univ.filter (fun i : Fin (2 * m) => i.1 < m)).card = m := by
    have hbij : Finset.univ.filter (fun i : Fin (2 * m) => i.1 < m) =
        (Finset.univ : Finset (Fin m)).map
          ⟨fun x => ⟨x.1, by omega⟩, fun x y h => Fin.ext (Fin.mk.inj h)⟩ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun h => ⟨⟨i.1, h⟩, Fin.ext rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have h2 : (Finset.univ.filter (fun i : Fin (2 * m) => ¬ i.1 < m)).card = m := by
    have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (2 * m)))
      (fun i => i.1 < m) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin, h1] at htot
    omega
  have hs1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => i.1 < m),
      (if i.1 < m then (1 : ℝ) else -1) = (m : ℝ) := by
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => i.1 < m),
        (if i.1 < m then (1 : ℝ) else -1) =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 * m) => i.1 < m), (1 : ℝ) :=
      Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_filter.mp hi).2
    rw [hcongr, Finset.sum_const, h1, nsmul_eq_mul, mul_one]
  have hs2 : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => ¬ i.1 < m),
      (if i.1 < m then (1 : ℝ) else -1) = -(m : ℝ) := by
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * m) => ¬ i.1 < m),
        (if i.1 < m then (1 : ℝ) else -1) =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 * m) => ¬ i.1 < m), (-1 : ℝ) :=
      Finset.sum_congr rfl fun i hi => if_neg (Finset.mem_filter.mp hi).2
    rw [hcongr, Finset.sum_const, h2, nsmul_eq_mul]; ring
  linarith

/-- Marginal contraction: `TV(P, p ⊗ q) ≤ 3 TV(P, a ⊗ b)` for every `P ∈ Δ_{k×k}` and `a, b ∈ Δ_k`. -/
lemma tvDistance_prod_marginals_le_three_mul {k : ℕ}
    (P : ProbDist (Fin k × Fin k)) (a b : ProbDist (Fin k)) :
    tvDistance P (P.fst.prod P.snd) ≤ 3 * tvDistance P (a.prod b) := by
  -- Triangle inequality: TV(P, p⊗q) ≤ TV(P, a⊗b) + TV(a⊗b, p⊗q)
  have htri : tvDistance P (P.fst.prod P.snd) ≤
      tvDistance P (a.prod b) + tvDistance (a.prod b) (P.fst.prod P.snd) := by
    unfold tvDistance
    have hsum : ∑ x : Fin k × Fin k, |P.pmf x - (P.fst.prod P.snd).pmf x| ≤
        (∑ x : Fin k × Fin k, |P.pmf x - (a.prod b).pmf x|) +
          ∑ x : Fin k × Fin k, |(a.prod b).pmf x - (P.fst.prod P.snd).pmf x| := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _ => abs_sub_le _ _ _
    linarith
  -- Product TV subadditivity: TV(a⊗b, p⊗q) ≤ TV(a, p) + TV(b, q)
  have hprod : tvDistance (a.prod b) (P.fst.prod P.snd) ≤
      tvDistance a P.fst + tvDistance b P.snd := by
    unfold tvDistance
    have hsum : ∑ x : Fin k × Fin k, |(a.prod b).pmf x - (P.fst.prod P.snd).pmf x| ≤
        (∑ i : Fin k, |a.pmf i - P.fst.pmf i|) + ∑ j : Fin k, |b.pmf j - P.snd.pmf j| := by
      rw [Fintype.sum_prod_type]
      calc ∑ i : Fin k, ∑ j : Fin k, |a.pmf i * b.pmf j - P.fst.pmf i * P.snd.pmf j|
          ≤ ∑ i : Fin k, ∑ j : Fin k,
              (|a.pmf i - P.fst.pmf i| * b.pmf j + P.fst.pmf i * |b.pmf j - P.snd.pmf j|) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have hid : a.pmf i * b.pmf j - P.fst.pmf i * P.snd.pmf j =
                (a.pmf i - P.fst.pmf i) * b.pmf j + P.fst.pmf i * (b.pmf j - P.snd.pmf j) := by
              ring
            rw [hid]
            calc |(a.pmf i - P.fst.pmf i) * b.pmf j + P.fst.pmf i * (b.pmf j - P.snd.pmf j)|
                ≤ |(a.pmf i - P.fst.pmf i) * b.pmf j| + |P.fst.pmf i * (b.pmf j - P.snd.pmf j)| :=
                  abs_add_le _ _
              _ = |a.pmf i - P.fst.pmf i| * b.pmf j + P.fst.pmf i * |b.pmf j - P.snd.pmf j| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (b.nonneg j), abs_of_nonneg (P.fst.nonneg i)]
        _ = (∑ i : Fin k, |a.pmf i - P.fst.pmf i|) + ∑ j : Fin k, |b.pmf j - P.snd.pmf j| := by
            simp_rw [Finset.sum_add_distrib]
            congr 1
            · simp_rw [← Finset.mul_sum, b.sum_one, mul_one]
            · rw [Finset.sum_comm]
              simp_rw [← Finset.sum_mul, P.fst.sum_one, one_mul]
    linarith
  -- Marginal contraction: TV(a, p) ≤ TV(P, a⊗b) and TV(b, q) ≤ TV(P, a⊗b)
  have hmarg1 : tvDistance a P.fst ≤ tvDistance P (a.prod b) := by
    unfold tvDistance
    have hsum : ∑ i : Fin k, |a.pmf i - P.fst.pmf i| ≤
        ∑ x : Fin k × Fin k, |P.pmf x - (a.prod b).pmf x| := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun i _ => ?_
      have heq : P.fst.pmf i - a.pmf i = ∑ j : Fin k, (P.pmf (i, j) - (a.prod b).pmf (i, j)) := by
        simp only [ProbDist.fst, ProbDist.prod, Finset.sum_sub_distrib, ← Finset.mul_sum, b.sum_one,
          mul_one]
      rw [abs_sub_comm, heq]
      exact Finset.abs_sum_le_sum_abs _ _
    linarith
  have hmarg2 : tvDistance b P.snd ≤ tvDistance P (a.prod b) := by
    unfold tvDistance
    have hsum : ∑ j : Fin k, |b.pmf j - P.snd.pmf j| ≤
        ∑ x : Fin k × Fin k, |P.pmf x - (a.prod b).pmf x| := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      have heq : P.snd.pmf j - b.pmf j = ∑ i : Fin k, (P.pmf (i, j) - (a.prod b).pmf (i, j)) := by
        simp only [ProbDist.snd, ProbDist.prod, Finset.sum_sub_distrib, ← Finset.sum_mul, a.sum_one,
          one_mul]
      rw [abs_sub_comm, heq]
      exact Finset.abs_sum_le_sum_abs _ _
    linarith
  linarith

/-- Even-subsquare sign perturbation witness for `0 < α ≤ 1/6`, `k ≥ 2`:
    `P_{ij} = (1 + 6 α x_i x_j) / l²` on `[l] × [l]` where `l = 2 ⌊k / 2⌋`. -/
noncomputable def smallAlphaWitness (k : ℕ) (hk : 2 ≤ k) {α : ℝ} (hα0 : 0 ≤ α) (hα6 : α ≤ 1 / 6) :
    ProbDist (Fin k × Fin k) where
  pmf := fun x =>
    let l := 2 * (k / 2)
    if h : x.1.1 < l ∧ x.2.1 < l then
      (1 + 6 * α * balancedSign l ⟨x.1.1, h.1⟩ * balancedSign l ⟨x.2.1, h.2⟩) / (l : ℝ) ^ 2
    else 0
  nonneg := fun x => by
    dsimp only
    split_ifs with h
    · have hsign : -1 ≤ balancedSign (2 * (k / 2)) ⟨x.1.1, h.1⟩ *
          balancedSign (2 * (k / 2)) ⟨x.2.1, h.2⟩ := by
        unfold balancedSign; split_ifs <;> norm_num
      have hnum : 0 ≤ 1 + 6 * α * balancedSign (2 * (k / 2)) ⟨x.1.1, h.1⟩ *
          balancedSign (2 * (k / 2)) ⟨x.2.1, h.2⟩ := by nlinarith
      exact div_nonneg hnum (sq_nonneg _)
    · exact le_rfl
  sum_one := by
    let l := 2 * (k / 2)
    have hl_pos : 0 < l := by omega
    have hl_le : l ≤ k := by omega
    have hlR : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl_pos.ne'
    rw [Fintype.sum_prod_type]
    have hrow (i : Fin k) :
        ∑ j : Fin k, (if h : i.1 < l ∧ j.1 < l then
            (1 + 6 * α * balancedSign l ⟨i.1, h.1⟩ * balancedSign l ⟨j.1, h.2⟩) / (l : ℝ) ^ 2
          else 0) = if i.1 < l then 1 / (l : ℝ) else 0 := by
      by_cases hi : i.1 < l
      · simp only [hi, true_and, ↓reduceIte]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k => j.1 < l)]
        have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin k => ¬ j.1 < l),
            (if h : j.1 < l then
              (1 + 6 * α * balancedSign l ⟨i.1, hi⟩ * balancedSign l ⟨j.1, h⟩) / (l : ℝ) ^ 2
            else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => by simp [(Finset.mem_filter.mp hj).2]
        rw [h0, add_zero]
        have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < l),
              (if h : j.1 < l then
                (1 + 6 * α * balancedSign l ⟨i.1, hi⟩ * balancedSign l ⟨j.1, h⟩) / (l : ℝ) ^ 2
              else 0) =
            ∑ b : Fin l, (1 + 6 * α * balancedSign l ⟨i.1, hi⟩ * balancedSign l b) / (l : ℝ) ^ 2 := by
          symm
          refine Finset.sum_nbij (fun b : Fin l => (⟨b.1, lt_of_lt_of_le b.2 hl_le⟩ : Fin k)) ?_ ?_ ?_ ?_
          · intro b _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩
          · intro b₁ _ b₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j hj; exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro b _; simp [b.2]
        rw [hbij, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
        have hzero : ∑ b : Fin l, balancedSign l b = 0 := sum_balancedSign_even
        rw [hzero, mul_zero, add_zero]
        field_simp [hlR]
      · simp [hi]
    trans (∑ i : Fin k, if i.1 < l then 1 / (l : ℝ) else 0)
    · exact Finset.sum_congr rfl fun i _ => hrow i
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun i : Fin k => i.1 < l)).card = l := by
      have hbij : Finset.univ.filter (fun i : Fin k => i.1 < l) =
          (Finset.univ : Finset (Fin l)).map
            ⟨fun x => ⟨x.1, lt_of_lt_of_le x.2 hl_le⟩, fun x y h => Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        exact ⟨fun h => ⟨⟨i.1, h⟩, Fin.ext rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩
      rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    rw [hcard]; field_simp [hlR]

/-- **Regime (i) (Small-distance characterization & SI converse)**:
    For every `k ≥ 2`, `0 < α ≤ 1/6`, and `ε ∈ (0, 1]`:
    - `h(k) ≤ F(k, α)` (feasible)
    - `4 α² / k² ≤ R(k, α) ≤ 81 α² / k²`
    - Every SI `ε`-LDP protocol with `n` users solving testing at distance `α` satisfies
      `2 k² / (729 (e - 1)² ε² α²) ≤ n`. -/
theorem small_alpha_regime {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα0 : 0 < α) (hα6 : α ≤ 1 / 6) :
    hParam k ≤ FParam k α ∧
    4 * α ^ 2 / (k : ℝ) ^ 2 ≤ variationalK k α ∧
    variationalK k α ≤ 81 * α ^ 2 / (k : ℝ) ^ 2 ∧
    ∀ {n : ℕ} {ε : ℝ} (_hε0 : 0 < ε) (_hε1 : ε ≤ 1)
      {U Z : Type} [Fintype U] [Fintype Z]
      (proto : PublicCoinSIProtocol k n ε U Z),
      SolvesIndependenceTesting proto α →
      2 * (k : ℝ) ^ 2 / (729 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 * α ^ 2) ≤ (n : ℝ) := by
  let l := 2 * (k / 2)
  have hl2 : 2 ≤ l := by omega
  have hlk : l ≤ k := by omega
  have hl_ge : (2 / 3 : ℝ) * (k : ℝ) ≤ (l : ℝ) := by
    have : 2 * k ≤ 3 * l := by omega
    have hcast : (2 : ℝ) * (k : ℝ) ≤ 3 * (l : ℝ) := by exact_mod_cast this
    linarith
  have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let P := smallAlphaWitness k hk hα0.le hα6
  -- Verify IsUniformSubsquare l P
  have hP_pmf (i j : Fin k) : P.pmf (i, j) =
      if h : i.1 < l ∧ j.1 < l then
        (1 + 6 * α * balancedSign l ⟨i.1, h.1⟩ * balancedSign l ⟨j.1, h.2⟩) / (l : ℝ) ^ 2
      else 0 := rfl
  have hsub : IsUniformSubsquare l P := by
    refine ⟨fun i j hij => ?_, fun i => ?_, fun j => ?_⟩
    · rw [hP_pmf]
      have hnot : ¬ (i.1 < l ∧ j.1 < l) := by rcases hij with hi | hj <;> omega
      rw [dif_neg hnot]
    · unfold ProbDist.fst; dsimp only
      simp_rw [hP_pmf]
      by_cases hi : i.1 < l
      · simp only [hi, true_and, ↓reduceIte]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k => j.1 < l)]
        have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin k => ¬ j.1 < l),
            (if h : j.1 < l then
              (1 + 6 * α * balancedSign l ⟨i.1, hi⟩ * balancedSign l ⟨j.1, h⟩) / (l : ℝ) ^ 2
            else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => dif_neg (Finset.mem_filter.mp hj).2
        rw [h0, add_zero]
        have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < l),
              (if h : j.1 < l then
                (1 + 6 * α * balancedSign l ⟨i.1, hi⟩ * balancedSign l ⟨j.1, h⟩) / (l : ℝ) ^ 2
              else 0) =
            ∑ b : Fin l, (1 + 6 * α * balancedSign l ⟨i.1, hi⟩ * balancedSign l b) / (l : ℝ) ^ 2 := by
          symm
          refine Finset.sum_nbij (fun b : Fin l => (⟨b.1, lt_of_lt_of_le b.2 hlk⟩ : Fin k)) ?_ ?_ ?_ ?_
          · intro b _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩
          · intro b₁ _ b₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j hj; exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro b _; simp [b.2]
        rw [hbij, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
          show ∑ b : Fin l, balancedSign l b = 0 from sum_balancedSign_even, mul_zero, add_zero]
        field_simp [hl_pos.ne']
      · rw [if_neg hi]
        exact Finset.sum_eq_zero fun j _ => dif_neg (fun h => hi h.1)
    · unfold ProbDist.snd; dsimp only
      simp_rw [hP_pmf]
      by_cases hj : j.1 < l
      · simp only [hj, and_true, ↓reduceIte]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => i.1 < l)]
        have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬ i.1 < l),
            (if h : i.1 < l then
              (1 + 6 * α * balancedSign l ⟨i.1, h⟩ * balancedSign l ⟨j.1, hj⟩) / (l : ℝ) ^ 2
            else 0) = 0 :=
          Finset.sum_eq_zero fun i hi => dif_neg (Finset.mem_filter.mp hi).2
        rw [h0, add_zero]
        have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < l),
              (if h : i.1 < l then
                (1 + 6 * α * balancedSign l ⟨i.1, h⟩ * balancedSign l ⟨j.1, hj⟩) / (l : ℝ) ^ 2
              else 0) =
            ∑ a : Fin l, (1 + 6 * α * balancedSign l a * balancedSign l ⟨j.1, hj⟩) / (l : ℝ) ^ 2 := by
          symm
          refine Finset.sum_nbij (fun a : Fin l => (⟨a.1, lt_of_lt_of_le a.2 hlk⟩ : Fin k)) ?_ ?_ ?_ ?_
          · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩
          · intro a₁ _ a₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro i hi; exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
          · intro a _; simp [a.2]
        rw [hbij, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        have hzero : ∑ a : Fin l, 6 * α * balancedSign l a * balancedSign l ⟨j.1, hj⟩ = 0 := by
          have : ∑ a : Fin l, 6 * α * balancedSign l a * balancedSign l ⟨j.1, hj⟩ =
              (6 * α * balancedSign l ⟨j.1, hj⟩) * ∑ a : Fin l, balancedSign l a := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
          rw [this, show ∑ a : Fin l, balancedSign l a = 0 from sum_balancedSign_even, mul_zero]
        rw [hzero, add_zero]; field_simp [hl_pos.ne']
      · rw [if_neg hj]
        exact Finset.sum_eq_zero fun i _ => dif_neg (fun h => hj h.2)
  -- Compute covMatrix P (i, j)
  have hcov (i j : Fin k) : covMatrix P (i, j) =
      if h : i.1 < l ∧ j.1 < l then
        6 * α * balancedSign l ⟨i.1, h.1⟩ * balancedSign l ⟨j.1, h.2⟩ / (l : ℝ) ^ 2
      else 0 := by
    unfold covMatrix
    simp only [ProbDist.prod, hsub.2.1 i, hsub.2.2 j]
    rw [hP_pmf]
    by_cases h : i.1 < l ∧ j.1 < l
    · rw [dif_pos h, dif_pos h, if_pos h.1, if_pos h.2]
      field_simp [hl_pos.ne']; ring
    · rw [dif_neg h, dif_neg h]
      by_cases hi : i.1 < l
      · have hj : ¬ j.1 < l := fun hj' => h ⟨hi, hj'⟩
        rw [if_pos hi, if_neg hj]; ring
      · rw [if_neg hi]; ring
  have hcard_lt : (Finset.univ.filter (fun i : Fin k => i.1 < l)).card = l := by
    have hbij : Finset.univ.filter (fun i : Fin k => i.1 < l) =
        (Finset.univ : Finset (Fin l)).map
          ⟨fun x => ⟨x.1, lt_of_lt_of_le x.2 hlk⟩, fun x y h => Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun h => ⟨⟨i.1, h⟩, Fin.ext rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  -- TV(P, p ⊗ q) = 3 α
  have htv_pq : tvDistance P (P.fst.prod P.snd) = 3 * α := by
    unfold tvDistance
    rw [Fintype.sum_prod_type]
    have hrow (i : Fin k) :
        ∑ j : Fin k, |P.pmf (i, j) - (P.fst.prod P.snd).pmf (i, j)| =
          if i.1 < l then 6 * α / (l : ℝ) else 0 := by
      have hterm (j : Fin k) :
          |P.pmf (i, j) - (P.fst.prod P.snd).pmf (i, j)| =
            if i.1 < l ∧ j.1 < l then 6 * α / (l : ℝ) ^ 2 else 0 := by
        change |covMatrix P (i, j)| = _
        rw [hcov i j]
        split_ifs with h
        · have habs : |balancedSign l ⟨i.1, h.1⟩ * balancedSign l ⟨j.1, h.2⟩| = 1 := by
            unfold balancedSign; split_ifs <;> norm_num
          have : 6 * α * balancedSign l ⟨i.1, h.1⟩ * balancedSign l ⟨j.1, h.2⟩ / (l : ℝ) ^ 2 =
              (6 * α / (l : ℝ) ^ 2) * (balancedSign l ⟨i.1, h.1⟩ * balancedSign l ⟨j.1, h.2⟩) := by
            ring
          rw [this, abs_mul, habs, mul_one, abs_of_pos (by positivity)]
        · simp
      simp_rw [hterm]
      by_cases hi : i.1 < l
      · simp only [hi, true_and, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const, hcard_lt,
          nsmul_eq_mul]
        field_simp [hl_pos.ne']
      · simp [hi]
    simp_rw [hrow, ← Finset.sum_filter, Finset.sum_const, hcard_lt, nsmul_eq_mul]
    field_simp [hl_pos.ne']; ring
  -- Hence P ∈ ℱ(k, α)
  have hP_alt : AlternativeK k α P := by
    intro a b
    have h3 := tvDistance_prod_marginals_le_three_mul P a b
    rw [htv_pq] at h3
    linarith
  -- Feasibility h(k) ≤ F(k, α)
  have hF : hParam k ≤ FParam k α := (feasibility_boundary hk).mp ⟨P, hP_alt⟩
  -- Compute ‖D(P)‖_F² = 36 α² / l² ≤ 81 α² / k²
  have hfrob : frobeniusSqK P = 36 * α ^ 2 / (l : ℝ) ^ 2 := by
    unfold frobeniusSqK
    rw [Fintype.sum_prod_type]
    have hrow (i : Fin k) :
        ∑ j : Fin k, (covMatrix P (i, j)) ^ 2 =
          if i.1 < l then 36 * α ^ 2 / (l : ℝ) ^ 3 else 0 := by
      have hterm (j : Fin k) :
          (covMatrix P (i, j)) ^ 2 = if i.1 < l ∧ j.1 < l then 36 * α ^ 2 / (l : ℝ) ^ 4 else 0 := by
        rw [hcov i j]
        split_ifs with h
        · have hsq : (balancedSign l ⟨i.1, h.1⟩ * balancedSign l ⟨j.1, h.2⟩) ^ 2 = 1 := by
            unfold balancedSign; split_ifs <;> norm_num
          calc (6 * α * balancedSign l ⟨i.1, h.1⟩ * balancedSign l ⟨j.1, h.2⟩ / (l : ℝ) ^ 2) ^ 2
              = (36 * α ^ 2 / (l : ℝ) ^ 4) *
                  (balancedSign l ⟨i.1, h.1⟩ * balancedSign l ⟨j.1, h.2⟩) ^ 2 := by ring
            _ = 36 * α ^ 2 / (l : ℝ) ^ 4 := by rw [hsq, mul_one]
        · simp
      simp_rw [hterm]
      by_cases hi : i.1 < l
      · simp only [hi, true_and, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const, hcard_lt,
          nsmul_eq_mul]
        field_simp [hl_pos.ne']
      · simp [hi]
    simp_rw [hrow, ← Finset.sum_filter, Finset.sum_const, hcard_lt, nsmul_eq_mul]
    field_simp [hl_pos.ne']
  have hfrob_le : frobeniusSqK P ≤ 81 * α ^ 2 / (k : ℝ) ^ 2 := by
    rw [hfrob, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : (4 / 9 : ℝ) * (k : ℝ) ^ 2 ≤ (l : ℝ) ^ 2 := by nlinarith [hl_ge]
    nlinarith [sq_nonneg α]
  have hR_lb : 4 * α ^ 2 / (k : ℝ) ^ 2 ≤ variationalK k α :=
    (variational_attainment_and_envelope hk hα0 hF).2.1
  have hR_ub : variationalK k α ≤ 81 * α ^ 2 / (k : ℝ) ^ 2 := by
    have hle : variationalK k α ≤ frobeniusSqK P := by
      unfold variationalK
      refine csInf_le ⟨0, ?_⟩ ⟨P, hP_alt, rfl⟩
      rintro _ ⟨Q, _, rfl⟩; exact frobeniusSqK_nonneg Q
    exact hle.trans hfrob_le
  refine ⟨hF, hR_lb, hR_ub, ?_⟩
  intro n ε hε0 hε1 U Z _ _ proto hsol
  have hfrob_pos : 0 < frobeniusSqK P := by rw [hfrob]; positivity
  have hsi := subsquare_si_converse_small_eps hl2 hlk hε0 hε1 proto hsol P hP_alt hsub hfrob_pos
  have he_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)
  have hstep : 2 * (k : ℝ) ^ 2 / (729 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 * α ^ 2) ≤
      2 / (9 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 * frobeniusSqK P) := by
    have hrew : 2 * (k : ℝ) ^ 2 / (729 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 * α ^ 2) =
        2 / (9 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 * (81 * α ^ 2 / (k : ℝ) ^ 2)) := by
      field_simp [hk_pos.ne', he_pos.ne', hε0.ne', hα0.ne']; ring
    rw [hrew]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hfrob_le (by positivity))
  exact hstep.trans hsi

end InfoTheory.PaperProofs.LdpIndependenceInteractivity
