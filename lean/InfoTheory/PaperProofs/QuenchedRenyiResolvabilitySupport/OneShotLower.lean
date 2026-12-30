import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.LowerPair
import InfoTheory.PaperProofs.QuenchedRenyiResolvabilitySupport.LowerAnti

/-!
# Theorem 1, lower bound
-/

open scoped BigOperators
open Finset Real

namespace InfoTheory.PaperProofs.QuenchedRenyiResolvability

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- `c_lo(α,r) = (1-e^{-1}) / (12 (α-1) 2^{5r/2+1})`. -/
noncomputable def clo (α r : ℝ) : ℝ := (1 - Real.exp (-1)) / (12 * (α - 1) * (2:ℝ) ^ (5 * r / 2 + 1))

section Lower

variable (P : X → ℝ) (hP : ∀ x, 0 ≤ P x) (hP1 : ∑ x, P x = 1)
  (W : X → Y → ℝ) (hW : ∀ x y, 0 ≤ W x y) (hW1 : ∀ x, ∑ y, W x y = 1)
  (hν : ∀ y, 0 < outLaw P W y)

include hP hP1 hW hW1 hν

/-- Normalised deviation `‖S - 1‖_r^r`. -/
noncomputable def devNorm (r : ℝ) {M : ℕ} (c : Fin M → X) : ℝ :=
  ∑ y, outLaw P W y * |codeOut W c y / outLaw P W y - 1| ^ r

omit hP hP1 hW hW1 hν in
theorem devNorm_nonneg (r : ℝ) {M : ℕ} (c : Fin M → X) (hν : ∀ y, 0 < outLaw P W y) :
    0 ≤ devNorm P W r c :=
  Finset.sum_nonneg fun y _ => mul_nonneg (hν y).le (rpow_nonneg (abs_nonneg _) _)

/-- Step A: `D_α ≥ (1 ∧ ‖S-1‖_r^r)/(α-1)` for `r ∈ {2, α}`. -/
theorem renyi_ge_dev {α r : ℝ} (hα : 2 ≤ α) (hr : r = 2 ∨ r = α) {M : ℕ} (hM : 0 < M)
    (c : Fin M → X) :
    min 1 (devNorm P W r c) / (α - 1) ≤ renyiDiv α (codeOut W c) (outLaw P W) := by
  set S := fun y => codeOut W c y / outLaw P W y
  have hS0 : ∀ y, 0 ≤ S y := fun y => codeOut_div_nonneg P W hW hν c y
  set Z := ∑ y, outLaw P W y * S y ^ α
  have hZ : Z = 1 + ∑ y, outLaw P W y * breg α (S y) := by
    have h1 := avg_integral P hP hP1 W hW hW1 hν hM c
    have h2 := outLaw_sum P hP hP1 W hW hW1
    have : ∑ y, outLaw P W y * breg α (S y) =
        Z - ∑ y, outLaw P W y - α * (∑ y, outLaw P W y * S y - ∑ y, outLaw P W y) := by
      simp only [Z, breg]
      have e : ∀ y, outLaw P W y * (S y ^ α - 1 - α * (S y - 1)) =
          outLaw P W y * S y ^ α - outLaw P W y - α * (outLaw P W y * S y) + α * outLaw P W y :=
        fun y => by ring
      rw [Finset.sum_congr rfl fun y _ => e y]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [this, h1, h2]; ring
  have hdev : devNorm P W r c ≤ ∑ y, outLaw P W y * breg α (S y) := by
    refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hν y).le
    rcases hr with hr | hr
    · rw [hr]
      have := breg_ge_sq hα (hS0 y)
      have e : |S y - 1| ^ (2:ℝ) = (S y - 1) ^ 2 := by rw [rpow_two, sq_abs]
      rw [e]
      nlinarith [sq_nonneg (S y - 1)]
    · rw [hr]; exact breg_ge_pow hα (hS0 y)
  have hx0 := devNorm_nonneg P W r c hν
  have hlog := logb_one_add_ge_min (hx0)
  unfold renyiDiv
  apply div_le_div_of_nonneg_right _ (by linarith)
  calc min 1 (devNorm P W r c) ≤ Real.logb 2 (1 + devNorm P W r c) := hlog
    _ ≤ Real.logb 2 Z := Real.logb_le_logb_of_le (by norm_num) (by linarith) (by rw [hZ]; linarith)

/-- Antisymmetric increment `φ((x,x'),y) = (L(x,y) - L(x',y))/M`. -/
noncomputable def incr (M : ℕ) (p : X × X) (y : Y) : ℝ := (lr P W p.1 y - lr P W p.2 y) / M

omit hP hP1 hW hW1 hν in
theorem incr_swap (M : ℕ) (p : X × X) (y : Y) : incr P W M p.swap y = -incr P W M p y := by
  unfold incr; simp; ring

omit hP hP1 hW hW1 in
theorem incr_sum {M : ℕ} (d : Fin M → X × X) (y : Y) :
    ∑ i, incr P W M (d i) y =
      codeOut W (fun i => (d i).1) y / outLaw P W y - codeOut W (fun i => (d i).2) y / outLaw P W y := by
  rw [codeOut_div P W hν, codeOut_div P W hν]
  unfold incr
  rw [← Finset.sum_div, Finset.sum_sub_distrib]; ring

/-- Theorem 1 (lower bound) for one branch `r ∈ {2, α}`. -/
theorem oneshot_lower {α r : ℝ} (hα : 2 ≤ α) (hr : r = 2 ∨ r = α) {M : ℕ} (hM : 0 < M) :
    clo α r * min 1 (Bprime P W r M) ≤ quenched P W α M := by
  classical
  have hMr : (0:ℝ) < M := by exact_mod_cast hM
  have hr2 : 2 ≤ r := by rcases hr with h | h <;> linarith
  have hα1 : 0 < α - 1 := by linarith
  set ν := outLaw P W
  -- Step A
  have hA : iidExp P M (fun c => min 1 (devNorm P W r c)) / (α - 1) ≤ quenched P W α M := by
    rw [div_eq_mul_inv, mul_comm, ← iidExp_const_mul]
    apply iidExp_mono P hP M
    intro c
    rw [← div_eq_inv_mul]
    exact renyi_ge_dev P hP hP1 W hW hW1 hν hα hr hM c
  -- Step B: symmetrisation
  set G : (Fin M → X × X) → ℝ := fun d => min 1 (∑ y, ν y * |∑ i, incr P W M (d i) y| ^ r)
  have hB : iidExp (P2 P) M G ≤ (2:ℝ) ^ r * iidExp P M (fun c => min 1 (devNorm P W r c)) := by
    have hpt : ∀ d : Fin M → X × X, G d ≤ (2:ℝ) ^ (r - 1) *
        (min 1 (devNorm P W r (fun i => (d i).1)) + min 1 (devNorm P W r (fun i => (d i).2))) := by
      intro d
      have h1 : ∑ y, ν y * |∑ i, incr P W M (d i) y| ^ r ≤ (2:ℝ) ^ (r - 1) *
          (devNorm P W r (fun i => (d i).1) + devNorm P W r (fun i => (d i).2)) := by
        simp only [devNorm, incr_sum P W hν d]
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        have := abs_sub_rpow_le (r := r) (a := codeOut W (fun i => (d i).1) y / ν y)
          (b := codeOut W (fun i => (d i).2) y / ν y) (by linarith)
        have := mul_le_mul_of_nonneg_left this (hν y).le
        linarith
      have hc1 : (1:ℝ) ≤ (2:ℝ) ^ (r - 1) := one_le_rpow (by norm_num) (by linarith)
      calc G d ≤ min 1 ((2:ℝ) ^ (r - 1) *
            (devNorm P W r (fun i => (d i).1) + devNorm P W r (fun i => (d i).2))) :=
            min_le_min le_rfl h1
        _ ≤ _ := min_one_mul_add_le hc1 (devNorm_nonneg P W r _ hν) (devNorm_nonneg P W r _ hν)
    calc iidExp (P2 P) M G ≤ iidExp (P2 P) M (fun d => (2:ℝ) ^ (r - 1) *
          (min 1 (devNorm P W r (fun i => (d i).1)) + min 1 (devNorm P W r (fun i => (d i).2)))) :=
          iidExp_mono (P2 P) (P2_nonneg P hP) M hpt
      _ = (2:ℝ) ^ (r - 1) * (2 * iidExp P M (fun c => min 1 (devNorm P W r c))) := by
          rw [iidExp_const_mul, iidExp_add,
            iidExp_pair_fst P hP1 M (fun c => min 1 (devNorm P W r c)),
            iidExp_pair_snd P hP1 M (fun c => min 1 (devNorm P W r c))]; ring
      _ = _ := by rw [rpow_sub (by norm_num), rpow_one]; field_simp
  -- Step C: Rademacher and Paley–Zygmund
  set ζ : X × X → ℝ := fun p => min 1 (∑ y, ν y * |incr P W M p y| ^ r)
  have hζ0 : ∀ p, 0 ≤ ζ p := fun p => le_min zero_le_one
    (Finset.sum_nonneg fun y _ => mul_nonneg (hν y).le (rpow_nonneg (abs_nonneg _) _))
  have hζ1 : ∀ p, ζ p ≤ 1 := fun p => min_le_left _ _
  have hC : (2:ℝ) ^ (-(r / 2)) / 12 * iidExp (P2 P) M (fun d => 1 - ∏ i, (1 - ζ (d i))) ≤
      iidExp (P2 P) M G := by
    have hrad := iidExp_rademacher P (M := M) (incr P W M) (incr_swap P W M)
      (fun g : Fin M → Y → ℝ => min 1 (∑ y, ν y * |∑ i, g i y| ^ r))
    try simp only at hrad
    have : iidExp (P2 P) M G = iidExp (P2 P) M (fun d => min 1 (∑ y, ν y * |∑ i, incr P W M (d i) y| ^ r)) :=
      rfl
    rw [this, hrad, ← iidExp_const_mul]
    apply iidExp_mono (P2 P) (P2_nonneg P hP) M
    intro d
    have htr := rad_trunc ν (fun y => (hν y).le) (fun i y => incr P W M (d i) y) hr2
    have e : ∀ ε : Fin M → Bool, ∀ y, radSum ε (fun i => incr P W M (d i) y) =
        ∑ i, sgn (ε i) * incr P W M (d i) y := fun ε y => rfl
    simp only [e] at htr
    refine le_trans ?_ htr
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    -- min 1 K ≥ 1 - ∏ (1 - ζ)
    have hK : ∑ i, ζ (d i) ≤ ∑ y, ν y * (∑ i, incr P W M (d i) y ^ 2) ^ (r / 2) := by
      calc ∑ i, ζ (d i) ≤ ∑ i, ∑ y, ν y * |incr P W M (d i) y| ^ r :=
            Finset.sum_le_sum fun i _ => min_le_right _ _
        _ = ∑ y, ν y * ∑ i, (incr P W M (d i) y ^ 2) ^ (r / 2) := by
            rw [Finset.sum_comm]; congr 1; ext y; rw [Finset.mul_sum]; congr 1; ext i
            congr 1
            rw [← sq_abs, ← rpow_natCast, ← rpow_mul (abs_nonneg _)]; congr 1; push_cast; ring
        _ ≤ _ := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
            (sum_rpow_le_rpow_sum Finset.univ _ (fun i => sq_nonneg _) (by linarith)) (hν y).le
    calc 1 - ∏ i, (1 - ζ (d i)) ≤ min 1 (∑ i, ζ (d i)) :=
          weierstrass Finset.univ (fun i => ζ (d i)) (fun i => hζ0 _) (fun i => hζ1 _)
      _ ≤ _ := min_le_min le_rfl hK
  -- Step D: expectation of the product
  set Eζ := ∑ p, P2 P p * ζ p
  have hEζ0 : 0 ≤ Eζ := Finset.sum_nonneg fun p _ => mul_nonneg (P2_nonneg P hP p) (hζ0 p)
  have hEζ1 : Eζ ≤ 1 := by
    calc Eζ ≤ ∑ p, P2 P p * 1 := Finset.sum_le_sum fun p _ =>
          mul_le_mul_of_nonneg_left (hζ1 p) (P2_nonneg P hP p)
      _ = 1 := by simp [P2_sum P hP1]
  have hD : iidExp (P2 P) M (fun d => 1 - ∏ i, (1 - ζ (d i))) = 1 - (1 - Eζ) ^ M := by
    rw [iidExp_sub, iidExp_const (P2 P) (P2_sum P hP1),
      iidExp_prod (P2 P) M (fun _ p => 1 - ζ p)]
    congr 1
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, P2_sum P hP1, Eζ]
  -- Step E: anti-cancellation
  have hE : (2:ℝ) ^ (-r - 1) * Bprime P W r M ≤ M * Eζ := by
    simp only [Bprime, Eζ, P2]
    rw [Fintype.sum_prod_type, ← mul_assoc, mul_comm _ (M : ℝ), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hMr.le
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have e : ∑ x', P x * P x' * ζ (x, x') = P x * ∑ x', P x' * ζ (x, x') := by
      rw [Finset.mul_sum]; congr 1; ext x'; ring
    rw [e]
    calc (2:ℝ) ^ (-r - 1) * (P x * (if (4:ℝ) ^ r ≤ lrMoment P W r x then
          min 1 (lrMoment P W r x / (M : ℝ) ^ r) else 0))
        = P x * (if (4:ℝ) ^ r ≤ lrMoment P W r x then
          (2:ℝ) ^ (-r - 1) * min 1 (lrMoment P W r x / (M : ℝ) ^ r) else 0) := by
          split_ifs <;> ring
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (hP x)
          split_ifs with h
          · exact anti_cancel P hP hP1 W hW hW1 hν hr2 hM x h
          · exact Finset.sum_nonneg fun x' _ => mul_nonneg (hP x') (hζ0 _)
  -- combine
  have hBp0 : 0 ≤ Bprime P W r M := by
    unfold Bprime
    refine mul_nonneg hMr.le (Finset.sum_nonneg fun x _ => mul_nonneg (hP x) ?_)
    split_ifs
    · exact le_min zero_le_one (div_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (hν y).le
        (rpow_nonneg (lr_nonneg P W hW hν x y) _)) (rpow_nonneg hMr.le _))
    · exact le_rfl
  have hc : (2:ℝ) ^ (-r - 1) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have hc0 : 0 < (2:ℝ) ^ (-r - 1) := rpow_pos_of_pos (by norm_num) _
  have hmin : (2:ℝ) ^ (-r - 1) * min 1 (Bprime P W r M) ≤ min 1 ((M : ℝ) * Eζ) := by
    rcases le_total (Bprime P W r M) 1 with h | h
    · rw [min_eq_right h]; exact le_min (by nlinarith) hE
    · rw [min_eq_left h, mul_one]
      exact le_min hc (le_trans (by nlinarith) hE)
  have hW1' := one_sub_pow_ge hEζ0 hEζ1 M
  have hexp : 0 ≤ 1 - Real.exp (-1) := by
    have : Real.exp (-1) ≤ 1 := by rw [Real.exp_le_one_iff]; norm_num
    linarith
  have hfin : clo α r * min 1 (Bprime P W r M) =
      (1 / (α - 1)) * (1 / (2:ℝ) ^ r) * ((2:ℝ) ^ (-(r / 2)) / 12) * (1 - Real.exp (-1)) *
        ((2:ℝ) ^ (-r - 1) * min 1 (Bprime P W r M)) := by
    unfold clo
    have h1 : (2:ℝ) ^ (5 * r / 2 + 1) = (2:ℝ) ^ r * (2:ℝ) ^ (r / 2) * (2:ℝ) ^ (r + 1) := by
      rw [← rpow_add (by norm_num), ← rpow_add (by norm_num)]; congr 1; ring
    have h2 : (2:ℝ) ^ (-(r / 2)) = 1 / (2:ℝ) ^ (r / 2) := by rw [rpow_neg (by norm_num)]; ring
    have h3 : (2:ℝ) ^ (-r - 1) = 1 / (2:ℝ) ^ (r + 1) := by
      rw [show -r - 1 = -(r + 1) by ring, rpow_neg (by norm_num)]; ring
    rw [h1, h2, h3]
    field_simp
  rw [hfin]
  have k1 : 0 ≤ (1 / (α - 1)) * (1 / (2:ℝ) ^ r) := by positivity
  have k2 : 0 ≤ (2:ℝ) ^ (-(r / 2)) / 12 := by positivity
  calc (1 / (α - 1)) * (1 / (2:ℝ) ^ r) * ((2:ℝ) ^ (-(r / 2)) / 12) * (1 - Real.exp (-1)) *
        ((2:ℝ) ^ (-r - 1) * min 1 (Bprime P W r M))
      ≤ (1 / (α - 1)) * (1 / (2:ℝ) ^ r) * ((2:ℝ) ^ (-(r / 2)) / 12) *
          ((1 - Real.exp (-1)) * min 1 ((M : ℝ) * Eζ)) := by
        rw [mul_assoc _ (1 - Real.exp (-1))]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin hexp) (mul_nonneg k1 k2)
    _ ≤ (1 / (α - 1)) * (1 / (2:ℝ) ^ r) * ((2:ℝ) ^ (-(r / 2)) / 12 *
          iidExp (P2 P) M (fun d => 1 - ∏ i, (1 - ζ (d i)))) := by
        rw [hD, mul_assoc _ ((2:ℝ) ^ (-(r / 2)) / 12)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW1' k2) k1
    _ ≤ (1 / (α - 1)) * (1 / (2:ℝ) ^ r) * iidExp (P2 P) M G :=
        mul_le_mul_of_nonneg_left hC k1
    _ ≤ (1 / (α - 1)) * (1 / (2:ℝ) ^ r) * ((2:ℝ) ^ r * iidExp P M (fun c => min 1 (devNorm P W r c))) :=
        mul_le_mul_of_nonneg_left hB k1
    _ = iidExp P M (fun c => min 1 (devNorm P W r c)) / (α - 1) := by
        field_simp
    _ ≤ _ := hA

end Lower

end InfoTheory.PaperProofs.QuenchedRenyiResolvability
