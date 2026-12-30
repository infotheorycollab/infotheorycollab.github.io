import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.FortuinKasteleyn
import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.PivotalRusso
import Mathlib.Tactic

/-!
# Unconditional Variational Query Lower Bound (Theorem 2)

Formalizes Section 3.2 (`thm:variational`) of `paper/lcc-constant-rate-query-bounds/main.tex`:
- `tvShift`, `convDist`, `tvShift_conv_le`: `L¹` convolution submultiplicativity
  `TV(μ * ν, T_e(μ * ν)) ≤ TV(μ, T_e μ) * TV(ν, T_e ν)`
- `central_binom_overlap`: central Hamming layer lower bound on translation overlap
- `cond_entropy_ge_one_sub_tv`: `H(Y_j | Y_{-j}) ≥ 1 - TV(Y, Y + e_j)`
- `tvShift_subsetSumDist_le`: data-processing + central-layer bound on `1 - TV(Y_S, Y_S + g_i)`
- `finEntropy_subsetSumDist_le` & `finEntropy_ge_sum_one_sub_tv`: entropy upper & lower bounds
- `good_event_change_of_measure`: Chebyshev + Lemma 4 + change of measure on `G_r`
- `disjoint_views_entropy_ineq`: finite-`n` biased random column-sum inequality
- `variational_query_lower_bound`: Theorem 2 asymptotic bound `liminf q / ln n ≥ varSup R θ`
  and strict inequality chain (eqs. (5)–(6))
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport

open Finset Classical
open InfoTheory.Solutions.LocallyCorrectableCodesConstantRateSupport

/-! ### `L¹` Convolution Submultiplicativity -/

/-- Total variation distance between `μ` and its translate `x ↦ μ(x + e)` on `𝔽₂^k`. -/
noncomputable def tvShift {k : ℕ} (μ : (Fin k → ZMod 2) → ℝ) (e : Fin k → ZMod 2) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : Fin k → ZMod 2, |μ x - μ (x + e)|

/-- Convolution `(μ * ν)(x) = ∑ y, μ(y) ν(x + y)` on `𝔽₂^k`. -/
def convDist {k : ℕ} (μ ν : (Fin k → ZMod 2) → ℝ) (x : Fin k → ZMod 2) : ℝ :=
  ∑ y : Fin k → ZMod 2, μ y * ν (x + y)

lemma add_self_vec {k : ℕ} (x : Fin k → ZMod 2) : x + x = 0 := by
  funext r; exact InfoTheory.PaperProofs.LccCosetPivotal.zmod2_add_self (x r)

lemma add_add_cancel_vec {k : ℕ} (x y : Fin k → ZMod 2) : x + y + y = x := by
  rw [add_assoc, add_self_vec, add_zero]

/-- **Convolution submultiplicativity of translation TV on `𝔽₂^k`:**
`TV(μ * ν, T_e(μ * ν)) ≤ TV(μ, T_e μ) * TV(ν, T_e ν)`. -/
theorem tvShift_conv_le {k : ℕ} (μ ν : (Fin k → ZMod 2) → ℝ) (e : Fin k → ZMod 2) :
    tvShift (convDist μ ν) e ≤ tvShift μ e * tvShift ν e := by
  unfold tvShift
  have hid : ∀ x : Fin k → ZMod 2,
      2 * (convDist μ ν x - convDist μ ν (x + e)) =
        ∑ y : Fin k → ZMod 2, (μ y - μ (y + e)) * (ν (x + y) - ν (x + y + e)) := by
    intro x
    unfold convDist
    have hshift : ∑ y : Fin k → ZMod 2, μ (y + e) * ν (x + y) =
        ∑ y : Fin k → ZMod 2, μ y * ν (x + e + y) := by
      rw [← Equiv.sum_comp (Equiv.addRight e)]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [Equiv.coe_addRight, add_add_cancel_vec]
      congr 2; abel
    have hshift2 : ∑ y : Fin k → ZMod 2, μ (y + e) * ν (x + y + e) =
        ∑ y : Fin k → ZMod 2, μ y * ν (x + y) := by
      rw [← Equiv.sum_comp (Equiv.addRight e)]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [Equiv.coe_addRight, add_add_cancel_vec]
      congr 2
      rw [← add_assoc, add_assoc (x + y), add_self_vec, add_zero]
    have hexp : ∑ y : Fin k → ZMod 2, (μ y - μ (y + e)) * (ν (x + y) - ν (x + y + e)) =
        (∑ y, μ y * ν (x + y)) - (∑ y, μ y * ν (x + y + e)) -
        (∑ y, μ (y + e) * ν (x + y)) + (∑ y, μ (y + e) * ν (x + y + e)) := by
      simp_rw [sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
    have hcomm : ∑ y : Fin k → ZMod 2, μ y * ν (x + y + e) =
        ∑ y : Fin k → ZMod 2, μ y * ν (x + e + y) :=
      Finset.sum_congr rfl fun y _ => by congr 2; abel
    rw [hexp, hshift, hshift2, hcomm]; ring
  have h1 : ∑ x : Fin k → ZMod 2, 2 * |convDist μ ν x - convDist μ ν (x + e)| ≤
      (∑ y : Fin k → ZMod 2, |μ y - μ (y + e)|) *
      (∑ z : Fin k → ZMod 2, |ν z - ν (z + e)|) := by
    calc ∑ x : Fin k → ZMod 2, 2 * |convDist μ ν x - convDist μ ν (x + e)|
        = ∑ x : Fin k → ZMod 2, |2 * (convDist μ ν x - convDist μ ν (x + e))| :=
            Finset.sum_congr rfl fun x _ => by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ = ∑ x : Fin k → ZMod 2, |∑ y : Fin k → ZMod 2, (μ y - μ (y + e)) * (ν (x + y) - ν (x + y + e))| :=
            Finset.sum_congr rfl fun x _ => by rw [hid x]
      _ ≤ ∑ x : Fin k → ZMod 2, ∑ y : Fin k → ZMod 2, |(μ y - μ (y + e)) * (ν (x + y) - ν (x + y + e))| :=
            Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : Fin k → ZMod 2, |μ y - μ (y + e)| * ∑ x : Fin k → ZMod 2, |ν (x + y) - ν (x + y + e)| := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => abs_mul _ _
      _ = (∑ y : Fin k → ZMod 2, |μ y - μ (y + e)|) * (∑ z : Fin k → ZMod 2, |ν z - ν (z + e)|) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun y _ => ?_
            congr 1
            exact Fintype.sum_equiv (Equiv.addRight y) _ _ (fun _ => rfl)
  rw [← Finset.mul_sum] at h1
  nlinarith

lemma tvShift_le_one {k : ℕ} (μ : (Fin k → ZMod 2) → ℝ)
    (hμ_nn : ∀ x, 0 ≤ μ x) (hμ_sum : ∑ x, μ x = 1) (e : Fin k → ZMod 2) :
    tvShift μ e ≤ 1 := by
  unfold tvShift
  have h1 : ∑ x : Fin k → ZMod 2, |μ x - μ (x + e)| ≤ ∑ x, (μ x + μ (x + e)) := by
    refine Finset.sum_le_sum fun x _ => ?_
    have := abs_sub (μ x) (μ (x + e))
    rw [abs_of_nonneg (hμ_nn x), abs_of_nonneg (hμ_nn (x + e))] at this
    exact this
  have h2 : ∑ x : Fin k → ZMod 2, μ (x + e) = 1 :=
    (Fintype.sum_equiv (Equiv.addRight e) _ _ (fun _ => rfl)).trans hμ_sum
  rw [Finset.sum_add_distrib, hμ_sum, h2] at h1
  linarith

lemma tvShift_nonneg {k : ℕ} (μ : (Fin k → ZMod 2) → ℝ) (e : Fin k → ZMod 2) :
    0 ≤ tvShift μ e :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-! ### Central Binomial Layer Overlap -/

/-- **Central binomial layer lower bound on `Bern(p)^ℓ` complement overlap:** -/
theorem central_binom_overlap {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Real.sqrt (p / (1 - p)) / ((ℓ : ℝ) + 1) * (2 * Real.sqrt (p * (1 - p))) ^ ℓ ≤
      ∑ z : Fin ℓ → ZMod 2,
        min (p ^ (InfoTheory.PaperProofs.LccCosetPivotal.wt z) *
              (1 - p) ^ (ℓ - InfoTheory.PaperProofs.LccCosetPivotal.wt z))
            (p ^ (ℓ - InfoTheory.PaperProofs.LccCosetPivotal.wt z) *
              (1 - p) ^ (InfoTheory.PaperProofs.LccCosetPivotal.wt z)) := by
  have h1mp : 0 < 1 - p := by linarith
  set h := ℓ / 2
  have hdiff : ℓ - h = h ∨ ℓ - h = h + 1 := by omega
  have hbinom_lb : (2 : ℝ) ^ ℓ / ((ℓ : ℝ) + 1) ≤ (Nat.choose ℓ h : ℝ) := by
    have hsum : ∑ r ∈ Finset.range (ℓ + 1), Nat.choose ℓ r = 2 ^ ℓ := Nat.sum_range_choose ℓ
    have hle : 2 ^ ℓ ≤ (ℓ + 1) * Nat.choose ℓ h := by
      rw [← hsum]
      calc ∑ r ∈ Finset.range (ℓ + 1), Nat.choose ℓ r
          ≤ ∑ _r ∈ Finset.range (ℓ + 1), Nat.choose ℓ h :=
              Finset.sum_le_sum fun r _ => Nat.choose_le_middle r ℓ
        _ = (ℓ + 1) * Nat.choose ℓ h := by simp [Finset.sum_const, smul_eq_mul]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (ℓ : ℝ) + 1)]
    have : ((2 ^ ℓ : ℕ) : ℝ) ≤ (((ℓ + 1) * Nat.choose ℓ h : ℕ) : ℝ) := by exact_mod_cast hle
    push_cast at this; linarith
  let L := Finset.univ.filter (fun z : Fin ℓ → ZMod 2 => InfoTheory.PaperProofs.LccCosetPivotal.wt z = h)
  have hL_card : L.card = Nat.choose ℓ h := by
    have hbij : L.card = (Finset.powersetCard h (Finset.univ : Finset (Fin ℓ))).card := by
      refine Finset.card_bij (fun z _ => Finset.univ.filter (fun j => z j ≠ 0)) ?_ ?_ ?_
      · intro z hz
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hz).2⟩
      · intro z1 _ z2 _ heq
        funext j
        have hiff : (z1 j ≠ 0) ↔ (z2 j ≠ 0) := by
          have := Finset.ext_iff.mp heq j; simpa using this
        revert hiff; generalize z1 j = a; generalize z2 j = b; decide +revert
      · intro S hS
        rw [Finset.mem_powersetCard] at hS
        refine ⟨fun j => if j ∈ S then 1 else 0, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hsupp : Finset.univ.filter (fun j : Fin ℓ => (if j ∈ S then (1 : ZMod 2) else 0) ≠ 0) = S := by
            ext j; by_cases hj : j ∈ S <;> simp [hj]
          show (Finset.univ.filter (fun j : Fin ℓ => (if j ∈ S then (1 : ZMod 2) else 0) ≠ 0)).card = h
          rw [hsupp]; exact hS.2
        · ext j; by_cases hj : j ∈ S <;> simp [hj]
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hmin_L : ∀ z ∈ L,
      min (p ^ (InfoTheory.PaperProofs.LccCosetPivotal.wt z) *
            (1 - p) ^ (ℓ - InfoTheory.PaperProofs.LccCosetPivotal.wt z))
          (p ^ (ℓ - InfoTheory.PaperProofs.LccCosetPivotal.wt z) *
            (1 - p) ^ (InfoTheory.PaperProofs.LccCosetPivotal.wt z)) =
      p ^ (ℓ - h) * (1 - p) ^ h := by
    intro z hz
    rw [(Finset.mem_filter.mp hz).2]
    apply min_eq_right
    have hple : p ≤ 1 - p := by linarith
    rcases hdiff with heq | heq
    · rw [heq]
    · rw [heq, pow_succ, pow_succ]
      have hnn : 0 ≤ p ^ h * (1 - p) ^ h := by positivity
      nlinarith
  have hlayer_le : (Nat.choose ℓ h : ℝ) * (p ^ (ℓ - h) * (1 - p) ^ h) ≤
      ∑ z : Fin ℓ → ZMod 2,
        min (p ^ (InfoTheory.PaperProofs.LccCosetPivotal.wt z) *
              (1 - p) ^ (ℓ - InfoTheory.PaperProofs.LccCosetPivotal.wt z))
            (p ^ (ℓ - InfoTheory.PaperProofs.LccCosetPivotal.wt z) *
              (1 - p) ^ (InfoTheory.PaperProofs.LccCosetPivotal.wt z)) := by
    calc (Nat.choose ℓ h : ℝ) * (p ^ (ℓ - h) * (1 - p) ^ h)
        = ∑ z ∈ L, (p ^ (ℓ - h) * (1 - p) ^ h) := by rw [Finset.sum_const, nsmul_eq_mul, hL_card]
      _ = ∑ z ∈ L, min (p ^ (InfoTheory.PaperProofs.LccCosetPivotal.wt z) *
              (1 - p) ^ (ℓ - InfoTheory.PaperProofs.LccCosetPivotal.wt z))
            (p ^ (ℓ - InfoTheory.PaperProofs.LccCosetPivotal.wt z) *
              (1 - p) ^ (InfoTheory.PaperProofs.LccCosetPivotal.wt z)) :=
            Finset.sum_congr rfl fun z hz => (hmin_L z hz).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ L)
            (fun z _ _ => le_min (by positivity) (by positivity))
  have hpow_le : Real.sqrt (p / (1 - p)) * (Real.sqrt (p * (1 - p))) ^ ℓ ≤ p ^ (ℓ - h) * (1 - p) ^ h := by
    have hprod_nn : 0 ≤ p * (1 - p) := by positivity
    rcases hdiff with heq | heq
    · have hℓ2 : ℓ = 2 * h := by omega
      rw [heq, hℓ2, pow_mul, Real.sq_sqrt hprod_nn, mul_pow]
      have hsq_le : Real.sqrt (p / (1 - p)) ≤ 1 := by
        rw [Real.sqrt_le_one, div_le_one h1mp]; linarith
      nlinarith [show 0 ≤ p ^ h * (1 - p) ^ h by positivity]
    · have hℓ2 : ℓ = 2 * h + 1 := by omega
      rw [heq, hℓ2, pow_succ, pow_mul, Real.sq_sqrt hprod_nn, mul_pow, pow_succ]
      have hsq_eq : Real.sqrt (p / (1 - p)) * Real.sqrt (p * (1 - p)) = p := by
        rw [← Real.sqrt_mul (div_nonneg hp0.le h1mp.le)]
        have : p / (1 - p) * (p * (1 - p)) = p ^ 2 := by field_simp [h1mp.ne']
        rw [this, Real.sqrt_sq hp0.le]
      exact le_of_eq (calc Real.sqrt (p / (1 - p)) * (p ^ h * (1 - p) ^ h * Real.sqrt (p * (1 - p)))
          = p ^ h * (1 - p) ^ h * (Real.sqrt (p / (1 - p)) * Real.sqrt (p * (1 - p))) := by ring
        _ = p ^ h * (1 - p) ^ h * p := by rw [hsq_eq]
        _ = p ^ h * p * (1 - p) ^ h := by ring)
  calc Real.sqrt (p / (1 - p)) / ((ℓ : ℝ) + 1) * (2 * Real.sqrt (p * (1 - p))) ^ ℓ
      = ((2 : ℝ) ^ ℓ / ((ℓ : ℝ) + 1)) * (Real.sqrt (p / (1 - p)) * (Real.sqrt (p * (1 - p))) ^ ℓ) := by
          rw [mul_pow]; ring
    _ ≤ (Nat.choose ℓ h : ℝ) * (p ^ (ℓ - h) * (1 - p) ^ h) :=
          mul_le_mul hbinom_lb hpow_le (by positivity) (Nat.cast_nonneg _)
    _ ≤ _ := hlayer_le

/-! ### Conditional Entropy vs Coordinate-Flip TV & Chain Rule -/

/-- Conditioning reduces entropy: for a joint distribution `P(a, b, c)`, `H(A | B, C) ≤ H(A | B)`. -/
lemma finCondEntropy_le_drop_right {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (P : A × (B × C) → ℝ) (hP_nn : ∀ x, 0 ≤ P x) :
    finCondEntropy P ≤ finCondEntropy (fun ab : A × B => ∑ c : C, P (ab.1, (ab.2, c))) := by
  unfold finCondEntropy
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun b _ => ?_
  set pb := ∑ a : A, ∑ c : C, P (a, (b, c))
  by_cases hpb0 : pb = 0
  · rw [if_pos hpb0]
    have h0 : ∀ c : C, ∑ a : A, P (a, (b, c)) = 0 := fun c => by
      have hswap : ∑ c' : C, ∑ a : A, P (a, (b, c')) = 0 := by rw [Finset.sum_comm]; exact hpb0
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun c' _ => Finset.sum_nonneg fun a _ => hP_nn (a, (b, c')))).mp hswap c (Finset.mem_univ c)
    simp [h0]
  · rw [if_neg hpb0]
    have hpb_pos : 0 < pb :=
      lt_of_le_of_ne (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ => hP_nn (a, (b, c))) (Ne.symm hpb0)
    -- Apply concavity of negPLogP (i.e. Real.concaveOn_negMulLog) for each a : A
    have hconc : ConcaveOn ℝ (Set.Ici 0) InfoTheory.negPLogP := by
      have hcongr : Set.EqOn InfoTheory.negPLogP (fun x => Real.negMulLog x / Real.log 2) (Set.Ici 0) := by
        intro x hx
        unfold InfoTheory.negPLogP InfoTheory.log2 Real.negMulLog
        rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hxpos
        · simp
        · rw [if_neg (not_le.mpr hxpos)]; ring
      exact (Real.concaveOn_negMulLog.smul (inv_nonneg.mpr log_two_pos.le)).congr
        (fun x hx => by rw [hcongr hx]; simp [smul_eq_mul, div_eq_inv_mul])
    -- Weights w c = (∑ a, P(a, b, c)) / pb, values v c a = P(a, b, c) / (∑ a', P(a', b, c))
    let pbc : C → ℝ := fun c => ∑ a : A, P (a, (b, c))
    have hpbc_sum : ∑ c : C, pbc c = pb := by dsimp [pbc, pb]; exact Finset.sum_comm
    have hper_a : ∀ a : A,
        ∑ c : C, (if pbc c = 0 then 0 else (pbc c / pb) * InfoTheory.negPLogP (P (a, (b, c)) / pbc c)) ≤
          InfoTheory.negPLogP ((∑ c : C, P (a, (b, c))) / pb) := by
      intro a
      let w : C → ℝ := fun c => pbc c / pb
      let v : C → ℝ := fun c => if pbc c = 0 then 0 else P (a, (b, c)) / pbc c
      have hw_nn : ∀ c ∈ (Finset.univ : Finset C), 0 ≤ w c := fun c _ =>
        div_nonneg (Finset.sum_nonneg fun a' _ => hP_nn (a', (b, c))) hpb_pos.le
      have hw_sum : ∑ c : C, w c = 1 := by
        dsimp [w]; rw [← Finset.sum_div, hpbc_sum, div_self hpb0]
      have hv_mem : ∀ c ∈ (Finset.univ : Finset C), v c ∈ Set.Ici (0 : ℝ) := fun c _ => by
        dsimp [v]; split_ifs with h0
        · exact Set.mem_Ici.mpr le_rfl
        · have hpos : 0 < pbc c :=
            lt_of_le_of_ne (Finset.sum_nonneg fun a' _ => hP_nn (a', (b, c))) (Ne.symm h0)
          exact Set.mem_Ici.mpr (div_nonneg (hP_nn (a, (b, c))) hpos.le)
      have hj := hconc.le_map_sum hw_nn hw_sum hv_mem
      have havg : ∑ c : C, w c • v c = (∑ c : C, P (a, (b, c))) / pb := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun c _ => ?_
        dsimp [w, v]
        split_ifs with h0
        · have hPa0 : P (a, (b, c)) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ => hP_nn (a', (b, c)))).mp h0 a (Finset.mem_univ a)
          simp [h0, hPa0]
        · field_simp [h0, hpb0]
      rw [havg] at hj
      refine le_trans (le_of_eq ?_) hj
      refine Finset.sum_congr rfl fun c _ => ?_
      dsimp [w, v]; split_ifs with h0
      · simp [h0]
      · rfl
    have hsum_a := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hper_a a
    have hmul := mul_le_mul_of_nonneg_left hsum_a hpb_pos.le
    refine le_trans (le_of_eq ?_) hmul
    unfold finEntropy
    conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    dsimp only [pbc]
    split_ifs with h0
    · simp [h0]
    · rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      field_simp [hpb0]

/-- Deterministic function reduces entropy: `H(f(Z)) ≤ H(Z)`. -/
lemma finEntropy_map_le {α β : Type*} [Fintype α] [Fintype β]
    (P : α → ℝ) (hP_nn : ∀ a, 0 ≤ P a) (f : α → β) :
    finEntropy (fun b => ∑ a ∈ Finset.univ.filter (fun a => f a = b), P a) ≤ finEntropy P := by
  unfold finEntropy
  -- Since negPLogP(x) = -x log₂ x is subadditive on [0, ∞):
  -- negPLogP(x + y) ≤ negPLogP(x) + negPLogP(y) (because log(x + y) ≥ log x and log(x + y) ≥ log y)!
  have hsubadd : ∀ (S : Finset α),
      InfoTheory.negPLogP (∑ a ∈ S, P a) ≤ ∑ a ∈ S, InfoTheory.negPLogP (P a) := by
    intro S
    have hS_nn : 0 ≤ ∑ a ∈ S, P a := Finset.sum_nonneg fun a _ => hP_nn a
    rcases eq_or_lt_of_le hS_nn with h0 | hpos
    · rw [← h0]
      have hall : ∀ a ∈ S, P a = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hP_nn a)).mp h0.symm
      rw [Finset.sum_eq_zero (fun a ha => by rw [hall a ha]; simp [InfoTheory.negPLogP])]
      simp [InfoTheory.negPLogP]
    · unfold InfoTheory.negPLogP InfoTheory.log2
      rw [if_neg (not_le.mpr hpos)]
      have hterm : ∀ a ∈ S, -P a * (Real.log (∑ a' ∈ S, P a') / Real.log 2) ≤
          if P a ≤ 0 then 0 else -P a * (Real.log (P a) / Real.log 2) := by
        intro a ha
        rcases eq_or_lt_of_le (hP_nn a) with ha0 | hapos
        · rw [← ha0]; simp
        · rw [if_neg (not_le.mpr hapos)]
          have hle : P a ≤ ∑ a' ∈ S, P a' := Finset.single_le_sum (fun a' _ => hP_nn a') ha
          have hlog : Real.log (P a) ≤ Real.log (∑ a' ∈ S, P a') := Real.log_le_log hapos hle
          have hdiv := div_le_div_of_nonneg_right hlog log_two_pos.le
          have hmul := mul_le_mul_of_nonneg_left hdiv hapos.le
          linarith
      calc -(∑ a ∈ S, P a) * (Real.log (∑ a' ∈ S, P a') / Real.log 2)
          = ∑ a ∈ S, -P a * (Real.log (∑ a' ∈ S, P a') / Real.log 2) := by
              rw [← Finset.sum_neg_distrib, Finset.sum_mul]
        _ ≤ ∑ a ∈ S, if P a ≤ 0 then 0 else -P a * (Real.log (P a) / Real.log 2) :=
              Finset.sum_le_sum hterm
  calc ∑ b : β, InfoTheory.negPLogP (∑ a ∈ Finset.univ.filter (fun a => f a = b), P a)
      ≤ ∑ b : β, ∑ a ∈ Finset.univ.filter (fun a => f a = b), InfoTheory.negPLogP (P a) :=
          Finset.sum_le_sum fun b _ => hsubadd _
    _ = ∑ a : α, InfoTheory.negPLogP (P a) :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _

/-- **Conditional entropy vs. coordinate-flip TV on `𝔽₂^k`:** -/
theorem cond_entropy_ge_one_sub_tv {k : ℕ} (μ : (Fin k → ZMod 2) → ℝ)
    (hμ_nn : ∀ x, 0 ≤ μ x) (hμ_sum : ∑ x, μ x = 1) (j : Fin k) :
    let e_j : Fin k → ZMod 2 := Pi.single j 1
    let P : ZMod 2 × (Fin k → ZMod 2) → ℝ := fun by_ =>
      if by_.2 j = 0 then μ (Function.update by_.2 j by_.1) else 0
    1 - tvShift μ e_j ≤ finCondEntropy P := by
  intro e_j P
  let S0 : Finset (Fin k → ZMod 2) := Finset.univ.filter (fun y => y j = 0)
  have hupd0 : ∀ y ∈ S0, Function.update y j 0 = y := fun y hy => by
    funext r; by_cases hr : r = j
    · subst hr; simp [(Finset.mem_filter.mp hy).2]
    · simp [Function.update_of_ne hr]
  have hupd1 : ∀ y ∈ S0, Function.update y j 1 = y + e_j := fun y hy => by
    funext r; by_cases hr : r = j
    · subst hr; simp [e_j, (Finset.mem_filter.mp hy).2]
    · simp [e_j, Function.update_of_ne hr, Pi.single_eq_of_ne hr]
  have hsum_split : ∀ f : (Fin k → ZMod 2) → ℝ,
      ∑ x : Fin k → ZMod 2, f x = ∑ y ∈ S0, (f y + f (y + e_j)) := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin k → ZMod 2 => x j = 0)]
    rw [Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_bij (fun x _ => x + e_j) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hx1 : x j = 1 := zmod2_eq_one_of_ne_zero hx.2
      simp [e_j, hx1, InfoTheory.PaperProofs.LccCosetPivotal.zmod2_add_self]
    · intro a _ b _ hab
      simpa [add_add_cancel_vec] using congrArg (· + e_j) hab
    · intro y hy
      refine ⟨y + e_j, ?_, add_add_cancel_vec y e_j⟩
      rw [Finset.mem_filter] at hy ⊢
      exact ⟨Finset.mem_univ _, by simp [e_j, hy.2]⟩
    · intro x _; rw [add_add_cancel_vec]
  have hsum_S0 : ∑ y ∈ S0, (μ y + μ (y + e_j)) = 1 := by rw [← hsum_split μ]; exact hμ_sum
  have htv_S0 : tvShift μ e_j = ∑ y ∈ S0, |μ y - μ (y + e_j)| := by
    unfold tvShift
    rw [hsum_split (fun x => |μ x - μ (x + e_j)|)]
    have hsym : ∀ y ∈ S0, |μ y - μ (y + e_j)| + |μ (y + e_j) - μ (y + e_j + e_j)| =
        2 * |μ y - μ (y + e_j)| := fun y _ => by
      rw [add_add_cancel_vec, abs_sub_comm]; ring
    rw [Finset.sum_congr rfl hsym, ← Finset.mul_sum]; ring
  have hcond_S0 : finCondEntropy P =
      ∑ y ∈ S0, let py := μ y + μ (y + e_j);
        if py = 0 then 0 else py * InfoTheory.binaryEntropy (μ (y + e_j) / py) := by
    unfold finCondEntropy
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Fin k → ZMod 2 => y j = 0)]
    have h0 : ∑ y ∈ Finset.univ.filter (fun y : Fin k → ZMod 2 => ¬ y j = 0),
        (let pb := ∑ a : ZMod 2, P (a, y); if pb = 0 then 0 else pb * finEntropy (fun a => P (a, y) / pb)) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      have hne : y j ≠ 0 := (Finset.mem_filter.mp hy).2
      have hpb : ∑ a : ZMod 2, P (a, y) = 0 := Finset.sum_eq_zero fun a _ => by simp [P, hne]
      simp [hpb]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hy0 : y j = 0 := (Finset.mem_filter.mp hy).2
    have hpb : ∑ a : ZMod 2, P (a, y) = μ y + μ (y + e_j) := by
      rw [sum_zmod2]; simp [P, hy0, hupd0 y hy, hupd1 y hy]
    dsimp only; rw [hpb]
    split_ifs with hzero
    · rfl
    · congr 1
      have hpos : 0 < μ y + μ (y + e_j) :=
        lt_of_le_of_ne (add_nonneg (hμ_nn y) (hμ_nn (y + e_j))) (Ne.symm hzero)
      have hdist : (fun a : ZMod 2 => P (a, y) / (μ y + μ (y + e_j))) =
          (fun a : ZMod 2 => if a = 1 then μ (y + e_j) / (μ y + μ (y + e_j))
            else 1 - μ (y + e_j) / (μ y + μ (y + e_j))) := by
        funext a; rcases zmod2_zero_or_one a with rfl | rfl
        · simp only [show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, P, hy0, hupd0 y hy]
          field_simp [hzero]; ring
        · simp [P, hy0, hupd1 y hy]
      rw [hdist]
      refine finEntropy_bernoulli_zmod2 (div_nonneg (hμ_nn _) hpos.le) ?_
      rw [div_le_one hpos]; linarith [hμ_nn y]
  rw [hcond_S0, ← hsum_S0, htv_S0, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun y _ => ?_
  set py := μ y + μ (y + e_j)
  dsimp only
  split_ifs with h0
  · dsimp [py] at h0
    have h1 : μ y = 0 := by linarith [hμ_nn y, hμ_nn (y + e_j)]
    have h2 : μ (y + e_j) = 0 := by linarith [hμ_nn y, hμ_nn (y + e_j)]
    simp [py, h1, h2]
  · have hpos : 0 < py := lt_of_le_of_ne (add_nonneg (hμ_nn y) (hμ_nn (y + e_j))) (Ne.symm h0)
    set u := μ (y + e_j) / py
    have hu0 : 0 ≤ u := div_nonneg (hμ_nn _) hpos.le
    have hu1 : u ≤ 1 := (div_le_one hpos).mpr (by dsimp [py]; linarith [hμ_nn y])
    have hineq := one_sub_abs_le_binaryEntropy hu0 hu1
    have hmul := mul_le_mul_of_nonneg_left hineq hpos.le
    have hlhs : py * (1 - |1 - 2 * u|) = py - |μ y - μ (y + e_j)| := by
      rw [mul_sub, mul_one]; congr 1
      rw [show py * |1 - 2 * u| = |py * (1 - 2 * u)| by rw [abs_mul, abs_of_pos hpos]]
      congr 1; dsimp [u, py] at h0 ⊢; field_simp [h0]; ring
    linarith

/-- **Full-vector entropy lower bound via coordinate-flip TVs:**
For any probability distribution `μ` on `Fin k → ZMod 2`:
`∑ j : Fin k, (1 - tvShift μ (Pi.single j 1)) ≤ finEntropy μ`. -/
theorem finEntropy_ge_sum_one_sub_tv :
    ∀ (k : ℕ) (μ : (Fin k → ZMod 2) → ℝ)
      (_hμ_nn : ∀ x, 0 ≤ μ x) (_hμ_sum : ∑ x, μ x = 1),
      (k : ℝ) - ∑ j : Fin k, tvShift μ (Pi.single j 1) ≤ finEntropy μ := by
  intro k
  induction k with
  | zero =>
    intro μ _ hμ_sum
    simp only [Nat.cast_zero, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    unfold finEntropy
    rw [Fintype.sum_unique] at hμ_sum ⊢
    rw [hμ_sum]; simp [InfoTheory.negPLogP, InfoTheory.log2]
  | succ k ih =>
    intro μ hμ_nn hμ_sum
    -- Split Fin (k + 1) → ZMod 2 ≃ (Fin k → ZMod 2) × ZMod 2
    let e : (Fin k → ZMod 2) × ZMod 2 ≃ (Fin (k + 1) → ZMod 2) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun x => (Fin.init x, x (Fin.last k))
        left_inv := fun ⟨x', xk⟩ => Prod.ext
          (funext fun j => by simp [Fin.init, Fin.snoc_castSucc]) (by simp [Fin.snoc_last])
        right_inv := Fin.snoc_init_self }
    let μ' : (Fin k → ZMod 2) → ℝ := fun x' => ∑ xk : ZMod 2, μ (Fin.snoc x' xk)
    have hμ'_nn : ∀ x', 0 ≤ μ' x' := fun x' => Finset.sum_nonneg fun xk _ => hμ_nn _
    have hμ'_sum : ∑ x', μ' x' = 1 := by
      have h1 : ∑ x', μ' x' = ∑ p : (Fin k → ZMod 2) × ZMod 2, μ (e p) :=
        (Fintype.sum_prod_type (fun p : (Fin k → ZMod 2) × ZMod 2 => μ (e p))).symm
      rw [h1]
      exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hμ_sum
    -- Chain rule: H(X_{<k}, X_k) = H(X_{<k}) + H(X_k | X_{<k})
    have hchain : finEntropy μ = finEntropy μ' +
        finCondEntropy (fun p : ZMod 2 × (Fin k → ZMod 2) => μ (Fin.snoc p.2 p.1)) := by
      have heq : finEntropy μ = finEntropy (fun p : (Fin k → ZMod 2) × ZMod 2 => μ (e p)) := by
        unfold finEntropy; exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
      rw [heq, finEntropy_prod_eq_add_cond _ (fun p => hμ_nn (e p))]
      rfl
    -- For j : Fin k, TV(μ', e_j) ≤ TV(μ, e_{j.castSucc}) by triangle inequality
    have htv_init : ∀ j : Fin k, tvShift μ' (Pi.single j 1) ≤ tvShift μ (Pi.single j.castSucc 1) := by
      intro j
      unfold tvShift
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun x' _ => ?_
      dsimp [μ', e]
      rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_of_eq ?_)
      refine Finset.sum_congr rfl fun xk _ => ?_
      congr 2; congr 1
      funext r
      refine Fin.lastCases ?_ (fun i => ?_) r
      · simp [Fin.snoc_last, Pi.single_apply, Fin.castSucc_ne_last]
      · simp [Fin.snoc_castSucc, Pi.single_apply]
    -- H(X_k | X_{<k}) = finCondEntropy P_last ≥ 1 - tvShift μ (Pi.single (Fin.last k) 1)
    have hlast := cond_entropy_ge_one_sub_tv μ hμ_nn hμ_sum (Fin.last k)
    have hcond_eq : finCondEntropy (fun p : ZMod 2 × (Fin k → ZMod 2) => μ (Fin.snoc p.2 p.1)) =
        finCondEntropy (fun by_ : ZMod 2 × (Fin (k + 1) → ZMod 2) =>
          if by_.2 (Fin.last k) = 0 then μ (Function.update by_.2 (Fin.last k) by_.1) else 0) := by
      unfold finCondEntropy
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x' _ => ?_
      conv_rhs => rw [sum_zmod2]
      have he : ∀ y : ZMod 2, e (x', y) = Fin.snoc (α := fun _ => ZMod 2) x' y := fun _ => rfl
      have h1 : ∀ a : ZMod 2,
          (if (Fin.snoc (α := fun _ => ZMod 2) x' (1 : ZMod 2)) (Fin.last k) = 0 then
            μ (Function.update (Fin.snoc (α := fun _ => ZMod 2) x' (1 : ZMod 2)) (Fin.last k) a) else 0) = 0 := fun a => by
        have hsnoc1 : (Fin.snoc (α := fun _ => ZMod 2) x' (1 : ZMod 2)) (Fin.last k) = 1 := by simp [Fin.snoc_last]
        rw [hsnoc1]; simp
      have hsnoc0 : (Fin.snoc (α := fun _ => ZMod 2) x' (0 : ZMod 2)) (Fin.last k) = 0 := by simp [Fin.snoc_last]
      have hupd : ∀ a : ZMod 2, Function.update (Fin.snoc (α := fun _ => ZMod 2) x' (0 : ZMod 2)) (Fin.last k) a =
          Fin.snoc (α := fun _ => ZMod 2) x' a := fun a => by
        funext r; refine Fin.lastCases ?_ (fun i => ?_) r
        · simp [Fin.snoc_last]
        · simp [Function.update_of_ne (Fin.castSucc_ne_last i), Fin.snoc_castSucc]
      simp only [he, h1, hsnoc0, hupd, Finset.sum_const_zero, ↓reduceIte, add_zero]
    have hih := ih μ' hμ'_nn hμ'_sum
    have hsum_split : ∑ j : Fin (k + 1), tvShift μ (Pi.single j 1) =
        (∑ j : Fin k, tvShift μ (Pi.single j.castSucc 1)) + tvShift μ (Pi.single (Fin.last k) 1) :=
      Fin.sum_univ_castSucc _
    have hsum_le : ∑ j : Fin k, tvShift μ' (Pi.single j 1) ≤
        ∑ j : Fin k, tvShift μ (Pi.single j.castSucc 1) :=
      Finset.sum_le_sum fun j _ => htv_init j
    rw [hchain, hcond_eq, hsum_split, Nat.cast_add, Nat.cast_one]
    linarith

/-! ### Biased Random Column Sums `Y_S = ∑_{j ∈ S} Z_j g_j` -/

/-- Distribution of `Y_S = ∑_{j ∈ S} Z_j g_j` where `Z_j ~ Bern(p)` i.i.d. -/
noncomputable def subsetSumDist {n k : ℕ} (g : Fin n → (Fin k → ZMod 2)) (p : ℝ)
    (S : Finset (Fin n)) (x : Fin k → ZMod 2) : ℝ :=
  ∑ z : S → ZMod 2,
    (∏ j : S, if z j = 1 then p else 1 - p) *
    (if (∑ j : S, z j • g j.1) = x then 1 else 0)

lemma subsetSumDist_nonneg {n k : ℕ} (g : Fin n → (Fin k → ZMod 2)) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Fin n)) (x : Fin k → ZMod 2) :
    0 ≤ subsetSumDist g p S x :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith) (by split_ifs <;> norm_num)

lemma subsetSumDist_sum_one {n k : ℕ} (g : Fin n → (Fin k → ZMod 2)) (p : ℝ) (S : Finset (Fin n)) :
    ∑ x : Fin k → ZMod 2, subsetSumDist g p S x = 1 := by
  unfold subsetSumDist
  rw [Finset.sum_comm]
  have h1 : ∀ z : S → ZMod 2,
      ∑ x : Fin k → ZMod 2, (∏ j : S, if z j = 1 then p else 1 - p) *
        (if (∑ j : S, z j • g j.1) = x then 1 else 0) =
      ∏ j : S, if z j = 1 then p else 1 - p := fun z => by
    rw [← Finset.mul_sum, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), mul_one]
  simp_rw [h1]
  rw [(Fintype.prod_sum (fun (_ : S) (b : ZMod 2) => if b = 1 then p else 1 - p)).symm]
  exact Finset.prod_eq_one fun _ _ => by rw [sum_zmod2]; simp

/-- Disjoint union of subsets corresponds to convolution of `subsetSumDist`. -/
lemma subsetSumDist_union {n k : ℕ} (g : Fin n → (Fin k → ZMod 2)) (p : ℝ)
    {S T : Finset (Fin n)} (hST : Disjoint S T) :
    subsetSumDist g p (S ∪ T) = convDist (subsetSumDist g p S) (subsetSumDist g p T) := by
  funext x
  unfold subsetSumDist convDist
  let e : (S → ZMod 2) × (T → ZMod 2) ≃ ((S ∪ T : Finset (Fin n)) → ZMod 2) :=
    { toFun := fun ⟨zS, zT⟩ j => if h : j.1 ∈ S then zS ⟨j.1, h⟩ else
        zT ⟨j.1, (Finset.mem_union.mp j.2).resolve_left h⟩
      invFun := fun z => (fun j => z ⟨j.1, Finset.mem_union_left T j.2⟩,
                          fun j => z ⟨j.1, Finset.mem_union_right S j.2⟩)
      left_inv := fun ⟨zS, zT⟩ => by
        apply Prod.ext
        · funext j; simp [j.2]
        · funext j
          have hnot : j.1 ∉ S := fun h => Finset.disjoint_left.mp hST h j.2
          simp [hnot]
      right_inv := fun z => by
        funext j; by_cases h : j.1 ∈ S <;> simp [h] }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hrhs : ∑ y : Fin k → ZMod 2,
      (∑ zS : S → ZMod 2, (∏ j : S, if zS j = 1 then p else 1 - p) *
        (if (∑ j : S, zS j • g j.1) = y then 1 else 0)) *
      (∑ zT : T → ZMod 2, (∏ j : T, if zT j = 1 then p else 1 - p) *
        (if (∑ j : T, zT j • g j.1) = x + y then 1 else 0)) =
      ∑ zS : S → ZMod 2, ∑ zT : T → ZMod 2,
        ((∏ j : S, if zS j = 1 then p else 1 - p) * (∏ j : T, if zT j = 1 then p else 1 - p)) *
        (if (∑ j : S, zS j • g j.1) + (∑ j : T, zT j • g j.1) = x then 1 else 0) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun zS _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun zT _ => ?_
    rw [Finset.sum_eq_single (∑ j : S, zS j • g j.1)]
    · simp only [↓reduceIte, mul_one]
      have hiff : ((∑ j : T, zT j • g j.1) = x + ∑ j : S, zS j • g j.1) ↔
          ((∑ j : S, zS j • g j.1) + (∑ j : T, zT j • g j.1) = x) := by
        constructor
        · intro h; rw [h, add_comm x, ← add_assoc, add_self_vec, zero_add]
        · intro h; rw [← h, add_comm (∑ j : S, _), add_assoc, add_self_vec, add_zero]
      by_cases h : (∑ j : S, zS j • g j.1) + (∑ j : T, zT j • g j.1) = x
      · rw [if_pos (hiff.mpr h), if_pos h]; ring
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]; ring
    · intro y _ hne
      have hne' : (∑ j : S, zS j • g j.1) ≠ y := Ne.symm hne
      rw [if_neg hne']; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrhs]
  refine Finset.sum_congr rfl fun zS _ => Finset.sum_congr rfl fun zT _ => ?_
  -- Split subtype products and sums over S ∪ T into S and T
  let eElem : (S ⊕ T) ≃ (S ∪ T : Finset (Fin n)) :=
    { toFun := fun s => match s with
        | Sum.inl j => ⟨j.1, Finset.mem_union_left T j.2⟩
        | Sum.inr j => ⟨j.1, Finset.mem_union_right S j.2⟩
      invFun := fun j => if h : j.1 ∈ S then Sum.inl ⟨j.1, h⟩
        else Sum.inr ⟨j.1, (Finset.mem_union.mp j.2).resolve_left h⟩
      left_inv := fun s => by
        cases s with
        | inl j => simp [j.2]
        | inr j =>
          have hnot : j.1 ∉ S := fun h => Finset.disjoint_left.mp hST h j.2
          simp [hnot]
      right_inv := fun j => by
        by_cases h : j.1 ∈ S <;> simp [h] }
  have hprod : (∏ j : (S ∪ T : Finset (Fin n)), if e (zS, zT) j = 1 then p else 1 - p) =
      (∏ j : S, if zS j = 1 then p else 1 - p) * (∏ j : T, if zT j = 1 then p else 1 - p) := by
    rw [← Fintype.prod_equiv eElem _ _ (fun _ => rfl), Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => by simp [e, eElem, j.2]
    · refine Finset.prod_congr rfl fun j _ => by
        have hnot : j.1 ∉ S := fun h => Finset.disjoint_left.mp hST h j.2
        simp [e, eElem, hnot]
  have hsum : (∑ j : (S ∪ T : Finset (Fin n)), e (zS, zT) j • g j.1) =
      (∑ j : S, zS j • g j.1) + (∑ j : T, zT j • g j.1) := by
    rw [← Fintype.sum_equiv eElem _ _ (fun _ => rfl), Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => by simp [e, eElem, j.2]
    · refine Finset.sum_congr rfl fun j _ => by
        have hnot : j.1 ∉ S := fun h => Finset.disjoint_left.mp hST h j.2
        simp [e, eElem, hnot]
  rw [hprod, hsum]

set_option maxHeartbeats 600000 in
/-- Entropy of `Y_S` is at most `|S| * h₂(p)`. -/
lemma finEntropy_subsetSumDist_le {n k : ℕ} (g : Fin n → (Fin k → ZMod 2)) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset (Fin n)) :
    finEntropy (subsetSumDist g p S) ≤ (S.card : ℝ) * InfoTheory.binaryEntropy p := by
  let Pz : (S → ZMod 2) → ℝ := fun z => ∏ j : S, if z j = 1 then p else 1 - p
  have hPz_nn : ∀ z, 0 ≤ Pz z := fun z => Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith
  have hmap : subsetSumDist g p S =
      fun x => ∑ z ∈ Finset.univ.filter (fun z : S → ZMod 2 => (∑ j : S, z j • g j.1) = x), Pz z := by
    funext x; unfold subsetSumDist; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun z _ => by split_ifs <;> simp [Pz]
  rw [hmap]
  refine le_trans (by convert finEntropy_map_le Pz hPz_nn (fun z : S → ZMod 2 => ∑ j : S, z j • g j.1)) ?_
  -- Entropy of i.i.d. Bern(p)^S is |S| * h₂(p)
  have hprod_ent : ∀ (m : ℕ),
      finEntropy (fun z : Fin m → ZMod 2 => ∏ j : Fin m, if z j = 1 then p else 1 - p) =
        (m : ℝ) * InfoTheory.binaryEntropy p := by
    intro m
    induction m with
    | zero =>
      unfold finEntropy
      rw [Fintype.sum_unique]
      simp [InfoTheory.negPLogP, InfoTheory.log2]
    | succ m ih =>
      let e : (Fin m → ZMod 2) × ZMod 2 ≃ (Fin (m + 1) → ZMod 2) :=
        { toFun := fun q => Fin.snoc q.1 q.2
          invFun := fun z => (Fin.init z, z (Fin.last m))
          left_inv := fun ⟨z', zm⟩ => Prod.ext
            (funext fun j => by simp [Fin.init, Fin.snoc_castSucc]) (by simp [Fin.snoc_last])
          right_inv := Fin.snoc_init_self }
      have heq : finEntropy (fun z : Fin (m + 1) → ZMod 2 => ∏ j : Fin (m + 1), if z j = 1 then p else 1 - p) =
          finEntropy (fun q : (Fin m → ZMod 2) × ZMod 2 =>
            (∏ j : Fin m, if q.1 j = 1 then p else 1 - p) * (if q.2 = 1 then p else 1 - p)) := by
        unfold finEntropy
        rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
        refine Finset.sum_congr rfl fun q _ => ?_
        congr 1; dsimp [e]; rw [Fin.prod_univ_castSucc]; simp [Fin.snoc_castSucc, Fin.snoc_last]
      rw [heq, finEntropy_prod_eq_add_cond _ (fun q => mul_nonneg
        (Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith) (by split_ifs <;> linarith))]
      have hmarg : (fun z' : Fin m → ZMod 2 => ∑ zm : ZMod 2,
          (∏ j : Fin m, if z' j = 1 then p else 1 - p) * (if zm = 1 then p else 1 - p)) =
          fun z' => ∏ j : Fin m, if z' j = 1 then p else 1 - p := by
        funext z'; rw [← Finset.mul_sum, sum_zmod2]; simp
      rw [hmarg, ih]
      have hcond : finCondEntropy (fun q : ZMod 2 × (Fin m → ZMod 2) =>
          (∏ j : Fin m, if q.2 j = 1 then p else 1 - p) * (if q.1 = 1 then p else 1 - p)) =
          InfoTheory.binaryEntropy p := by
        unfold finCondEntropy
        have hsum_z' : ∑ z' : Fin m → ZMod 2, ∏ j : Fin m, (if z' j = 1 then p else 1 - p) = 1 := by
          rw [(Fintype.prod_sum (fun (_ : Fin m) (b : ZMod 2) => if b = 1 then p else 1 - p)).symm]
          exact Finset.prod_eq_one fun _ _ => by rw [sum_zmod2]; simp
        have hterm : ∀ z' : Fin m → ZMod 2,
            (let pb := ∑ a : ZMod 2, (∏ j : Fin m, if z' j = 1 then p else 1 - p) * (if a = 1 then p else 1 - p);
              if pb = 0 then 0 else pb * finEntropy (fun a : ZMod 2 => ((∏ j : Fin m, if z' j = 1 then p else 1 - p) * (if a = 1 then p else 1 - p)) / pb)) =
            (∏ j : Fin m, if z' j = 1 then p else 1 - p) * InfoTheory.binaryEntropy p := by
          intro z'
          have hpb : ∑ a : ZMod 2, (∏ j : Fin m, if z' j = 1 then p else 1 - p) * (if a = 1 then p else 1 - p) =
              ∏ j : Fin m, if z' j = 1 then p else 1 - p := by
            rw [← Finset.mul_sum, sum_zmod2]; simp
          dsimp only; rw [hpb]
          split_ifs with h0
          · simp [h0]
          · congr 1
            convert finEntropy_bernoulli_zmod2 hp0 hp1 using 1
            congr 1; funext a; exact mul_div_cancel_left₀ _ h0
        simp_rw [hterm, ← Finset.sum_mul, hsum_z', one_mul]
      rw [hcond, Nat.cast_add, Nat.cast_one]; ring
  let eS : (Fin S.card → ZMod 2) ≃ (S → ZMod 2) := Equiv.arrowCongr S.equivFin.symm (Equiv.refl _)
  have heqS : finEntropy Pz =
      finEntropy (fun z : Fin S.card → ZMod 2 => ∏ j : Fin S.card, if z j = 1 then p else 1 - p) := by
    unfold finEntropy
    rw [← Fintype.sum_equiv eS _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1; dsimp [Pz, eS]
    exact (Fintype.prod_equiv S.equivFin.symm _ _ (fun j => by simp)).symm
  rw [heqS, hprod_ent S.card]

/-- **Translation overlap lower bound for `subsetSumDist` (eq. (9)):**
If `R ⊆ S` is a recovery of `target` of size `ℓ = R.card ≥ 1`, then for `p ∈ (0, 1/2]`:
`1 - TV(Y_S, Y_S + target) ≥ √(p / (1 - p)) / (ℓ + 1) * (2 √(p (1 - p))) ^ ℓ`. -/
theorem one_sub_tvShift_subsetSumDist_ge {n k : ℕ} (g : Fin n → (Fin k → ZMod 2))
    (target : Fin k → ZMod 2) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    {S R : Finset (Fin n)} (hRS : R ⊆ S) (hRrec : IsRecovery g target R) (hRpos : 1 ≤ R.card) :
    Real.sqrt (p / (1 - p)) / ((R.card : ℝ) + 1) * (2 * Real.sqrt (p * (1 - p))) ^ R.card ≤
      1 - tvShift (subsetSumDist g p S) target := by
  -- Step 1: Data processing via S = R ∪ (S \ R)
  have hS_eq : S = R ∪ (S \ R) := (Finset.union_sdiff_of_subset hRS).symm
  have htv_le : tvShift (subsetSumDist g p S) target ≤ tvShift (subsetSumDist g p R) target := by
    rw [hS_eq, subsetSumDist_union g p Finset.disjoint_sdiff]
    calc tvShift (convDist (subsetSumDist g p R) (subsetSumDist g p (S \ R))) target
        ≤ tvShift (subsetSumDist g p R) target * tvShift (subsetSumDist g p (S \ R)) target :=
            tvShift_conv_le _ _ _
      _ ≤ tvShift (subsetSumDist g p R) target * 1 :=
            mul_le_mul_of_nonneg_left
              (tvShift_le_one _ (subsetSumDist_nonneg g hp0.le (by linarith) _) (subsetSumDist_sum_one g p _) _)
              (tvShift_nonneg _ _)
      _ = tvShift (subsetSumDist g p R) target := mul_one _
  -- Step 2: Complementing z ↦ z + 1 on R shifts ∑_{j ∈ R} z_j g_j by target
  let Pz : (R → ZMod 2) → ℝ := fun z => ∏ j : R, if z j = 1 then p else 1 - p
  have hPz_sum : ∑ z : R → ZMod 2, Pz z = 1 := by
    refine (Fintype.prod_sum (fun (_ : R) (b : ZMod 2) => if b = 1 then p else 1 - p)).symm.trans ?_
    exact Finset.prod_eq_one fun _ _ => by rw [sum_zmod2]; simp
  have hcomp_shift : ∀ z : R → ZMod 2,
      (∑ j : R, (z j + 1) • g j.1) = (∑ j : R, z j • g j.1) + target := by
    intro z
    simp_rw [add_smul, one_smul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_coe_sort R g]; exact hRrec
  have htv_R : tvShift (subsetSumDist g p R) target ≤
      (1 / 2 : ℝ) * ∑ z : R → ZMod 2, |Pz z - Pz (fun j => z j + 1)| := by
    unfold tvShift
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hdiff : ∀ x : Fin k → ZMod 2,
        subsetSumDist g p R x - subsetSumDist g p R (x + target) =
          ∑ z : R → ZMod 2, (Pz z - Pz (fun j => z j + 1)) *
            (if (∑ j : R, z j • g j.1) = x then 1 else 0) := by
      intro x
      unfold subsetSumDist
      have hshift_z : ∑ z : R → ZMod 2, Pz z * (if (∑ j : R, z j • g j.1) = x + target then 1 else 0) =
          ∑ z : R → ZMod 2, Pz (fun j => z j + 1) * (if (∑ j : R, z j • g j.1) = x then 1 else 0) := by
        let inv1 : (R → ZMod 2) ≃ (R → ZMod 2) :=
          { toFun := fun z j => z j + 1
            invFun := fun z j => z j + 1
            left_inv := fun z => by funext j; simp [add_assoc, InfoTheory.PaperProofs.LccCosetPivotal.zmod2_add_self]
            right_inv := fun z => by funext j; simp [add_assoc, InfoTheory.PaperProofs.LccCosetPivotal.zmod2_add_self] }
        rw [← Fintype.sum_equiv inv1 _ _ (fun _ => rfl)]
        refine Finset.sum_congr rfl fun z _ => ?_
        change Pz (fun j => z j + 1) * (if (∑ j : R, (z j + 1) • g j.1) = x + target then 1 else 0) =
          Pz (fun j => z j + 1) * (if (∑ j : R, z j • g j.1) = x then 1 else 0)
        rw [hcomp_shift z]
        have hiff : ((∑ j : R, z j • g j.1) + target = x + target) ↔ ((∑ j : R, z j • g j.1) = x) :=
          ⟨fun h => by simpa [add_add_cancel_vec] using congrArg (· + target) h, fun h => by rw [h]⟩
        by_cases h : (∑ j : R, z j • g j.1) = x
        · rw [if_pos (hiff.mpr h), if_pos h]
        · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
      change (∑ z : R → ZMod 2, Pz z * (if (∑ j : R, z j • g j.1) = x then 1 else 0)) -
          (∑ z : R → ZMod 2, Pz z * (if (∑ j : R, z j • g j.1) = x + target then 1 else 0)) = _
      rw [hshift_z, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => by ring
    calc ∑ x : Fin k → ZMod 2, |subsetSumDist g p R x - subsetSumDist g p R (x + target)|
        = ∑ x : Fin k → ZMod 2, |∑ z : R → ZMod 2, (Pz z - Pz (fun j => z j + 1)) *
            (if (∑ j : R, z j • g j.1) = x then 1 else 0)| :=
            Finset.sum_congr rfl fun x _ => by rw [hdiff x]
      _ ≤ ∑ x : Fin k → ZMod 2, ∑ z : R → ZMod 2,
            |(Pz z - Pz (fun j => z j + 1)) * (if (∑ j : R, z j • g j.1) = x then 1 else 0)| :=
            Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ z : R → ZMod 2, |Pz z - Pz (fun j => z j + 1)| := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            simp_rw [abs_mul]
            rw [← Finset.mul_sum]
            have h1 : ∑ x : Fin k → ZMod 2, |(if (∑ j : R, z j • g j.1) = x then (1 : ℝ) else 0)| = 1 := by
              rw [Finset.sum_eq_single (∑ j : R, z j • g j.1)]
              · simp
              · intro x _ hne
                have hne' : (∑ j : R, z j • g j.1) ≠ x := Ne.symm hne
                rw [if_neg hne']; simp
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [h1, mul_one]
  -- Step 3: 1 - (1/2) ∑ |Pz z - Pz (z + 1)| = ∑ min(Pz z, Pz (z + 1))
  have hmin_id : 1 - (1 / 2 : ℝ) * ∑ z : R → ZMod 2, |Pz z - Pz (fun j => z j + 1)| =
      ∑ z : R → ZMod 2, min (Pz z) (Pz (fun j => z j + 1)) := by
    have hsum_comp : ∑ z : R → ZMod 2, Pz (fun j => z j + 1) = 1 := by
      let inv1 : (R → ZMod 2) ≃ (R → ZMod 2) :=
        { toFun := fun z j => z j + 1
          invFun := fun z j => z j + 1
          left_inv := fun z => by funext j; simp [add_assoc, InfoTheory.PaperProofs.LccCosetPivotal.zmod2_add_self]
          right_inv := fun z => by funext j; simp [add_assoc, InfoTheory.PaperProofs.LccCosetPivotal.zmod2_add_self] }
      exact Fintype.sum_equiv inv1 _ _ (fun _ => rfl) |>.trans hPz_sum
    have hpt : ∀ z : R → ZMod 2,
        min (Pz z) (Pz (fun j => z j + 1)) =
          (1 / 2 : ℝ) * (Pz z + Pz (fun j => z j + 1) - |Pz z - Pz (fun j => z j + 1)|) := fun z => by
      rw [min_def]; split_ifs with h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [abs_of_pos (sub_pos.mpr (not_le.mp h))]; ring
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, hPz_sum, hsum_comp]
    ring
  -- Step 4: Identify ∑ min(Pz z, Pz (z+1)) with central_binom_overlap on Fin R.card
  let eR : (Fin R.card → ZMod 2) ≃ (R → ZMod 2) := Equiv.arrowCongr R.equivFin.symm (Equiv.refl _)
  have hPz_wt : ∀ z : Fin R.card → ZMod 2,
      Pz (eR z) = p ^ (InfoTheory.PaperProofs.LccCosetPivotal.wt z) *
        (1 - p) ^ (R.card - InfoTheory.PaperProofs.LccCosetPivotal.wt z) := by
    intro z
    have heq_prod : Pz (eR z) = ∏ i : Fin R.card, if z i = 1 then p else 1 - p :=
      (Fintype.prod_equiv R.equivFin.symm (fun i => if z i = 1 then p else 1 - p)
        (fun j : R => if eR z j = 1 then p else 1 - p) (fun j => by simp [eR])).symm
    rw [heq_prod]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin R.card => z j = 1)]
    have h1 : (Finset.univ.filter (fun j : Fin R.card => z j = 1)).card =
        InfoTheory.PaperProofs.LccCosetPivotal.wt z := by
      congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => by rw [h]; decide, fun h => zmod2_eq_one_of_ne_zero h⟩
    have h2 : (Finset.univ.filter (fun j : Fin R.card => ¬ z j = 1)).card =
        R.card - InfoTheory.PaperProofs.LccCosetPivotal.wt z := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin R.card))) (fun j => z j = 1)
      rw [Finset.card_univ, Fintype.card_fin, h1] at htot
      omega
    have hp1' : ∏ j ∈ Finset.univ.filter (fun j : Fin R.card => z j = 1), (if z j = 1 then p else 1 - p) =
        p ^ InfoTheory.PaperProofs.LccCosetPivotal.wt z := by
      rw [Finset.prod_congr rfl (fun j hj => by rw [if_pos (Finset.mem_filter.mp hj).2]),
          Finset.prod_const, h1]
    have hp2' : ∏ j ∈ Finset.univ.filter (fun j : Fin R.card => ¬ z j = 1), (if z j = 1 then p else 1 - p) =
        (1 - p) ^ (R.card - InfoTheory.PaperProofs.LccCosetPivotal.wt z) := by
      rw [Finset.prod_congr rfl (fun j hj => by rw [if_neg (Finset.mem_filter.mp hj).2]),
          Finset.prod_const, h2]
    rw [hp1', hp2']
  have hPz_comp : ∀ z : Fin R.card → ZMod 2,
      Pz (fun j => eR z j + 1) = p ^ (R.card - InfoTheory.PaperProofs.LccCosetPivotal.wt z) *
        (1 - p) ^ (InfoTheory.PaperProofs.LccCosetPivotal.wt z) := by
    intro z
    have heq : (fun j => eR z j + 1) = eR (fun i => z i + 1) := by funext j; simp [eR]
    rw [heq, hPz_wt]
    have hwt_comp : InfoTheory.PaperProofs.LccCosetPivotal.wt (fun i => z i + 1) =
        R.card - InfoTheory.PaperProofs.LccCosetPivotal.wt z := by
      unfold InfoTheory.PaperProofs.LccCosetPivotal.wt
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin R.card))) (fun i => z i ≠ 0)
      rw [Finset.card_univ, Fintype.card_fin] at htot
      have hfilt : Finset.univ.filter (fun i : Fin R.card => z i + 1 ≠ 0) =
          Finset.univ.filter (fun i : Fin R.card => ¬ z i ≠ 0) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        generalize z i = a; revert a; decide
      rw [hfilt]; omega
    have hwt_le : InfoTheory.PaperProofs.LccCosetPivotal.wt z ≤ R.card := by
      simpa [InfoTheory.PaperProofs.LccCosetPivotal.wt] using
        Finset.card_le_univ (Finset.univ.filter (fun j : Fin R.card => z j ≠ 0))
    rw [hwt_comp, Nat.sub_sub_self hwt_le]
  have hsum_eq : ∑ z : R → ZMod 2, min (Pz z) (Pz (fun j => z j + 1)) =
      ∑ z : Fin R.card → ZMod 2,
        min (p ^ (InfoTheory.PaperProofs.LccCosetPivotal.wt z) *
              (1 - p) ^ (R.card - InfoTheory.PaperProofs.LccCosetPivotal.wt z))
            (p ^ (R.card - InfoTheory.PaperProofs.LccCosetPivotal.wt z) *
              (1 - p) ^ (InfoTheory.PaperProofs.LccCosetPivotal.wt z)) := by
    rw [← Fintype.sum_equiv eR _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun z _ => by rw [hPz_wt z, hPz_comp z]
  have hcb := central_binom_overlap hp0 hp1 hRpos
  linarith

/-! ### Change of Measure on Good Survivor Event & Disjoint-View Variational Contradiction -/

/-- **Single-view expected translation overlap lower bound (eqs. (8)–(9)):**
For a view `V ⊆ Fin n` of size `1 ≤ |V| ≤ q` with spanning probability `P_s(V) ≥ c > 0`
at `s ∈ (0, 1)`, and `t ∈ (0, 1)`, `p ∈ (0, 1/2]`:
if `q` is large enough that `s(1 - s) / q^(1/3) + √(s / (1 - s)) / q^(1/6) ≤ c / 2`, then
`E_{B ~ Bern(t)^V}[1 - TV(Y_B, Y_B + target)] ≥
  (c / 2) * (√(p / (1 - p)) / (q + 1)) * exp(-q * varDenom s t p - (C_{s,t} + Γ(p)) * q^(2/3))`. -/
theorem single_view_overlap_lower_bound {n k q : ℕ} (hq : 1 ≤ q)
    (g : Fin n → (Fin k → ZMod 2)) (target : Fin k → ZMod 2) (htarget : target ≠ 0)
    (V : Finset (Fin n)) (hVm : V.card ≤ q)
    {s t p c : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hc0 : 0 < c)
    (hspan : c ≤ retainExpectation V s (fun S => if InColumnSpan g target S then 1 else 0))
    (hq_large : s * (1 - s) / (q : ℝ) ^ ((1 : ℝ) / 3) +
      Real.sqrt (s / (1 - s)) / (q : ℝ) ^ ((1 : ℝ) / 6) ≤ c / 2) :
    let Cst := |Real.log (t * (1 - s) / (s * (1 - t)))|
    (c / 2) * (Real.sqrt (p / (1 - p)) / ((q : ℝ) + 1)) *
      Real.exp (-(q : ℝ) * varDenom s t p - (Cst + bhattExp p) * (q : ℝ) ^ ((2 : ℝ) / 3)) ≤
      retainExpectation V t (fun S => 1 - tvShift (subsetSumDist g p S) target) := by
  intro Cst
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h1ms : 0 < 1 - s := by linarith
  have h1mt : 0 < 1 - t := by linarith
  have h1mp : 0 < 1 - p := by linarith
  let A : Finset (Fin n) → Prop := InColumnSpan g target
  let F : Finset (Fin n) → ℕ := pivotalSurvivorCount A
  let G : Finset (Fin n) → Prop := fun S =>
    A S ∧ |(S.card : ℝ) - s * (V.card : ℝ)| ≤ (q : ℝ) ^ ((2 : ℝ) / 3) ∧
      (F S : ℝ) ≤ (q : ℝ) ^ ((2 : ℝ) / 3)
  -- Step 1: Chebyshev bound Pr_s[||S| - s |V|| > q^(2/3)] ≤ s(1-s) / q^(1/3)
  have hcheb : retainExpectation V s
        (fun S => if (q : ℝ) ^ ((2 : ℝ) / 3) < |(S.card : ℝ) - s * (V.card : ℝ)| then 1 else 0) ≤
      s * (1 - s) / (q : ℝ) ^ ((1 : ℝ) / 3) := by
    have hvar := retainExpectation_centered_card_variance V s
    have hq43 : 0 < ((q : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := by positivity
    have hmark : ((q : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 *
        retainExpectation V s
          (fun S => if (q : ℝ) ^ ((2 : ℝ) / 3) < |(S.card : ℝ) - s * (V.card : ℝ)| then 1 else 0) ≤
        retainExpectation V s (fun S => ((S.card : ℝ) - s * (V.card : ℝ)) ^ 2) := by
      unfold retainExpectation
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ => ?_
      have hw : 0 ≤ ∏ j ∈ V, if j ∈ S then s else 1 - s :=
        Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ hw
      dsimp only
      split_ifs with hgt
      · rw [mul_one, ← sq_abs ((S.card : ℝ) - s * (V.card : ℝ))]
        exact pow_le_pow_left₀ (by positivity) hgt.le 2
      · rw [mul_zero]; exact sq_nonneg _
    rw [hvar] at hmark
    have hle1 : retainExpectation V s
        (fun S => if (q : ℝ) ^ ((2 : ℝ) / 3) < |(S.card : ℝ) - s * (V.card : ℝ)| then 1 else 0) ≤
        (V.card : ℝ) * s * (1 - s) / ((q : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 :=
      (le_div_iff₀' hq43).mpr hmark
    refine le_trans hle1 ?_
    have hVm' : (V.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hVm
    have hpow : ((q : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 = (q : ℝ) * (q : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
      conv_rhs => lhs; rw [← Real.rpow_one (q : ℝ)]
      rw [← Real.rpow_add hq_pos]
      congr 1; norm_num
    rw [hpow]
    calc (V.card : ℝ) * s * (1 - s) / ((q : ℝ) * (q : ℝ) ^ ((1 : ℝ) / 3))
        ≤ (q : ℝ) * s * (1 - s) / ((q : ℝ) * (q : ℝ) ^ ((1 : ℝ) / 3)) :=
            div_le_div_of_nonneg_right (by nlinarith [mul_pos hs0 h1ms]) (by positivity)
      _ = s * (1 - s) / (q : ℝ) ^ ((1 : ℝ) / 3) := by
            field_simp [hq_pos.ne', (Real.rpow_pos_of_pos hq_pos _).ne']
  -- Step 2: Markov + Lemma 4 gives Pr_s[F(S) > q^(2/3)] ≤ √(s / (1-s)) / q^(1/6)
  have hmarkF : retainExpectation V s
        (fun S => if (q : ℝ) ^ ((2 : ℝ) / 3) < (F S : ℝ) then 1 else 0) ≤
      Real.sqrt (s / (1 - s)) / (q : ℝ) ^ ((1 : ℝ) / 6) := by
    have hcs := retainExpectation_pivotal_survivors_le V s hs0.le hs1 A
      (fun _ _ hsub h => inColumnSpan_mono g target hsub h)
    set P := retainExpectation V s (fun S => if A S then 1 else 0)
    have hP0 : 0 ≤ P := by
      dsimp [P]; unfold retainExpectation
      exact Finset.sum_nonneg fun S _ =>
        mul_nonneg (Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith) (by dsimp only; split_ifs <;> norm_num)
    have hP1 : P ≤ 1 := by
      have hone : retainExpectation V s (fun _ => 1) = 1 := by
        simpa using retainExpectation_disjoint_miss V s ∅ (by simp) (by simp)
      rw [← hone]; dsimp [P]; unfold retainExpectation
      refine Finset.sum_le_sum fun S _ =>
        mul_le_mul_of_nonneg_left (by dsimp only; split_ifs <;> norm_num)
          (Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith)
    have hEF_le : retainExpectation V s (fun S => (F S : ℝ)) ≤
        Real.sqrt (q : ℝ) * Real.sqrt (s / (1 - s)) := by
      refine le_trans hcs ?_
      have hPprod : P * (1 - P) ≤ 1 := by nlinarith
      have hVm' : (V.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hVm
      have hrad : (V.card : ℝ) * s * (1 - s) * P * (1 - P) ≤ (q : ℝ) * s * (1 - s) := by
        have h1 : (V.card : ℝ) * s * (1 - s) * (P * (1 - P)) ≤ (V.card : ℝ) * s * (1 - s) * 1 :=
          mul_le_mul_of_nonneg_left hPprod (by positivity)
        have h2 : (V.card : ℝ) * s * (1 - s) ≤ (q : ℝ) * s * (1 - s) := by nlinarith [mul_pos hs0 h1ms]
        linarith
      have hsq := Real.sqrt_le_sqrt hrad
      have hdiv_eq : Real.sqrt ((q : ℝ) * s * (1 - s)) / (1 - s) =
          Real.sqrt (q : ℝ) * Real.sqrt (s / (1 - s)) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul hq_pos.le,
            Real.sqrt_div hs0.le]
        have hsq1ms : Real.sqrt (1 - s) * Real.sqrt (1 - s) = 1 - s := Real.mul_self_sqrt h1ms.le
        field_simp [(Real.sqrt_pos.mpr h1ms).ne', h1ms.ne']
        nlinarith [hsq1ms]
      rw [← hdiv_eq]
      exact div_le_div_of_nonneg_right hsq h1ms.le
    have hq23 : 0 < (q : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hq_pos _
    have hmark : (q : ℝ) ^ ((2 : ℝ) / 3) *
        retainExpectation V s (fun S => if (q : ℝ) ^ ((2 : ℝ) / 3) < (F S : ℝ) then 1 else 0) ≤
        retainExpectation V s (fun S => (F S : ℝ)) := by
      unfold retainExpectation
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ => ?_
      have hw : 0 ≤ ∏ j ∈ V, if j ∈ S then s else 1 - s :=
        Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ hw
      dsimp only
      split_ifs with hgt
      · linarith
      · rw [mul_zero]; exact Nat.cast_nonneg _
    have hle1 := (le_div_iff₀' hq23).mpr (le_trans hmark hEF_le)
    refine le_trans hle1 (le_of_eq ?_)
    rw [Real.sqrt_eq_rpow]
    have hpow : (q : ℝ) ^ ((1 : ℝ) / 2) / (q : ℝ) ^ ((2 : ℝ) / 3) =
        ((q : ℝ) ^ ((1 : ℝ) / 6))⁻¹ := by
      rw [← Real.rpow_sub hq_pos, ← Real.rpow_neg hq_pos.le]
      congr 1; norm_num
    rw [mul_div_right_comm, hpow, inv_mul_eq_div]
  -- Step 3: Union bound gives Pr_s(G) ≥ c / 2
  have hPG_ge : c / 2 ≤ retainExpectation V s (fun S => if G S then 1 else 0) := by
    have hunion : retainExpectation V s (fun S => if A S then 1 else 0) ≤
        retainExpectation V s (fun S => if G S then 1 else 0) +
        retainExpectation V s (fun S => if (q : ℝ) ^ ((2 : ℝ) / 3) < |(S.card : ℝ) - s * (V.card : ℝ)| then 1 else 0) +
        retainExpectation V s (fun S => if (q : ℝ) ^ ((2 : ℝ) / 3) < (F S : ℝ) then 1 else 0) := by
      unfold retainExpectation
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun S _ => ?_
      have hw : 0 ≤ ∏ j ∈ V, if j ∈ S then s else 1 - s :=
        Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith
      rw [← mul_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hw
      dsimp [G]
      by_cases hA : A S
      · by_cases h1 : |(S.card : ℝ) - s * (V.card : ℝ)| ≤ (q : ℝ) ^ ((2 : ℝ) / 3)
        · by_cases h2 : (F S : ℝ) ≤ (q : ℝ) ^ ((2 : ℝ) / 3)
          · simp [hA, h1, h2, not_lt.mpr h1, not_lt.mpr h2]
          · simp [hA, h1, h2, not_lt.mpr h1, not_le.mp h2]
        · simp [hA, h1, not_le.mp h1]; split_ifs <;> norm_num
      · simp [hA]; split_ifs <;> norm_num
    linarith
  -- Step 4: For every S ∈ G with S ⊆ V:
  -- (a) likelihood ratio P_t(S) / P_s(S) ≥ exp(-q D(s‖t) - Cst q^(2/3))
  -- (b) overlap 1 - TV(Y_S, Y_S + target) ≥ √(p/(1-p)) / (q+1) * exp(-(s/2) q Γ(p) - Γ(p) q^(2/3))
  have hterm : ∀ S ∈ V.powerset,
      (if G S then (∏ j ∈ V, if j ∈ S then s else 1 - s) *
        ((Real.sqrt (p / (1 - p)) / ((q : ℝ) + 1)) *
          Real.exp (-(q : ℝ) * varDenom s t p - (Cst + bhattExp p) * (q : ℝ) ^ ((2 : ℝ) / 3)))
       else 0) ≤
      (∏ j ∈ V, if j ∈ S then t else 1 - t) * (1 - tvShift (subsetSumDist g p S) target) := by
    intro S hSV
    have hsub : S ⊆ V := Finset.mem_powerset.mp hSV
    by_cases hGS : G S
    · rw [if_pos hGS]
      -- Likelihood ratio identity
      have hprod_eq : ∀ r : ℝ, (∏ j ∈ V, if j ∈ S then r else 1 - r) =
          r ^ S.card * (1 - r) ^ (V.card - S.card) := fun r => by
        rw [← Finset.prod_filter_mul_prod_filter_not V (fun j => j ∈ S)]
        have hf1 : V.filter (fun j => j ∈ S) = S := by
          ext j; simp only [Finset.mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
        have hf2 : (V.filter (fun j => ¬ j ∈ S)).card = V.card - S.card := by
          have := Finset.card_filter_add_card_filter_not (s := V) (fun j => j ∈ S)
          rw [hf1] at this; omega
        have hp1' : ∏ j ∈ V.filter (fun j => j ∈ S), (if j ∈ S then r else 1 - r) = r ^ S.card := by
          rw [Finset.prod_congr rfl (fun j hj => if_pos (Finset.mem_filter.mp hj).2), Finset.prod_const, hf1]
        have hp2' : ∏ j ∈ V.filter (fun j => ¬ j ∈ S), (if j ∈ S then r else 1 - r) = (1 - r) ^ (V.card - S.card) := by
          rw [Finset.prod_congr rfl (fun j hj => if_neg (Finset.mem_filter.mp hj).2), Finset.prod_const, hf2]
        rw [hp1', hp2']
      have hlr : (∏ j ∈ V, if j ∈ S then s else 1 - s) *
          Real.exp (-(V.card : ℝ) * bernoulliKL s t - Cst * (q : ℝ) ^ ((2 : ℝ) / 3)) ≤
          (∏ j ∈ V, if j ∈ S then t else 1 - t) := by
        rw [hprod_eq s, hprod_eq t]
        have hpos_s : 0 < s ^ S.card * (1 - s) ^ (V.card - S.card) := by positivity
        have hpos_t : 0 < t ^ S.card * (1 - t) ^ (V.card - S.card) := by positivity
        rw [← Real.exp_log hpos_s, ← Real.exp_log hpos_t, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        rw [Real.log_mul (pow_pos hs0 _).ne' (pow_pos h1ms _).ne',
            Real.log_mul (pow_pos ht0 _).ne' (pow_pos h1mt _).ne',
            Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow,
            Nat.cast_sub (Finset.card_le_card hsub)]
        have hkl_exp : (S.card : ℝ) * Real.log t + ((V.card : ℝ) - S.card) * Real.log (1 - t) -
            ((S.card : ℝ) * Real.log s + ((V.card : ℝ) - S.card) * Real.log (1 - s)) =
            -(V.card : ℝ) * bernoulliKL s t +
              ((S.card : ℝ) - s * (V.card : ℝ)) * Real.log (t * (1 - s) / (s * (1 - t))) := by
          unfold bernoulliKL
          rw [Real.log_div hs0.ne' ht0.ne', Real.log_div h1ms.ne' h1mt.ne',
              Real.log_div (mul_pos ht0 h1ms).ne' (mul_pos hs0 h1mt).ne',
              Real.log_mul ht0.ne' h1ms.ne', Real.log_mul hs0.ne' h1mt.ne']
          ring
        have habs_le : -Cst * (q : ℝ) ^ ((2 : ℝ) / 3) ≤
            ((S.card : ℝ) - s * (V.card : ℝ)) * Real.log (t * (1 - s) / (s * (1 - t))) := by
          have h1 : |((S.card : ℝ) - s * (V.card : ℝ)) * Real.log (t * (1 - s) / (s * (1 - t)))| ≤
              Cst * (q : ℝ) ^ ((2 : ℝ) / 3) := by
            rw [abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_left hGS.2.1 (abs_nonneg _)
          linarith [(abs_le.mp h1).1]
        linarith
      -- Overlap bound on S ∈ G: pick shortest recovery R ⊆ S
      obtain ⟨R, hRS, hRrec, hRcard⟩ := exists_recovery_of_inColumnSpan g target hGS.1
      have hRpos : 1 ≤ R.card := by
        by_contra h0
        have hRe : R = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hRe] at hRrec
        exact htarget (by simpa [IsRecovery] using hRrec.symm)
      have hcoset := two_mul_minRecoveryLen_le g target S hGS.1
      have hR_ub : (R.card : ℝ) ≤ (s * (V.card : ℝ)) / 2 + (q : ℝ) ^ ((2 : ℝ) / 3) := by
        have h1 : 2 * (R.card : ℝ) ≤ (S.card : ℝ) + (F S : ℝ) := by
          rw [hRcard]; exact_mod_cast hcoset
        have hS_ub : (S.card : ℝ) ≤ s * (V.card : ℝ) + (q : ℝ) ^ ((2 : ℝ) / 3) := by
          linarith [(abs_le.mp hGS.2.1).2]
        linarith [hGS.2.2]
      have hR_le_q : (R.card : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast le_trans (Finset.card_le_card (hRS.trans hsub)) hVm
      have hoverlap := one_sub_tvShift_subsetSumDist_ge g target hp0 hp1 hRS hRrec hRpos
      have hoverlap2 : Real.sqrt (p / (1 - p)) / ((q : ℝ) + 1) *
          Real.exp (-((s * (V.card : ℝ)) / 2 + (q : ℝ) ^ ((2 : ℝ) / 3)) * bhattExp p) ≤
          1 - tvShift (subsetSumDist g p S) target := by
        refine le_trans ?_ hoverlap
        have h2sq_pos : 0 < 2 * Real.sqrt (p * (1 - p)) := by positivity
        have hpow_eq : (2 * Real.sqrt (p * (1 - p))) ^ R.card =
            Real.exp (-(R.card : ℝ) * bhattExp p) := by
          unfold bhattExp
          conv_lhs => rw [← Real.exp_log h2sq_pos, ← Real.exp_nat_mul]
          congr 1; ring
        rw [hpow_eq]
        refine mul_le_mul ?_ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
        · exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (by linarith)
        · have hG_nn := bhattExp_nonneg hp0 hp1
          nlinarith
      -- Replace V.card ≤ q in both D(s‖t) ≥ 0 and (s/2) Γ(p) ≥ 0
      have hD_nn := bernoulliKL_nonneg hs0 hs1 ht0 ht1
      have hG_nn := bhattExp_nonneg hp0 hp1
      have hVm' : (V.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hVm
      have hexp_le : Real.exp (-(q : ℝ) * varDenom s t p - (Cst + bhattExp p) * (q : ℝ) ^ ((2 : ℝ) / 3)) ≤
          Real.exp (-(V.card : ℝ) * bernoulliKL s t - Cst * (q : ℝ) ^ ((2 : ℝ) / 3)) *
          Real.exp (-((s * (V.card : ℝ)) / 2 + (q : ℝ) ^ ((2 : ℝ) / 3)) * bhattExp p) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        unfold varDenom
        have h1 : (V.card : ℝ) * bernoulliKL s t ≤ (q : ℝ) * bernoulliKL s t :=
          mul_le_mul_of_nonneg_right hVm' hD_nn
        have h2 : (V.card : ℝ) * ((s / 2) * bhattExp p) ≤ (q : ℝ) * ((s / 2) * bhattExp p) :=
          mul_le_mul_of_nonneg_right hVm' (by positivity)
        linarith
      have hprod_s_nn : 0 ≤ ∏ j ∈ V, if j ∈ S then s else 1 - s :=
        Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith
      calc (∏ j ∈ V, if j ∈ S then s else 1 - s) *
            ((Real.sqrt (p / (1 - p)) / ((q : ℝ) + 1)) *
              Real.exp (-(q : ℝ) * varDenom s t p - (Cst + bhattExp p) * (q : ℝ) ^ ((2 : ℝ) / 3)))
          ≤ (∏ j ∈ V, if j ∈ S then s else 1 - s) *
            ((Real.sqrt (p / (1 - p)) / ((q : ℝ) + 1)) *
              (Real.exp (-(V.card : ℝ) * bernoulliKL s t - Cst * (q : ℝ) ^ ((2 : ℝ) / 3)) *
                Real.exp (-((s * (V.card : ℝ)) / 2 + (q : ℝ) ^ ((2 : ℝ) / 3)) * bhattExp p))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hprod_s_nn
        _ = ((∏ j ∈ V, if j ∈ S then s else 1 - s) *
              Real.exp (-(V.card : ℝ) * bernoulliKL s t - Cst * (q : ℝ) ^ ((2 : ℝ) / 3))) *
            (Real.sqrt (p / (1 - p)) / ((q : ℝ) + 1) *
              Real.exp (-((s * (V.card : ℝ)) / 2 + (q : ℝ) ^ ((2 : ℝ) / 3)) * bhattExp p)) := by ring
        _ ≤ (∏ j ∈ V, if j ∈ S then t else 1 - t) * (1 - tvShift (subsetSumDist g p S) target) :=
              mul_le_mul hlr hoverlap2 (by positivity)
                (Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith)
    · rw [if_neg hGS]
      exact mul_nonneg (Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith)
        (sub_nonneg.mpr (tvShift_le_one _ (subsetSumDist_nonneg g hp0.le (by linarith) _)
          (subsetSumDist_sum_one g p _) _))
  -- Sum over S ∈ V.powerset
  have hsum := Finset.sum_le_sum hterm
  have hlhs_eq : ∑ S ∈ V.powerset,
      (if G S then (∏ j ∈ V, if j ∈ S then s else 1 - s) *
        ((Real.sqrt (p / (1 - p)) / ((q : ℝ) + 1)) *
          Real.exp (-(q : ℝ) * varDenom s t p - (Cst + bhattExp p) * (q : ℝ) ^ ((2 : ℝ) / 3)))
       else 0) =
      retainExpectation V s (fun S => if G S then 1 else 0) *
        ((Real.sqrt (p / (1 - p)) / ((q : ℝ) + 1)) *
          Real.exp (-(q : ℝ) * varDenom s t p - (Cst + bhattExp p) * (q : ℝ) ^ ((2 : ℝ) / 3))) := by
    unfold retainExpectation
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => by
      by_cases hG : G S <;> simp [hG] <;> ring
  rw [hlhs_eq] at hsum
  refine le_trans ?_ hsum
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right hPG_ge (by positivity)

set_option maxHeartbeats 600000 in
/-- **Disjoint-views biased-sum TV upper bound (eq. (10)):**
If `V₁, …, V_M ⊆ Fin n` are pairwise disjoint views for `target` such that each view has
`E_{B ~ Bern(t)^{V_r}}[1 - TV(Y_{B ∩ V_r}, Y_{B ∩ V_r} + target)] ≥ ω₀`, then
`E_{B ~ Bern(t)^n}[TV(Y_B, Y_B + target)] ≤ exp(-M * ω₀)`. -/
theorem disjoint_views_tv_exp_bound {n k M : ℕ} (g : Fin n → (Fin k → ZMod 2))
    (target : Fin k → ZMod 2) {t p ω₀ : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (V : Fin M → Finset (Fin n))
    (hdisj : Pairwise (fun r₁ r₂ => Disjoint (V r₁) (V r₂)))
    (hω : ∀ r : Fin M, ω₀ ≤ retainExpectation (V r) t (fun S => 1 - tvShift (subsetSumDist g p S) target)) :
    retainExpectation (Finset.univ : Finset (Fin n)) t
        (fun B => tvShift (subsetSumDist g p B) target) ≤
      Real.exp (-(M : ℝ) * ω₀) := by
  -- Helper: factorization of retainExpectation on disjoint subsets
  have hfactor : ∀ (U W : Finset (Fin n)) (f1 f2 : Finset (Fin n) → ℝ),
      Disjoint U W →
      retainExpectation (U ∪ W) t (fun A => f1 (A ∩ U) * f2 (A ∩ W)) =
        retainExpectation U t f1 * retainExpectation W t f2 := by
    intro U W f1 f2 hUW
    induction U using Finset.induction_on generalizing f1 with
    | empty =>
      simp only [Finset.empty_union, Finset.inter_empty, retainExpectation, Finset.powerset_empty,
        Finset.sum_singleton, Finset.prod_empty, one_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      rw [Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hS)]; ring
    | @insert x U hx ih =>
      have hxW : x ∉ W := fun h => Finset.disjoint_left.mp hUW (Finset.mem_insert_self x U) h
      have hUW' : Disjoint U W := Finset.disjoint_of_subset_left (Finset.subset_insert x U) hUW
      have hxUW : x ∉ U ∪ W := by simp [hx, hxW]
      have hstep : ∀ (T : Finset (Fin n)) (y : Fin n) (hy : y ∉ T) (h : Finset (Fin n) → ℝ),
          retainExpectation (insert y T) t h =
            (1 - t) * retainExpectation T t h + t * retainExpectation T t (fun S => h (insert y S)) := by
        intro T y hy h
        unfold retainExpectation
        have hpi := Finset.sum_powerset_insert (s := T) (a := y)
          (f := fun S => (∏ i ∈ insert y T, if i ∈ S then t else 1 - t) * h S) hy
        rw [hpi, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hyS : y ∉ S := fun hm => hy (Finset.mem_powerset.mp hS hm)
        have hprod : (∏ j ∈ T, if j ∈ insert y S then t else 1 - t) =
            ∏ j ∈ T, if j ∈ S then t else 1 - t :=
          Finset.prod_congr rfl fun j hj => by
            have hne : j ≠ y := fun heq => hy (heq ▸ hj); simp [Finset.mem_insert, hne]
        rw [Finset.prod_insert hy, Finset.prod_insert hy, hprod]
        simp only [hyS, ite_false, Finset.mem_insert_self, ite_true]; ring
      rw [Finset.insert_union, hstep (U ∪ W) x hxUW, hstep U x hx]
      have h1 : retainExpectation (U ∪ W) t (fun A => f1 (A ∩ insert x U) * f2 (A ∩ W)) =
          retainExpectation U t f1 * retainExpectation W t f2 := by
        rw [← ih f1 hUW']; unfold retainExpectation
        refine Finset.sum_congr rfl fun A hA => ?_
        have hxA : x ∉ A := fun hm => hxUW (Finset.mem_powerset.mp hA hm)
        have hAi : A ∩ insert x U = A ∩ U := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨hA', h⟩ => ⟨hA', h.resolve_left (fun heq => hxA (heq ▸ hA'))⟩,
                 fun ⟨hA', hU⟩ => ⟨hA', Or.inr hU⟩⟩
        dsimp only; rw [hAi]
      have h2 : retainExpectation (U ∪ W) t (fun A => f1 (insert x A ∩ insert x U) * f2 (insert x A ∩ W)) =
          retainExpectation U t (fun S => f1 (insert x S)) * retainExpectation W t f2 := by
        rw [← ih (fun S => f1 (insert x S)) hUW']; unfold retainExpectation
        refine Finset.sum_congr rfl fun A hA => ?_
        have hAi : insert x A ∩ insert x U = insert x (A ∩ U) := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert]; tauto
        have hAW : insert x A ∩ W = A ∩ W := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert]
          exact ⟨fun ⟨h, hW'⟩ => ⟨h.resolve_left (fun heq => hxW (heq ▸ hW')), hW'⟩,
                 fun ⟨hA', hW'⟩ => ⟨Or.inr hA', hW'⟩⟩
        dsimp only; rw [hAi, hAW]
      rw [h1, h2]; ring
  -- Pointwise for every B ⊆ univ: TV(Y_B, Y_B + target) ≤ ∏ r : Fin M, TV(Y_{B ∩ V r}, Y_{B ∩ V r} + target)
  have hpt : ∀ B : Finset (Fin n),
      tvShift (subsetSumDist g p B) target ≤
        ∏ r : Fin M, tvShift (subsetSumDist g p (B ∩ V r)) target := by
    intro B
    -- Induct over Finset (Fin M)
    have hsub : ∀ (I : Finset (Fin M)),
        tvShift (subsetSumDist g p B) target ≤
          (∏ r ∈ I, tvShift (subsetSumDist g p (B ∩ V r)) target) *
          tvShift (subsetSumDist g p (B \ I.biUnion V)) target := by
      intro I
      induction I using Finset.induction_on with
      | empty => simp
      | @insert r I hr ih =>
        rw [Finset.prod_insert hr, Finset.biUnion_insert]
        have hdisj_r : Disjoint (B ∩ V r) (B \ (V r ∪ I.biUnion V)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rw [Finset.mem_inter] at hx1; rw [Finset.mem_sdiff] at hx2
          exact hx2.2 (Finset.mem_union_left _ hx1.2)
        have hunion_eq : B \ I.biUnion V = (B ∩ V r) ∪ (B \ (V r ∪ I.biUnion V)) := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion]
          constructor
          · rintro ⟨hxB, hxI⟩
            by_cases hxr : x ∈ V r
            · left; exact ⟨hxB, hxr⟩
            · right; exact ⟨hxB, fun h => h.elim hxr hxI⟩
          · rintro (⟨hxB, hxr⟩ | ⟨hxB, hxnot⟩)
            · refine ⟨hxB, ?_⟩
              rintro ⟨r', hr'I, hxr'⟩
              have hne : r ≠ r' := fun heq => hr (heq ▸ hr'I)
              exact Finset.disjoint_left.mp (hdisj hne) hxr hxr'
            · exact ⟨hxB, fun h => hxnot (Or.inr h)⟩
        have hconv : tvShift (subsetSumDist g p (B \ I.biUnion V)) target ≤
            tvShift (subsetSumDist g p (B ∩ V r)) target *
            tvShift (subsetSumDist g p (B \ (V r ∪ I.biUnion V))) target := by
          rw [hunion_eq, subsetSumDist_union g p hdisj_r]
          exact tvShift_conv_le _ _ _
        have hprod_nn : 0 ≤ ∏ r' ∈ I, tvShift (subsetSumDist g p (B ∩ V r')) target :=
          Finset.prod_nonneg fun _ _ => tvShift_nonneg _ _
        calc tvShift (subsetSumDist g p B) target
            ≤ (∏ r' ∈ I, tvShift (subsetSumDist g p (B ∩ V r')) target) *
                tvShift (subsetSumDist g p (B \ I.biUnion V)) target := ih
          _ ≤ (∏ r' ∈ I, tvShift (subsetSumDist g p (B ∩ V r')) target) *
                (tvShift (subsetSumDist g p (B ∩ V r)) target *
                  tvShift (subsetSumDist g p (B \ (V r ∪ I.biUnion V))) target) :=
                mul_le_mul_of_nonneg_left hconv hprod_nn
          _ = tvShift (subsetSumDist g p (B ∩ V r)) target *
                (∏ r' ∈ I, tvShift (subsetSumDist g p (B ∩ V r')) target) *
                tvShift (subsetSumDist g p (B \ (V r ∪ I.biUnion V))) target := by ring
    have h1 := hsub Finset.univ
    have hle1 : tvShift (subsetSumDist g p (B \ Finset.univ.biUnion V)) target ≤ 1 :=
      tvShift_le_one _ (subsetSumDist_nonneg g hp0 hp1 _) (subsetSumDist_sum_one g p _) _
    have hnn : 0 ≤ ∏ r : Fin M, tvShift (subsetSumDist g p (B ∩ V r)) target :=
      Finset.prod_nonneg fun _ _ => tvShift_nonneg _ _
    nlinarith
  -- Expectation of product over disjoint V r factors into product of expectations
  have hexp_prod : retainExpectation (Finset.univ : Finset (Fin n)) t
        (fun B => ∏ r : Fin M, tvShift (subsetSumDist g p (B ∩ V r)) target) =
      ∏ r : Fin M, retainExpectation (V r) t (fun S => tvShift (subsetSumDist g p S) target) := by
    -- Split univ = (univ.biUnion V) ∪ (univ \ univ.biUnion V)
    set Uall := (Finset.univ : Finset (Fin M)).biUnion V
    have hUsplit : (Finset.univ : Finset (Fin n)) = Uall ∪ (Finset.univ \ Uall) :=
      (Finset.union_sdiff_of_subset (Finset.subset_univ Uall)).symm
    have h1 : retainExpectation (Finset.univ : Finset (Fin n)) t
        (fun B => ∏ r : Fin M, tvShift (subsetSumDist g p (B ∩ V r)) target) =
        retainExpectation Uall t
          (fun B => ∏ r : Fin M, tvShift (subsetSumDist g p (B ∩ V r)) target) := by
      conv_lhs => rw [hUsplit]
      have hcongr : retainExpectation (Uall ∪ (Finset.univ \ Uall)) t
            (fun B => ∏ r : Fin M, tvShift (subsetSumDist g p (B ∩ V r)) target) =
          retainExpectation (Uall ∪ (Finset.univ \ Uall)) t
            (fun B => (∏ r : Fin M, tvShift (subsetSumDist g p ((B ∩ Uall) ∩ V r)) target) * 1) := by
        unfold retainExpectation
        refine Finset.sum_congr rfl fun B _ => ?_
        dsimp only; rw [mul_one]
        refine congrArg ((∏ i ∈ Uall ∪ (Finset.univ \ Uall), if i ∈ B then t else 1 - t) * ·) ?_
        refine Finset.prod_congr rfl fun r _ => ?_
        have hsub : V r ⊆ Uall := Finset.subset_biUnion_of_mem V (Finset.mem_univ r)
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hsub]
      have hfac := hfactor Uall (Finset.univ \ Uall)
        (fun B => ∏ r : Fin M, tvShift (subsetSumDist g p (B ∩ V r)) target) (fun _ => 1) Finset.disjoint_sdiff
      rw [hcongr, hfac]
      have hone : retainExpectation (Finset.univ \ Uall) t (fun _ => 1) = 1 := by
        simpa using retainExpectation_disjoint_miss (Finset.univ \ Uall) t ∅ (by simp) (by simp)
      rw [hone, mul_one]
    rw [h1]
    -- Induct on I : Finset (Fin M)
    suffices hgen : ∀ I : Finset (Fin M),
        retainExpectation (I.biUnion V) t
          (fun B => ∏ r ∈ I, tvShift (subsetSumDist g p (B ∩ V r)) target) =
        ∏ r ∈ I, retainExpectation (V r) t (fun S => tvShift (subsetSumDist g p S) target) from
      hgen Finset.univ
    intro I
    induction I using Finset.induction_on with
    | empty => simp [retainExpectation]
    | @insert r I hr ih =>
      rw [Finset.biUnion_insert, Finset.prod_insert hr]
      have hdisj_r : Disjoint (V r) (I.biUnion V) := by
        rw [Finset.disjoint_biUnion_right]
        intro r' hr'; exact hdisj (fun heq => hr (heq ▸ hr'))
      have hcongr : retainExpectation (V r ∪ I.biUnion V) t
            (fun B => ∏ r' ∈ insert r I, tvShift (subsetSumDist g p (B ∩ V r')) target) =
          retainExpectation (V r ∪ I.biUnion V) t
            (fun B => tvShift (subsetSumDist g p (B ∩ V r)) target *
              ∏ r' ∈ I, tvShift (subsetSumDist g p ((B ∩ I.biUnion V) ∩ V r')) target) := by
        unfold retainExpectation
        refine Finset.sum_congr rfl fun B _ => ?_
        dsimp only; rw [Finset.prod_insert hr]
        refine congrArg ((∏ i ∈ V r ∪ I.biUnion V, if i ∈ B then t else 1 - t) * ·)
          (congrArg (tvShift (subsetSumDist g p (B ∩ V r)) target * ·) ?_)
        refine Finset.prod_congr rfl fun r' hr' => ?_
        have hsub : V r' ⊆ I.biUnion V := Finset.subset_biUnion_of_mem V hr'
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hsub]
      have hfac := hfactor (V r) (I.biUnion V)
        (fun S => tvShift (subsetSumDist g p S) target)
        (fun B => ∏ r' ∈ I, tvShift (subsetSumDist g p (B ∩ V r')) target) hdisj_r
      rw [hcongr, hfac, ih]
  -- Combine pointwise bound + factorization + 1 - ω₀ ≤ exp(-ω₀)
  have hle_prod : retainExpectation (Finset.univ : Finset (Fin n)) t
        (fun B => tvShift (subsetSumDist g p B) target) ≤
      ∏ r : Fin M, retainExpectation (V r) t (fun S => tvShift (subsetSumDist g p S) target) := by
    rw [← hexp_prod]
    unfold retainExpectation
    refine Finset.sum_le_sum fun B _ =>
      mul_le_mul_of_nonneg_left (hpt B) (Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith)
  have hfactor_le : ∀ r : Fin M,
      retainExpectation (V r) t (fun S => tvShift (subsetSumDist g p S) target) ≤ Real.exp (-ω₀) := by
    intro r
    have hone : retainExpectation (V r) t (fun _ => 1) = 1 := by
      simpa using retainExpectation_disjoint_miss (V r) t ∅ (by simp) (by simp)
    have hsub_eq : retainExpectation (V r) t (fun S => 1 - tvShift (subsetSumDist g p S) target) =
        1 - retainExpectation (V r) t (fun S => tvShift (subsetSumDist g p S) target) := by
      have hsplit : retainExpectation (V r) t (fun S => 1 - tvShift (subsetSumDist g p S) target) =
          retainExpectation (V r) t (fun _ => 1) -
          retainExpectation (V r) t (fun S => tvShift (subsetSumDist g p S) target) := by
        unfold retainExpectation
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun S _ => by ring
      rw [hsplit, hone]
    have h1 := hω r
    have h2 : retainExpectation (V r) t (fun S => tvShift (subsetSumDist g p S) target) ≤ 1 - ω₀ := by
      linarith
    exact le_trans h2 (by linarith [Real.add_one_le_exp (-ω₀)])
  have hnn_term : ∀ r ∈ (Finset.univ : Finset (Fin M)),
      0 ≤ retainExpectation (V r) t (fun S => tvShift (subsetSumDist g p S) target) := fun r _ => by
    unfold retainExpectation
    exact Finset.sum_nonneg fun S _ =>
      mul_nonneg (Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith) (tvShift_nonneg _ _)
  have hprod_le : (∏ r : Fin M, retainExpectation (V r) t (fun S => tvShift (subsetSumDist g p S) target)) ≤
      ∏ _r : Fin M, Real.exp (-ω₀) := by
    suffices h : ∀ I : Finset (Fin M),
        (∏ r ∈ I, retainExpectation (V r) t (fun S => tvShift (subsetSumDist g p S) target)) ≤
        ∏ _r ∈ I, Real.exp (-ω₀) from h Finset.univ
    intro I
    induction I using Finset.induction_on with
    | empty => simp
    | @insert r I hr ih =>
      rw [Finset.prod_insert hr, Finset.prod_insert hr]
      exact mul_le_mul (hfactor_le r) ih
        (Finset.prod_nonneg fun r' _ => hnn_term r' (Finset.mem_univ _)) (Real.exp_pos _).le
  calc retainExpectation (Finset.univ : Finset (Fin n)) t
          (fun B => tvShift (subsetSumDist g p B) target)
      ≤ ∏ r : Fin M, retainExpectation (V r) t (fun S => tvShift (subsetSumDist g p S) target) := hle_prod
    _ ≤ ∏ _r : Fin M, Real.exp (-ω₀) := hprod_le
    _ = (Real.exp (-ω₀)) ^ M := by simp [Finset.prod_const]
    _ = Real.exp (-(M : ℝ) * ω₀) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- **Master finite-`n` biased-sum entropy inequality (Theorem 2, Step 4):**
If a generator matrix `g : Fin n → (Fin k → ZMod 2)` has an information set `I` (linearly
independent, `|I| = k` — here expressed directly in the information basis `g (idx j) = Pi.single j 1`),
and for each `j : Fin k` we have `M` pairwise disjoint views `V j 1, …, V j M` of size `≤ q` with
`P_s(V j r) ≥ c`, then for `t ∈ (0, 1)`, `p ∈ (0, 1/2]`:
`k * (1 - exp(-M * ω_lb)) ≤ n * t * h₂(p)`. -/
theorem disjoint_views_entropy_contradiction {n k q M : ℕ} (hq : 1 ≤ q)
    (g : Fin n → (Fin k → ZMod 2))
    {s t p c : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (hc0 : 0 < c)
    (hq_large : s * (1 - s) / (q : ℝ) ^ ((1 : ℝ) / 3) +
      Real.sqrt (s / (1 - s)) / (q : ℝ) ^ ((1 : ℝ) / 6) ≤ c / 2)
    (V : Fin k → Fin M → Finset (Fin n))
    (hdisj : ∀ j : Fin k, Pairwise (fun r₁ r₂ => Disjoint (V j r₁) (V j r₂)))
    (hcard : ∀ j r, (V j r).card ≤ q)
    (hspan : ∀ j r, c ≤ retainExpectation (V j r) s
      (fun S => if InColumnSpan g (Pi.single j 1) S then 1 else 0)) :
    let Cst := |Real.log (t * (1 - s) / (s * (1 - t)))|
    let ω₀ := (c / 2) * (Real.sqrt (p / (1 - p)) / ((q : ℝ) + 1)) *
      Real.exp (-(q : ℝ) * varDenom s t p - (Cst + bhattExp p) * (q : ℝ) ^ ((2 : ℝ) / 3))
    (k : ℝ) * (1 - Real.exp (-(M : ℝ) * ω₀)) ≤ (n : ℝ) * t * InfoTheory.binaryEntropy p := by
  intro Cst ω₀
  -- Step 1: For every B, k - ∑ j, tvShift (Y_B) e_j ≤ H(Y_B) ≤ |B| * h₂(p)
  have hB_ineq : ∀ B : Finset (Fin n),
      (k : ℝ) - ∑ j : Fin k, tvShift (subsetSumDist g p B) (Pi.single j 1) ≤
        (B.card : ℝ) * InfoTheory.binaryEntropy p := fun B =>
    le_trans
      (finEntropy_ge_sum_one_sub_tv k (subsetSumDist g p B)
        (subsetSumDist_nonneg g hp0.le (by linarith) B) (subsetSumDist_sum_one g p B))
      (finEntropy_subsetSumDist_le g hp0.le (by linarith) B)
  -- Step 2: Take E_{B ~ Bern(t)^n}
  have hmean : retainExpectation (Finset.univ : Finset (Fin n)) t (fun B => (B.card : ℝ)) = t * (n : ℝ) := by
    have h0 := retainExpectation_centered_card_mean (Finset.univ : Finset (Fin n)) t
    have h1 : retainExpectation (Finset.univ : Finset (Fin n)) t (fun _ => 1) = 1 := by
      simpa using retainExpectation_disjoint_miss (Finset.univ : Finset (Fin n)) t ∅ (by simp) (by simp)
    have hsub : retainExpectation (Finset.univ : Finset (Fin n)) t (fun B => (B.card : ℝ)) -
        t * (n : ℝ) * retainExpectation (Finset.univ : Finset (Fin n)) t (fun _ => 1) =
        retainExpectation (Finset.univ : Finset (Fin n)) t
          (fun B => (B.card : ℝ) - t * ((Finset.univ : Finset (Fin n)).card : ℝ)) := by
      unfold retainExpectation; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun B _ => by simp [Fintype.card_fin]; ring
    rw [h1, mul_one, h0] at hsub; linarith
  have hone : retainExpectation (Finset.univ : Finset (Fin n)) t (fun _ => 1) = 1 := by
    simpa using retainExpectation_disjoint_miss (Finset.univ : Finset (Fin n)) t ∅ (by simp) (by simp)
  have hE_ineq : (k : ℝ) - ∑ j : Fin k, retainExpectation (Finset.univ : Finset (Fin n)) t
        (fun B => tvShift (subsetSumDist g p B) (Pi.single j 1)) ≤
      (n : ℝ) * t * InfoTheory.binaryEntropy p := by
    have h1 : retainExpectation (Finset.univ : Finset (Fin n)) t
          (fun B => (k : ℝ) - ∑ j : Fin k, tvShift (subsetSumDist g p B) (Pi.single j 1)) ≤
        retainExpectation (Finset.univ : Finset (Fin n)) t
          (fun B => (B.card : ℝ) * InfoTheory.binaryEntropy p) := by
      unfold retainExpectation
      refine Finset.sum_le_sum fun B _ =>
        mul_le_mul_of_nonneg_left (hB_ineq B) (Finset.prod_nonneg fun _ _ => by split_ifs <;> linarith)
    have hlhs : retainExpectation (Finset.univ : Finset (Fin n)) t
          (fun B => (k : ℝ) - ∑ j : Fin k, tvShift (subsetSumDist g p B) (Pi.single j 1)) =
        (k : ℝ) - ∑ j : Fin k, retainExpectation (Finset.univ : Finset (Fin n)) t
          (fun B => tvShift (subsetSumDist g p B) (Pi.single j 1)) := by
      unfold retainExpectation
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      have : (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset, ∏ i ∈ Finset.univ, if i ∈ S then t else 1 - t) = 1 := by
        simpa [retainExpectation] using hone
      rw [this, one_mul]
    have hrhs : retainExpectation (Finset.univ : Finset (Fin n)) t
          (fun B => (B.card : ℝ) * InfoTheory.binaryEntropy p) =
        (n : ℝ) * t * InfoTheory.binaryEntropy p := by
      unfold retainExpectation at hmean ⊢
      have : ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
          (∏ i ∈ Finset.univ, if i ∈ S then t else 1 - t) * ((S.card : ℝ) * InfoTheory.binaryEntropy p) =
          (∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
            (∏ i ∈ Finset.univ, if i ∈ S then t else 1 - t) * (S.card : ℝ)) * InfoTheory.binaryEntropy p := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun S _ => by ring
      rw [this, hmean]; ring
    linarith
  -- Step 3: Apply disjoint_views_tv_exp_bound + single_view_overlap_lower_bound for each j : Fin k
  have htv_j : ∀ j : Fin k,
      retainExpectation (Finset.univ : Finset (Fin n)) t
        (fun B => tvShift (subsetSumDist g p B) (Pi.single j 1)) ≤
      Real.exp (-(M : ℝ) * ω₀) := by
    intro j
    have hne : (Pi.single j (1 : ZMod 2) : Fin k → ZMod 2) ≠ 0 := by
      intro h0
      have := congrFun h0 j
      simp at this
    exact disjoint_views_tv_exp_bound g (Pi.single j 1) ht0.le ht1.le hp0.le (by linarith)
      (V j) (hdisj j) (fun r => single_view_overlap_lower_bound hq g (Pi.single j 1) hne
        (V j r) (hcard j r) hs0 hs1 ht0 ht1 hp0 hp1 hc0 (hspan j r) hq_large)
  have hsum_tv : ∑ j : Fin k, retainExpectation (Finset.univ : Finset (Fin n)) t
        (fun B => tvShift (subsetSumDist g p B) (Pi.single j 1)) ≤
      (k : ℝ) * Real.exp (-(M : ℝ) * ω₀) := by
    calc ∑ j : Fin k, retainExpectation (Finset.univ : Finset (Fin n)) t
            (fun B => tvShift (subsetSumDist g p B) (Pi.single j 1))
        ≤ ∑ _j : Fin k, Real.exp (-(M : ℝ) * ω₀) := Finset.sum_le_sum fun j _ => htv_j j
      _ = (k : ℝ) * Real.exp (-(M : ℝ) * ω₀) := by simp [Finset.sum_const, Fintype.card_fin]
  linarith

set_option maxHeartbeats 600000 in
/-- **Theorem 2 (Asymptotic Variational Query Lower Bound — eq. (5) & strict chain (6)):**
Along any infinite family of binary linear `[n_m, k_m]` codes (`n_m → ∞`, `k_m ≥ R n_m`)
such that for every `α ∈ (0, δ)` and all large `m`, each basis coordinate admits
`M_m ≥ (δ - α) n_m / (2 q_m)` pairwise disjoint views of size `≤ q_m` with `BEC(1 - s(α))`
spanning probability `≥ c(α) > 0` (which holds for nonadaptive LCCs with `s(α) = (1 - 2α)²`
by Fano + Lemma 7, and for adaptive LCCs with `s(α) = (1 - 2α)/(1 - α)` by Theorem 1):
for every `v < varSup R θ`, eventually `v ≤ q_m / ln n_m`. -/
theorem variational_query_lower_bound
    {R δ θ : ℝ} (hR : 0 < R) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hRθ : R < θ) (hθ1 : θ < 1)
    (sFun : ℝ → ℝ)
    (hs_range : ∀ α, 0 < α → α < δ → θ < sFun α ∧ sFun α < 1)
    (hs_tendsto : Filter.Tendsto sFun (nhdsWithin δ (Set.Iio δ)) (nhds θ))
    (n k q : ℕ → ℕ)
    (hn_inf : Filter.Tendsto (fun m => (n m : ℝ)) Filter.atTop Filter.atTop)
    (hk_rate : ∀ m, R * (n m : ℝ) ≤ (k m : ℝ))
    (hq_pos : ∀ m, 1 ≤ q m)
    (hq_inf : Filter.Tendsto (fun m => (q m : ℝ)) Filter.atTop Filter.atTop)
    (hviews : ∀ α, 0 < α → α < δ → ∃ c > 0, ∀ᶠ m in Filter.atTop,
      ∃ (g : Fin (n m) → (Fin (k m) → ZMod 2)) (M : ℕ)
        (V : Fin (k m) → Fin M → Finset (Fin (n m))),
        (δ - α) * (n m : ℝ) / (2 * (q m : ℝ)) ≤ (M : ℝ) ∧
        (∀ j, Pairwise (fun r₁ r₂ => Disjoint (V j r₁) (V j r₂))) ∧
        (∀ j r, (V j r).card ≤ q m) ∧
        (∀ j r, c ≤ retainExpectation (V j r) (sFun α)
          (fun S => if InColumnSpan g (Pi.single j 1) S then 1 else 0))) :
    ∀ v < varSup R θ, ∀ᶠ m in Filter.atTop, v ≤ (q m : ℝ) / Real.log (n m : ℝ) := by
  intro v hv
  -- First, by definition of varSup as sSup, there exist feasible (t, p) with v < (varDenom θ t p)⁻¹
  have hθ0 : 0 < θ := lt_trans hR hRθ
  have hne : {w : ℝ | ∃ t p : ℝ, 0 < t ∧ t < 1 ∧ 0 < p ∧ p ≤ 1 / 2 ∧
      t * InfoTheory.binaryEntropy p < R ∧ w = (varDenom θ t p)⁻¹}.Nonempty := by
    have hRθ0 : 0 < R / θ := div_pos hR hθ0
    have hRθ1 : R / θ < 1 := (div_lt_one hθ0).mpr hRθ
    obtain ⟨hp0_pos, hp0_lt⟩ := h2Inv_pos_and_lt_half hRθ0 hRθ1
    refine ⟨(varDenom θ θ (h2Inv (R / θ) / 2))⁻¹, θ, h2Inv (R / θ) / 2, hθ0, hθ1,
      half_pos hp0_pos, by linarith, ?_, rfl⟩
    have hlt := binaryEntropy_strictMonoOn ⟨(half_pos hp0_pos).le, by linarith⟩
      ⟨hp0_pos.le, hp0_lt.le⟩ (by linarith : h2Inv (R / θ) / 2 < h2Inv (R / θ))
    rw [(binaryEntropy_h2Inv hRθ0.le hRθ1.le).1] at hlt
    have := mul_lt_mul_of_pos_left hlt hθ0
    rwa [mul_div_cancel₀ R hθ0.ne'] at this
  obtain ⟨w, ⟨t, p, ht0, ht1, hp0, hp1, hthR, rfl⟩, hvw⟩ := exists_lt_of_lt_csSup hne hv
  -- By continuity of s ↦ varDenom s t p at s = θ, pick α ∈ (0, δ) with v < (varDenom (sFun α) t p)⁻¹
  have hdenom_pos_θ : 0 < varDenom θ t p := by
    by_contra hle
    push Not at hle
    have hD := bernoulliKL_nonneg hθ0 hθ1 ht0 ht1
    have hG := bhattExp_nonneg hp0 hp1
    unfold varDenom at hle
    have hD0 : bernoulliKL θ t = 0 := by linarith [mul_nonneg (half_pos hθ0).le hG]
    have hG0 : bhattExp p = 0 := by nlinarith
    -- bhattExp p = 0 forces p = 1/2, bernoulliKL θ t = 0 forces t = θ, contradicting t * h₂(p) < R < θ
    have hp_half : p = 1 / 2 := by
      by_contra hne_p
      have hp_lt : p < 1 / 2 := lt_of_le_of_ne hp1 hne_p
      linarith [bhattExp_pos hp0 hp_lt]
    have ht_eq : t = θ := by
      by_contra hne_t
      have hx1 : t / θ ≠ 1 := fun h => hne_t (by field_simp [hθ0.ne'] at h; linarith)
      have h1 : Real.log (t / θ) < t / θ - 1 := Real.log_lt_sub_one_of_pos (div_pos ht0 hθ0) hx1
      have h2 : Real.log ((1 - t) / (1 - θ)) ≤ (1 - t) / (1 - θ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
      unfold bernoulliKL at hD0
      rw [show Real.log (θ / t) = -Real.log (t / θ) by rw [← Real.log_inv, inv_div],
          show Real.log ((1 - θ) / (1 - t)) = -Real.log ((1 - t) / (1 - θ)) by rw [← Real.log_inv, inv_div]] at hD0
      have hsum : θ * (1 - t / θ) + (1 - θ) * (1 - (1 - t) / (1 - θ)) = 0 := by
        field_simp [hθ0.ne', (show 1 - θ ≠ 0 by linarith)]; ring
      nlinarith
    rw [hp_half, ht_eq, InfoTheory.Known.binaryEntropy_half, mul_one] at hthR
    linarith
  have hcont_vd : ContinuousAt (fun s => varDenom s t p) θ := by
    have h1 : ContinuousAt (fun s => s * Real.log (s / t)) θ := by
      fun_prop (disch := positivity)
    have h2 : ContinuousAt (fun s => (1 - s) * Real.log ((1 - s) / (1 - t))) θ := by
      have h1mθ : 1 - θ ≠ 0 := by linarith
      have h1mt : 1 - t ≠ 0 := by linarith
      fun_prop (disch := simp [h1mθ, h1mt])
    have h3 : ContinuousAt (fun s => s / 2 * bhattExp p) θ := by fun_prop
    exact (h1.add h2).add h3
  have hcont_denom : ContinuousAt (fun s => (varDenom s t p)⁻¹) θ :=
    hcont_vd.inv₀ hdenom_pos_θ.ne'
  have hev_α : ∀ᶠ α in nhdsWithin δ (Set.Iio δ),
      0 < α ∧ α < δ ∧ v < (varDenom (sFun α) t p)⁻¹ ∧ 0 < varDenom (sFun α) t p := by
    have h1 : ∀ᶠ α in nhdsWithin δ (Set.Iio δ), v < (varDenom (sFun α) t p)⁻¹ :=
      (hcont_denom.tendsto.comp hs_tendsto).eventually (Ioi_mem_nhds hvw)
    have h2 : ∀ᶠ α in nhdsWithin δ (Set.Iio δ), 0 < varDenom (sFun α) t p :=
      (hcont_vd.tendsto.comp hs_tendsto).eventually (Ioi_mem_nhds hdenom_pos_θ)
    have h3 : ∀ᶠ α in nhdsWithin δ (Set.Iio δ), 0 < α :=
      nhdsWithin_le_nhds (Ioi_mem_nhds hδ0)
    filter_upwards [h3, self_mem_nhdsWithin, h1, h2] with α hα0 hαδ hvα hvdα
    exact ⟨hα0, hαδ, hvα, hvdα⟩
  have hne_nhds : (nhdsWithin δ (Set.Iio δ)).NeBot := nhdsLT_neBot δ
  obtain ⟨α, hα0, hαδ, hvα, hE_pos⟩ := hev_α.exists
  set s := sFun α
  have ⟨hθs, hs1⟩ := hs_range α hα0 hαδ
  have hs0 : 0 < s := lt_trans hθ0 hθs
  set E := varDenom s t p
  -- Since v < E⁻¹, we have v * E < 1; set η = 1 - max (v * E) 0 > 0
  have hvE_lt : v * E < 1 := by
    have := mul_lt_mul_of_pos_right hvα hE_pos
    rwa [inv_mul_cancel₀ hE_pos.ne'] at this
  set η := (1 - max (v * E) 0) / 2
  have hη_pos : 0 < η := by
    have : max (v * E) 0 < 1 := max_lt hvE_lt zero_lt_one
    dsimp [η]; linarith
  -- Obtain disjoint views for α
  obtain ⟨c, hc0, hviews_m⟩ := hviews α hα0 hαδ
  -- For large m, n m > 1, q m is large enough for hq_large, and the exponential term is < (R - t h₂(p)) / R
  set Cst := |Real.log (t * (1 - s) / (s * (1 - t)))|
  set C' := Cst + bhattExp p
  have hC'_nn : 0 ≤ C' := add_nonneg (abs_nonneg _) (bhattExp_nonneg hp0 hp1)
  set A₀ := (δ - α) * (c / 2) * Real.sqrt (p / (1 - p)) / 2
  have hA₀_pos : 0 < A₀ := by
    have : 0 < δ - α := by linarith
    have : 0 < 1 - p := by linarith
    positivity
  set gap := (R - t * InfoTheory.binaryEntropy p) / R
  have hgap_pos : 0 < gap := div_pos (by linarith) hR
  -- Eventually: (1) hviews_m holds, (2) n m ≥ 3, (3) q m satisfies hq_large,
  -- (4) C' / (q m)^(1/3) ≤ η / 2, and (5) A₀ * (n m)^(η / 2) / ((1/E * ln n m) * (1/E * ln n m + 1)) > log(1 / gap)
  have hev_n3 : ∀ᶠ m in Filter.atTop, (3 : ℝ) ≤ (n m : ℝ) :=
    hn_inf.eventually (Filter.eventually_ge_atTop 3)
  have hev_q_large : ∀ᶠ m in Filter.atTop,
      s * (1 - s) / (q m : ℝ) ^ ((1 : ℝ) / 3) +
        Real.sqrt (s / (1 - s)) / (q m : ℝ) ^ ((1 : ℝ) / 6) ≤ c / 2 := by
    have h1 : Filter.Tendsto (fun m => s * (1 - s) / (q m : ℝ) ^ ((1 : ℝ) / 3)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hq_inf)
    have h2 : Filter.Tendsto (fun m => Real.sqrt (s / (1 - s)) / (q m : ℝ) ^ ((1 : ℝ) / 6)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 6)).comp hq_inf)
    have hsum : Filter.Tendsto (fun m => s * (1 - s) / (q m : ℝ) ^ ((1 : ℝ) / 3) +
        Real.sqrt (s / (1 - s)) / (q m : ℝ) ^ ((1 : ℝ) / 6)) Filter.atTop (nhds 0) := by
      simpa using h1.add h2
    exact hsum.eventually (Iic_mem_nhds (half_pos hc0))
  have hev_q_sub : ∀ᶠ m in Filter.atTop, C' / (q m : ℝ) ^ ((1 : ℝ) / 3) ≤ η * E := by
    have h1 : Filter.Tendsto (fun m => C' / (q m : ℝ) ^ ((1 : ℝ) / 3)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hq_inf)
    exact h1.eventually (Iic_mem_nhds (mul_pos hη_pos hE_pos))
  -- Show A₀ * x^η / ((x_log / E) * (x_log / E + 1)) → ∞ as x → ∞
  have hev_poly : ∀ᶠ m in Filter.atTop,
      Real.log (1 / gap) < A₀ * (n m : ℝ) ^ η / ((Real.log (n m : ℝ) / E) * (Real.log (n m : ℝ) / E + 1)) := by
    -- Since (log x)^2 / x^η → 0 as x → ∞, A₀ * x^η / ((log x / E) * (log x / E + 1)) → ∞
    have hlittle : (fun x : ℝ => Real.log x) =o[Filter.atTop] (fun x : ℝ => x ^ (η / 2)) :=
      isLittleO_log_rpow_atTop (half_pos hη_pos)
    have ht0' : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (η / 2)) Filter.atTop (nhds 0) :=
      hlittle.tendsto_div_nhds_zero
    have hev_x : ∀ᶠ x : ℝ in Filter.atTop,
        Real.log (1 / gap) < A₀ * x ^ η / ((Real.log x / E) * (Real.log x / E + 1)) := by
      -- For large x: log x / x^(η/2) ≤ c_small and 1 / x^(η/2) ≤ c_small
      set B := max 1 (Real.log (1 / gap))
      have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      set ε₀ := Real.sqrt (A₀ / (4 * B)) * E / (1 + E)
      have hε₀_pos : 0 < ε₀ := by positivity
      have h1 := ht0'.eventually (Iio_mem_nhds hε₀_pos)
      have h2 : ∀ᶠ x : ℝ in Filter.atTop, 1 / x ^ (η / 2) < ε₀ :=
        (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (half_pos hη_pos))).eventually (Iio_mem_nhds hε₀_pos)
      filter_upwards [Filter.eventually_ge_atTop (3 : ℝ), h1, h2] with x hx3 hlt1 hlt2
      have hx_pos : 0 < x := by linarith
      have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
      have hxh_pos : 0 < x ^ (η / 2) := Real.rpow_pos_of_pos hx_pos _
      have hxη_eq : x ^ η = x ^ (η / 2) * x ^ (η / 2) := by
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      have hbd1 : Real.log x / E < (ε₀ / E) * x ^ (η / 2) := by
        have hlt1' := (div_lt_iff₀ hxh_pos).mp hlt1
        rw [div_lt_iff₀ hE_pos, mul_right_comm, div_mul_cancel₀ _ hE_pos.ne']
        exact hlt1'
      have hbd2 : Real.log x / E + 1 < ((ε₀ / E) + ε₀) * x ^ (η / 2) := by
        have hlt2' : 1 < ε₀ * x ^ (η / 2) := by simpa using (div_lt_iff₀ hxh_pos).mp hlt2
        linarith
      have hden_pos : 0 < (Real.log x / E) * (Real.log x / E + 1) := by positivity
      have hden_lt : (Real.log x / E) * (Real.log x / E + 1) <
          (ε₀ / E) * ((ε₀ / E) + ε₀) * x ^ η := by
        rw [hxη_eq]
        have := mul_lt_mul'' hbd1 hbd2 (by positivity) (by positivity)
        linarith
      have hcoeff_le : (ε₀ / E) * ((ε₀ / E) + ε₀) ≤ A₀ / (4 * B) := by
        have hsimpl : (ε₀ / E) + ε₀ = Real.sqrt (A₀ / (4 * B)) := by
          dsimp [ε₀]; field_simp [hE_pos.ne', (show 1 + E ≠ 0 by linarith)]
        have hsimpl2 : ε₀ / E ≤ Real.sqrt (A₀ / (4 * B)) := by
          dsimp [ε₀]
          have : Real.sqrt (A₀ / (4 * B)) * E / (1 + E) / E = Real.sqrt (A₀ / (4 * B)) / (1 + E) := by
            field_simp [hE_pos.ne', (show 1 + E ≠ 0 by linarith)]
          rw [this]
          exact div_le_self (Real.sqrt_nonneg _) (by linarith)
        rw [hsimpl]
        calc (ε₀ / E) * Real.sqrt (A₀ / (4 * B))
            ≤ Real.sqrt (A₀ / (4 * B)) * Real.sqrt (A₀ / (4 * B)) :=
                mul_le_mul_of_nonneg_right hsimpl2 (Real.sqrt_nonneg _)
          _ = A₀ / (4 * B) := Real.mul_self_sqrt (by positivity)
      have hden_le2 : (Real.log x / E) * (Real.log x / E + 1) < (A₀ / (4 * B)) * x ^ η :=
        lt_of_lt_of_le hden_lt (mul_le_mul_of_nonneg_right hcoeff_le (Real.rpow_pos_of_pos hx_pos _).le)
      have hgt : 4 * B < A₀ * x ^ η / ((Real.log x / E) * (Real.log x / E + 1)) := by
        rw [lt_div_iff₀ hden_pos]
        have hmul := mul_lt_mul_of_pos_left hden_le2 (show 0 < 4 * B by positivity)
        have : 4 * B * (A₀ / (4 * B) * x ^ η) = A₀ * x ^ η := by field_simp [hB_pos.ne']
        linarith
      have hB_ge : Real.log (1 / gap) ≤ B := le_max_right _ _
      linarith
    exact hn_inf.eventually hev_x
  -- Combine all eventual properties to derive contradiction if q m / ln (n m) < v
  filter_upwards [hviews_m, hev_n3, hev_q_large, hev_q_sub, hev_poly] with m hm hn3 hql hqsub hpoly
  by_contra hlt
  push Not at hlt
  have hn_pos : 0 < (n m : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n m : ℝ) := Real.log_pos (by linarith)
  have hq_rpos : 0 < (q m : ℝ) := by exact_mod_cast hq_pos m
  have hq_lt : (q m : ℝ) < v * Real.log (n m : ℝ) := (div_lt_iff₀ hlogn_pos).mp hlt
  have hv_pos : 0 < v := by nlinarith
  have hq_lt_E : (q m : ℝ) < Real.log (n m : ℝ) / E := by
    have : v < E⁻¹ := hvα
    calc (q m : ℝ) < v * Real.log (n m : ℝ) := hq_lt
      _ < E⁻¹ * Real.log (n m : ℝ) := mul_lt_mul_of_pos_right this hlogn_pos
      _ = Real.log (n m : ℝ) / E := by rw [inv_mul_eq_div]
  obtain ⟨g, M, V, hM_ge, hdisj, hcard, hspan⟩ := hm
  have hent := disjoint_views_entropy_contradiction (hq_pos m) g hs0 hs1 ht0 ht1 hp0 hp1 hc0
    hql V hdisj hcard hspan
  -- Show M * ω₀ > log(1 / gap), so exp(-M * ω₀) < gap = (R - t h₂(p)) / R
  set ω₀ := (c / 2) * (Real.sqrt (p / (1 - p)) / ((q m : ℝ) + 1)) *
    Real.exp (-(q m : ℝ) * E - C' * (q m : ℝ) ^ ((2 : ℝ) / 3))
  have hexp_ge : (n m : ℝ) ^ (-(1 - η)) ≤ Real.exp (-(q m : ℝ) * E - C' * (q m : ℝ) ^ ((2 : ℝ) / 3)) := by
    rw [Real.rpow_def_of_pos hn_pos]
    apply Real.exp_le_exp.mpr
    -- q * E + C' * q^(2/3) ≤ (1 - η) * log n
    have h1 : (q m : ℝ) * E ≤ (1 - 2 * η) * Real.log (n m : ℝ) := by
      have : v * E ≤ 1 - 2 * η := by
        dsimp [η]; linarith [le_max_left (v * E) 0]
      nlinarith
    have h2 : C' * (q m : ℝ) ^ ((2 : ℝ) / 3) ≤ η * Real.log (n m : ℝ) := by
      have hpow : (q m : ℝ) ^ ((2 : ℝ) / 3) = (q m : ℝ) / (q m : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [eq_div_iff (Real.rpow_pos_of_pos hq_rpos _).ne', ← Real.rpow_add hq_rpos]
        norm_num
      rw [hpow, mul_div_left_comm]
      have hmul := mul_le_mul_of_nonneg_right hqsub hq_rpos.le
      have hqE : (q m : ℝ) * E ≤ Real.log (n m : ℝ) := by
        have := mul_lt_mul_of_pos_right hq_lt_E hE_pos
        rw [div_mul_cancel₀ _ hE_pos.ne'] at this; exact this.le
      nlinarith
    linarith
  have hMω_gt : Real.log (1 / gap) < (M : ℝ) * ω₀ := by
    have hω_pos : 0 < ω₀ := by
      have : 0 < 1 - p := by linarith
      positivity
    have h1 : (δ - α) * (n m : ℝ) / (2 * (q m : ℝ)) * ω₀ ≤ (M : ℝ) * ω₀ :=
      mul_le_mul_of_nonneg_right hM_ge hω_pos.le
    have h2 : A₀ * (n m : ℝ) ^ η / ((q m : ℝ) * ((q m : ℝ) + 1)) ≤
        (δ - α) * (n m : ℝ) / (2 * (q m : ℝ)) * ω₀ := by
      have hn_pow : (n m : ℝ) * (n m : ℝ) ^ (-(1 - η)) = (n m : ℝ) ^ η := by
        conv_lhs => lhs; rw [← Real.rpow_one (n m : ℝ)]
        rw [← Real.rpow_add hn_pos]
        congr 1; ring
      calc A₀ * (n m : ℝ) ^ η / ((q m : ℝ) * ((q m : ℝ) + 1))
          = ((δ - α) * (n m : ℝ) / (2 * (q m : ℝ))) *
              ((c / 2) * (Real.sqrt (p / (1 - p)) / ((q m : ℝ) + 1)) * (n m : ℝ) ^ (-(1 - η))) := by
                dsimp [A₀]; rw [← hn_pow]
                field_simp [hq_rpos.ne', (show (q m : ℝ) + 1 ≠ 0 by positivity)]
        _ ≤ (δ - α) * (n m : ℝ) / (2 * (q m : ℝ)) * ω₀ := by
              dsimp [ω₀]
              refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_ge (by positivity)) ?_
              have : 0 < δ - α := by linarith
              positivity
    have h3 : A₀ * (n m : ℝ) ^ η / ((Real.log (n m : ℝ) / E) * (Real.log (n m : ℝ) / E + 1)) ≤
        A₀ * (n m : ℝ) ^ η / ((q m : ℝ) * ((q m : ℝ) + 1)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact mul_le_mul hq_lt_E.le (by linarith) (by positivity) (by positivity)
    linarith
  have hexp_lt : Real.exp (-(M : ℝ) * ω₀) < gap := by
    have h1 := Real.exp_lt_exp.mpr (show -(M : ℝ) * ω₀ < -Real.log (1 / gap) by linarith)
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div, div_one] at h1
    exact h1
  -- Contradict hent: R * n * (1 - gap) = n * t * h₂(p) < k * (1 - exp(-M * ω₀)) ≤ n * t * h₂(p)
  have hk_ge := hk_rate m
  have h1mgap : 1 - gap = t * InfoTheory.binaryEntropy p / R := by
    dsimp [gap]; field_simp [hR.ne']; ring
  have hstrict : (n m : ℝ) * t * InfoTheory.binaryEntropy p < (k m : ℝ) * (1 - Real.exp (-(M : ℝ) * ω₀)) := by
    calc (n m : ℝ) * t * InfoTheory.binaryEntropy p
        = R * (n m : ℝ) * (1 - gap) := by rw [h1mgap]; field_simp [hR.ne']
      _ ≤ (k m : ℝ) * (1 - gap) := by
            refine mul_le_mul_of_nonneg_right hk_ge ?_
            rw [h1mgap]
            exact div_nonneg (mul_nonneg ht0.le (InfoTheory.Known.binaryEntropy_nonneg hp0.le (by linarith))) hR.le
      _ < (k m : ℝ) * (1 - Real.exp (-(M : ℝ) * ω₀)) := by
            have hk_pos : 0 < (k m : ℝ) := lt_of_lt_of_le (mul_pos hR hn_pos) hk_ge
            exact mul_lt_mul_of_pos_left (by linarith) hk_pos
  linarith

end InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport
