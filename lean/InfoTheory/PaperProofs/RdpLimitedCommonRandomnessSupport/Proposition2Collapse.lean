import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.Theorem2Achievability
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.DiscreteTheorems
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Proposition 2(a) and 2(c): Forward-KL Collapse & Non-Atomic Deterministic-Decoder Infeasibility

Kernel-verified operational proofs for:
1. **Proposition 2(a) — DMS (`prop_collapse_a_dms_full`)**:
   Under normalized forward KL `dmsPerFKL P` with `R_d = ∞`, for every finite-alphabet DMS `P`,
   bounded distortion `0 ≤ d ≤ d_max`, and `R, R_c, P ≥ 0`:
   `D*_FKL(R, R_c, ∞, P) = D_RD(R)` (assuming `CitedShannonRDDms`).
2. **Proposition 2(a) — Vector Gaussian (`prop_collapse_a_gauss_full`)**:
   Under normalized forward KL `generalPerFKL` with `R_d = ∞`, for every vector Gaussian source
   `N(0, diag(λ))` (`λ_i > 0`) under squared Euclidean distortion and `R, R_c, P ≥ 0`:
   `D*_FKL(R, R_c, ∞, P) = D_RD^Gauss(R)` (assuming `CitedShannonRDGauss`).
3. **Proposition 2(c) (`prop_collapse_c_full`, `prop_collapse_c_gauss`)**:
   For any non-atomic probability measure `μ` (in particular any non-degenerate vector Gaussian)
   and deterministic decoder (`R_d = 0`), every operational `GeneralCode` has finite output support,
   `TV = 1`, and `KL = ⊤` in both directions (normalized and unnormalized), hence
   `D*_TV = ⊤` for `P < 1` and `D*_RKL = D*_uRKL = D*_FKL = D*_uFKL = ⊤` for every finite `P`.
-/

open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge MeasureTheory ProbabilityTheory Filter Topology

namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness

open Classical

private lemma probDist_ext_p2 {β : Type*} [Fintype β] {P Q : ProbDist β}
    (h : ∀ b, P.pmf b = Q.pmf b) : P = Q := by
  cases P; cases Q; congr; funext b; exact h b

private lemma probDist_map_pmf_p2 {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (f : α → β) (b : β) :
    (P.map f).pmf b = ∑ a : α, if f a = b then P.pmf a else 0 := by
  unfold ProbDist.map; dsimp only

private lemma ereal_le_coe_of_forall_pos_add_p2 {x : EReal} {c : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → x ≤ ((c + ε : ℝ) : EReal)) : x ≤ (c : EReal) := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  cases b with
  | bot => exact absurd hb not_lt_bot
  | top => exact le_top
  | coe r =>
    have hcr : c < r := EReal.coe_lt_coe_iff.mp hb
    have h1 := h (r - c) (sub_pos.mpr hcr)
    simpa [add_sub_cancel] using h1

private lemma lintegral_finset_sum_p2 {ι β : Type*} [MeasurableSpace β] {μ : Measure β}
    (s : Finset ι) {f : ι → β → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left (hf a (Finset.mem_insert_self a s)),
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma tendsto_log2_div_nat_p2 :
    Tendsto (fun n : ℕ => log2 ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hnat : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h2 := (h1.comp hnat).div_const (Real.log 2)
  rw [zero_div] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply, log2]; ring

/-! ### 1. Proposition 2(a): DMS Normalized Forward-KL Collapse -/

set_option maxHeartbeats 800000 in
/-- **Proposition 2(a) (`prop:collapse`, DMS operational proof):**
Under normalized forward KL `dmsPerFKL P` with `R_d = ∞`, for every finite-alphabet DMS `P`,
bounded distortion `0 ≤ d ≤ d_max`, and `R, R_c, P ≥ 0`:
`D*_FKL(R, R_c, ∞, P) = D_RD(R)` (assuming Shannon's rate-distortion theorem `CitedShannonRDDms`). -/
theorem prop_collapse_a_dms_full {α : Type*} [Fintype α]
    (P : ProbDist α) (d : α → α → ℝ) {R Rc Pper dmax : ℝ}
    (hRc : 0 ≤ Rc) (hP : 0 ≤ Pper)
    (hd_nn : ∀ a b, 0 ≤ d a b) (hd_le : ∀ a b, d a b ≤ dmax)
    (hRD : CitedShannonRDDms α P d R) :
    dmsDStar P d (dmsPerFKL P) R Rc ⊤ hRc Pper = (dmsDRD P d R : EReal) := by
  have hdmax_nn : 0 ≤ dmax := by
    by_cases hne : Nonempty α
    · obtain ⟨a⟩ := hne; exact (hd_nn a a).trans (hd_le a a)
    · have h0 : ∑ a : α, P.pmf a = 0 := Finset.sum_eq_zero fun a _ => absurd ⟨a⟩ hne
      linarith [P.sum_one]
  apply le_antisymm
  · obtain ⟨C0, hC0_dist⟩ := hRD.achievable
    have hK0_eq : ∀ n : ℕ, floorPow2 (n + 1) 0 = 1 := fun n => by unfold floorPow2; norm_num
    let C : ∀ n : ℕ, DmsCode α (n + 1) R Rc ⊤ := fun n =>
      let ε : ℝ := 1 / ((n + 1 : ℕ) : ℝ)
      have hε0 : 0 ≤ ε := by positivity
      have hε1 : ε ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos n) (by positivity)
      { M := (C0 n).M
        hM_pos := (C0 n).hM_pos
        hM_le := (C0 n).hM_le
        enc := fun xk => (C0 n).enc (xk.1, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)
        dec := fun mk =>
          { pmf := fun y => (1 - ε) * ((C0 n).dec (mk.1, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y +
              ε * (iidDist P (n + 1)).pmf y
            nonneg := fun y => add_nonneg
              (mul_nonneg (by linarith) (((C0 n).dec _).nonneg y))
              (mul_nonneg hε0 ((iidDist P (n + 1)).nonneg y))
            sum_one := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ((C0 n).dec _).sum_one,
                (iidDist P (n + 1)).sum_one]
              ring }
        hRd := fun _ h => absurd h (by simp) }
    have hC_out : ∀ n : ℕ, ∀ y : Fin (n + 1) → α,
        ((C n).outputDist P hRc).pmf y =
          (1 - 1 / ((n + 1 : ℕ) : ℝ)) * ((C0 n).outputDist P le_rfl).pmf y +
          (1 / ((n + 1 : ℕ) : ℝ)) * (iidDist P (n + 1)).pmf y := fun n y => by
      have hK_pos : (0 : ℝ) < (floorPow2 (n + 1) Rc : ℝ) := by exact_mod_cast floorPow2_pos (n + 1) hRc
      have hK0 : (floorPow2 (n + 1) 0 : ℝ) = 1 := by exact_mod_cast hK0_eq n
      unfold DmsCode.outputDist
      rw [probDist_map_pmf_p2, probDist_map_pmf_p2]
      simp_rw [Fintype.sum_prod_type]
      dsimp only [DmsCode.jointLaw, C]
      have hsum_k : ∀ (x : Fin (n + 1) → α) (m : Fin (C0 n).M),
          ∑ k : Fin (floorPow2 (n + 1) Rc), ∑ y' : Fin (n + 1) → α,
            (if y' = y then
              (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
                ((C0 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf m *
                ((1 - 1 / ((n + 1 : ℕ) : ℝ)) *
                  ((C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y' +
                 1 / ((n + 1 : ℕ) : ℝ) * (iidDist P (n + 1)).pmf y')
            else 0) =
          (iidDist P (n + 1)).pmf x * ((C0 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf m *
            ((1 - 1 / ((n + 1 : ℕ) : ℝ)) *
              ((C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y +
             1 / ((n + 1 : ℕ) : ℝ) * (iidDist P (n + 1)).pmf y) := fun x m => by
        have hsy : ∀ k : Fin (floorPow2 (n + 1) Rc),
            ∑ y' : Fin (n + 1) → α,
              (if y' = y then
                (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
                  ((C0 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf m *
                  ((1 - 1 / ((n + 1 : ℕ) : ℝ)) *
                    ((C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y' +
                   1 / ((n + 1 : ℕ) : ℝ) * (iidDist P (n + 1)).pmf y')
              else 0) =
            (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
              ((C0 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf m *
              ((1 - 1 / ((n + 1 : ℕ) : ℝ)) *
                ((C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y +
               1 / ((n + 1 : ℕ) : ℝ) * (iidDist P (n + 1)).pmf y) := fun _ => by
          rw [Finset.sum_eq_single y]
          · rw [ite_eq_left rfl]
          · intro y' _ hne; exact ite_eq_right hne
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [Finset.sum_congr rfl fun k _ => hsy k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [ne_of_gt hK_pos]
      have h0_sum : ∀ (x : Fin (n + 1) → α) (m : Fin (C0 n).M),
          ∑ k : Fin (floorPow2 (n + 1) 0), ∑ y' : Fin (n + 1) → α,
            (if y' = y then
              (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) 0 : ℝ)) *
                ((C0 n).enc (x, k)).pmf m * ((C0 n).dec (m, k)).pmf y'
            else 0) =
          (iidDist P (n + 1)).pmf x * ((C0 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf m *
            ((C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y := fun x m => by
        rw [Finset.sum_eq_single (⟨0, floorPow2_pos (n + 1) le_rfl⟩ : Fin (floorPow2 (n + 1) 0))]
        · rw [Finset.sum_eq_single y]
          · rw [ite_eq_left rfl, hK0, div_one, mul_one]
          · intro y' _ hne; exact ite_eq_right hne
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro k _ hne; exact absurd (Fin.ext (by have := hK0_eq n; have := k.isLt; omega : k.val = 0)) hne
        · intro h; exact absurd (Finset.mem_univ _) h
      have hL_eq : ∑ x : Fin (n + 1) → α, ∑ m : Fin (C0 n).M,
            ∑ k : Fin (floorPow2 (n + 1) Rc), ∑ y' : Fin (n + 1) → α,
              (if y' = y then
                (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
                  ((C0 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf m *
                  ((1 - 1 / ((n + 1 : ℕ) : ℝ)) *
                    ((C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y' +
                   1 / ((n + 1 : ℕ) : ℝ) * (iidDist P (n + 1)).pmf y')
              else 0) =
          ∑ x : Fin (n + 1) → α, ∑ m : Fin (C0 n).M,
            (iidDist P (n + 1)).pmf x * ((C0 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf m *
              ((1 - 1 / ((n + 1 : ℕ) : ℝ)) *
                ((C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y +
               1 / ((n + 1 : ℕ) : ℝ) * (iidDist P (n + 1)).pmf y) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m _ => hsum_k x m
      have hR_eq : ∑ x : Fin (n + 1) → α, ∑ m : Fin (C0 n).M,
            ∑ k : Fin (floorPow2 (n + 1) 0), ∑ y' : Fin (n + 1) → α,
              (if y' = y then
                (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) 0 : ℝ)) *
                  ((C0 n).enc (x, k)).pmf m * ((C0 n).dec (m, k)).pmf y'
              else 0) =
          ∑ x : Fin (n + 1) → α, ∑ m : Fin (C0 n).M,
            (iidDist P (n + 1)).pmf x * ((C0 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf m *
              ((C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m _ => h0_sum x m
      have hgoal_lhs : ∑ x : Fin (n + 1) → α, ∑ m : Fin (C0 n).M,
            ∑ k : Fin (floorPow2 (n + 1) Rc), ∑ y' : Fin (n + 1) → α,
              (if y' = y then
                (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
                  ((C0 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf m *
                  ((1 - 1 / ((n + 1 : ℕ) : ℝ)) *
                    ((C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y' +
                   1 / ((n + 1 : ℕ) : ℝ) * (iidDist P (n + 1)).pmf y')
              else 0) =
          (1 - 1 / ((n + 1 : ℕ) : ℝ)) *
            (∑ x : Fin (n + 1) → α, ∑ m : Fin (C0 n).M,
              ∑ k : Fin (floorPow2 (n + 1) 0), ∑ y' : Fin (n + 1) → α,
                (if y' = y then
                  (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) 0 : ℝ)) *
                    ((C0 n).enc (x, k)).pmf m * ((C0 n).dec (m, k)).pmf y'
                else 0)) +
          (1 / ((n + 1 : ℕ) : ℝ)) * (iidDist P (n + 1)).pmf y := by
        rw [hL_eq, hR_eq]
        calc ∑ x : Fin (n + 1) → α, ∑ m : Fin (C0 n).M,
                (iidDist P (n + 1)).pmf x * ((C0 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf m *
                  ((1 - 1 / ((n + 1 : ℕ) : ℝ)) *
                    ((C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y +
                   1 / ((n + 1 : ℕ) : ℝ) * (iidDist P (n + 1)).pmf y)
            = (1 - 1 / ((n + 1 : ℕ) : ℝ)) *
                (∑ x : Fin (n + 1) → α, ∑ m : Fin (C0 n).M,
                  (iidDist P (n + 1)).pmf x * ((C0 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf m *
                    ((C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y) +
              (1 / ((n + 1 : ℕ) : ℝ)) *
                (∑ x : Fin (n + 1) → α, ∑ m : Fin (C0 n).M,
                  (iidDist P (n + 1)).pmf x * ((C0 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf m *
                    (iidDist P (n + 1)).pmf y) := by
              simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1 <;> refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
          _ = (1 - 1 / ((n + 1 : ℕ) : ℝ)) *
                (∑ x : Fin (n + 1) → α, ∑ m : Fin (C0 n).M,
                  (iidDist P (n + 1)).pmf x * ((C0 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf m *
                    ((C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y) +
              (1 / ((n + 1 : ℕ) : ℝ)) * (iidDist P (n + 1)).pmf y := by
              congr 2
              calc ∑ x : Fin (n + 1) → α, ∑ m : Fin (C0 n).M,
                      (iidDist P (n + 1)).pmf x * ((C0 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf m *
                        (iidDist P (n + 1)).pmf y
                  = ∑ x : Fin (n + 1) → α, (iidDist P (n + 1)).pmf x *
                      (∑ m : Fin (C0 n).M, ((C0 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf m) *
                      (iidDist P (n + 1)).pmf y := by
                    refine Finset.sum_congr rfl fun x _ => ?_
                    rw [Finset.mul_sum, Finset.sum_mul]
                  _ = (iidDist P (n + 1)).pmf y := by
                    simp_rw [((C0 n).enc _).sum_one, mul_one, ← Finset.sum_mul,
                      (iidDist P (n + 1)).sum_one, one_mul]
      simpa using hgoal_lhs
    have hC_dist_le : ∀ n : ℕ,
        (C n).distortion P d hRc ≤
          (C0 n).distortion P d le_rfl + dmax / ((n + 1 : ℕ) : ℝ) := fun n => by
      have hK_pos : (0 : ℝ) < (floorPow2 (n + 1) Rc : ℝ) := by exact_mod_cast floorPow2_pos (n + 1) hRc
      have hK0 : (floorPow2 (n + 1) 0 : ℝ) = 1 := by exact_mod_cast hK0_eq n
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hε1 : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos n) hn_pos.le
      unfold DmsCode.distortion expectDist
      simp_rw [Fintype.sum_prod_type]
      dsimp only [DmsCode.jointLaw, C]
      have hdropK : ∀ (x : Fin (n + 1) → α) (m : Fin (C0 n).M),
          ∑ k : Fin (floorPow2 (n + 1) Rc), ∑ y : Fin (n + 1) → α,
            (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) Rc : ℝ)) *
            ((C0 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf m *
            ((1 - 1 / ((n + 1 : ℕ) : ℝ)) *
              ((C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y +
             1 / ((n + 1 : ℕ) : ℝ) * (iidDist P (n + 1)).pmf y) *
            ∑ i : Fin (n + 1), d (x i) (y i) =
          ∑ y : Fin (n + 1) → α,
            (iidDist P (n + 1)).pmf x *
            ((C0 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf m *
            ((1 - 1 / ((n + 1 : ℕ) : ℝ)) *
              ((C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y +
             1 / ((n + 1 : ℕ) : ℝ) * (iidDist P (n + 1)).pmf y) *
            ∑ i : Fin (n + 1), d (x i) (y i) := fun x m => by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by field_simp [ne_of_gt hK_pos]
      have hdropK0 : ∀ (x : Fin (n + 1) → α) (m : Fin (C0 n).M),
          ∑ k : Fin (floorPow2 (n + 1) 0), ∑ y : Fin (n + 1) → α,
            (iidDist P (n + 1)).pmf x * (1 / (floorPow2 (n + 1) 0 : ℝ)) *
            ((C0 n).enc (x, k)).pmf m * ((C0 n).dec (m, k)).pmf y *
            ∑ i : Fin (n + 1), d (x i) (y i) =
          ∑ y : Fin (n + 1) → α,
            (iidDist P (n + 1)).pmf x *
            ((C0 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf m *
            ((C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y *
            ∑ i : Fin (n + 1), d (x i) (y i) := fun x m => by
        rw [Finset.sum_eq_single (⟨0, floorPow2_pos (n + 1) le_rfl⟩ : Fin (floorPow2 (n + 1) 0))]
        · refine Finset.sum_congr rfl fun y _ => by rw [hK0, div_one, mul_one]
        · intro k _ hne; exact absurd (Fin.ext (by have := hK0_eq n; have := k.isLt; omega : k.val = 0)) hne
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hdropK, hdropK0]
      have hsplit :
          ∑ x : Fin (n + 1) → α, ∑ m : Fin (C0 n).M, ∑ y : Fin (n + 1) → α,
            (iidDist P (n + 1)).pmf x *
            ((C0 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf m *
            ((1 - 1 / ((n + 1 : ℕ) : ℝ)) *
              ((C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y +
             1 / ((n + 1 : ℕ) : ℝ) * (iidDist P (n + 1)).pmf y) *
            ∑ i : Fin (n + 1), d (x i) (y i) =
          (1 - 1 / ((n + 1 : ℕ) : ℝ)) *
            (∑ x : Fin (n + 1) → α, ∑ m : Fin (C0 n).M, ∑ y : Fin (n + 1) → α,
              (iidDist P (n + 1)).pmf x *
              ((C0 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf m *
              ((C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y *
              ∑ i : Fin (n + 1), d (x i) (y i)) +
          (1 / ((n + 1 : ℕ) : ℝ)) *
            (∑ x : Fin (n + 1) → α, ∑ y : Fin (n + 1) → α,
              (iidDist P (n + 1)).pmf x * (iidDist P (n + 1)).pmf y *
              ∑ i : Fin (n + 1), d (x i) (y i)) := by
        trans (∑ x : Fin (n + 1) → α, ∑ m : Fin (C0 n).M, ∑ y : Fin (n + 1) → α,
            (1 - 1 / ((n + 1 : ℕ) : ℝ)) *
              ((iidDist P (n + 1)).pmf x *
               ((C0 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf m *
               ((C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y *
               ∑ i : Fin (n + 1), d (x i) (y i))) +
          (∑ x : Fin (n + 1) → α, ∑ m : Fin (C0 n).M, ∑ y : Fin (n + 1) → α,
            (1 / ((n + 1 : ℕ) : ℝ)) *
              (((C0 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf m *
               ((iidDist P (n + 1)).pmf x * (iidDist P (n + 1)).pmf y *
                ∑ i : Fin (n + 1), d (x i) (y i))))
        · simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m _ =>
            Finset.sum_congr rfl fun y _ => by ring
        · congr 1
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]
          · trans (1 / ((n + 1 : ℕ) : ℝ)) * ∑ x : Fin (n + 1) → α, ∑ m : Fin (C0 n).M, ∑ y : Fin (n + 1) → α,
                ((C0 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf m *
                ((iidDist P (n + 1)).pmf x * (iidDist P (n + 1)).pmf y * ∑ i : Fin (n + 1), d (x i) (y i))
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => ?_
              rw [Finset.mul_sum]
            · congr 1
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [← Finset.sum_mul, ((C0 n).enc _).sum_one, one_mul]
      rw [hsplit, mul_add]
      set S0 := ∑ x : Fin (n + 1) → α, ∑ m : Fin (C0 n).M, ∑ y : Fin (n + 1) → α,
        (iidDist P (n + 1)).pmf x * ((C0 n).enc (x, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf m *
        ((C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)).pmf y * ∑ i : Fin (n + 1), d (x i) (y i)
      have hS0_nn : 0 ≤ S0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (mul_nonneg ((iidDist P (n + 1)).nonneg _)
          (((C0 n).enc _).nonneg _)) (((C0 n).dec _).nonneg _)) (Finset.sum_nonneg fun _ _ => hd_nn _ _)
      have hterm2_le : (1 / ((n + 1 : ℕ) : ℝ)) *
          ∑ x : Fin (n + 1) → α, ∑ y : Fin (n + 1) → α,
            (iidDist P (n + 1)).pmf x * (iidDist P (n + 1)).pmf y *
            ∑ i : Fin (n + 1), d (x i) (y i) ≤ dmax := by
        calc (1 / ((n + 1 : ℕ) : ℝ)) *
              ∑ x : Fin (n + 1) → α, ∑ y : Fin (n + 1) → α,
                (iidDist P (n + 1)).pmf x * (iidDist P (n + 1)).pmf y *
                ∑ i : Fin (n + 1), d (x i) (y i)
            ≤ (1 / ((n + 1 : ℕ) : ℝ)) *
              ∑ x : Fin (n + 1) → α, ∑ y : Fin (n + 1) → α,
                (iidDist P (n + 1)).pmf x * (iidDist P (n + 1)).pmf y *
                (((n + 1 : ℕ) : ℝ) * dmax) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
                mul_le_mul_of_nonneg_left ?_ (mul_nonneg ((iidDist P (n + 1)).nonneg x)
                  ((iidDist P (n + 1)).nonneg y))) (by positivity)
              calc ∑ i : Fin (n + 1), d (x i) (y i)
                  ≤ ∑ _i : Fin (n + 1), dmax := Finset.sum_le_sum fun i _ => hd_le _ _
                _ = ((n + 1 : ℕ) : ℝ) * dmax := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = dmax := by
              have hs1 : ∑ x : Fin (n + 1) → α, ∑ y : Fin (n + 1) → α,
                  (iidDist P (n + 1)).pmf x * (iidDist P (n + 1)).pmf y * (((n + 1 : ℕ) : ℝ) * dmax) =
                  ((n + 1 : ℕ) : ℝ) * dmax := by
                trans (∑ x : Fin (n + 1) → α, (iidDist P (n + 1)).pmf x *
                    (∑ y : Fin (n + 1) → α, (iidDist P (n + 1)).pmf y)) * (((n + 1 : ℕ) : ℝ) * dmax)
                · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => ?_
                  rw [Finset.mul_sum, Finset.sum_mul]
                · simp_rw [(iidDist P (n + 1)).sum_one, mul_one]
                  rw [(iidDist P (n + 1)).sum_one, one_mul]
              rw [hs1]; field_simp [ne_of_gt hn_pos]
      have h1 : (1 / ((n + 1 : ℕ) : ℝ)) * ((1 - 1 / ((n + 1 : ℕ) : ℝ)) * S0) ≤
          (1 / ((n + 1 : ℕ) : ℝ)) * S0 := by
        have hsub : (1 - 1 / ((n + 1 : ℕ) : ℝ)) * S0 ≤ S0 := by
          have hpos : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
          nlinarith
        exact mul_le_mul_of_nonneg_left hsub (by positivity)
      have h2 : (1 / ((n + 1 : ℕ) : ℝ)) * ((1 / ((n + 1 : ℕ) : ℝ)) *
          ∑ x : Fin (n + 1) → α, ∑ y : Fin (n + 1) → α,
            (iidDist P (n + 1)).pmf x * (iidDist P (n + 1)).pmf y *
            ∑ i : Fin (n + 1), d (x i) (y i)) ≤ dmax / ((n + 1 : ℕ) : ℝ) := by
        calc (1 / ((n + 1 : ℕ) : ℝ)) * ((1 / ((n + 1 : ℕ) : ℝ)) * _)
            ≤ (1 / ((n + 1 : ℕ) : ℝ)) * dmax := mul_le_mul_of_nonneg_left hterm2_le (by positivity)
          _ = dmax / ((n + 1 : ℕ) : ℝ) := by ring
      linarith
    have hach : DmsAchievable P d (dmsPerFKL P) R Rc ⊤ hRc (dmsDRD P d R) Pper := by
      refine ⟨C, ?_, ?_⟩
      · refine ereal_le_coe_of_forall_pos_add_p2 fun ε hε => ?_
        have hev1 : ∀ᶠ n in atTop, (((C0 n).distortion P d le_rfl : ℝ) : EReal) ≤
            ((dmsDRD P d R + ε / 2 : ℝ) : EReal) :=
          eventually_le_of_limsup_le (half_pos hε) hC0_dist
        have htend0 : Tendsto (fun n : ℕ => dmax / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
          (tendsto_const_div_atTop_nhds_zero_nat dmax).comp (tendsto_add_atTop_nat 1)
        have hev2 : ∀ᶠ n in atTop, dmax / ((n + 1 : ℕ) : ℝ) < ε / 2 :=
          htend0.eventually (gt_mem_nhds (half_pos hε))
        refine limsup_le_of_eventually_le ((hev1.and hev2).mono fun n ⟨h1, h2⟩ => ?_)
        have h1' : (C0 n).distortion P d le_rfl ≤ dmsDRD P d R + ε / 2 := EReal.coe_le_coe_iff.mp h1
        exact EReal.coe_le_coe_iff.mpr (by linarith [hC_dist_le n])
      · have hper_le : ∀ n : ℕ, dmsPerFKL P (n + 1) ((C n).outputDist P hRc) ≤
            ((log2 ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal) := fun n => by
          have hprop := prop_collapse_a_dms (Nat.succ_pos n) P ((C0 n).outputDist P le_rfl)
          have hM_eq : (C n).outputDist P hRc =
              { pmf := fun y => (1 - 1 / ((n + 1 : ℕ) : ℝ)) * ((C0 n).outputDist P le_rfl).pmf y +
                  (1 / ((n + 1 : ℕ) : ℝ)) * (iidDist P (n + 1)).pmf y
                nonneg := fun y => add_nonneg
                  (mul_nonneg (by have : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos n) (by positivity); linarith)
                    (((C0 n).outputDist P le_rfl).nonneg y))
                  (mul_nonneg (by positivity) ((iidDist P (n + 1)).nonneg y))
                sum_one := by
                  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum,
                    ((C0 n).outputDist P le_rfl).sum_one, (iidDist P (n + 1)).sum_one]
                  ring } :=
            probDist_ext_p2 (hC_out n)
          have hac : AbsCont (iidDist P (n + 1)) ((C n).outputDist P hRc) := fun y h0 => by
            by_contra hne
            have hpos : 0 < (iidDist P (n + 1)).pmf y :=
              lt_of_le_of_ne ((iidDist P (n + 1)).nonneg y) (Ne.symm hne)
            have hle : (1 / ((n + 1 : ℕ) : ℝ)) * (iidDist P (n + 1)).pmf y ≤
                ((C n).outputDist P hRc).pmf y := by
              rw [hC_out n y]
              have h1 : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos n) (by positivity)
              linarith [mul_nonneg (sub_nonneg.mpr h1) (((C0 n).outputDist P le_rfl).nonneg y)]
            have hpos' : 0 < (1 / ((n + 1 : ℕ) : ℝ)) * (iidDist P (n + 1)).pmf y := by positivity
            linarith
          unfold dmsPerFKL
          rw [ite_eq_left hac, hM_eq]
          exact EReal.coe_le_coe_iff.mpr hprop.2.1
        have hls0 : limsup (fun n => dmsPerFKL P (n + 1) ((C n).outputDist P hRc)) atTop ≤ (0 : EReal) := by
          refine ereal_le_coe_of_forall_pos_add_p2 fun ε hε => ?_
          have hev := tendsto_log2_div_nat_p2.eventually (gt_mem_nhds hε)
          refine limsup_le_of_eventually_le (hev.mono fun n hn => ?_)
          exact (hper_le n).trans (EReal.coe_le_coe_iff.mpr (by linarith))
        exact hls0.trans (EReal.coe_le_coe_iff.mpr hP)
    exact sInf_le ⟨dmsDRD P d R, rfl, hach⟩
  · refine le_sInf ?_
    rintro x ⟨D, rfl, ⟨C, hD, _⟩⟩
    exact (hRD.converse Rc hRc ⊤ C).trans hD

/-! ### 2. Proposition 2(a): Vector Gaussian Normalized Forward-KL Collapse -/

/-- Elementary `rnDeriv` domination bound: if `μ ≤ ENNReal.ofReal c • ν` (`c ≥ 1`) for
probability measures `μ, ν`, then `μ.rnDeriv ν x ≤ ENNReal.ofReal c` for `ν`-a.e. `x`. -/
lemma rnDeriv_le_of_le_smul {β : Type*} [MeasurableSpace β]
    (μ ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ} (hc : 1 ≤ c) (hle : μ ≤ ENNReal.ofReal c • ν) :
    ∀ᵐ x ∂ν, μ.rnDeriv ν x ≤ ENNReal.ofReal c := by
  have hac : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun s _ hνs => by
    have := hle s
    rw [Measure.smul_apply, smul_eq_mul, hνs, mul_zero] at this
    exact le_antisymm this zero_le
  -- Show `ν { x | ENNReal.ofReal c + (n + 1)⁻¹ ≤ μ.rnDeriv ν x } = 0` for every `n : ℕ`
  have hstep : ∀ n : ℕ, ν { x | ENNReal.ofReal c + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ μ.rnDeriv ν x } = 0 := by
    intro n
    let s := { x | ENNReal.ofReal c + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ μ.rnDeriv ν x }
    have hs : MeasurableSet s := measurableSet_le measurable_const (Measure.measurable_rnDeriv μ ν)
    have hlow : (ENNReal.ofReal c + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * ν s ≤ μ s := by
      rw [← Measure.setLIntegral_rnDeriv hac s]
      calc (ENNReal.ofReal c + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) * ν s
          = ∫⁻ _x in s, (ENNReal.ofReal c + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ∂ν := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ x in s, μ.rnDeriv ν x ∂ν := setLIntegral_mono_ae (Measure.measurable_rnDeriv μ ν).aemeasurable
            (ae_of_all _ fun x hx => hx)
    have hup : μ s ≤ ENNReal.ofReal c * ν s := by simpa [Measure.smul_apply, smul_eq_mul] using hle s
    have hcomb : ENNReal.ofReal c * ν s + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ν s ≤ ENNReal.ofReal c * ν s := by
      rw [← add_mul]; exact hlow.trans hup
    have hfin : ENNReal.ofReal c * ν s ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν s)
    have h0 : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ν s = 0 := by
      have hcomb' : ENNReal.ofReal c * ν s + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ν s ≤ ENNReal.ofReal c * ν s + 0 := by
        rwa [add_zero]
      exact le_antisymm ((ENNReal.add_le_add_iff_left hfin).mp hcomb') zero_le
    have hinv_ne : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    exact (mul_eq_zero.mp h0).resolve_left hinv_ne
  rw [ae_iff]
  have hsub : { x | ¬ μ.rnDeriv ν x ≤ ENNReal.ofReal c } ⊆
      ⋃ n : ℕ, { x | ENNReal.ofReal c + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ μ.rnDeriv ν x } := by
    intro x hx
    simp only [Set.mem_setOf_eq, not_le] at hx
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    by_cases htop : μ.rnDeriv ν x = ⊤
    · exact ⟨0, htop ▸ le_top⟩
    · have hlt : (ENNReal.ofReal c).toReal < (μ.rnDeriv ν x).toReal :=
        (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top htop).mpr hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      refine ⟨n, ?_⟩
      have h1 : (ENNReal.ofReal c + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹).toReal ≤ (μ.rnDeriv ν x).toReal := by
        rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast (Nat.succ_pos n).ne')),
            ENNReal.toReal_inv, ENNReal.toReal_natCast, ← one_div]
        push_cast; linarith
      exact (ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
        ENNReal.inv_ne_top.mpr (by exact_mod_cast (Nat.succ_pos n).ne')⟩) htop).mp h1
  have htsum : (∑' n : ℕ, ν { x | ENNReal.ofReal c + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ μ.rnDeriv ν x }) = 0 :=
    ENNReal.tsum_eq_zero.mpr hstep
  exact le_antisymm ((measure_mono hsub).trans ((measure_iUnion_le _).trans htsum.le)) zero_le

/-- General measure-theoretic KL domination bound: if `μ ≤ ENNReal.ofReal c • ν` (`c ≥ 1`)
for probability measures `μ, ν`, then `klDiv μ ν ≤ ENNReal.ofReal (Real.log c)`. -/
lemma klDiv_le_log_of_le_smul {β : Type*} [MeasurableSpace β]
    (μ ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ} (hc : 1 ≤ c) (hle : μ ≤ ENNReal.ofReal c • ν) :
    InformationTheory.klDiv μ ν ≤ ENNReal.ofReal (Real.log c) := by
  have hc_pos : 0 < c := by linarith
  have hac : μ ≪ ν := Measure.AbsolutelyContinuous.mk fun s _ hνs => by
    have := hle s
    rw [Measure.smul_apply, smul_eq_mul, hνs, mul_zero] at this
    exact le_antisymm this zero_le
  rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac]
  have hrn_le := rnDeriv_le_of_le_smul μ ν hc hle
  have hrn_toReal_le : ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal ≤ c := by
    filter_upwards [hrn_le] with x hx
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans (by rw [ENNReal.toReal_ofReal hc_pos.le])
  have hrn_int : Integrable (fun x => (μ.rnDeriv ν x).toReal) ν := by
    refine Integrable.mono' (integrable_const c)
      ((Measure.measurable_rnDeriv μ ν).ennreal_toReal.aestronglyMeasurable) ?_
    filter_upwards [hrn_toReal_le] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact hx
  have hkl_le_pt : ∀ᵐ x ∂ν, InformationTheory.klFun (μ.rnDeriv ν x).toReal ≤
      (μ.rnDeriv ν x).toReal * Real.log c + 1 - (μ.rnDeriv ν x).toReal := by
    filter_upwards [hrn_toReal_le] with x hx
    unfold InformationTheory.klFun
    set r := (μ.rnDeriv ν x).toReal
    have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
    by_cases hr_pos : 0 < r
    · have hlog : Real.log r ≤ Real.log c := Real.log_le_log hr_pos hx
      have hmul : r * Real.log r ≤ r * Real.log c := mul_le_mul_of_nonneg_left hlog hr0
      linarith
    · have hr_zero : r = 0 := le_antisymm (not_lt.mp hr_pos) hr0
      simp [hr_zero]
  have hbd_int : Integrable (fun x => (μ.rnDeriv ν x).toReal * Real.log c + 1 -
      (μ.rnDeriv ν x).toReal) ν :=
    ((hrn_int.mul_const (Real.log c)).add (integrable_const 1)).sub hrn_int
  have hkl_int : Integrable (fun x => InformationTheory.klFun (μ.rnDeriv ν x).toReal) ν := by
    refine Integrable.mono' hbd_int
      ((InformationTheory.measurable_klFun.comp (Measure.measurable_rnDeriv μ ν).ennreal_toReal).aestronglyMeasurable) ?_
    filter_upwards [hkl_le_pt] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (InformationTheory.klFun_nonneg ENNReal.toReal_nonneg)]
    exact hx
  rw [← ofReal_integral_eq_lintegral_ofReal hkl_int
      (ae_of_all _ fun _ => InformationTheory.klFun_nonneg ENNReal.toReal_nonneg)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hint_rn : ∫ x, (μ.rnDeriv ν x).toReal ∂ν = 1 := by
    have hlint : ∫⁻ x, μ.rnDeriv ν x ∂ν = 1 := by
      have h := Measure.setLIntegral_rnDeriv hac Set.univ
      simpa using h
    rw [← ENNReal.toReal_one, ← hlint]
    exact integral_toReal (Measure.measurable_rnDeriv μ ν).aemeasurable (Measure.rnDeriv_lt_top μ ν)
  have hadd_int : Integrable (fun x => (μ.rnDeriv ν x).toReal * Real.log c + 1) ν :=
    (hrn_int.mul_const (Real.log c)).add (integrable_const 1)
  calc ∫ x, InformationTheory.klFun (μ.rnDeriv ν x).toReal ∂ν
      ≤ ∫ x, ((μ.rnDeriv ν x).toReal * Real.log c + 1 - (μ.rnDeriv ν x).toReal) ∂ν :=
        integral_mono_ae hkl_int hbd_int hkl_le_pt
    _ = (∫ x, (μ.rnDeriv ν x).toReal ∂ν) * Real.log c + (∫ _x, (1 : ℝ) ∂ν) -
        (∫ x, (μ.rnDeriv ν x).toReal ∂ν) := by
        rw [integral_sub hadd_int hrn_int, integral_add (hrn_int.mul_const _) (integrable_const 1),
            integral_mul_const]
    _ = Real.log c := by
        rw [hint_rn, integral_const, probReal_univ, smul_eq_mul, one_mul]; ring

private lemma continuous_finset_sum_p2 {α ι M : Type*} [TopologicalSpace α] [TopologicalSpace M]
    [AddCommMonoid M] [ContinuousAdd M] (s : Finset ι) {f : ι → α → M}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_sqEuclidDist_pair_p2 (d : ℕ) :
    Continuous (fun p : (Fin d → ℝ) × (Fin d → ℝ) => sqEuclidDist p.1 p.2) := by
  unfold sqEuclidDist
  refine ENNReal.continuous_ofReal.comp (continuous_finset_sum_p2 Finset.univ fun i _ => ?_)
  exact (((continuous_apply i).comp continuous_fst).sub
    ((continuous_apply i).comp continuous_snd)).pow 2

private lemma measurable_sqEuclidDist_pair_p2 (d : ℕ) :
    Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => sqEuclidDist p.1 p.2) :=
  (continuous_sqEuclidDist_pair_p2 d).measurable

private lemma measurable_sum_sqEuclidDist_pair_p2 (n d : ℕ) :
    Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ) =>
      ∑ t : Fin n, sqEuclidDist (p.1 t) (p.2 t)) :=
  (continuous_finset_sum_p2 Finset.univ fun t _ =>
    (continuous_sqEuclidDist_pair_p2 d).comp
      (((continuous_apply t).comp continuous_fst).prodMk
        ((continuous_apply t).comp continuous_snd))).measurable

private lemma measurable_lintegral_sum_sqEuclidDist_p2 {n d : ℕ}
    (ν : Measure (Fin n → Fin d → ℝ)) [SFinite ν] :
    Measurable (fun x : Fin n → Fin d → ℝ =>
      ∫⁻ y : Fin n → Fin d → ℝ, (∑ t : Fin n, sqEuclidDist (x t) (y t)) ∂ν) :=
  Measurable.lintegral_prod_right' (measurable_sum_sqEuclidDist_pair_p2 n d)

private lemma measurable_coord_sq_pair_p2 {d : ℕ} (i : Fin d) :
    Measurable (fun p : (Fin d → ℝ) × (Fin d → ℝ) => ENNReal.ofReal ((p.1 i - p.2 i) ^ 2)) :=
  ENNReal.measurable_ofReal.comp
    ((((measurable_pi_apply i).comp measurable_fst).sub
      ((measurable_pi_apply i).comp measurable_snd)).pow_const 2)

set_option maxHeartbeats 800000 in
/-- Expected squared Euclidean distance between two independent `N(0, diag(λ))` vectors equals
`2 ∑_i λ_i`. -/
lemma lintegral_sqEuclidDist_vecGauss_indep {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i) :
    ∫⁻ x : Fin d → ℝ, (∫⁻ y : Fin d → ℝ, sqEuclidDist x y ∂(vecGaussMeasure lam))
      ∂(vecGaussMeasure lam) = ENNReal.ofReal (2 * ∑ i : Fin d, lam i) := by
  have hgauss_m2 : ∀ i : Fin d,
      ∫ x : Fin d → ℝ, (x i) ^ 2 ∂(vecGaussMeasure lam) = lam i := fun i => by
    have hmp := MeasureTheory.measurePreserving_eval (fun j : Fin d =>
      ProbabilityTheory.gaussianReal 0 (lam j).toNNReal) i
    unfold vecGaussMeasure
    have hme := hmp.map_eq
    have h1 : ∫ t : ℝ, t ^ 2 ∂(ProbabilityTheory.gaussianReal 0 (lam i).toNNReal) =
        ∫ x : Fin d → ℝ, (x i) ^ 2 ∂(Measure.pi fun j : Fin d => ProbabilityTheory.gaussianReal 0 (lam j).toNNReal) := by
      rw [← hme, integral_map hmp.measurable.aemeasurable (by fun_prop : Continuous (fun t : ℝ => t ^ 2)).aestronglyMeasurable]
    rw [← h1]
    have hvar : ProbabilityTheory.variance (id : ℝ → ℝ)
        (ProbabilityTheory.gaussianReal 0 (lam i).toNNReal) = lam i := by
      rw [ProbabilityTheory.variance_id_gaussianReal]
      exact Real.coe_toNNReal (lam i) (hlam i).le
    have hmean : ∫ t : ℝ, t ∂(ProbabilityTheory.gaussianReal 0 (lam i).toNNReal) = 0 := by
      simpa using ProbabilityTheory.integral_id_gaussianReal (μ := 0) (v := (lam i).toNNReal)
    have hmem : MemLp (id : ℝ → ℝ) 2 (ProbabilityTheory.gaussianReal 0 (lam i).toNNReal) :=
      ProbabilityTheory.memLp_id_gaussianReal 2
    rw [ProbabilityTheory.variance_eq_integral hmem.aemeasurable] at hvar
    simpa [hmean] using hvar
  have hgauss_m1 : ∀ i : Fin d,
      ∫ x : Fin d → ℝ, x i ∂(vecGaussMeasure lam) = 0 := fun i => by
    have hmp := MeasureTheory.measurePreserving_eval (fun j : Fin d =>
      ProbabilityTheory.gaussianReal 0 (lam j).toNNReal) i
    unfold vecGaussMeasure
    have hme := hmp.map_eq
    have h1 : ∫ t : ℝ, t ∂(ProbabilityTheory.gaussianReal 0 (lam i).toNNReal) =
        ∫ x : Fin d → ℝ, x i ∂(Measure.pi fun j : Fin d => ProbabilityTheory.gaussianReal 0 (lam j).toNNReal) := by
      change ∫ t : ℝ, id t ∂(ProbabilityTheory.gaussianReal 0 (lam i).toNNReal) = _
      rw [← hme, integral_map hmp.measurable.aemeasurable continuous_id.aestronglyMeasurable]
      rfl
    rw [← h1]
    simpa using ProbabilityTheory.integral_id_gaussianReal (μ := 0) (v := (lam i).toNNReal)
  have hcoord : ∀ i : Fin d,
      ∫⁻ x : Fin d → ℝ, (∫⁻ y : Fin d → ℝ, ENNReal.ofReal ((x i - y i) ^ 2) ∂(vecGaussMeasure lam))
        ∂(vecGaussMeasure lam) = ENNReal.ofReal (2 * lam i) := fun i => by
    have hmp := MeasureTheory.measurePreserving_eval (fun j : Fin d =>
      ProbabilityTheory.gaussianReal 0 (lam j).toNNReal) i
    have hmem_t : MemLp (id : ℝ → ℝ) 2 (ProbabilityTheory.gaussianReal 0 (lam i).toNNReal) :=
      ProbabilityTheory.memLp_id_gaussianReal 2
    have hmem_x : Integrable (fun x : Fin d → ℝ => (x i) ^ 2) (vecGaussMeasure lam) := by
      have hsq : Integrable (fun t : ℝ => t ^ 2) (ProbabilityTheory.gaussianReal 0 (lam i).toNNReal) := by
        simpa using hmem_t.integrable_sq
      unfold vecGaussMeasure
      exact hmp.integrable_comp_of_integrable hsq
    have hmem_x1 : Integrable (fun x : Fin d → ℝ => x i) (vecGaussMeasure lam) := by
      have h1 : Integrable (id : ℝ → ℝ) (ProbabilityTheory.gaussianReal 0 (lam i).toNNReal) :=
        hmem_t.integrable one_le_two
      unfold vecGaussMeasure
      exact hmp.integrable_comp_of_integrable h1
    have hinner : ∀ x : Fin d → ℝ,
        ∫⁻ y : Fin d → ℝ, ENNReal.ofReal ((x i - y i) ^ 2) ∂(vecGaussMeasure lam) =
          ENNReal.ofReal ((x i) ^ 2 + lam i) := fun x => by
      have hsub_int : Integrable (fun y : Fin d → ℝ => (x i) ^ 2 - 2 * x i * y i) (vecGaussMeasure lam) :=
        (integrable_const _).sub (hmem_x1.const_mul _)
      have hint_y : Integrable (fun y : Fin d → ℝ => (x i - y i) ^ 2) (vecGaussMeasure lam) := by
        have hrew : (fun y : Fin d → ℝ => (x i - y i) ^ 2) =
            fun y => (x i) ^ 2 - 2 * x i * y i + (y i) ^ 2 := by funext y; ring
        rw [hrew]; exact hsub_int.add hmem_x
      rw [← ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all _ fun _ => sq_nonneg _)]
      congr 1
      have hrew : (fun y : Fin d → ℝ => (x i - y i) ^ 2) =
          fun y => (x i) ^ 2 - 2 * x i * y i + (y i) ^ 2 := by funext y; ring
      rw [hrew, integral_add hsub_int hmem_x,
          integral_sub (integrable_const _) (hmem_x1.const_mul _),
          integral_const, probReal_univ, smul_eq_mul, one_mul,
          integral_const_mul, hgauss_m1 i, mul_zero, sub_zero, hgauss_m2 i]
    simp_rw [hinner]
    have hint_x : Integrable (fun x : Fin d → ℝ => (x i) ^ 2 + lam i) (vecGaussMeasure lam) :=
      hmem_x.add (integrable_const _)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_x
        (ae_of_all _ fun x => add_nonneg (sq_nonneg _) (hlam i).le)]
    congr 1
    rw [integral_add hmem_x (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
        one_mul, hgauss_m2 i]
    ring
  have hsum_inner : ∀ x : Fin d → ℝ,
      ∫⁻ y : Fin d → ℝ, sqEuclidDist x y ∂(vecGaussMeasure lam) =
        ∑ i : Fin d, ∫⁻ y : Fin d → ℝ, ENNReal.ofReal ((x i - y i) ^ 2) ∂(vecGaussMeasure lam) := fun x => by
    unfold sqEuclidDist
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
    exact lintegral_finset_sum_p2 Finset.univ fun i _ =>
      ENNReal.measurable_ofReal.comp ((measurable_const.sub (measurable_pi_apply i)).pow_const 2)
  simp_rw [hsum_inner]
  rw [lintegral_finset_sum_p2 Finset.univ
      (f := fun (i : Fin d) (x : Fin d → ℝ) => ∫⁻ y : Fin d → ℝ, ENNReal.ofReal ((x i - y i) ^ 2) ∂(vecGaussMeasure lam))
      fun i _ => Measurable.lintegral_prod_right' (measurable_coord_sq_pair_p2 i)]
  simp_rw [hcoord]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by linarith [hlam i]), ← Finset.mul_sum]

set_option maxHeartbeats 800000 in
/-- **Proposition 2(a) (`prop:collapse`, vector Gaussian operational proof):**
Under normalized forward KL `generalPerFKL` with `R_d = ∞`, for every vector Gaussian source
`N(0, diag(λ))` (`λ_i > 0`) under squared Euclidean distortion and `R, R_c, P ≥ 0`:
`D*_FKL(R, R_c, ∞, P) = D_RD^Gauss(R)` (assuming `CitedShannonRDGauss`). -/
theorem prop_collapse_a_gauss_full {d : ℕ} (lam : Fin d → ℝ) (hlam : ∀ i, 0 < lam i)
    {R Rc Pper : ℝ} (hRc : 0 ≤ Rc) (hP : 0 ≤ Pper)
    (hRD : CitedShannonRDGauss lam R) :
    generalDStar (vecGaussMeasure lam) sqEuclidDist
      (generalPerFKL (vecGaussMeasure lam)) R Rc ⊤ Pper = (gaussDR lam R : EReal) := by
  let μ := vecGaussMeasure lam
  have h2lam_nn : 0 ≤ 2 * ∑ i : Fin d, lam i :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => (hlam i).le)
  apply le_antisymm
  · obtain ⟨C0, hC0_dist⟩ := hRD.achievable
    have hK0_eq : ∀ n : ℕ, floorPow2 (n + 1) 0 = 1 := fun n => by unfold floorPow2; norm_num
    let C : ∀ n : ℕ, GeneralCode (Fin d → ℝ) (n + 1) R Rc ⊤ := fun n =>
      let ε : ℝ := 1 / ((n + 1 : ℕ) : ℝ)
      { M := (C0 n).M
        hM_pos := (C0 n).hM_pos
        hM_le := (C0 n).hM_le
        enc := fun x _k => (C0 n).enc x ⟨0, floorPow2_pos (n + 1) le_rfl⟩
        hEncMeas := fun _k m => (C0 n).hEncMeas ⟨0, floorPow2_pos (n + 1) le_rfl⟩ m
        dec := fun mk =>
          ENNReal.ofReal (1 - ε) • (C0 n).dec (mk.1, ⟨0, floorPow2_pos (n + 1) le_rfl⟩) +
          ENNReal.ofReal ε • GeneralCode.iidMeasure μ (n + 1)
        hDecProb := fun mk => by
          have := (C0 n).hDecProb (mk.1, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)
          have : IsProbabilityMeasure (GeneralCode.iidMeasure μ (n + 1)) := by
            unfold GeneralCode.iidMeasure; infer_instance
          have hε0 : 0 ≤ ε := by positivity
          have hε1 : ε ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos n) (by positivity)
          constructor
          simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
          rw [← ENNReal.ofReal_add (by linarith) hε0, sub_add_cancel, ENNReal.ofReal_one]
        hRd := fun _ h => absurd h (by simp) }
    have hC_out_ge : ∀ n : ℕ,
        GeneralCode.iidMeasure μ (n + 1) ≤
          ENNReal.ofReal ((n + 1 : ℕ) : ℝ) • (C n).outputMeasure μ := fun n => by
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      intro s
      have hfin_apply : ∀ {ι : Type} (S : Finset ι) (f : ι → Measure (Fin (n + 1) → Fin d → ℝ)),
          (∑ i ∈ S, f i) s = ∑ i ∈ S, f i s := fun S f => by
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih => rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]
      have hsum_prob := (C n).sum_msgSeedProb μ hRc
      have hout_ge : ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) * GeneralCode.iidMeasure μ (n + 1) s ≤
          (C n).outputMeasure μ s := by
        unfold GeneralCode.outputMeasure
        rw [hfin_apply Finset.univ]
        calc ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) * GeneralCode.iidMeasure μ (n + 1) s
            = (∑ m : Fin (C n).M, ∑ k : Fin (floorPow2 (n + 1) Rc), (C n).msgSeedProb μ m k) *
                (ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) * GeneralCode.iidMeasure μ (n + 1) s) := by
              rw [hsum_prob, one_mul]
          _ = ∑ m : Fin (C n).M, ∑ k : Fin (floorPow2 (n + 1) Rc),
                (C n).msgSeedProb μ m k *
                (ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) * GeneralCode.iidMeasure μ (n + 1) s) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ => Finset.sum_mul _ _ _
          _ ≤ ∑ m : Fin (C n).M, (∑ k : Fin (floorPow2 (n + 1) Rc),
                (C n).msgSeedProb μ m k • (C n).dec (m, k)) s := by
              refine Finset.sum_le_sum fun m _ => ?_
              rw [hfin_apply Finset.univ]
              refine Finset.sum_le_sum fun k _ => ?_
              simp only [Measure.smul_apply, smul_eq_mul]
              gcongr
              dsimp only [C]
              simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
              exact le_add_self
      simp only [Measure.smul_apply, smul_eq_mul]
      calc GeneralCode.iidMeasure μ (n + 1) s
          = ENNReal.ofReal ((n + 1 : ℕ) : ℝ) *
              (ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) * GeneralCode.iidMeasure μ (n + 1) s) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul hn_pos.le,
                mul_one_div_cancel (ne_of_gt hn_pos), ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal ((n + 1 : ℕ) : ℝ) * (C n).outputMeasure μ s := by gcongr
    have hC_dist_le : ∀ n : ℕ,
        (C n).distortion μ sqEuclidDist ≤
          (C0 n).distortion μ sqEuclidDist +
            (((2 * ∑ i : Fin d, lam i) / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal) := fun n => by
      have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hK_pos : 0 < floorPow2 (n + 1) Rc := floorPow2_pos (n + 1) hRc
      have hK_ne : (floorPow2 (n + 1) Rc : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK_pos.ne'
      have hK_top : (floorPow2 (n + 1) Rc : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hK0 : (floorPow2 (n + 1) 0 : ℝ≥0∞) = 1 := by exact_mod_cast hK0_eq n
      have h_iid_dist :
          ∫⁻ x : Fin (n + 1) → Fin d → ℝ,
            (∫⁻ y : Fin (n + 1) → Fin d → ℝ, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
              ∂(GeneralCode.iidMeasure μ (n + 1))) ∂(GeneralCode.iidMeasure μ (n + 1)) =
          ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * ∑ i : Fin d, lam i) := by
        have hinner : ∀ x : Fin (n + 1) → Fin d → ℝ,
            ∫⁻ y : Fin (n + 1) → Fin d → ℝ, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
              ∂(GeneralCode.iidMeasure μ (n + 1)) =
            ∑ t : Fin (n + 1), ∫⁻ z : Fin d → ℝ, sqEuclidDist (x t) z ∂μ := fun x => by
          rw [lintegral_finset_sum_p2 Finset.univ
            (f := fun (t : Fin (n + 1)) (y : Fin (n + 1) → Fin d → ℝ) => sqEuclidDist (x t) (y t))
            fun t _ => ((continuous_sqEuclidDist_pair_p2 d).comp
              (continuous_const.prodMk (continuous_apply t))).measurable]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin (n + 1) => μ) t
          unfold GeneralCode.iidMeasure
          exact hmp.lintegral_comp (f := fun z => sqEuclidDist (x t) z)
            ((continuous_sqEuclidDist_pair_p2 d).comp (continuous_const.prodMk continuous_id)).measurable
        simp_rw [hinner]
        rw [lintegral_finset_sum_p2 Finset.univ
          (f := fun (t : Fin (n + 1)) (x : Fin (n + 1) → Fin d → ℝ) => ∫⁻ z : Fin d → ℝ, sqEuclidDist (x t) z ∂μ)
          fun t _ => (Measurable.lintegral_prod_right' (measurable_sqEuclidDist_pair_p2 d)).comp (measurable_pi_apply t)]
        have hcoord : ∀ t : Fin (n + 1),
            ∫⁻ x : Fin (n + 1) → Fin d → ℝ, (∫⁻ z : Fin d → ℝ, sqEuclidDist (x t) z ∂μ)
              ∂(GeneralCode.iidMeasure μ (n + 1)) = ENNReal.ofReal (2 * ∑ i : Fin d, lam i) := fun t => by
          have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin (n + 1) => μ) t
          unfold GeneralCode.iidMeasure
          rw [hmp.lintegral_comp (f := fun w => ∫⁻ z : Fin d → ℝ, sqEuclidDist w z ∂μ)
            (Measurable.lintegral_prod_right' (measurable_sqEuclidDist_pair_p2 d))]
          exact lintegral_sqEuclidDist_vecGauss_indep hlam
        simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      unfold GeneralCode.distortion
      have h_er : (((2 * ∑ i : Fin d, lam i) / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal) =
          ((ENNReal.ofReal ((2 * ∑ i : Fin d, lam i) / ((n + 1 : ℕ) : ℝ)) : ℝ≥0∞) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
      rw [h_er, ← EReal.coe_ennreal_add]
      refine EReal.coe_ennreal_le_coe_ennreal_iff.mpr ?_
      have hterm_le :
          ∑ m : Fin (C n).M, ∑ k : Fin (floorPow2 (n + 1) Rc),
            (floorPow2 (n + 1) Rc : ℝ≥0∞)⁻¹ *
              ∫⁻ x, ENNReal.ofReal (((C n).enc x k).pmf m) *
                (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t)) ∂((C n).dec (m, k)))
                ∂(GeneralCode.iidMeasure μ (n + 1)) ≤
          (∑ m : Fin (C0 n).M, ∑ k : Fin (floorPow2 (n + 1) 0),
            (floorPow2 (n + 1) 0 : ℝ≥0∞)⁻¹ *
              ∫⁻ x, ENNReal.ofReal (((C0 n).enc x k).pmf m) *
                (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t)) ∂((C0 n).dec (m, k)))
                ∂(GeneralCode.iidMeasure μ (n + 1))) +
          ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) *
            (((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * ∑ i : Fin d, lam i)) := by
        dsimp only [C]
        have hdropK : ∀ m : Fin (C0 n).M,
            ∑ k : Fin (floorPow2 (n + 1) Rc),
              (floorPow2 (n + 1) Rc : ℝ≥0∞)⁻¹ *
                ∫⁻ x, ENNReal.ofReal (((C0 n).enc x ⟨0, floorPow2_pos (n + 1) le_rfl⟩).pmf m) *
                  (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                    ∂(ENNReal.ofReal (1 - 1 / ((n + 1 : ℕ) : ℝ)) •
                        (C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩) +
                      ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) • GeneralCode.iidMeasure μ (n + 1)))
                  ∂(GeneralCode.iidMeasure μ (n + 1)) =
            ∫⁻ x, ENNReal.ofReal (((C0 n).enc x ⟨0, floorPow2_pos (n + 1) le_rfl⟩).pmf m) *
              (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                ∂(ENNReal.ofReal (1 - 1 / ((n + 1 : ℕ) : ℝ)) •
                    (C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩) +
                  ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) • GeneralCode.iidMeasure μ (n + 1)))
              ∂(GeneralCode.iidMeasure μ (n + 1)) := fun m => by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← mul_assoc, ENNReal.mul_inv_cancel hK_ne hK_top, one_mul]
        have hdropK0 : ∀ m : Fin (C0 n).M,
            ∑ k : Fin (floorPow2 (n + 1) 0),
              (floorPow2 (n + 1) 0 : ℝ≥0∞)⁻¹ *
                ∫⁻ x, ENNReal.ofReal (((C0 n).enc x k).pmf m) *
                  (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t)) ∂((C0 n).dec (m, k)))
                  ∂(GeneralCode.iidMeasure μ (n + 1)) =
            ∫⁻ x, ENNReal.ofReal (((C0 n).enc x ⟨0, floorPow2_pos (n + 1) le_rfl⟩).pmf m) *
              (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                ∂((C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)))
              ∂(GeneralCode.iidMeasure μ (n + 1)) := fun m => by
          rw [Finset.sum_eq_single (⟨0, floorPow2_pos (n + 1) le_rfl⟩ : Fin (floorPow2 (n + 1) 0))]
          · simp [hK0]
          · intro k _ hne; exact absurd (Fin.ext (by have := hK0_eq n; have := k.isLt; omega : k.val = 0)) hne
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hdropK, hdropK0]
        have hsplit : ∀ m : Fin (C0 n).M,
            ∫⁻ x, ENNReal.ofReal (((C0 n).enc x ⟨0, floorPow2_pos (n + 1) le_rfl⟩).pmf m) *
              (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                ∂(ENNReal.ofReal (1 - 1 / ((n + 1 : ℕ) : ℝ)) •
                    (C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩) +
                  ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) • GeneralCode.iidMeasure μ (n + 1)))
              ∂(GeneralCode.iidMeasure μ (n + 1)) ≤
            (∫⁻ x, ENNReal.ofReal (((C0 n).enc x ⟨0, floorPow2_pos (n + 1) le_rfl⟩).pmf m) *
              (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                ∂((C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)))
              ∂(GeneralCode.iidMeasure μ (n + 1))) +
            ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) *
              (∫⁻ x, ENNReal.ofReal (((C0 n).enc x ⟨0, floorPow2_pos (n + 1) le_rfl⟩).pmf m) *
                (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                  ∂(GeneralCode.iidMeasure μ (n + 1)))
                ∂(GeneralCode.iidMeasure μ (n + 1))) := fun m => by
          have hdec : ∀ x : Fin (n + 1) → Fin d → ℝ,
              ∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                ∂(ENNReal.ofReal (1 - 1 / ((n + 1 : ℕ) : ℝ)) •
                    (C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩) +
                  ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) • GeneralCode.iidMeasure μ (n + 1)) ≤
              (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                ∂((C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩))) +
              ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) *
                (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                  ∂(GeneralCode.iidMeasure μ (n + 1))) := fun x => by
            rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
                smul_eq_mul, smul_eq_mul]
            gcongr
            have hle1 : ENNReal.ofReal (1 - 1 / ((n + 1 : ℕ) : ℝ)) ≤ 1 :=
              ENNReal.ofReal_le_one.mpr (by linarith [show (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) by positivity])
            calc ENNReal.ofReal (1 - 1 / ((n + 1 : ℕ) : ℝ)) * _
                ≤ 1 * _ := by gcongr
              _ = _ := one_mul _
          calc ∫⁻ x, ENNReal.ofReal (((C0 n).enc x ⟨0, floorPow2_pos (n + 1) le_rfl⟩).pmf m) *
                  (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                    ∂(ENNReal.ofReal (1 - 1 / ((n + 1 : ℕ) : ℝ)) •
                        (C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩) +
                      ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) • GeneralCode.iidMeasure μ (n + 1)))
                  ∂(GeneralCode.iidMeasure μ (n + 1))
              ≤ ∫⁻ x, (ENNReal.ofReal (((C0 n).enc x ⟨0, floorPow2_pos (n + 1) le_rfl⟩).pmf m) *
                  (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                    ∂((C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩))) +
                  ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) *
                    (ENNReal.ofReal (((C0 n).enc x ⟨0, floorPow2_pos (n + 1) le_rfl⟩).pmf m) *
                      (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                        ∂(GeneralCode.iidMeasure μ (n + 1)))))
                  ∂(GeneralCode.iidMeasure μ (n + 1)) := by
                refine lintegral_mono fun x => ?_
                have hdx := hdec x
                calc ENNReal.ofReal (((C0 n).enc x _).pmf m) * _
                    ≤ ENNReal.ofReal (((C0 n).enc x _).pmf m) * (_ + _) := by gcongr
                  _ = _ := by ring
            _ = _ := by
                have hm1 : Measurable (fun x : Fin (n + 1) → Fin d → ℝ =>
                    ENNReal.ofReal (((C0 n).enc x ⟨0, floorPow2_pos (n + 1) le_rfl⟩).pmf m) *
                      (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                        ∂((C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)))) := by
                  refine ((C0 n).hEncMeas _ m).ennreal_ofReal.mul ?_
                  have := (C0 n).hDecProb (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)
                  exact measurable_lintegral_sum_sqEuclidDist_p2 _
                rw [lintegral_add_left hm1, lintegral_const_mul _ (by
                  refine ((C0 n).hEncMeas _ m).ennreal_ofReal.mul ?_
                  have : IsProbabilityMeasure (GeneralCode.iidMeasure μ (n + 1)) := by
                    unfold GeneralCode.iidMeasure; infer_instance
                  exact measurable_lintegral_sum_sqEuclidDist_p2 _)]
        calc ∑ m : Fin (C0 n).M, _
            ≤ ∑ m : Fin (C0 n).M,
                ((∫⁻ x, ENNReal.ofReal (((C0 n).enc x ⟨0, floorPow2_pos (n + 1) le_rfl⟩).pmf m) *
                    (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                      ∂((C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)))
                    ∂(GeneralCode.iidMeasure μ (n + 1))) +
                 ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) *
                  (∫⁻ x, ENNReal.ofReal (((C0 n).enc x ⟨0, floorPow2_pos (n + 1) le_rfl⟩).pmf m) *
                    (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                      ∂(GeneralCode.iidMeasure μ (n + 1)))
                    ∂(GeneralCode.iidMeasure μ (n + 1)))) :=
              Finset.sum_le_sum fun m _ => hsplit m
          _ = (∑ m : Fin (C0 n).M,
                ∫⁻ x, ENNReal.ofReal (((C0 n).enc x ⟨0, floorPow2_pos (n + 1) le_rfl⟩).pmf m) *
                  (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                    ∂((C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)))
                  ∂(GeneralCode.iidMeasure μ (n + 1))) +
              ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) *
                (∑ m : Fin (C0 n).M,
                  ∫⁻ x, ENNReal.ofReal (((C0 n).enc x ⟨0, floorPow2_pos (n + 1) le_rfl⟩).pmf m) *
                    (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                      ∂(GeneralCode.iidMeasure μ (n + 1)))
                    ∂(GeneralCode.iidMeasure μ (n + 1))) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = (∑ m : Fin (C0 n).M,
                ∫⁻ x, ENNReal.ofReal (((C0 n).enc x ⟨0, floorPow2_pos (n + 1) le_rfl⟩).pmf m) *
                  (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                    ∂((C0 n).dec (m, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)))
                  ∂(GeneralCode.iidMeasure μ (n + 1))) +
              ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) *
                (((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * ∑ i : Fin d, lam i)) := by
              congr 2
              rw [← lintegral_finset_sum_p2 Finset.univ
                (f := fun (m : Fin (C0 n).M) (x : Fin (n + 1) → Fin d → ℝ) =>
                  ENNReal.ofReal (((C0 n).enc x ⟨0, floorPow2_pos (n + 1) le_rfl⟩).pmf m) *
                    (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                      ∂(GeneralCode.iidMeasure μ (n + 1))))
                fun m _ => by
                  refine ((C0 n).hEncMeas _ m).ennreal_ofReal.mul ?_
                  have : IsProbabilityMeasure (GeneralCode.iidMeasure μ (n + 1)) := by
                    unfold GeneralCode.iidMeasure; infer_instance
                  exact measurable_lintegral_sum_sqEuclidDist_p2 _]
              have h1 : ∀ x : Fin (n + 1) → Fin d → ℝ,
                  ∑ m : Fin (C0 n).M,
                    ENNReal.ofReal (((C0 n).enc x ⟨0, floorPow2_pos (n + 1) le_rfl⟩).pmf m) *
                    (∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                      ∂(GeneralCode.iidMeasure μ (n + 1))) =
                  ∫⁻ y, (∑ t : Fin (n + 1), sqEuclidDist (x t) (y t))
                    ∂(GeneralCode.iidMeasure μ (n + 1)) := fun x => by
                rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun m _ => ((C0 n).enc _ _).nonneg m),
                    ((C0 n).enc _ _).sum_one, ENNReal.ofReal_one, one_mul]
              simp_rw [h1]
              exact h_iid_dist
      calc ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * _
          ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * (_ + _) := by gcongr
        _ = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * _ +
            ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) *
              (((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * ∑ i : Fin d, lam i))) := mul_add _ _ _
        _ = ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * _ +
            ENNReal.ofReal ((2 * ∑ i : Fin d, lam i) / ((n + 1 : ℕ) : ℝ)) := by
            congr 1
            have hn_ne : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.succ_pos n).ne'
            have hn_top : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
            rw [mul_left_comm ((n + 1 : ℕ) : ℝ≥0∞)⁻¹, ← mul_assoc ((n + 1 : ℕ) : ℝ≥0∞)⁻¹,
                ENNReal.inv_mul_cancel hn_ne hn_top, one_mul,
                ← ENNReal.ofReal_mul (by positivity),
                show (1 / ((n + 1 : ℕ) : ℝ)) * (2 * ∑ i : Fin d, lam i) =
                  (2 * ∑ i : Fin d, lam i) / ((n + 1 : ℕ) : ℝ) by ring]
    have hach : GeneralAchievable μ sqEuclidDist (generalPerFKL μ) R Rc ⊤ (gaussDR lam R) Pper := by
      refine ⟨C, ?_, ?_⟩
      · refine ereal_le_coe_of_forall_pos_add_p2 fun ε hε => ?_
        have hev1 : ∀ᶠ n in atTop, (C0 n).distortion μ sqEuclidDist ≤
            ((gaussDR lam R + ε / 2 : ℝ) : EReal) :=
          eventually_le_of_limsup_le (half_pos hε) hC0_dist
        have htend0 : Tendsto (fun n : ℕ => (2 * ∑ i : Fin d, lam i) / ((n + 1 : ℕ) : ℝ))
            atTop (𝓝 0) :=
          (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1)
        have hev2 : ∀ᶠ n in atTop, (2 * ∑ i : Fin d, lam i) / ((n + 1 : ℕ) : ℝ) < ε / 2 :=
          htend0.eventually (gt_mem_nhds (half_pos hε))
        refine limsup_le_of_eventually_le ((hev1.and hev2).mono fun n ⟨h1, h2⟩ => ?_)
        calc (C n).distortion μ sqEuclidDist
            ≤ (C0 n).distortion μ sqEuclidDist +
                (((2 * ∑ i : Fin d, lam i) / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal) := hC_dist_le n
          _ ≤ ((gaussDR lam R + ε / 2 : ℝ) : EReal) + ((ε / 2 : ℝ) : EReal) :=
              add_le_add h1 (EReal.coe_le_coe_iff.mpr h2.le)
          _ = ((gaussDR lam R + ε : ℝ) : EReal) := by
              rw [← EReal.coe_add]; congr 1; ring
      · have hper_le : ∀ n : ℕ, generalPerFKL μ (n + 1) ((C n).outputMeasure μ) ≤
            ((log2 ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal) := fun n => by
          have : IsProbabilityMeasure (GeneralCode.iidMeasure μ (n + 1)) := by
            unfold GeneralCode.iidMeasure; infer_instance
          have : IsProbabilityMeasure ((C n).outputMeasure μ) :=
            (C n).isProbabilityMeasure_outputMeasure μ hRc
          have hkl := klDiv_le_log_of_le_smul (GeneralCode.iidMeasure μ (n + 1))
            ((C n).outputMeasure μ) (by exact_mod_cast Nat.succ_pos n) (hC_out_ge n)
          have hlog_nn : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)
          have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
          have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          unfold generalPerFKL
          have h_er : ((log2 ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : EReal) =
              ((ENNReal.ofReal (log2 ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) : ℝ≥0∞) : EReal) := by
            rw [EReal.coe_ennreal_ofReal, max_eq_left (div_nonneg (by unfold log2; exact div_nonneg hlog_nn hlog2_pos.le) hn_pos.le)]
          rw [h_er]
          refine EReal.coe_ennreal_le_coe_ennreal_iff.mpr ?_
          calc ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
                (InformationTheory.klDiv (GeneralCode.iidMeasure μ (n + 1)) ((C n).outputMeasure μ) /
                  ENNReal.ofReal (Real.log 2))
              ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
                (ENNReal.ofReal (Real.log ((n + 1 : ℕ) : ℝ)) / ENNReal.ofReal (Real.log 2)) := by
                gcongr
            _ = ENNReal.ofReal (log2 ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
                rw [← ENNReal.ofReal_div_of_pos hlog2_pos,
                    show ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / ((n + 1 : ℕ) : ℝ)) by
                      rw [one_div, ENNReal.ofReal_inv_of_pos hn_pos, ENNReal.ofReal_natCast],
                    ← ENNReal.ofReal_mul (by positivity)]
                congr 1; unfold log2; ring
        have hls0 : limsup (fun n => generalPerFKL μ (n + 1) ((C n).outputMeasure μ)) atTop ≤
            (0 : EReal) := by
          refine ereal_le_coe_of_forall_pos_add_p2 fun ε hε => ?_
          have hev := tendsto_log2_div_nat_p2.eventually (gt_mem_nhds hε)
          refine limsup_le_of_eventually_le (hev.mono fun n hn => ?_)
          exact (hper_le n).trans (EReal.coe_le_coe_iff.mpr (by linarith))
        exact hls0.trans (EReal.coe_le_coe_iff.mpr hP)
    exact sInf_le ⟨gaussDR lam R, rfl, hach⟩
  · refine le_sInf ?_
    rintro x ⟨D, rfl, ⟨C, hD, _⟩⟩
    exact (hRD.converse Rc hRc ⊤ C).trans hD

/-! ### 3. Proposition 2(c): Non-Atomic Deterministic-Decoder Infeasibility -/

/-- Unnormalized forward relative entropy in bits on the block alphabet. -/
noncomputable def generalPerUFKL {α : Type*} [MeasurableSpace α] (μ : Measure α) (n : ℕ)
    (ν : Measure (Fin n → α)) : EReal :=
  klDivBits (GeneralCode.iidMeasure μ n) ν

/-- If `μ` is a non-atomic probability measure on `α`, then `μ^{⊗(n+1)}` is non-atomic on
`Fin (n + 1) → α`. -/
lemma iidMeasure_nonatomic {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] (hnonatom : ∀ x : α, μ {x} = 0)
    (n : ℕ) (x : Fin (n + 1) → α) :
    GeneralCode.iidMeasure μ (n + 1) {x} = 0 := by
  have hsub : ({x} : Set (Fin (n + 1) → α)) ⊆ (fun y : Fin (n + 1) → α => y 0) ⁻¹' {x 0} := by
    intro y hy; simp only [Set.mem_singleton_iff] at hy; simp [hy]
  have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin (n + 1) => μ) (0 : Fin (n + 1))
  have hzero : GeneralCode.iidMeasure μ (n + 1) ((fun y : Fin (n + 1) → α => y 0) ⁻¹' {x 0}) = 0 := by
    unfold GeneralCode.iidMeasure
    rw [hmp.measure_preimage (MeasurableSet.singleton _).nullMeasurableSet, hnonatom (x 0)]
  exact le_antisymm ((measure_mono hsub).trans hzero.le) zero_le

/-- Any deterministic-decoder `GeneralCode` (`R_d = 0`) induces an output measure supported on a
finite set `S : Finset (Fin (n + 1) → α)` (the image of `g(m, k, 0)`). -/
lemma generalCode_det_finite_support {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {n : ℕ} {R Rc : ℝ} (C : GeneralCode α (n + 1) R Rc (0 : ℝ))
    (μ : Measure α) [IsProbabilityMeasure μ] :
    ∃ S : Finset (Fin (n + 1) → α), C.outputMeasure μ (S : Set (Fin (n + 1) → α))ᶜ = 0 := by
  obtain ⟨g, hg⟩ := C.hRd 0 rfl le_rfl
  have hJ1 : floorPow2 (n + 1) 0 = 1 := by unfold floorPow2; norm_num
  let j0 : Fin (floorPow2 (n + 1) 0) := ⟨0, floorPow2_pos (n + 1) le_rfl⟩
  let S : Finset (Fin (n + 1) → α) :=
    Finset.univ.image (fun l : Fin C.M × Fin (floorPow2 (n + 1) Rc) => g (l.1, l.2, j0))
  refine ⟨S, ?_⟩
  have hfin_apply : ∀ {ι : Type} (T : Finset ι) (f : ι → Measure (Fin (n + 1) → α))
      (A : Set (Fin (n + 1) → α)), (∑ i ∈ T, f i) A = ∑ i ∈ T, f i A := fun T f A => by
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih => rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]
  unfold GeneralCode.outputMeasure
  rw [hfin_apply Finset.univ]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [hfin_apply Finset.univ]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [hg m k]
  simp only [Measure.smul_apply, smul_eq_mul]
  rw [hfin_apply Finset.univ]
  have hzero : ∑ j : Fin (floorPow2 (n + 1) 0),
      Measure.dirac (g (m, k, j)) (S : Set (Fin (n + 1) → α))ᶜ = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : j = j0 := Fin.ext (by have := j.isLt; omega : j.val = 0)
    subst hj
    have hmem : g (m, k, j0) ∈ (S : Set (Fin (n + 1) → α)) := by
      simp only [Finset.mem_coe, S, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨(m, k), rfl⟩
    rw [Measure.dirac_apply' _ S.measurableSet.compl]
    simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem)]
  rw [hzero, mul_zero, mul_zero]

/-- **Proposition 2(c) (`prop:collapse`, full operational proof):**
For any non-atomic probability measure `μ` on `α`, any distortion `d`, `R, R_c ≥ 0`, and
deterministic decoder (`R_d = 0`):
1. For every `n` and every `(n+1, R, R_c, 0)` code `C`:
   `TV(μ^{⊗(n+1)}, P_{Y^{n+1}}) = 1` and `generalPerRKL = generalPerURKL = generalPerFKL = generalPerUFKL = ⊤`.
2. Operational `D*_TV(R, R_c, 0, P) = ⊤` for every `P < 1`, and
   `D*_RKL = D*_uRKL = D*_FKL = D*_uFKL = ⊤` for every finite `P : ℝ`. -/
theorem prop_collapse_c_full {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ] (hnonatom : ∀ x : α, μ {x} = 0)
    (d : α → α → ℝ≥0∞) {R Rc : ℝ} (hRc : 0 ≤ Rc) :
    (∀ (n : ℕ) (C : GeneralCode α (n + 1) R Rc (0 : ℝ)),
      tvMeasure (GeneralCode.iidMeasure μ (n + 1)) (C.outputMeasure μ) = 1 ∧
      generalPerRKL μ (n + 1) (C.outputMeasure μ) = ⊤ ∧
      generalPerURKL μ (n + 1) (C.outputMeasure μ) = ⊤ ∧
      generalPerFKL μ (n + 1) (C.outputMeasure μ) = ⊤ ∧
      generalPerUFKL μ (n + 1) (C.outputMeasure μ) = ⊤) ∧
    (∀ P : ℝ, P < 1 → generalDStar μ d (generalPerTV μ) R Rc (0 : ℝ) P = ⊤) ∧
    (∀ P : ℝ,
      generalDStar μ d (generalPerRKL μ) R Rc (0 : ℝ) P = ⊤ ∧
      generalDStar μ d (generalPerURKL μ) R Rc (0 : ℝ) P = ⊤ ∧
      generalDStar μ d (generalPerFKL μ) R Rc (0 : ℝ) P = ⊤ ∧
      generalDStar μ d (generalPerUFKL μ) R Rc (0 : ℝ) P = ⊤) := by
  have hcode : ∀ (n : ℕ) (C : GeneralCode α (n + 1) R Rc (0 : ℝ)),
      tvMeasure (GeneralCode.iidMeasure μ (n + 1)) (C.outputMeasure μ) = 1 ∧
      generalPerRKL μ (n + 1) (C.outputMeasure μ) = ⊤ ∧
      generalPerURKL μ (n + 1) (C.outputMeasure μ) = ⊤ ∧
      generalPerFKL μ (n + 1) (C.outputMeasure μ) = ⊤ ∧
      generalPerUFKL μ (n + 1) (C.outputMeasure μ) = ⊤ := fun n C => by
    have : IsProbabilityMeasure (GeneralCode.iidMeasure μ (n + 1)) := by
      unfold GeneralCode.iidMeasure; infer_instance
    have : IsProbabilityMeasure (C.outputMeasure μ) :=
      C.isProbabilityMeasure_outputMeasure μ hRc
    obtain ⟨S, hS⟩ := generalCode_det_finite_support C μ
    have hinfeas := nonatomic_det_decoder_infeasible (GeneralCode.iidMeasure μ (n + 1))
      (C.outputMeasure μ) (iidMeasure_nonatomic μ hnonatom n) S hS
    have htv : tvMeasure (GeneralCode.iidMeasure μ (n + 1)) (C.outputMeasure μ) = 1 := by
      unfold tvMeasure
      apply le_antisymm
      · refine csSup_le ⟨1, S, S.measurableSet, by simp [hinfeas.1, hinfeas.2.1]⟩ ?_
        rintro r ⟨A, _, rfl⟩
        have h1 : (GeneralCode.iidMeasure μ (n + 1) A).toReal ≤ 1 := by
          rw [← ENNReal.toReal_one]
          exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
        have h2 : (C.outputMeasure μ A).toReal ≤ 1 := by
          rw [← ENNReal.toReal_one]
          exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
        have h1' : 0 ≤ (GeneralCode.iidMeasure μ (n + 1) A).toReal := ENNReal.toReal_nonneg
        have h2' : 0 ≤ (C.outputMeasure μ A).toReal := ENNReal.toReal_nonneg
        rw [abs_le]; constructor <;> linarith
      · refine le_csSup ?_ ⟨S, S.measurableSet, by simp [hinfeas.1, hinfeas.2.1]⟩
        refine ⟨1, ?_⟩
        rintro r ⟨A, _, rfl⟩
        have h1 : (GeneralCode.iidMeasure μ (n + 1) A).toReal ≤ 1 := by
          rw [← ENNReal.toReal_one]
          exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
        have h2 : (C.outputMeasure μ A).toReal ≤ 1 := by
          rw [← ENNReal.toReal_one]
          exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
        have h1' : 0 ≤ (GeneralCode.iidMeasure μ (n + 1) A).toReal := ENNReal.toReal_nonneg
        have h2' : 0 ≤ (C.outputMeasure μ A).toReal := ENNReal.toReal_nonneg
        rw [abs_le]; constructor <;> linarith
    have hlog2_ne : ENNReal.ofReal (Real.log 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hn_ne : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
    have hrkl : generalPerRKL μ (n + 1) (C.outputMeasure μ) = ⊤ := by
      unfold generalPerRKL
      rw [hinfeas.2.2.1, ENNReal.top_div_of_ne_top hlog2_ne, ENNReal.mul_top hn_ne]; rfl
    have hurkl : generalPerURKL μ (n + 1) (C.outputMeasure μ) = ⊤ := by
      unfold generalPerURKL klDivBits
      rw [hinfeas.2.2.1, ENNReal.top_div_of_ne_top hlog2_ne]; rfl
    have hfkl : generalPerFKL μ (n + 1) (C.outputMeasure μ) = ⊤ := by
      unfold generalPerFKL
      rw [hinfeas.2.2.2, ENNReal.top_div_of_ne_top hlog2_ne, ENNReal.mul_top hn_ne]; rfl
    have hufkl : generalPerUFKL μ (n + 1) (C.outputMeasure μ) = ⊤ := by
      unfold generalPerUFKL klDivBits
      rw [hinfeas.2.2.2, ENNReal.top_div_of_ne_top hlog2_ne]; rfl
    exact ⟨htv, hrkl, hurkl, hfkl, hufkl⟩
  have hempty_top : ∀ (per : ∀ n : ℕ, Measure (Fin n → α) → EReal) (P : ℝ),
      (∀ D : ℝ, ¬ GeneralAchievable μ d per R Rc (0 : ℝ) D P) →
      generalDStar μ d per R Rc (0 : ℝ) P = ⊤ := fun per P h => by
    unfold generalDStar
    have he : { x : EReal | ∃ D : ℝ, x = (D : EReal) ∧ GeneralAchievable μ d per R Rc (0 : ℝ) D P } = ∅ := by
      ext x; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨D, _, hach⟩; exact h D hach
    rw [he, sInf_empty]
  refine ⟨hcode, fun P hP => hempty_top _ _ fun D ⟨C, _, hper⟩ => ?_, fun P => ⟨?_, ?_, ?_, ?_⟩⟩
  · have hconst : (fun n => generalPerTV μ (n + 1) ((C n).outputMeasure μ)) = fun _ => (1 : EReal) := by
      funext n; unfold generalPerTV; rw [(hcode n (C n)).1]; rfl
    rw [hconst, limsup_const] at hper
    have : (1 : ℝ) ≤ P := EReal.coe_le_coe_iff.mp hper
    linarith
  · refine hempty_top _ _ fun D ⟨C, _, hper⟩ => ?_
    have hconst : (fun n => generalPerRKL μ (n + 1) ((C n).outputMeasure μ)) = fun _ => ⊤ := by
      funext n; exact (hcode n (C n)).2.1
    rw [hconst, limsup_const] at hper
    exact absurd (le_antisymm le_top hper) (EReal.coe_ne_top P)
  · refine hempty_top _ _ fun D ⟨C, _, hper⟩ => ?_
    have hconst : (fun n => generalPerURKL μ (n + 1) ((C n).outputMeasure μ)) = fun _ => ⊤ := by
      funext n; exact (hcode n (C n)).2.2.1
    rw [hconst, limsup_const] at hper
    exact absurd (le_antisymm le_top hper) (EReal.coe_ne_top P)
  · refine hempty_top _ _ fun D ⟨C, _, hper⟩ => ?_
    have hconst : (fun n => generalPerFKL μ (n + 1) ((C n).outputMeasure μ)) = fun _ => ⊤ := by
      funext n; exact (hcode n (C n)).2.2.2.1
    rw [hconst, limsup_const] at hper
    exact absurd (le_antisymm le_top hper) (EReal.coe_ne_top P)
  · refine hempty_top _ _ fun D ⟨C, _, hper⟩ => ?_
    have hconst : (fun n => generalPerUFKL μ (n + 1) ((C n).outputMeasure μ)) = fun _ => ⊤ := by
      funext n; exact (hcode n (C n)).2.2.2.2
    rw [hconst, limsup_const] at hper
    exact absurd (le_antisymm le_top hper) (EReal.coe_ne_top P)

/-- Every non-degenerate vector Gaussian source `N(0, diag(λ))` (`d > 0`, `λ_i > 0`) is non-atomic,
so Proposition 2(c) applies directly to it. -/
theorem prop_collapse_c_gauss {d : ℕ} (hd : 0 < d) (lam : Fin d → ℝ) (hlam : ∀ i, 0 < lam i)
    {R Rc : ℝ} (hRc : 0 ≤ Rc) :
    (∀ P : ℝ, P < 1 →
      generalDStar (vecGaussMeasure lam) sqEuclidDist
        (generalPerTV (vecGaussMeasure lam)) R Rc (0 : ℝ) P = ⊤) ∧
    (∀ P : ℝ,
      generalDStar (vecGaussMeasure lam) sqEuclidDist
        (generalPerRKL (vecGaussMeasure lam)) R Rc (0 : ℝ) P = ⊤ ∧
      generalDStar (vecGaussMeasure lam) sqEuclidDist
        (generalPerURKL (vecGaussMeasure lam)) R Rc (0 : ℝ) P = ⊤ ∧
      generalDStar (vecGaussMeasure lam) sqEuclidDist
        (generalPerFKL (vecGaussMeasure lam)) R Rc (0 : ℝ) P = ⊤ ∧
      generalDStar (vecGaussMeasure lam) sqEuclidDist
        (generalPerUFKL (vecGaussMeasure lam)) R Rc (0 : ℝ) P = ⊤) := by
  have hnonatom : ∀ x : Fin d → ℝ, vecGaussMeasure lam {x} = 0 := fun x => by
    let i0 : Fin d := ⟨0, hd⟩
    have hsub : ({x} : Set (Fin d → ℝ)) ⊆ (fun y : Fin d → ℝ => y i0) ⁻¹' {x i0} := by
      intro y hy; simp only [Set.mem_singleton_iff] at hy; simp [hy]
    have hmp := MeasureTheory.measurePreserving_eval
      (fun j : Fin d => ProbabilityTheory.gaussianReal 0 (lam j).toNNReal) i0
    have hv_ne : (lam i0).toNNReal ≠ 0 := by
      intro h; have := congrArg NNReal.toReal h
      rw [Real.coe_toNNReal _ (hlam i0).le, NNReal.coe_zero] at this
      linarith [hlam i0]
    have hzero : vecGaussMeasure lam ((fun y : Fin d → ℝ => y i0) ⁻¹' {x i0}) = 0 := by
      unfold vecGaussMeasure
      rw [hmp.measure_preimage (MeasurableSet.singleton _).nullMeasurableSet]
      rw [ProbabilityTheory.gaussianReal_of_var_ne_zero _ hv_ne]
      exact MeasureTheory.measure_singleton (x i0)
    exact le_antisymm ((measure_mono hsub).trans hzero.le) zero_le
  exact (prop_collapse_c_full (vecGaussMeasure lam) hnonatom sqEuclidDist hRc).2

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness
