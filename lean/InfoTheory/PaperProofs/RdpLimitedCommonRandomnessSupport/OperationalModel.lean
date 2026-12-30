import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.DiscreteAsymptotics
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.GaussianCore
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.ScalarAlgebra
import InfoTheory.Bridge.Coding
import InfoTheory.Bridge.ContinuityAndShearer
import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.EReal.Basic

/-!
# Operational Coding Model (Definition 1) for Rate–Distortion–Perception Coding

This module defines the exact operational coding model from Definition 1 (`def:code`) of the
manuscript for both finite-alphabet discrete memoryless sources (DMS) and general measurable
sources (including vector Gaussian sources on `ℝ^d`):

- `(n, R, R_c, R_d)` strong-realism codes (`DmsCode`, `GeneralCode`):
  1. Shared seed `K ~ Unif(Fin ⌊2^{n R_c}⌋)` independent of `X^n`,
  2. Possibly randomized encoder mapping `(X^n, K)` to `M ∈ Fin M` with `1 ≤ M ≤ ⌊2^{n R}⌋`,
  3. Independent private decoder seed `J ~ Unif(Fin ⌊2^{n R_d}⌋)` and deterministic decoder
     `g_n(M, K, J)` when `R_d < ∞`, or arbitrary randomized decoder kernel when `R_d = ∞`.
- Induced joint laws (`DmsCode.jointLaw`, `GeneralCode.outputMeasure`), blocklength-`n`
  distortion `D_n`, and all five block-level perception measures `P_n`:
  normalized squared Wasserstein-2 (`generalPerW2`), normalized reverse KL (`dmsPerRKL`,
  `generalPerRKL`), unnormalized reverse KL (`dmsPerURKL`, `generalPerURKL`), unnormalized total
  variation (`dmsPerTV`, `generalPerTV`), and normalized forward KL (`dmsPerFKL`, `generalPerFKL`).
- Achievability by `Filter.limsup` (`DmsAchievable`, `GeneralAchievable`) and operational optimal
  distortion `D*(R, R_c, R_d, P)` as `sInf` in `EReal` (`dmsDStar`, `generalDStar`), taking value
  `⊤` when infeasible.
- Code-to-information-bound lemmas (`DmsCode.marginal_X`, `DmsCode.isMarkovChain`,
  `DmsCode.mutualInfo_X_le`, `DmsCode.mutualInfo_Y_le`).
- Reference single-letter / Gaussian formulas (`dmsDRD`, `dmsDPerf`, `dmsRklOpt`, `gaussDRD`,
  `gaussDPerf`, `gaussW2Opt`, `gaussRklOpt`).
-/

open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge MeasureTheory ProbabilityTheory Filter Topology

namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness

open Classical

/-! ### 1. Cardinality Helper `⌊2^{n R}⌋` -/

/-- `⌊2^{n R}⌋` as a natural number. -/
noncomputable def floorPow2 (n : ℕ) (R : ℝ) : ℕ :=
  Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))

lemma floorPow2_pos (n : ℕ) {R : ℝ} (hR : 0 ≤ R) : 0 < floorPow2 n R := by
  unfold floorPow2
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hR)
  exact Nat.floor_pos.mpr h1

lemma floorPow2_le (n : ℕ) {R : ℝ} (_hR : 0 ≤ R) :
    (floorPow2 n R : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
  Nat.floor_le (by positivity)

lemma floorPow2_gt_half (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (2 : ℝ) ^ ((n : ℝ) * R) / 2 < (floorPow2 n R : ℝ) := by
  have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ ((n : ℝ) * R))
  have h1 : (1 : ℝ) ≤ (floorPow2 n R : ℝ) := by exact_mod_cast floorPow2_pos n hR
  unfold floorPow2 at *
  linarith

lemma log2_floorPow2_le (n : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    log2 (floorPow2 n R : ℝ) ≤ (n : ℝ) * R := by
  have hpos : (0 : ℝ) < (floorPow2 n R : ℝ) := by exact_mod_cast floorPow2_pos n hR
  have hle := floorPow2_le n hR
  unfold log2
  have hln2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [div_le_iff₀ hln2]
  calc Real.log (floorPow2 n R : ℝ)
      ≤ Real.log ((2 : ℝ) ^ ((n : ℝ) * R)) := Real.log_le_log hpos hle
    _ = ((n : ℝ) * R) * Real.log 2 := Real.log_rpow (by norm_num) _

lemma tendsto_rate_floorPow2 {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (fun n : ℕ => (1 / ((n + 1 : ℕ) : ℝ)) * log2 (floorPow2 (n + 1) R : ℝ))
      atTop (𝓝 R) := by
  have hln2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun n : ℕ => R - 1 / ((n + 1 : ℕ) : ℝ))
    (h := fun _ : ℕ => R) ?_ tendsto_const_nhds ?_ ?_
  · have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hsub : Tendsto (fun n : ℕ => R - (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (R - 0)) :=
      tendsto_const_nhds.sub h0
    rwa [sub_zero] at hsub
  · intro n
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hgt := floorPow2_gt_half (n + 1) hR
    have hlog : ((n + 1 : ℕ) : ℝ) * R - 1 ≤ log2 (floorPow2 (n + 1) R : ℝ) := by
      have hhalf_pos : 0 < (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R) / 2 := by positivity
      have h1 : Real.log ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R) / 2) ≤
          Real.log (floorPow2 (n + 1) R : ℝ) :=
        Real.log_le_log hhalf_pos hgt.le
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow (by norm_num)] at h1
      unfold log2
      rw [le_div_iff₀ hln2]; linarith
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ))
    have heq : (1 / ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) * R - 1) =
        R - 1 / ((n + 1 : ℕ) : ℝ) := by field_simp
    linarith
  · intro n
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hle := log2_floorPow2_le (n + 1) hR
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ))
    have heq : (1 / ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) * R) = R := by field_simp
    linarith

/-! ### 2. Operational DMS Coding Model (Definition 1, Finite Alphabet) -/

/-- An `(n, R, R_c, R_d)` strong-realism code for a finite-alphabet DMS on `α` (Definition 1):
- Message alphabet `Fin M` with `1 ≤ M ≤ ⌊2^{n R}⌋`.
- Shared seed `K ~ Unif(Fin ⌊2^{n R_c}⌋)` independent of `X^n`.
- Possibly randomized encoder `enc : (Fin n → α) × Fin ⌊2^{n R_c}⌋ → ProbDist (Fin M)`.
- Decoder kernel `dec : Fin M × Fin ⌊2^{n R_c}⌋ → ProbDist (Fin n → α)`, which when `R_d = r < ∞`
  is realized by a deterministic function `g(M, K, J)` with `J ~ Unif(Fin ⌊2^{n r}⌋)`. -/
structure DmsCode (α : Type*) [Fintype α] (n : ℕ) (R Rc : ℝ) (Rd : WithTop ℝ) where
  M : ℕ
  hM_pos : 0 < M
  hM_le : M ≤ floorPow2 n R
  enc : (Fin n → α) × Fin (floorPow2 n Rc) → ProbDist (Fin M)
  dec : Fin M × Fin (floorPow2 n Rc) → ProbDist (Fin n → α)
  hRd : ∀ (r : ℝ), Rd = (r : WithTop ℝ) → (hr0 : 0 ≤ r) →
    ∃ g : Fin M × Fin (floorPow2 n Rc) × Fin (floorPow2 n r) → (Fin n → α),
      ∀ m k,
        haveI : Nonempty (Fin (floorPow2 n r)) := ⟨⟨0, floorPow2_pos n hr0⟩⟩
        dec (m, k) = (ProbDist.uniform (α := Fin (floorPow2 n r))).map (fun j => g (m, k, j))

namespace DmsCode

variable {α : Type*} [Fintype α] {n : ℕ} {R Rc : ℝ} {Rd : WithTop ℝ}

/-- Induced joint distribution of `(X^n, (M, K), Y^n)` for a DMS code on source `P`. -/
noncomputable def jointLaw (C : DmsCode α n R Rc Rd) (P : ProbDist α) (hRc : 0 ≤ Rc) :
    ProbDist ((Fin n → α) × (Fin C.M × Fin (floorPow2 n Rc)) × (Fin n → α)) where
  pmf t :=
    (iidDist P n).pmf t.1 *
    (1 / (floorPow2 n Rc : ℝ)) *
    (C.enc (t.1, t.2.1.2)).pmf t.2.1.1 *
    (C.dec t.2.1).pmf t.2.2
  nonneg t := by
    have hK : (0 : ℝ) < (floorPow2 n Rc : ℝ) := by exact_mod_cast floorPow2_pos n hRc
    exact mul_nonneg (mul_nonneg (mul_nonneg ((iidDist P n).nonneg t.1) (by positivity))
      ((C.enc _).nonneg _)) ((C.dec _).nonneg _)
  sum_one := by
    have hK : (0 : ℝ) < (floorPow2 n Rc : ℝ) := by exact_mod_cast floorPow2_pos n hRc
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have hsum_y : ∀ x (m : Fin C.M) (k : Fin (floorPow2 n Rc)),
        ∑ y : Fin n → α, (iidDist P n).pmf x * (1 / (floorPow2 n Rc : ℝ)) *
          (C.enc (x, k)).pmf m * (C.dec (m, k)).pmf y =
        (iidDist P n).pmf x * (1 / (floorPow2 n Rc : ℝ)) * (C.enc (x, k)).pmf m := fun x m k => by
      rw [← Finset.mul_sum, (C.dec (m, k)).sum_one, mul_one]
    simp_rw [hsum_y]
    have hsum_mk : ∀ x,
        ∑ m : Fin C.M, ∑ k : Fin (floorPow2 n Rc),
          (iidDist P n).pmf x * (1 / (floorPow2 n Rc : ℝ)) * (C.enc (x, k)).pmf m =
        (iidDist P n).pmf x := fun x => by
      rw [Finset.sum_comm]
      calc ∑ k : Fin (floorPow2 n Rc), ∑ m : Fin C.M,
              (iidDist P n).pmf x * (1 / (floorPow2 n Rc : ℝ)) * (C.enc (x, k)).pmf m
          = ∑ k : Fin (floorPow2 n Rc), (iidDist P n).pmf x * (1 / (floorPow2 n Rc : ℝ)) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.mul_sum, (C.enc (x, k)).sum_one, mul_one]
        _ = (iidDist P n).pmf x := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [ne_of_gt hK]
    simp_rw [hsum_mk]
    exact (iidDist P n).sum_one

/-- Induced output distribution `P_{Y^n}` of a DMS code. -/
noncomputable def outputDist (C : DmsCode α n R Rc Rd) (P : ProbDist α) (hRc : 0 ≤ Rc) :
    ProbDist (Fin n → α) :=
  (C.jointLaw P hRc).map (fun t => t.2.2)

/-- Blocklength-`n` average per-symbol distortion `D_n = (1/n) ∑_t E[d(X_t, Y_t)]`. -/
noncomputable def distortion (C : DmsCode α n R Rc Rd) (P : ProbDist α) (d : α → α → ℝ)
    (hRc : 0 ≤ Rc) : ℝ :=
  (1 / (n : ℝ)) * expectDist (C.jointLaw P hRc) (fun t => ∑ i : Fin n, d (t.1 i) (t.2.2 i))

private lemma probDist_ext_om {β : Type*} [Fintype β] {P Q : ProbDist β}
    (h : ∀ b, P.pmf b = Q.pmf b) : P = Q := by
  cases P; cases Q; congr; funext b; exact h b

private lemma probDist_map_pmf_om {β γ : Type*} [Fintype β] [Fintype γ]
    (P : ProbDist β) (f : β → γ) (c : γ) :
    (P.map f).pmf c = ∑ b : β, if f b = c then P.pmf b else 0 := rfl

/-- The `X^n` marginal of `C.jointLaw P` is `P^{⊗n}`. -/
theorem marginal_X (C : DmsCode α n R Rc Rd) (P : ProbDist α) (hRc : 0 ≤ Rc) :
    (C.jointLaw P hRc).map (fun t => t.1) = iidDist P n := by
  have hK : (0 : ℝ) < (floorPow2 n Rc : ℝ) := by exact_mod_cast floorPow2_pos n hRc
  apply probDist_ext_om; intro x
  rw [probDist_map_pmf_om, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · simp_rw [Fintype.sum_prod_type, ite_true]
    have hsum_y : ∀ (m : Fin C.M) (k : Fin (floorPow2 n Rc)),
        ∑ y : Fin n → α, (C.jointLaw P hRc).pmf (x, (m, k), y) =
        (iidDist P n).pmf x * (1 / (floorPow2 n Rc : ℝ)) * (C.enc (x, k)).pmf m := fun m k => by
      dsimp only [jointLaw]; rw [← Finset.mul_sum, (C.dec (m, k)).sum_one, mul_one]
    simp_rw [hsum_y]
    rw [Finset.sum_comm]
    calc ∑ k : Fin (floorPow2 n Rc), ∑ m : Fin C.M,
            (iidDist P n).pmf x * (1 / (floorPow2 n Rc : ℝ)) * (C.enc (x, k)).pmf m
        = ∑ k : Fin (floorPow2 n Rc), (iidDist P n).pmf x * (1 / (floorPow2 n Rc : ℝ)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.mul_sum, (C.enc (x, k)).sum_one, mul_one]
      _ = (iidDist P n).pmf x := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [ne_of_gt hK]
  · intro x' _ hne
    exact Finset.sum_eq_zero fun _ _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Every DMS code satisfies the Markov chain `X^n - (M, K) - Y^n`. -/
theorem isMarkovChain (C : DmsCode α n R Rc Rd) (P : ProbDist α) (hRc : 0 ≤ Rc) :
    IsMarkovChain (C.jointLaw P hRc) := by
  unfold IsMarkovChain
  rw [condMutualInfo_eq_zero_iff]
  let J := C.jointLaw P hRc
  let Q := J.map (fun t => (t.1, t.2.2, t.2.1))
  apply probDist_ext_om; rintro ⟨x, y, m, k⟩
  have hQ_pmf : Q.pmf (x, y, (m, k)) = J.pmf (x, (m, k), y) := by
    unfold Q; rw [probDist_map_pmf_om, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single (m, k)]
      · rw [Finset.sum_eq_single y]
        · simp
        · intro y' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro l' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQ_xz : (Q.map (fun t => (t.1, t.2.2))).pmf (x, (m, k)) =
      (iidDist P n).pmf x * (1 / (floorPow2 n Rc : ℝ)) * (C.enc (x, k)).pmf m := by
    unfold Q; rw [map_comp_eq, probDist_map_pmf_om, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single x]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single (m, k)]
      · simp only [Function.comp_apply, ↓reduceIte]
        dsimp only [J, jointLaw]
        rw [← Finset.mul_sum, (C.dec (m, k)).sum_one, mul_one]
      · intro l' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  set pL : ℝ := ∑ x' : Fin n → α, (iidDist P n).pmf x' * (1 / (floorPow2 n Rc : ℝ)) *
      (C.enc (x', k)).pmf m
  have hQ_z : (Q.map (fun t => t.2.2)).pmf (m, k) = pL := by
    unfold Q; rw [map_comp_eq, probDist_map_pmf_om, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (m, k)]
    · simp only [Function.comp_apply, ↓reduceIte]; dsimp only [J, jointLaw]
      rw [← Finset.mul_sum, (C.dec (m, k)).sum_one, mul_one]
    · intro l' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hQ_yz : (Q.map (fun t => (t.2.1, t.2.2))).pmf (y, (m, k)) = pL * (C.dec (m, k)).pmf y := by
    unfold Q; rw [map_comp_eq, probDist_map_pmf_om, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (m, k)]
    · rw [Finset.sum_eq_single y]
      · simp [J, jointLaw]
      · intro y' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro l' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hQ_pmf]
  change J.pmf (x, (m, k), y) =
    if (Q.map (fun t => t.2.2)).pmf (m, k) = 0 then 0 else
      (Q.map (fun t => (t.1, t.2.2))).pmf (x, (m, k)) *
      (Q.map (fun t => (t.2.1, t.2.2))).pmf (y, (m, k)) /
      (Q.map (fun t => t.2.2)).pmf (m, k)
  rw [hQ_xz, hQ_yz, hQ_z]
  by_cases hpL : pL = 0
  · simp only [hpL, ↓reduceIte]
    have hK : (0 : ℝ) < (floorPow2 n Rc : ℝ) := by exact_mod_cast floorPow2_pos n hRc
    have hx_le : (iidDist P n).pmf x * (1 / (floorPow2 n Rc : ℝ)) * (C.enc (x, k)).pmf m ≤ pL :=
      Finset.single_le_sum (fun x' _ => mul_nonneg (mul_nonneg ((iidDist P n).nonneg x') (by positivity))
        ((C.enc (x', k)).nonneg m)) (Finset.mem_univ x)
    have hx0 : (iidDist P n).pmf x * (1 / (floorPow2 n Rc : ℝ)) * (C.enc (x, k)).pmf m = 0 :=
      le_antisymm (hx_le.trans hpL.le)
        (mul_nonneg (mul_nonneg ((iidDist P n).nonneg x) (by positivity)) ((C.enc (x, k)).nonneg m))
    dsimp only [J, jointLaw]; rw [hx0, zero_mul]
  · rw [ite_eq_right hpL]
    dsimp only [J, jointLaw]
    field_simp [hpL]

private lemma probDist_fst_eq_map_om {β γ : Type*} [Fintype β] [Fintype γ] (Q : ProbDist (β × γ)) :
    Q.fst = Q.map Prod.fst := by
  apply probDist_ext_om; intro b
  rw [probDist_map_pmf_om, Fintype.sum_prod_type]
  change ∑ c, Q.pmf (b, c) = _
  symm; rw [Finset.sum_eq_single b]
  · exact Finset.sum_congr rfl fun c _ => by simp
  · intro b' _ hne; exact Finset.sum_eq_zero fun c _ => by simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma probDist_snd_eq_map_om {β γ : Type*} [Fintype β] [Fintype γ] (Q : ProbDist (β × γ)) :
    Q.snd = Q.map Prod.snd := by
  apply probDist_ext_om; intro c
  rw [probDist_map_pmf_om, Fintype.sum_prod_type]
  change ∑ b, Q.pmf (b, c) = _
  symm; refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single c]
  · simp
  · intro c' _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma dmsCode_XK_eq (C : DmsCode α n R Rc Rd) (P : ProbDist α) (hRc : 0 ≤ Rc)
    [Nonempty (Fin (floorPow2 n Rc))] :
    ((C.jointLaw P hRc).map (fun t => (t.1, t.2.1))).map (fun p => (p.1, p.2.2)) =
      (iidDist P n).prod (ProbDist.uniform (α := Fin (floorPow2 n Rc))) := by
  apply probDist_ext_om; rintro ⟨x, k⟩
  rw [map_comp_eq, probDist_map_pmf_om, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x]
  · rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have hsum : ∑ m : Fin C.M, ∑ k' : Fin (floorPow2 n Rc), ∑ y : Fin n → α,
          (if (x, k') = (x, k) then (C.jointLaw P hRc).pmf (x, (m, k'), y) else 0) =
        ∑ m : Fin C.M, (iidDist P n).pmf x * (1 / (floorPow2 n Rc : ℝ)) * (C.enc (x, k)).pmf m := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_eq_single k]
      · simp only [↓reduceIte]
        dsimp only [jointLaw]
        rw [← Finset.mul_sum, (C.dec (m, k)).sum_one, mul_one]
      · intro k' _ hne; exact Finset.sum_eq_zero fun _ _ => ite_eq_right (by intro h; exact hne (Prod.mk.inj h).2)
      · intro h; exact absurd (Finset.mem_univ _) h
    trans ∑ m : Fin C.M, (iidDist P n).pmf x * (1 / (floorPow2 n Rc : ℝ)) * (C.enc (x, k)).pmf m
    · rw [← hsum]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k' _ =>
        Finset.sum_congr rfl fun y _ => ?_
      by_cases h : k' = k <;> simp [Function.comp_apply, h]
    · rw [← Finset.mul_sum, (C.enc (x, k)).sum_one, mul_one]
      change (iidDist P n).pmf x * (1 / (floorPow2 n Rc : ℝ)) =
        (iidDist P n).pmf x * (1 / (Fintype.card (Fin (floorPow2 n Rc)) : ℝ))
      rw [Fintype.card_fin]
  · intro x' _ hne
    exact Finset.sum_eq_zero fun _ _ => by simp [Function.comp_apply, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma mutualInfo_le_log2_of_indep_snd {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Nonempty B] (Q : ProbDist (A × (B × C))) (PA : ProbDist A) (PC : ProbDist C)
    (hXK : Q.map (fun p => (p.1, p.2.2)) = PA.prod PC) :
    mutualInfo Q ≤ log2 (Fintype.card B : ℝ) := by
  have hsub : shannonEntropy Q.snd ≤ shannonEntropy Q.snd.fst + shannonEntropy Q.snd.snd :=
    shannonEntropy_subadd Q.snd
  have hH_B : shannonEntropy Q.snd.fst ≤ log2 (Fintype.card B : ℝ) :=
    shannonEntropy_le_log2_card _
  have hfst : Q.fst = PA := by
    apply probDist_ext_om; intro a
    have h1 : Q.fst.pmf a = (Q.map (fun p => (p.1, p.2.2))).fst.pmf a := by
      change ∑ bc : B × C, Q.pmf (a, bc) = ∑ c : C, (Q.map (fun p => (p.1, p.2.2))).pmf (a, c)
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [probDist_map_pmf_om, Fintype.sum_prod_type]
      symm; rw [Finset.sum_eq_single a]
      · rw [Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_eq_single c]
        · exact Finset.sum_congr rfl fun b _ => by simp
        · intro c' _ hne; exact Finset.sum_eq_zero fun b _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, hXK]
    change ∑ c, PA.pmf a * PC.pmf c = PA.pmf a
    rw [← Finset.mul_sum, PC.sum_one, mul_one]
  have hsndC : Q.snd.snd = PC := by
    apply probDist_ext_om; intro c
    have h1 : Q.snd.snd.pmf c = (Q.map (fun p => (p.1, p.2.2))).snd.pmf c := by
      change ∑ b : B, ∑ a : A, Q.pmf (a, (b, c)) =
        ∑ a : A, (Q.map (fun p => (p.1, p.2.2))).pmf (a, c)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [probDist_map_pmf_om, Fintype.sum_prod_type]
      symm; rw [Finset.sum_eq_single a]
      · rw [Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_eq_single c]
        · exact Finset.sum_congr rfl fun b _ => by simp
        · intro c' _ hne; exact Finset.sum_eq_zero fun b _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, hXK]
    change ∑ a, PA.pmf a * PC.pmf c = PC.pmf c
    rw [← Finset.sum_mul, PA.sum_one, one_mul]
  have hH_le : shannonEntropy (Q.map (fun p => (p.1, p.2.2))) ≤ shannonEntropy Q := by
    let e : A × (B × C) ≃ (A × C) × B :=
      { toFun := fun p => ((p.1, p.2.2), p.2.1)
        invFun := fun q => (q.1.1, (q.2, q.1.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let Q' : ProbDist ((A × C) × B) := Q.map e
    have hfst' : Q'.fst = Q.map (fun p => (p.1, p.2.2)) := by
      apply probDist_ext_om; rintro ⟨a, c⟩
      change ∑ b : B, Q'.pmf ((a, c), b) = _
      unfold Q'; simp_rw [probDist_map_pmf_om]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      have he : ∀ b : B, (e p = ((a, c), b)) ↔ (p.1 = a ∧ p.2.2 = c ∧ p.2.1 = b) := fun b => by
        simp [e, Prod.ext_iff]; tauto
      by_cases h : p.1 = a ∧ p.2.2 = c
      · rw [Finset.sum_eq_single p.2.1]
        · simp [e, h]
        · intro b _ hne; simp [e, hne.symm]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · trans (0 : ℝ)
        · exact Finset.sum_eq_zero fun b _ =>
            ite_eq_right (by intro heq; exact h ⟨((Prod.mk.inj (Prod.mk.inj heq).1).1), ((Prod.mk.inj (Prod.mk.inj heq).1).2)⟩)
        · symm; exact ite_eq_right (by intro heq; exact h ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩)
    have hcr := shannonEntropy_chain_rule (Q'.map Prod.swap)
    have hnn := condEntropy_nonneg (Q'.map Prod.swap)
    have hsw := shannonEntropy_swap Q'
    have hsnd := snd_map_swap Q'
    have heq := shannonEntropy_map_equiv e Q
    rw [hsw, hsnd, hfst'] at hcr
    have : shannonEntropy Q' = shannonEntropy Q := heq
    linarith
  rw [hXK, shannonEntropy_prod] at hH_le
  unfold mutualInfo
  rw [hfst]
  rw [hsndC] at hsub
  have h1 : shannonEntropy PA + shannonEntropy Q.snd ≤
      shannonEntropy PA + (shannonEntropy Q.snd.fst + shannonEntropy PC) :=
    add_le_add_right hsub (shannonEntropy PA)
  have h2 : shannonEntropy PA + (shannonEntropy Q.snd.fst + shannonEntropy PC) - shannonEntropy Q ≤
      shannonEntropy Q.snd.fst :=
    sub_le_iff_le_add.mpr (by rw [add_comm (shannonEntropy Q.snd.fst) (shannonEntropy PC), ← add_assoc, add_comm (shannonEntropy PA + shannonEntropy PC)]; exact add_le_add_right hH_le _)
  exact (sub_le_sub_right h1 (shannonEntropy Q)).trans (h2.trans hH_B)

/-- Code-to-rate bound for `X^n`: since `K ⊥ X^n` and `|M| ≤ ⌊2^{n R}⌋`,
`I(X^n; M, K) ≤ n R`. -/
theorem mutualInfo_X_le (C : DmsCode α n R Rc Rd) (P : ProbDist α)
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) :
    mutualInfo ((C.jointLaw P hRc).map (fun t => (t.1, t.2.1))) ≤ (n : ℝ) * R := by
  have : Nonempty (Fin C.M) := ⟨⟨0, C.hM_pos⟩⟩
  have : Nonempty (Fin (floorPow2 n Rc)) := ⟨⟨0, floorPow2_pos n hRc⟩⟩
  calc mutualInfo ((C.jointLaw P hRc).map (fun t => (t.1, t.2.1)))
      ≤ log2 (Fintype.card (Fin C.M) : ℝ) :=
        mutualInfo_le_log2_of_indep_snd _ (iidDist P n)
          (ProbDist.uniform (α := Fin (floorPow2 n Rc))) (dmsCode_XK_eq C P hRc)
    _ = log2 (C.M : ℝ) := by simp
    _ ≤ log2 (floorPow2 n R : ℝ) := by
        unfold log2
        exact div_le_div_of_nonneg_right
          (Real.log_le_log (by exact_mod_cast C.hM_pos) (by exact_mod_cast C.hM_le))
          (Real.log_pos one_lt_two).le
    _ ≤ (n : ℝ) * R := log2_floorPow2_le n hR

/-- Code-to-rate bound for `Y^n`: `I(Y^n; M, K) ≤ n (R + R_c)`. -/
theorem mutualInfo_Y_le (C : DmsCode α n R Rc Rd) (P : ProbDist α)
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) :
    mutualInfo ((C.jointLaw P hRc).map (fun t => (t.2.2, t.2.1))) ≤ (n : ℝ) * (R + Rc) := by
  have : Nonempty (Fin C.M) := ⟨⟨0, C.hM_pos⟩⟩
  have : Nonempty (Fin (floorPow2 n Rc)) := ⟨⟨0, floorPow2_pos n hRc⟩⟩
  let QYL := (C.jointLaw P hRc).map (fun t => (t.2.2, t.2.1))
  have hmi_le : mutualInfo QYL ≤ shannonEntropy QYL.snd := by
    have hnn := condEntropy_nonneg (QYL.map Prod.swap)
    have hsw := shannonEntropy_swap QYL
    have h1 := shannonEntropy_chain_rule (QYL.map Prod.swap)
    rw [hsw, snd_map_swap] at h1
    unfold mutualInfo; linarith
  have hH_le : shannonEntropy QYL.snd ≤ (n : ℝ) * (R + Rc) := by
    calc shannonEntropy QYL.snd
        ≤ log2 (Fintype.card (Fin C.M × Fin (floorPow2 n Rc)) : ℝ) := shannonEntropy_le_log2_card _
      _ = log2 ((C.M : ℝ) * (floorPow2 n Rc : ℝ)) := by simp [Fintype.card_prod]
      _ = log2 (C.M : ℝ) + log2 (floorPow2 n Rc : ℝ) :=
          log2_mul_pos (by exact_mod_cast C.hM_pos) (by exact_mod_cast floorPow2_pos n hRc)
      _ ≤ log2 (floorPow2 n R : ℝ) + log2 (floorPow2 n Rc : ℝ) := by
          gcongr
          unfold log2
          exact div_le_div_of_nonneg_right
            (Real.log_le_log (by exact_mod_cast C.hM_pos) (by exact_mod_cast C.hM_le))
            (Real.log_pos one_lt_two).le
      _ ≤ (n : ℝ) * R + (n : ℝ) * Rc := add_le_add (log2_floorPow2_le n hR) (log2_floorPow2_le n hRc)
      _ = (n : ℝ) * (R + Rc) := by ring
  exact hmi_le.trans hH_le

end DmsCode

/-! ### 3. DMS Perception Measures, Achievability, and Operational `D*` -/

/-- Normalized reverse KL perception `(1/n) D(P_{Y^n} ‖ P_X^{⊗n})` in `EReal` (`⊤` if not `≪`). -/
noncomputable def dmsPerRKL {α : Type*} [Fintype α] (P : ProbDist α) (n : ℕ)
    (PY : ProbDist (Fin n → α)) : EReal :=
  if AbsCont PY (iidDist P n) then (((1 / (n : ℝ)) * klDivergence PY (iidDist P n) : ℝ) : EReal)
  else ⊤

/-- Unnormalized reverse KL perception `D(P_{Y^n} ‖ P_X^{⊗n})` in `EReal` (`⊤` if not `≪`). -/
noncomputable def dmsPerURKL {α : Type*} [Fintype α] (P : ProbDist α) (n : ℕ)
    (PY : ProbDist (Fin n → α)) : EReal :=
  if AbsCont PY (iidDist P n) then ((klDivergence PY (iidDist P n) : ℝ) : EReal)
  else ⊤

/-- Unnormalized block total variation perception `TV(P_X^{⊗n}, P_{Y^n})` in `EReal`. -/
noncomputable def dmsPerTV {α : Type*} [Fintype α] (P : ProbDist α) (n : ℕ)
    (PY : ProbDist (Fin n → α)) : EReal :=
  ((tvDistance (iidDist P n) PY : ℝ) : EReal)

/-- Normalized forward KL perception `(1/n) D(P_X^{⊗n} ‖ P_{Y^n})` in `EReal` (`⊤` if not `≪`). -/
noncomputable def dmsPerFKL {α : Type*} [Fintype α] (P : ProbDist α) (n : ℕ)
    (PY : ProbDist (Fin n → α)) : EReal :=
  if AbsCont (iidDist P n) PY then (((1 / (n : ℝ)) * klDivergence (iidDist P n) PY : ℝ) : EReal)
  else ⊤

/-- Operational achievability for a DMS under perception sequence `per` (Definition 1):
there exists a sequence of `(n+1, R, R_c, R_d)` codes with
`limsup_{n→∞} D_{n+1} ≤ D` and `limsup_{n→∞} P_{n+1} ≤ P`. -/
def DmsAchievable {α : Type*} [Fintype α] (P : ProbDist α) (d : α → α → ℝ)
    (per : ∀ n : ℕ, ProbDist (Fin n → α) → EReal)
    (R Rc : ℝ) (Rd : WithTop ℝ) (hRc : 0 ≤ Rc) (D Pper : ℝ) : Prop :=
  ∃ C : ∀ n : ℕ, DmsCode α (n + 1) R Rc Rd,
    limsup (fun n => (((C n).distortion P d hRc : ℝ) : EReal)) atTop ≤ (D : EReal) ∧
    limsup (fun n => per (n + 1) ((C n).outputDist P hRc)) atTop ≤ (Pper : EReal)

/-- Operational minimum achievable distortion `D*(R, R_c, R_d, P)` in `EReal` (`⊤` if infeasible). -/
noncomputable def dmsDStar {α : Type*} [Fintype α] (P : ProbDist α) (d : α → α → ℝ)
    (per : ∀ n : ℕ, ProbDist (Fin n → α) → EReal)
    (R Rc : ℝ) (Rd : WithTop ℝ) (hRc : 0 ≤ Rc) (Pper : ℝ) : EReal :=
  sInf { x : EReal | ∃ D : ℝ, x = (D : EReal) ∧ DmsAchievable P d per R Rc Rd hRc D Pper }

/-! ### 4. Single-Letter DMS Reference Quantities (`D_RD`, `D_perf`, `D_RKL^sl`) -/

/-- Shannon's classical distortion-rate function `D_RD(R) = inf_{I(X;Y) ≤ R} E[d(X,Y)]` for a DMS. -/
noncomputable def dmsDRD {α : Type*} [Fintype α] (P : ProbDist α) (d : α → α → ℝ) (R : ℝ) : ℝ :=
  sInf { val : ℝ | ∃ Q : ProbDist (α × α),
    Q.fst = P ∧ mutualInfo Q ≤ R ∧ val = expectDist Q (fun p => d p.1 p.2) }

/-- Feasible set of single-letter Markov chains `X - U - Y` with `|U| ≤ 2m + 1` for Theorem 2. -/
def DmsRklFeasible {α : Type*} [Fintype α] (P : ProbDist α) (R Rc Pper : ℝ)
    (J : ProbDist (α × Fin (2 * Fintype.card α + 1) × α)) : Prop :=
  J.map (fun t => t.1) = P ∧
  IsMarkovChain J ∧
  AbsCont (J.map (fun t => t.2.2)) P ∧
  mutualInfo (J.map (fun t => (t.1, t.2.1))) ≤ R ∧
  klDivergence (J.map (fun t => t.2.2)) P +
    max (mutualInfo (J.map (fun t => (t.2.2, t.2.1))) - (R + Rc)) 0 ≤ Pper

/-- Single-letter optimal distortion in Theorem 2 (`eq:dms-rkl`). -/
noncomputable def dmsRklOpt {α : Type*} [Fintype α] (P : ProbDist α) (d : α → α → ℝ)
    (R Rc Pper : ℝ) : ℝ :=
  sInf { val : ℝ | ∃ J : ProbDist (α × Fin (2 * Fintype.card α + 1) × α),
    DmsRklFeasible P R Rc Pper J ∧ val = expectDist J (fun t => d t.1 t.2.2) }

/-- Wagner's perfect-realism distortion function `D_perf(R, R_c)` for a DMS (`eq:dms-rkl` at `P=0`). -/
noncomputable def dmsDPerf {α : Type*} [Fintype α] (P : ProbDist α) (d : α → α → ℝ)
    (R Rc : ℝ) : ℝ :=
  dmsRklOpt P d R Rc 0

/-! ### 5. Operational General / Vector Gaussian Coding Model (Definition 1) -/

/-- An `(n, R, R_c, R_d)` strong-realism code on a general measurable alphabet `α` (Definition 1):
- Message alphabet `Fin M` with `1 ≤ M ≤ ⌊2^{n R}⌋`.
- Shared seed `K ~ Unif(Fin ⌊2^{n R_c}⌋)` independent of `X^n`.
- Measurable randomized encoder `enc : (Fin n → α) → Fin ⌊2^{n R_c}⌋ → ProbDist (Fin M)`.
- Decoder kernel `dec : Fin M × Fin ⌊2^{n R_c}⌋ → Measure (Fin n → α)` (probability measures),
  which when `R_d = r < ∞` is realized by a deterministic decoder `g(M, K, J)` with
  `J ~ Unif(Fin ⌊2^{n r}⌋)`. -/
structure GeneralCode (α : Type*) [MeasurableSpace α] (n : ℕ) (R Rc : ℝ) (Rd : WithTop ℝ) where
  M : ℕ
  hM_pos : 0 < M
  hM_le : M ≤ floorPow2 n R
  enc : (Fin n → α) → Fin (floorPow2 n Rc) → ProbDist (Fin M)
  hEncMeas : ∀ k m, Measurable (fun x => (enc x k).pmf m)
  dec : Fin M × Fin (floorPow2 n Rc) → Measure (Fin n → α)
  hDecProb : ∀ l, IsProbabilityMeasure (dec l)
  hRd : ∀ r : ℝ, Rd = (r : WithTop ℝ) → 0 ≤ r →
    ∃ g : Fin M × Fin (floorPow2 n Rc) × Fin (floorPow2 n r) → (Fin n → α),
      ∀ m k,
        dec (m, k) =
          ((floorPow2 n r : ℝ≥0∞)⁻¹) •
            ∑ j : Fin (floorPow2 n r), Measure.dirac (g (m, k, j))

namespace GeneralCode

variable {α : Type*} [MeasurableSpace α] {n : ℕ} {R Rc : ℝ} {Rd : WithTop ℝ}

/-- I.i.d. product measure `μ^{⊗n}` on `Fin n → α`. -/
noncomputable def iidMeasure (μ : Measure α) (n : ℕ) : Measure (Fin n → α) :=
  Measure.pi (fun _ : Fin n => μ)

/-- Joint probability of `(M = m, K = k)` under `μ^{⊗n}` and uniform `K`. -/
noncomputable def msgSeedProb (C : GeneralCode α n R Rc Rd) (μ : Measure α)
    (m : Fin C.M) (k : Fin (floorPow2 n Rc)) : ℝ≥0∞ :=
  ((floorPow2 n Rc : ℝ≥0∞)⁻¹) * ∫⁻ x, ENNReal.ofReal ((C.enc x k).pmf m) ∂(iidMeasure μ n)

/-- Induced output marginal measure `P_{Y^n}` on `Fin n → α`. -/
noncomputable def outputMeasure (C : GeneralCode α n R Rc Rd) (μ : Measure α) :
    Measure (Fin n → α) :=
  ∑ m : Fin C.M, ∑ k : Fin (floorPow2 n Rc), C.msgSeedProb μ m k • C.dec (m, k)

/-- Blocklength-`n` expected per-symbol distortion `D_n` in `EReal` (using `∫⁻` for nonnegative
distortion functions `d : α → α → ℝ≥0∞`). -/
noncomputable def distortion (C : GeneralCode α n R Rc Rd) (μ : Measure α)
    (d : α → α → ℝ≥0∞) : EReal :=
  ((n : ℝ≥0∞)⁻¹ *
    ∑ m : Fin C.M, ∑ k : Fin (floorPow2 n Rc),
      ((floorPow2 n Rc : ℝ≥0∞)⁻¹) *
        ∫⁻ x, ENNReal.ofReal ((C.enc x k).pmf m) *
          (∫⁻ y, (∑ t : Fin n, d (x t) (y t)) ∂(C.dec (m, k))) ∂(iidMeasure μ n)).toEReal

/-- Sum of `C.msgSeedProb μ m k` over all `(m, k)` equals `1` when `μ` is a probability measure. -/
lemma sum_msgSeedProb (C : GeneralCode α n R Rc Rd) (μ : Measure α) [IsProbabilityMeasure μ]
    (hRc : 0 ≤ Rc) :
    ∑ m : Fin C.M, ∑ k : Fin (floorPow2 n Rc), C.msgSeedProb μ m k = 1 := by
  have hK_pos : 0 < floorPow2 n Rc := floorPow2_pos n hRc
  have hK_ne : (floorPow2 n Rc : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK_pos.ne'
  have hK_top : (floorPow2 n Rc : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have : IsProbabilityMeasure (iidMeasure μ n) := by unfold iidMeasure; infer_instance
  rw [Finset.sum_comm]
  have hinner : ∀ k : Fin (floorPow2 n Rc),
      ∑ m : Fin C.M, C.msgSeedProb μ m k = (floorPow2 n Rc : ℝ≥0∞)⁻¹ := fun k => by
    unfold msgSeedProb
    rw [← Finset.mul_sum]
    have hsum_int : ∑ m : Fin C.M, ∫⁻ x, ENNReal.ofReal ((C.enc x k).pmf m) ∂(iidMeasure μ n) = 1 := by
      have hfin : ∀ (s : Finset (Fin C.M)),
          ∑ m ∈ s, ∫⁻ x, ENNReal.ofReal ((C.enc x k).pmf m) ∂(iidMeasure μ n) =
          ∫⁻ x, (∑ m ∈ s, ENNReal.ofReal ((C.enc x k).pmf m)) ∂(iidMeasure μ n) := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, ih, ← lintegral_add_left ((C.hEncMeas k a).ennreal_ofReal)]
          exact lintegral_congr fun x => (Finset.sum_insert (f := fun m => ENNReal.ofReal ((C.enc x k).pmf m)) ha).symm
      rw [hfin Finset.univ]
      have h1 : ∀ x, ∑ m : Fin C.M, ENNReal.ofReal ((C.enc x k).pmf m) = 1 := fun x => by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => (C.enc x k).nonneg m),
            (C.enc x k).sum_one, ENNReal.ofReal_one]
      simp_rw [h1, lintegral_const, measure_univ, one_mul]
    rw [hsum_int, mul_one]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel hK_ne hK_top

/-- `C.outputMeasure μ` is a probability measure whenever `μ` is a probability measure and `R_c ≥ 0`. -/
lemma isProbabilityMeasure_outputMeasure (C : GeneralCode α n R Rc Rd) (μ : Measure α)
    [IsProbabilityMeasure μ] (hRc : 0 ≤ Rc) :
    IsProbabilityMeasure (C.outputMeasure μ) := by
  have hfin_apply : ∀ {ι : Type} (s : Finset ι) (f : ι → Measure (Fin n → α)) (A : Set (Fin n → α)),
      (∑ i ∈ s, f i) A = ∑ i ∈ s, f i A := fun s f A => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih, Finset.sum_insert ha]
  constructor
  unfold outputMeasure
  rw [hfin_apply Finset.univ (fun m => ∑ k : Fin (floorPow2 n Rc), C.msgSeedProb μ m k • C.dec (m, k))]
  have hinner : ∀ m : Fin C.M,
      (∑ k : Fin (floorPow2 n Rc), C.msgSeedProb μ m k • C.dec (m, k)) Set.univ =
      ∑ k : Fin (floorPow2 n Rc), C.msgSeedProb μ m k := fun m => by
    rw [hfin_apply Finset.univ (fun k => C.msgSeedProb μ m k • C.dec (m, k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := C.hDecProb (m, k)
    simp [measure_univ]
  simp_rw [hinner]
  exact C.sum_msgSeedProb μ hRc

end GeneralCode

/-! ### 6. General-Alphabet Perception Measures, Achievability, and `D*` -/

/-- Squared Euclidean distortion on `Fin d → ℝ` in `ℝ≥0∞`. -/
noncomputable def sqEuclidDist {d : ℕ} (x y : Fin d → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ i : Fin d, (x i - y i) ^ 2)

/-- A probability coupling `π` of two probability measures `μ` and `ν` on `β`. -/
def IsCoupling {β : Type*} [MeasurableSpace β] (μ ν : Measure β) (π : Measure (β × β)) : Prop :=
  IsProbabilityMeasure π ∧ π.map Prod.fst = μ ∧ π.map Prod.snd = ν

/-- Normalized squared Wasserstein-2 distance `(1/n) W_2^2(μ, ν)` on `Fin n → Fin d → ℝ` in `EReal`. -/
noncomputable def generalPerW2 {d : ℕ} (μ : Measure (Fin d → ℝ)) (n : ℕ)
    (ν : Measure (Fin n → Fin d → ℝ)) : EReal :=
  sInf { val : EReal | ∃ π : Measure ((Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ)),
    IsCoupling (GeneralCode.iidMeasure μ n) ν π ∧
    val = ((n : ℝ≥0∞)⁻¹ * ∫⁻ p, (∑ t : Fin n, sqEuclidDist (p.1 t) (p.2 t)) ∂π).toEReal }

/-- Unnormalized KL divergence in bits `D_KL(ν ‖ μ) / ln 2` in `EReal`. -/
noncomputable def klDivBits {β : Type*} [MeasurableSpace β] (ν μ : Measure β) : EReal :=
  (InformationTheory.klDiv ν μ / ENNReal.ofReal (Real.log 2)).toEReal

/-- Normalized reverse KL perception `(1/n) D_KL(P_{Y^n} ‖ μ^{⊗n})` in bits (`EReal`). -/
noncomputable def generalPerRKL {α : Type*} [MeasurableSpace α] (μ : Measure α) (n : ℕ)
    (ν : Measure (Fin n → α)) : EReal :=
  ((n : ℝ≥0∞)⁻¹ * (InformationTheory.klDiv ν (GeneralCode.iidMeasure μ n) /
    ENNReal.ofReal (Real.log 2))).toEReal

/-- Unnormalized reverse KL perception `D_KL(P_{Y^n} ‖ μ^{⊗n})` in bits (`EReal`). -/
noncomputable def generalPerURKL {α : Type*} [MeasurableSpace α] (μ : Measure α) (n : ℕ)
    (ν : Measure (Fin n → α)) : EReal :=
  klDivBits ν (GeneralCode.iidMeasure μ n)

/-- Normalized forward KL perception `(1/n) D_KL(μ^{⊗n} ‖ P_{Y^n})` in bits (`EReal`). -/
noncomputable def generalPerFKL {α : Type*} [MeasurableSpace α] (μ : Measure α) (n : ℕ)
    (ν : Measure (Fin n → α)) : EReal :=
  ((n : ℝ≥0∞)⁻¹ * (InformationTheory.klDiv (GeneralCode.iidMeasure μ n) ν /
    ENNReal.ofReal (Real.log 2))).toEReal

/-- Total variation distance `TV(μ, ν) = sup_{A measurable} |μ(A) - ν(A)|` in `ℝ`. -/
noncomputable def tvMeasure {β : Type*} [MeasurableSpace β] (μ ν : Measure β) : ℝ :=
  sSup { r : ℝ | ∃ A : Set β, MeasurableSet A ∧ r = |(μ A).toReal - (ν A).toReal| }

/-- Unnormalized block total variation perception `TV(μ^{⊗n}, P_{Y^n})` in `EReal`. -/
noncomputable def generalPerTV {α : Type*} [MeasurableSpace α] (μ : Measure α) (n : ℕ)
    (ν : Measure (Fin n → α)) : EReal :=
  (tvMeasure (GeneralCode.iidMeasure μ n) ν : EReal)

/-- Operational achievability on a general measurable space `α` (Definition 1). -/
def GeneralAchievable {α : Type*} [MeasurableSpace α] (μ : Measure α) (d : α → α → ℝ≥0∞)
    (per : ∀ n : ℕ, Measure (Fin n → α) → EReal)
    (R Rc : ℝ) (Rd : WithTop ℝ) (D Pper : ℝ) : Prop :=
  ∃ C : ∀ n : ℕ, GeneralCode α (n + 1) R Rc Rd,
    limsup (fun n => (C n).distortion μ d) atTop ≤ (D : EReal) ∧
    limsup (fun n => per (n + 1) ((C n).outputMeasure μ)) atTop ≤ (Pper : EReal)

/-- Operational minimum achievable distortion `D*(R, R_c, R_d, P)` in `EReal` (`⊤` if infeasible). -/
noncomputable def generalDStar {α : Type*} [MeasurableSpace α] (μ : Measure α) (d : α → α → ℝ≥0∞)
    (per : ∀ n : ℕ, Measure (Fin n → α) → EReal)
    (R Rc : ℝ) (Rd : WithTop ℝ) (Pper : ℝ) : EReal :=
  sInf { x : EReal | ∃ D : ℝ, x = (D : EReal) ∧ GeneralAchievable μ d per R Rc Rd D Pper }

/-! ### 7. Vector Gaussian Source & Analytical Formulas -/

/-- Zero-mean diagonal vector Gaussian measure `N(0, diag(λ))` on `Fin d → ℝ`. -/
noncomputable def vecGaussMeasure {d : ℕ} (lam : Fin d → ℝ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun i : Fin d => ProbabilityTheory.gaussianReal 0 (lam i).toNNReal)

instance {d : ℕ} (lam : Fin d → ℝ) : IsProbabilityMeasure (vecGaussMeasure lam) := by
  unfold vecGaussMeasure; infer_instance

/-- Vector Gaussian `W_2^2` finite-`R_d` formula (Theorem 1, `eq:vec-gauss-w2`) in `EReal`
(`⊤` when the feasible set `{E ≤ P}` is empty). Uses `w2F`, `w2E`, `w2G` from `ScalarAlgebra`. -/
noncomputable def gaussW2Formula {d : ℕ} (lam : Fin d → ℝ) (R Rc Rd P : ℝ) : EReal :=
  sInf { val : EReal | ∃ r s t : Fin d → ℝ,
    (∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, 0 ≤ t i) ∧
    ∑ i, r i ≤ R ∧ ∑ i, s i ≤ R + Rc ∧ ∑ i, t i ≤ Rd ∧
    w2E lam s t ≤ P ∧
    val = ((w2F lam r + (max (Real.sqrt (w2G lam r s - w2E lam s t) -
      Real.sqrt (P - w2E lam s t)) 0) ^ 2 : ℝ) : EReal) }

/-- Vector Gaussian normalized reverse-KL formula (Theorem 3, `eq:vec-gauss-rkl`). -/
noncomputable def gaussRklFormula {d : ℕ} (lam : Fin d → ℝ) (R Rc P : ℝ) : ℝ :=
  sInf { val : ℝ | ∃ r s v : Fin d → ℝ,
    (∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, 0 < v i) ∧
    ∑ i, r i ≤ R ∧
    (∑ i, phi2 (v i / lam i)) + max ((∑ i, s i) - (R + Rc)) 0 ≤ P ∧
    val = ∑ i, (lam i + v i - 2 * Real.sqrt (lam i * v i *
      (1 - (2 : ℝ) ^ (-(2 * r i))) * (1 - (2 : ℝ) ^ (-(2 * s i))))) }

/-! ### 8. Helper Lemmas on `EReal` `limsup` and `sInf` -/

/-- If `∀ᶠ n, f n ≤ (c : EReal)` then `limsup f atTop ≤ (c : EReal)`. -/
lemma limsup_le_of_eventually_le {f : ℕ → EReal} {c : ℝ}
    (h : ∀ᶠ n in atTop, f n ≤ (c : EReal)) :
    limsup f atTop ≤ (c : EReal) :=
  limsup_le_of_le (by isBoundedDefault) h

/-- If `limsup f atTop ≤ (c : EReal)`, then for every `ε > 0`, `∀ᶠ n, f n ≤ (c + ε : EReal)`. -/
lemma eventually_le_of_limsup_le {f : ℕ → EReal} {c ε : ℝ} (hε : 0 < ε)
    (h : limsup f atTop ≤ (c : EReal)) :
    ∀ᶠ n in atTop, f n ≤ ((c + ε : ℝ) : EReal) := by
  have hlt : limsup f atTop < ((c + ε : ℝ) : EReal) :=
    lt_of_le_of_lt h (EReal.coe_lt_coe_iff.mpr (by linarith))
  exact (eventually_lt_of_limsup_lt hlt).mono fun _ hn => hn.le

/-- `limsup` of a real sequence `f n` bounded by `g n → c` is `≤ c` in `EReal`. -/
lemma limsup_coe_le_of_tendsto {f g : ℕ → ℝ} {c : ℝ}
    (hle : ∀ᶠ n in atTop, f n ≤ g n) (htend : Tendsto g atTop (𝓝 c)) :
    limsup (fun n => (f n : EReal)) atTop ≤ (c : EReal) := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  cases b with
  | bot => exact absurd hb (not_lt_bot)
  | top => exact le_top
  | coe r =>
    have hcr : c < r := EReal.coe_lt_coe_iff.mp hb
    have hball : ∀ᶠ n in atTop, g n < r := htend.eventually (gt_mem_nhds hcr)
    have hev : ∀ᶠ n in atTop, (f n : EReal) ≤ (r : EReal) :=
      (hle.and hball).mono fun n ⟨h1, h2⟩ => EReal.coe_le_coe_iff.mpr (h1.trans h2.le)
    exact limsup_le_of_eventually_le hev

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness
