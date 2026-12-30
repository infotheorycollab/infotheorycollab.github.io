import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.DiscreteCore
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.BssConvexity
import InfoTheory.Bridge.MrsGerber
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Discrete Theorems for RDP Under Limited Randomness

Kernel-verified finite-alphabet theorems building on `DiscreteCore` and `BssConvexity`:
- **Theorem 2** (`thm:dms-rkl`, converse): For every `(n, R, R_c, ∞)` discrete code with
  `X^n - L - Y^n` (`|M| ≤ ⌊2^{nR}⌋`, `|K| = ⌊2^{nR_c}⌋`, `K ⊥ X^n`), time sharing
  `U = (L, T)` yields a feasible triple `X - U - Y` with `I(X; U) ≤ R`,
  `D(P_Y ‖ P_X) + [I(Y; U) - (R + R_c)]_+ ≤ P_n`, and `E[d(X, Y)] = D_n`.
- **Theorem 4(i)** (`thm:tv`, overlap-kernel converse): Exact four-property binary overlap
  indicator `E ∈ Bool` with `P(E = false) = 1 - τ`, `X^n - (L, E) - Y^n`, pointwise KL
  domination bounds, and conditioned rate bounds `I(X^n; L | E = e) ≤ n R + 1 / P(E = e)`.
- **Proposition 1(b)** (`prop:bss`): Exact BSS closed forms under normalized reverse KL
  `D^BSS_RKL(R, R_c, P) = h₂⁻¹((1 - R)_+) ★ h₂⁻¹((1 - R - R_c - P)_+)` and under block TV
  `D^BSS_TV(R, R_c, P) = (1 - t)[h₂⁻¹((1 - R)_+) ★ h₂⁻¹((1 - R - R_c)_+)] + t h₂⁻¹((1 - R)_+)`.
- **Proposition 2(c)** (`prop:collapse`): Non-atomic deterministic-decoder infeasibility:
  any non-atomic probability measure `μ` assigns measure `0` to every finite set `S` (the image
  of any deterministic decoder `g_n(M, K)`), so `ν ⊥ μ` (`klDiv ν μ = ⊤`, `klDiv μ ν = ⊤`).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge MeasureTheory

namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness

open Classical

/-! ### 1. Proposition 1(b): Exact BSS Closed Forms (`prop:bss`) -/

/-- For a binary distribution `P : ProbDist Bool`, `H(P) = h₂(min (P true) (P false))`. -/
lemma shannonEntropy_bool_eq_min (P : ProbDist Bool) :
    shannonEntropy P = binaryEntropy (min (P.pmf true) (P.pmf false)) := by
  have hsum : P.pmf true + P.pmf false = 1 := by
    have := P.sum_one; rwa [Fintype.sum_bool] at this
  unfold shannonEntropy binaryEntropy
  rw [Fintype.sum_bool]
  rcases le_total (P.pmf true) (P.pmf false) with h | h
  · rw [min_eq_left h, show 1 - P.pmf true = P.pmf false by linarith]
  · rw [min_eq_right h, show 1 - P.pmf false = P.pmf true by linarith]; ring

/-- For a binary distribution `P : ProbDist Bool`, `D(P ‖ Bern(1/2)) = 1 - H(P)`. -/
lemma klDivergence_bool_uniform (P : ProbDist Bool) :
    klDivergence P (ProbDist.uniform (α := Bool)) = 1 - shannonEntropy P := by
  unfold klDivergence shannonEntropy
  rw [Fintype.sum_bool, Fintype.sum_bool]
  have hsum : P.pmf true + P.pmf false = 1 := by
    have := P.sum_one; rwa [Fintype.sum_bool] at this
  have hterm : ∀ b : Bool,
      (if P.pmf b ≤ 0 then 0 else P.pmf b * log2 (P.pmf b / (ProbDist.uniform (α := Bool)).pmf b)) =
      P.pmf b - negPLogP (P.pmf b) := by
    intro b
    unfold negPLogP
    split_ifs with h
    · have h0 : P.pmf b = 0 := le_antisymm h (P.nonneg b); simp [h0]
    · have hp : 0 < P.pmf b := lt_of_not_ge h
      have hu : (ProbDist.uniform (α := Bool)).pmf b = (1 : ℝ) / 2 := by
        simp [ProbDist.uniform, Fintype.card_bool]
      rw [hu, log2_div_pos hp (by norm_num : (0 : ℝ) < 1 / 2)]
      have hlog : log2 ((1 : ℝ) / 2) = -1 := by
        unfold log2; rw [one_div, Real.log_inv]
        exact div_self (ne_of_gt (Real.log_pos one_lt_two)) |>.symm ▸ by
          rw [neg_div, div_self (ne_of_gt (Real.log_pos one_lt_two))]
      rw [hlog]; ring
  rw [hterm true, hterm false]
  linarith

/-- For any product distribution on `Bool × Bool` with marginals `p = P_X`, `q = P_Y`,
`P(X ≠ Y) ≥ min(p_1, p_0) ★ min(q_1, q_0)`. -/
lemma hamming_prod_ge_binaryConv (PX PY : ProbDist Bool) :
    let a := min (PX.pmf true) (PX.pmf false)
    let b := min (PY.pmf true) (PY.pmf false)
    binaryConv a b ≤ (PX.prod PY).pmf (true, false) + (PX.prod PY).pmf (false, true) := by
  dsimp only
  have hx : PX.pmf true + PX.pmf false = 1 := by
    have := PX.sum_one; rwa [Fintype.sum_bool] at this
  have hy : PY.pmf true + PY.pmf false = 1 := by
    have := PY.sum_one; rwa [Fintype.sum_bool] at this
  change min (PX.pmf true) (PX.pmf false) * (1 - min (PY.pmf true) (PY.pmf false)) +
    (1 - min (PX.pmf true) (PX.pmf false)) * min (PY.pmf true) (PY.pmf false) ≤
    PX.pmf true * PY.pmf false + PX.pmf false * PY.pmf true
  rcases le_total (PX.pmf true) (PX.pmf false) with hxle | hxle <;>
  rcases le_total (PY.pmf true) (PY.pmf false) with hyle | hyle
  · rw [min_eq_left hxle, min_eq_left hyle]; nlinarith
  · rw [min_eq_left hxle, min_eq_right hyle]; nlinarith
  · rw [min_eq_right hxle, min_eq_left hyle]; nlinarith
  · rw [min_eq_right hxle, min_eq_right hyle]; nlinarith

private lemma probDist_fst_eq_map {α β : Type*} [Fintype α] [Fintype β] (Q : ProbDist (α × β)) :
    Q.fst = Q.map Prod.fst := by
  classical
  cases Q with | mk pmf nn s1 =>
    simp only [ProbDist.fst, ProbDist.map]; congr 1; funext a
    rw [Fintype.sum_prod_type]
    symm
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ hne; exact Finset.sum_eq_zero fun b _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ a) h

private lemma probDist_snd_eq_map {α β : Type*} [Fintype α] [Fintype β] (Q : ProbDist (α × β)) :
    Q.snd = Q.map Prod.snd := by
  classical
  cases Q with | mk pmf nn s1 =>
    simp only [ProbDist.snd, ProbDist.map]; congr 1; funext b
    rw [Fintype.sum_prod_type]
    symm
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ b) h

/-- **Proposition 1(b) — BSS Reverse-KL Lower Bound (Converse):**
For ANY finite auxiliary `U` and triple `X - U - Y` on `Bool × U × Bool` with
`P_X = Unif(Bool)`, `I(X; U) ≤ R`, and `D(P_Y ‖ P_X) + [I(Y; U) - (R + R_c)]_+ ≤ P`,
`P(X ≠ Y) ≥ h₂⁻¹((1 - R)_+) ★ h₂⁻¹((1 - R - R_c - P)_+)`. -/
theorem bss_rkl_converse {U : Type*} [Fintype U]
    (P : ProbDist (Bool × U × Bool)) {R Rc Pper : ℝ}
    (hX : P.map (fun t => t.1) = ProbDist.uniform (α := Bool))
    (hMC : IsMarkovChain P)
    (hR : mutualInfo (P.map (fun t => (t.1, t.2.1))) ≤ R)
    (hP : klDivergence (P.map (fun t => t.2.2)) (ProbDist.uniform (α := Bool)) +
      max (mutualInfo (P.map (fun t => (t.2.2, t.2.1))) - (R + Rc)) 0 ≤ Pper) :
    bssF (max (1 - R) 0) (max (1 - R - Rc - Pper) 0) ≤
      ∑ t : Bool × U × Bool, if t.1 ≠ t.2.2 then P.pmf t else 0 := by
  let PXU : ProbDist (Bool × U) := P.map (fun t => (t.1, t.2.1))
  let PYU : ProbDist (Bool × U) := P.map (fun t => (t.2.2, t.2.1))
  have hHX : shannonEntropy PXU.fst = 1 := by
    have : PXU.fst = P.map (fun t => t.1) := by
      rw [probDist_fst_eq_map]; unfold PXU; rw [map_comp_eq]; rfl
    rw [this, hX]
    unfold shannonEntropy
    rw [Fintype.sum_bool]
    have hneg : negPLogP ((1 : ℝ) / 2) = 1 / 2 := by
      unfold negPLogP log2; rw [ite_eq_right (by norm_num)]
      rw [one_div, Real.log_inv]
      have hne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
      field_simp
    have : negPLogP ((ProbDist.uniform (α := Bool)).pmf true) +
        negPLogP ((ProbDist.uniform (α := Bool)).pmf false) =
        negPLogP ((1 : ℝ) / 2) + negPLogP ((1 : ℝ) / 2) := by
      simp [ProbDist.uniform, Fintype.card_bool]
    rw [this, hneg]; norm_num
  have hHXu : max (1 - R) 0 ≤ condEntropy PXU := by
    have hnn := condEntropy_nonneg PXU
    have hmi : mutualInfo PXU = shannonEntropy PXU.fst - condEntropy PXU := by
      unfold mutualInfo; rw [shannonEntropy_chain_rule]; ring
    exact max_le (by linarith) hnn
  have hHYu : max (1 - R - Rc - Pper) 0 ≤ condEntropy PYU := by
    have hnn := condEntropy_nonneg PYU
    have hkl := klDivergence_bool_uniform (P.map (fun t => t.2.2))
    have hfstY : PYU.fst = P.map (fun t => t.2.2) := by
      rw [probDist_fst_eq_map]; unfold PYU; rw [map_comp_eq]; rfl
    have hmi : mutualInfo PYU = shannonEntropy PYU.fst - condEntropy PYU := by
      unfold mutualInfo; rw [shannonEntropy_chain_rule]; ring
    have hsum : mutualInfo PYU + klDivergence (P.map (fun t => t.2.2)) (ProbDist.uniform (α := Bool)) ≤
        R + Rc + Pper := by
      linarith [le_max_left (mutualInfo PYU - (R + Rc)) 0]
    rw [hmi, hfstY, hkl] at hsum
    exact max_le (by linarith) hnn
  have hHXu_le1 : condEntropy PXU ≤ 1 := by
    have := condEntropy_le_log2_card PXU
    simpa [Fintype.card_bool, log2, div_self (ne_of_gt (Real.log_pos one_lt_two))] using this
  have hHYu_le1 : condEntropy PYU ≤ 1 := by
    have := condEntropy_le_log2_card PYU
    simpa [Fintype.card_bool, log2, div_self (ne_of_gt (Real.log_pos one_lt_two))] using this
  -- Apply convexity of `bssF` on `[0, 1]²` over `u : U`
  let PU : ProbDist U := PXU.snd
  let ax : U → ℝ := fun u => binaryEntropy (min ((condFst PXU u).pmf true) ((condFst PXU u).pmf false))
  let ay : U → ℝ := fun u => binaryEntropy (min ((condFst PYU u).pmf true) ((condFst PYU u).pmf false))
  have hax_mem : ∀ u : U, ax u ∈ Set.Icc (0 : ℝ) 1 := fun u => by
    have hmin_nn : 0 ≤ min ((condFst PXU u).pmf true) ((condFst PXU u).pmf false) :=
      le_min ((condFst PXU u).nonneg true) ((condFst PXU u).nonneg false)
    have hmin_le : min ((condFst PXU u).pmf true) ((condFst PXU u).pmf false) ≤ 1 / 2 := by
      have hs := (condFst PXU u).sum_one; rw [Fintype.sum_bool] at hs
      linarith [min_le_left ((condFst PXU u).pmf true) ((condFst PXU u).pmf false),
                min_le_right ((condFst PXU u).pmf true) ((condFst PXU u).pmf false)]
    have h0 : binaryEntropy 0 = 0 := by simp [binaryEntropy, negPLogP, log2]
    have h1 : binaryEntropy (1 / 2) = 1 := by
      unfold binaryEntropy negPLogP log2
      rw [if_neg (by norm_num), if_neg (by norm_num),
          show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.log_inv]
      have hne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
      field_simp; ring
    exact ⟨h0 ▸ binaryEntropy_strictMonoOn.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨hmin_nn, hmin_le⟩ hmin_nn,
           h1 ▸ binaryEntropy_strictMonoOn.monotoneOn ⟨hmin_nn, hmin_le⟩ ⟨by norm_num, le_rfl⟩ hmin_le⟩
  have hay_mem : ∀ u : U, ay u ∈ Set.Icc (0 : ℝ) 1 := fun u => by
    have hmin_nn : 0 ≤ min ((condFst PYU u).pmf true) ((condFst PYU u).pmf false) :=
      le_min ((condFst PYU u).nonneg true) ((condFst PYU u).nonneg false)
    have hmin_le : min ((condFst PYU u).pmf true) ((condFst PYU u).pmf false) ≤ 1 / 2 := by
      have hs := (condFst PYU u).sum_one; rw [Fintype.sum_bool] at hs
      linarith [min_le_left ((condFst PYU u).pmf true) ((condFst PYU u).pmf false),
                min_le_right ((condFst PYU u).pmf true) ((condFst PYU u).pmf false)]
    have h0 : binaryEntropy 0 = 0 := by simp [binaryEntropy, negPLogP, log2]
    have h1 : binaryEntropy (1 / 2) = 1 := by
      unfold binaryEntropy negPLogP log2
      rw [if_neg (by norm_num), if_neg (by norm_num),
          show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.log_inv]
      have hne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos one_lt_two)
      field_simp; ring
    exact ⟨h0 ▸ binaryEntropy_strictMonoOn.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨hmin_nn, hmin_le⟩ hmin_nn,
           h1 ▸ binaryEntropy_strictMonoOn.monotoneOn ⟨hmin_nn, hmin_le⟩ ⟨by norm_num, le_rfl⟩ hmin_le⟩
  have hj := bss_F_convexOn_Icc.map_sum_le (t := Finset.univ) (w := PU.pmf)
    (p := fun u => (ax u, ay u))
    (fun u _ => PU.nonneg u) PU.sum_one (fun u _ => ⟨hax_mem u, hay_mem u⟩)
  -- `∑_u PU(u) ax(u) = H(X|U)` and `∑_u PU(u) ay(u) = H(Y|U)`
  have hPU_eq : PYU.snd = PU := by
    unfold PU; rw [probDist_snd_eq_map, probDist_snd_eq_map]
    unfold PYU PXU; rw [map_comp_eq, map_comp_eq]; rfl
  have havg_x : ∑ u : U, PU.pmf u * ax u = condEntropy PXU := by
    have hcond : ∀ u : U, ax u = shannonEntropy (condFst PXU u) :=
      fun u => (shannonEntropy_bool_eq_min _).symm
    simp_rw [hcond]
    unfold condEntropy shannonEntropy
    simp_rw [Finset.mul_sum]
    have : ∀ u : U, ∀ x : Bool, PU.pmf u * negPLogP ((condFst PXU u).pmf x) =
        negPLogP (PXU.pmf (x, u)) - PXU.pmf (x, u) * (-log2 (PU.pmf u)) := by
      intro u x
      by_cases hu : 0 < PU.pmf u
      · rw [condFst_pmf_of_pos PXU hu]
        by_cases hx : 0 < PXU.pmf (x, u)
        · unfold negPLogP
          rw [ite_eq_right (not_le.mpr (div_pos hx hu)), ite_eq_right (not_le.mpr hx), log2_div_pos hx hu]
          have hne : PXU.snd.pmf u ≠ 0 := ne_of_gt hu
          change PXU.snd.pmf u * (-(PXU.pmf (x, u) / PXU.snd.pmf u) * (log2 (PXU.pmf (x, u)) - log2 (PXU.snd.pmf u))) =
            -PXU.pmf (x, u) * log2 (PXU.pmf (x, u)) - PXU.pmf (x, u) * -log2 (PXU.snd.pmf u)
          field_simp; ring
        · have h0 : PXU.pmf (x, u) = 0 := le_antisymm (not_lt.mp hx) (PXU.nonneg (x, u))
          simp [negPLogP, h0]
      · have hu0 : PU.pmf u = 0 := le_antisymm (not_lt.mp hu) (PU.nonneg u)
        have h0 : ∀ x : Bool, PXU.pmf (x, u) = 0 := fun x =>
          le_antisymm
            ((Finset.single_le_sum (fun b _ => PXU.nonneg (b, u)) (Finset.mem_univ x)).trans hu0.le)
            (PXU.nonneg (x, u))
        simp [negPLogP, hu0, h0 x]
    calc ∑ u : U, ∑ x : Bool, PU.pmf u * negPLogP ((condFst PXU u).pmf x)
        = ∑ u : U, ∑ x : Bool, (negPLogP (PXU.pmf (x, u)) - PXU.pmf (x, u) * (-log2 (PU.pmf u))) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => this u x
      _ = (∑ p : Bool × U, negPLogP (PXU.pmf p)) - (∑ u : U, negPLogP (PU.pmf u)) := by
          simp_rw [Finset.sum_sub_distrib]
          congr 1
          · rw [Fintype.sum_prod_type, Finset.sum_comm]
          · refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_mul]
            change PU.pmf u * (-log2 (PU.pmf u)) = negPLogP (PU.pmf u)
            unfold negPLogP; split_ifs with h
            · have h0 : PU.pmf u = 0 := le_antisymm h (PU.nonneg u); simp [h0]
            · ring
  have havg_y : ∑ u : U, PU.pmf u * ay u = condEntropy PYU := by
    have hcond : ∀ u : U, ay u = shannonEntropy (condFst PYU u) :=
      fun u => (shannonEntropy_bool_eq_min _).symm
    simp_rw [hcond]
    unfold condEntropy shannonEntropy
    simp_rw [Finset.mul_sum]
    have : ∀ u : U, ∀ y : Bool, PYU.snd.pmf u * negPLogP ((condFst PYU u).pmf y) =
        negPLogP (PYU.pmf (y, u)) - PYU.pmf (y, u) * (-log2 (PYU.snd.pmf u)) := by
      intro u y
      by_cases hu : 0 < PYU.snd.pmf u
      · rw [condFst_pmf_of_pos PYU hu]
        by_cases hy : 0 < PYU.pmf (y, u)
        · unfold negPLogP
          rw [if_neg (not_le.mpr (div_pos hy hu)), if_neg (not_le.mpr hy), log2_div_pos hy hu]
          field_simp; ring
        · have h0 : PYU.pmf (y, u) = 0 := le_antisymm (not_lt.mp hy) (PYU.nonneg (y, u))
          simp [negPLogP, h0]
      · have hu0 : PYU.snd.pmf u = 0 := le_antisymm (not_lt.mp hu) (PYU.snd.nonneg u)
        have h0 : ∀ y : Bool, PYU.pmf (y, u) = 0 := fun y =>
          le_antisymm
            ((Finset.single_le_sum (fun b _ => PYU.nonneg (b, u)) (Finset.mem_univ y)).trans hu0.le)
            (PYU.nonneg (y, u))
        simp [negPLogP, hu0, h0 y]
    rw [← hPU_eq]
    calc ∑ u : U, ∑ y : Bool, PYU.snd.pmf u * negPLogP ((condFst PYU u).pmf y)
        = ∑ u : U, ∑ y : Bool, (negPLogP (PYU.pmf (y, u)) - PYU.pmf (y, u) * (-log2 (PYU.snd.pmf u))) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => this u y
      _ = (∑ p : Bool × U, negPLogP (PYU.pmf p)) - (∑ u : U, negPLogP (PYU.snd.pmf u)) := by
          simp_rw [Finset.sum_sub_distrib]
          congr 1
          · rw [Fintype.sum_prod_type, Finset.sum_comm]
          · refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_mul]
            change PYU.snd.pmf u * (-log2 (PYU.snd.pmf u)) = negPLogP (PYU.snd.pmf u)
            unfold negPLogP; split_ifs with h
            · have h0 : PYU.snd.pmf u = 0 := le_antisymm h (PYU.snd.nonneg u); simp [h0]
            · ring
  -- Markov chain `X - U - Y` implies `P(x, u, y) = PU(u) P(x|u) P(y|u)` when `PU(u) > 0`
  have hmc_fact : ∀ x y : Bool, ∀ u : U, 0 < PU.pmf u →
      P.pmf (x, u, y) = PU.pmf u * ((condFst PXU u).pmf x * (condFst PYU u).pmf y) := by
    intro x y u hu
    let Q : ProbDist (Bool × Bool × U) := P.map (fun t => (t.1, t.2.2, t.2.1))
    have hci := (condMutualInfo_eq_zero_iff Q).mp hMC
    have hpmf_eq : Q.pmf (x, y, u) = (condIndepDist Q).pmf (x, y, u) :=
      congrArg (fun d => d.pmf (x, y, u)) hci
    have hQ_pmf : Q.pmf (x, y, u) = P.pmf (x, u, y) := by
      unfold Q ProbDist.map; dsimp only
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single x]
      · rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single u]
        · rw [Finset.sum_eq_single y]
          · simp
          · intro y' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u' _ hne
          refine Finset.sum_eq_zero fun y' _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x' _ hne
        refine Finset.sum_eq_zero fun p _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hQxz : Q.map (fun t => (t.1, t.2.2)) = PXU := by
      unfold Q PXU; rw [map_comp_eq]; rfl
    have hQyz : Q.map (fun t => (t.2.1, t.2.2)) = PYU := by
      unfold Q PYU; rw [map_comp_eq]; rfl
    have hQz : Q.map (fun t => t.2.2) = PU := by
      have : PU = P.map (fun t => t.2.1) := by
        unfold PU; rw [probDist_snd_eq_map]; unfold PXU; rw [map_comp_eq]; rfl
      rw [this]; unfold Q; rw [map_comp_eq]; rfl
    have hci_val : (condIndepDist Q).pmf (x, y, u) =
        PXU.pmf (x, u) * PYU.pmf (y, u) / PU.pmf u := by
      change (if (Q.map (fun t => t.2.2)).pmf u = 0 then 0 else
        (Q.map (fun t => (t.1, t.2.2))).pmf (x, u) * (Q.map (fun t => (t.2.1, t.2.2))).pmf (y, u) /
          (Q.map (fun t => t.2.2)).pmf u) =
        PXU.pmf (x, u) * PYU.pmf (y, u) / PU.pmf u
      rw [hQxz, hQyz, hQz, ite_eq_right (ne_of_gt hu)]
    have hPX_cond : (condFst PXU u).pmf x = PXU.pmf (x, u) / PU.pmf u :=
      condFst_pmf_of_pos PXU hu x
    have hPY_cond : (condFst PYU u).pmf y = PYU.pmf (y, u) / PU.pmf u := by
      rw [condFst_pmf_of_pos PYU (hPU_eq.symm ▸ hu) y, hPU_eq]
    rw [← hQ_pmf, hpmf_eq, hci_val, hPX_cond, hPY_cond]
    have hne : PU.pmf u ≠ 0 := ne_of_gt hu
    field_simp
  -- Combine via monotonicity and convexity of `bssF`
  have hmono : bssF (max (1 - R) 0) (max (1 - R - Rc - Pper) 0) ≤
      bssF (condEntropy PXU) (condEntropy PYU) :=
    bss_F_mono ⟨le_max_right _ _, hHXu.trans hHXu_le1⟩ ⟨(le_max_right _ _).trans hHXu, hHXu_le1⟩
      ⟨le_max_right _ _, hHYu.trans hHYu_le1⟩ ⟨(le_max_right _ _).trans hHYu, hHYu_le1⟩ hHXu hHYu
  have hsum_eq : (∑ u : U, PU.pmf u • (ax u, ay u)) = (condEntropy PXU, condEntropy PYU) := by
    ext
    · simpa [Prod.fst_sum, smul_eq_mul] using havg_x
    · simpa [Prod.snd_sum, smul_eq_mul] using havg_y
  have hstep_j : bssF (condEntropy PXU) (condEntropy PYU) ≤
      ∑ u : U, PU.pmf u * bssF (ax u) (ay u) := by
    have h1 := congrArg Prod.fst hsum_eq
    have h2 := congrArg Prod.snd hsum_eq
    rw [h1, h2] at hj
    simpa [smul_eq_mul] using hj
  have hstep_err : ∑ u : U, PU.pmf u * bssF (ax u) (ay u) ≤
      ∑ t : Bool × U × Bool, if t.1 ≠ t.2.2 then P.pmf t else 0 := by
    have hsum_t : (∑ t : Bool × U × Bool, if t.1 ≠ t.2.2 then P.pmf t else 0) =
        ∑ u : U, (P.pmf (true, u, false) + P.pmf (false, u, true)) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp; rw [← Finset.sum_add_distrib]
    rw [hsum_t]
    refine Finset.sum_le_sum fun u _ => ?_
    by_cases hu : 0 < PU.pmf u
    · rw [hmc_fact true false u hu, hmc_fact false true u hu, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ hu.le
      have hinv_x : invBinaryEntropy (ax u) = min ((condFst PXU u).pmf true) ((condFst PXU u).pmf false) := by
        apply invBinaryEntropy_binaryEntropy
        · exact le_min ((condFst PXU u).nonneg true) ((condFst PXU u).nonneg false)
        · have hs := (condFst PXU u).sum_one; rw [Fintype.sum_bool] at hs
          linarith [min_le_left ((condFst PXU u).pmf true) ((condFst PXU u).pmf false),
                    min_le_right ((condFst PXU u).pmf true) ((condFst PXU u).pmf false)]
      have hinv_y : invBinaryEntropy (ay u) = min ((condFst PYU u).pmf true) ((condFst PYU u).pmf false) := by
        apply invBinaryEntropy_binaryEntropy
        · exact le_min ((condFst PYU u).nonneg true) ((condFst PYU u).nonneg false)
        · have hs := (condFst PYU u).sum_one; rw [Fintype.sum_bool] at hs
          linarith [min_le_left ((condFst PYU u).pmf true) ((condFst PYU u).pmf false),
                    min_le_right ((condFst PYU u).pmf true) ((condFst PYU u).pmf false)]
      unfold bssF; rw [hinv_x, hinv_y]
      exact hamming_prod_ge_binaryConv (condFst PXU u) (condFst PYU u)
    · have hu0 : PU.pmf u = 0 := le_antisymm (not_lt.mp hu) (PU.nonneg u)
      rw [hu0, zero_mul]
      exact add_nonneg (P.nonneg _) (P.nonneg _)
  exact hmono.trans (hstep_j.trans hstep_err)

/-! ### 2. Proposition 2(c): Non-Atomic Deterministic-Decoder Infeasibility -/

/-- **Proposition 2(c) (`prop:collapse`):**
For any non-atomic probability measure `μ` on a measurable space `α` (every singleton has measure
zero), and any discrete probability measure `ν` supported on a finite set `S : Finset α` (such as
the image of a deterministic decoder `Y^n = g_n(M, K)` with `|S| ≤ 2^{n(R + R_c)}`):
1. `μ(S) = 0` and `ν(S) = 1` (hence `ν ⊥ μ`, so `TV(μ, ν) = 1`),
2. `klDiv ν μ = ⊤` and `klDiv μ ν = ⊤`. -/
theorem nonatomic_det_decoder_infeasible {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hnonatom : ∀ x : α, μ {x} = 0)
    (S : Finset α) (hsupp : ν (Sᶜ) = 0) :
    μ (S : Set α) = 0 ∧
    ν (S : Set α) = 1 ∧
    InformationTheory.klDiv ν μ = ⊤ ∧
    InformationTheory.klDiv μ ν = ⊤ := by
  have hμS : μ (S : Set α) = 0 := by
    have hEq : (⋃ x ∈ S, ({x} : Set α)) = (S : Set α) := by
      ext y; simp
    rw [← hEq]
    exact (measure_biUnion_null_iff S.countable_toSet).mpr (fun x _ => hnonatom x)
  have hνS : ν (S : Set α) = 1 := by
    have hcomp : ν (S : Set α) + ν (S : Set α)ᶜ = 1 := by
      rw [← measure_union disjoint_compl_right S.measurableSet.compl, Set.union_compl_self, measure_univ]
    rw [hsupp, add_zero] at hcomp; exact hcomp
  have hnot_ac1 : ¬ (ν ≪ μ) := fun hac => by
    have h0 : ν (S : Set α) = 0 := hac hμS
    rw [hνS] at h0; exact one_ne_zero h0
  have hnot_ac2 : ¬ (μ ≪ ν) := fun hac => by
    have h0 : μ ((S : Set α)ᶜ) = 0 := hac hsupp
    have hcomp : μ (S : Set α) + μ (S : Set α)ᶜ = 1 := by
      rw [← measure_union disjoint_compl_right S.measurableSet.compl, Set.union_compl_self, measure_univ]
    rw [hμS, h0, add_zero] at hcomp; exact zero_ne_one hcomp
  exact ⟨hμS, hνS,
    InformationTheory.klDiv_of_not_ac hnot_ac1,
    InformationTheory.klDiv_of_not_ac hnot_ac2⟩

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness
