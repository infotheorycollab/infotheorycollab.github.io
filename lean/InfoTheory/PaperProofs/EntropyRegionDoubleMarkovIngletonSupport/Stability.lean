import InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngletonSupport.Defs
import InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngletonSupport.VandermondeLift
import InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngletonSupport.LatticeBall

/-!
# Theorem 1: Double-Markov Stability of the Ingleton Inequality

Formalizes Theorem 1 of `main.tex`:
- **(a) Non-asymptotic upper bound (`thm_stability_upper`):**
  For every `ε ∈ (0, 1]`,
  `F(ε) ≤ F_J(ε) ≤ (1/2) * ε * log₂(1/ε) + ε`.
- **(b) Asymptotic lower bound (`thm_stability_lower`):**
  For every `δ > 0`, there exists `ε₀ > 0` such that for all `ε ∈ (0, ε₀]`,
  `F_J(ε) ≥ F(ε) ≥ (1/16 - δ) * ε * log₂(1/ε) / log₂(log₂(1/ε))`.
-/

open scoped BigOperators Topology
open Finset Filter

namespace InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton

open InfoTheory
open InfoTheory.Solutions.EntropyRegionSupport

/-! ### Part (a): Non-asymptotic upper bound -/

lemma three_mul_succ_le_two_mul_pow (k : ℕ) (hk : 1 ≤ k) :
    3 * ((k : ℝ) + 1) ≤ 2 * ((2 : ℝ) ^ (k + 1) - 1) := by
  have hnat : 3 * (k + 1) + 2 ≤ 2 * 2 ^ (k + 1) := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [pow_succ]
      omega
  have hcast : (3 * (k + 1) + 2 : ℝ) ≤ (2 * 2 ^ (k + 1) : ℝ) := by exact_mod_cast hnat
  linarith

/-- **Theorem 1(a):** Non-asymptotic upper bound `F(ε) ≤ F_J(ε) ≤ (1/2) ε log₂(1/ε) + ε`
for all `ε ∈ (0, 1]`. -/
theorem thm_stability_upper {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    F_stab ε ≤ FJ_stab ε ∧ FJ_stab ε ≤ (1 / 2) * ε * log2 (1 / ε) + ε := by
  refine ⟨F_stab_le_FJ_stab hε0.le hε1, ?_⟩
  apply csSup_le (FJ_stab_nonempty hε0.le)
  rintro v ⟨h, hh, hJ, hP, rfl⟩
  have hdfz := (lemma_dfz_symmetrized h hh).2.1
  by_cases hεeq1 : ε = 1
  · subst hεeq1
    have h0 := hdfz 0
    norm_num [hJ, hP, log2] at h0 ⊢
    exact h0
  · have hεlt1 : ε < 1 := lt_of_le_of_ne hε1 hεeq1
    have hinv_gt1 : 1 < 1 / ε := (one_lt_div hε0).mpr hεlt1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hL_pos : 0 < log2 (1 / ε) := div_pos (Real.log_pos hinv_gt1) hlog2_pos
    by_cases hεhalf : ε ≤ 1 / 2
    · -- ε ∈ (0, 1/2]: choose k = ⌈log₂(1/ε)⌉ ≥ 1
      let k : ℕ := Nat.ceil (log2 (1 / ε))
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
        intro hk0
        have hle0 : log2 (1 / ε) ≤ 0 := Nat.ceil_eq_zero.mp hk0
        linarith)
      have hkm1_lt : ((k : ℝ) - 1) < log2 (1 / ε) := by
        have h1 : (k : ℝ) < log2 (1 / ε) + 1 := Nat.ceil_lt_add_one (by linarith)
        linarith
      have h2k_ge : 1 / ε ≤ (2 : ℝ) ^ k := by
        have hle : log2 (1 / ε) ≤ (k : ℝ) := Nat.le_ceil _
        have hlog_le : Real.log (1 / ε) ≤ (k : ℝ) * Real.log 2 :=
          (div_le_iff₀ hlog2_pos).mp hle
        calc 1 / ε = Real.exp (Real.log (1 / ε)) := (Real.exp_log (by positivity)).symm
          _ ≤ Real.exp ((k : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hlog_le
          _ = (2 : ℝ) ^ k := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have hden_pos : 0 < (2 : ℝ) ^ (k + 1) - 1 := by
        have : (4 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
          have : 2 ^ 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          exact_mod_cast this
        linarith
      have hstep := hdfz k
      rw [hJ, hP] at hstep
      have hV_le : V4 h ≤ (1 + (((k : ℝ) - 1) * (2 : ℝ) ^ k + 1) * ε) / ((2 : ℝ) ^ (k + 1) - 1) :=
        (le_div_iff₀ hden_pos).mpr (by linarith)
      have hsplit : (1 + (((k : ℝ) - 1) * (2 : ℝ) ^ k + 1) * ε) / ((2 : ℝ) ^ (k + 1) - 1) =
          ((k : ℝ) - 1) / 2 * ε + 1 / ((2 : ℝ) ^ (k + 1) - 1) +
            ((k : ℝ) + 1) / (2 * ((2 : ℝ) ^ (k + 1) - 1)) * ε := by
        have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
        field_simp [hden_pos.ne']
        rw [hpow]; ring
      have hterm1 : ((k : ℝ) - 1) / 2 * ε ≤ (1 / 2) * ε * log2 (1 / ε) := by nlinarith
      have hterm2 : 1 / ((2 : ℝ) ^ (k + 1) - 1) ≤ (2 / 3) * ε := by
        have h1 : 3 / (2 * ε) ≤ (2 : ℝ) ^ (k + 1) - 1 := by
          have hpow : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
          have h2 : 2 / ε ≤ (2 : ℝ) ^ (k + 1) := by
            rw [hpow]
            have : 2 / ε = 2 * (1 / ε) := by ring
            linarith
          have h3 : (1 : ℝ) ≤ 1 / (2 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
          have h4 : 2 / ε - 1 / (2 * ε) = 3 / (2 * ε) := by field_simp [hε0.ne']; ring
          linarith
        rw [div_le_iff₀ hden_pos]
        have hmul : (2 / 3) * ε * (3 / (2 * ε)) = 1 := by field_simp [hε0.ne']
        nlinarith
      have hterm3 : ((k : ℝ) + 1) / (2 * ((2 : ℝ) ^ (k + 1) - 1)) * ε ≤ (1 / 3) * ε := by
        have h3 := three_mul_succ_le_two_mul_pow k hk1
        have hdiv : ((k : ℝ) + 1) / (2 * ((2 : ℝ) ^ (k + 1) - 1)) ≤ 1 / 3 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        nlinarith
      linarith
    · -- ε ∈ (1/2, 1): k = 1 gives V4 h ≤ (1 + ε) / 3 < ε ≤ (1/2) ε log₂(1/ε) + ε
      push Not at hεhalf
      have h1 := hdfz 1
      rw [hJ, hP] at h1
      norm_num at h1
      nlinarith

/-! ### Part (b): Asymptotic lower bound via packed-center lattice shells -/

/-- Step 1: Greedy packing `Z ⊆ {1,...,d}^d` with pairwise squared distance `> d`. -/
lemma exists_greedy_center_packing (d : ℕ) (hd : 16 ≤ d) :
    ∃ Z : Finset (Fin d → ℤ),
      (∀ z ∈ Z, ∀ i : Fin d, 1 ≤ z i ∧ z i ≤ (d : ℤ)) ∧
      (∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → (d : ℝ) < intNormSq (z₁ - z₂)) ∧
      ((d : ℝ) / 8) ^ d ≤ (Z.card : ℝ) ∧ (Z.card : ℝ) ≤ (d : ℝ) ^ d := by
  classical
  let box : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ : Fin d => Finset.Icc (1 : ℤ) d)
  have hbox_card : box.card = d ^ d := by
    simp [box, Fintype.card_piFinset, Int.card_Icc]
  let good : Finset (Finset (Fin d → ℤ)) :=
    box.powerset.filter fun Z => ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → (d : ℝ) < intNormSq (z₁ - z₂)
  have hgood_ne : good.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
  obtain ⟨Z, hZ_mem, hZ_max⟩ := good.exists_max_image Finset.card hgood_ne
  obtain ⟨hZ_sub, hZ_sep⟩ := Finset.mem_filter.mp hZ_mem
  rw [Finset.mem_powerset] at hZ_sub
  -- Maximality implies every w ∈ box is within distance √d of some z ∈ Z.
  have hcover : box ⊆ Z.biUnion (fun z => (latticeBall d (Real.sqrt d)).image (fun u => z + u)) := by
    intro w hw
    by_contra hnot
    -- Then w ∉ Z and for all z ∈ Z, intNormSq (w - z) > d, so insert w Z ∈ good, contradicting maximality!
    have hw_not_Z : w ∉ Z := by
      intro hwZ
      apply hnot
      rw [Finset.mem_biUnion]
      refine ⟨w, hwZ, Finset.mem_image.mpr ⟨0, ?_, by simp⟩⟩
      rw [mem_latticeBall_iff (Real.sqrt_nonneg d)]
      simp [intNormSq, Real.sq_sqrt (Nat.cast_nonneg d)]
    have hsep_w : ∀ z ∈ Z, (d : ℝ) < intNormSq (w - z) := by
      intro z hz
      by_contra hle
      push Not at hle
      apply hnot
      rw [Finset.mem_biUnion]
      refine ⟨z, hz, Finset.mem_image.mpr ⟨w - z, ?_, by simp⟩⟩
      rw [mem_latticeBall_iff (Real.sqrt_nonneg d)]
      rwa [Real.sq_sqrt (Nat.cast_nonneg d)]
    have hins_good : insert w Z ∈ good := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset hw hZ_sub, ?_⟩
      intro z₁ hz₁ z₂ hz₂ hne
      rw [Finset.mem_insert] at hz₁ hz₂
      rcases hz₁ with rfl | hz₁ <;> rcases hz₂ with rfl | hz₂
      · exact absurd rfl hne
      · exact hsep_w z₂ hz₂
      · have heq : intNormSq (z₁ - z₂) = intNormSq (z₂ - z₁) := by
          unfold intNormSq
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Pi.sub_apply, Int.cast_sub]; ring
        rw [heq]; exact hsep_w z₁ hz₁
      · exact hZ_sep z₁ hz₁ z₂ hz₂ hne
    have hle_max := hZ_max (insert w Z) hins_good
    rw [Finset.card_insert_of_notMem hw_not_Z] at hle_max
    omega
  have hbox_le : box.card ≤ Z.card * latticeBallCard d (Real.sqrt d) := by
    calc box.card
        ≤ (Z.biUnion (fun z => (latticeBall d (Real.sqrt d)).image (fun u => z + u))).card :=
          Finset.card_le_card hcover
      _ ≤ ∑ z ∈ Z, ((latticeBall d (Real.sqrt d)).image (fun u => z + u)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ Z, (latticeBall d (Real.sqrt d)).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = Z.card * latticeBallCard d (Real.sqrt d) := by simp [latticeBallCard]
  have hpack := lemma_lattice_ball_packing d (by omega)
  have hZ_ub : Z.card ≤ d ^ d := (Finset.card_le_card hZ_sub).trans hbox_card.le
  have hZ_lb : d ^ d ≤ Z.card * 8 ^ d := by
    rw [← hbox_card]; exact hbox_le.trans (Nat.mul_le_mul_left _ hpack)
  refine ⟨Z, ?_, hZ_sep, ?_, ?_⟩
  · intro z hz i
    have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (hZ_sub hz) i)
    exact this
  · have hcast : ((d : ℝ) ^ d) ≤ (Z.card : ℝ) * (8 : ℝ) ^ d := by exact_mod_cast hZ_lb
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact hcast
  · exact_mod_cast hZ_ub

/-- Step 2: Sign- and permutation-invariant norm-bin `S` inside the annulus `A_d`,
and second-moment inner-product truncation `S_z`. -/
lemma exists_annulus_bin_and_truncation (d : ℕ) (hd : 16 ≤ d)
    (hAnn : ((latticeBallCard d ((d : ℝ) ^ 2) : ℝ) -
      (latticeBallCard d (Real.sqrt ((d : ℝ) ^ 4 - (d : ℝ) ^ 3)) : ℝ)) ≥
      (1 / 4 : ℝ) * (latticeBallCard d ((d : ℝ) ^ 2) : ℝ)) :
    ∃ (M₀ : ℕ) (S : Finset (Fin d → ℤ)),
      (∀ u ∈ S, (M₀ : ℝ) ≤ intNormSq u ∧ intNormSq u < (M₀ : ℝ) + (d : ℝ)) ∧
      (∀ u ∈ S, intNormSq u ≤ (d : ℝ) ^ 4) ∧
      (∀ u ∈ S, ∀ i : Fin d, Function.update u i (-u i) ∈ S) ∧
      (∀ u ∈ S, ∀ σ : Equiv.Perm (Fin d), (u ∘ σ) ∈ S) ∧
      (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) / (5 * (d : ℝ) ^ 2) ≤ (S.card : ℝ) ∧
      (∀ z : Fin d → ℤ, (∀ i, 1 ≤ z i ∧ z i ≤ (d : ℤ)) →
        let Sz := S.filter fun u => |∑ i : Fin d, (u i : ℝ) * (z i : ℝ)| ≤ 2 * (d : ℝ) ^ 3
        (3 / 4 : ℝ) * (S.card : ℝ) ≤ (Sz.card : ℝ)) := by
  classical
  have hdR : (16 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  let R : ℝ := (d : ℝ) ^ 2
  let Rm : ℝ := Real.sqrt ((d : ℝ) ^ 4 - (d : ℝ) ^ 3)
  let A_d : Finset (Fin d → ℤ) :=
    (latticeBall d R).filter fun u => (d : ℝ) ^ 4 - (d : ℝ) ^ 3 ≤ intNormSq u
  have hAd_card : ((latticeBallCard d R : ℝ) - (latticeBallCard d Rm : ℝ)) ≤ (A_d.card : ℝ) := by
    have hsub : latticeBall d R \ latticeBall d Rm ⊆ A_d := by
      intro u hu
      rw [Finset.mem_sdiff] at hu
      rw [Finset.mem_filter]
      refine ⟨hu.1, ?_⟩
      have hnot := hu.2
      have hsub_nn : (0 : ℝ) ≤ (d : ℝ) ^ 4 - (d : ℝ) ^ 3 := by
        have : (d : ℝ) ^ 3 * 1 ≤ (d : ℝ) ^ 3 * (d : ℝ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith [show (d : ℝ) ^ 4 = (d : ℝ) ^ 3 * (d : ℝ) by ring]
      rw [mem_latticeBall_iff (Real.sqrt_nonneg _), Real.sq_sqrt hsub_nn] at hnot
      linarith
    have h1 : (latticeBall d R \ latticeBall d Rm).card ≤ A_d.card := Finset.card_le_card hsub
    have h2 : latticeBallCard d R - latticeBallCard d Rm ≤ (latticeBall d R \ latticeBall d Rm).card :=
      Finset.le_card_sdiff _ _
    have h3 : (latticeBallCard d R : ℝ) - (latticeBallCard d Rm : ℝ) ≤
        ((latticeBallCard d R - latticeBallCard d Rm : ℕ) : ℝ) := by
      by_cases hle : latticeBallCard d Rm ≤ latticeBallCard d R
      · rw [Nat.cast_sub hle]
      · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), Nat.cast_zero]
        have : (latticeBallCard d R : ℝ) < (latticeBallCard d Rm : ℝ) := by exact_mod_cast (not_le.mp hle)
        linarith
    exact h3.trans (by exact_mod_cast (h2.trans h1))
  -- Map each u ∈ A_d to bin index j ∈ Fin (d^2 + 1) via floor((intNormSq u - (d^4 - d^3)) / d)
  let binOf (u : Fin d → ℤ) : Fin (d ^ 2 + 1) :=
    let k : ℕ := (∑ i : Fin d, (u i).natAbs ^ 2) - (d ^ 4 - d ^ 3)
    ⟨min (k / d) (d ^ 2), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hnorm_nat : ∀ u : Fin d → ℤ, intNormSq u = ((∑ i : Fin d, (u i).natAbs ^ 2 : ℕ) : ℝ) := by
    intro u; unfold intNormSq; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsq : ((u i).natAbs : ℤ) ^ 2 = (u i) ^ 2 := Int.natAbs_sq (u i)
    have hsqR : ((u i).natAbs : ℝ) ^ 2 = (u i : ℝ) ^ 2 := by
      rw [← Int.cast_natCast, ← Int.cast_pow, hsq, Int.cast_pow]
    exact hsqR.symm
  have hbin_bounds : ∀ u ∈ A_d,
      let j := (binOf u).val
      (((d ^ 4 - d ^ 3 + j * d : ℕ) : ℝ) ≤ intNormSq u ∧
        intNormSq u < ((d ^ 4 - d ^ 3 + j * d : ℕ) : ℝ) + (d : ℝ)) := by
    intro u hu
    obtain ⟨huR, huL⟩ := Finset.mem_filter.mp hu
    rw [mem_latticeBall_iff (by positivity)] at huR
    have hRsq : R ^ 2 = ((d ^ 4 : ℕ) : ℝ) := by dsimp [R]; push_cast; ring
    rw [hRsq, hnorm_nat] at huR
    have hLcast : ((d ^ 4 - d ^ 3 : ℕ) : ℝ) = (d : ℝ) ^ 4 - (d : ℝ) ^ 3 := by
      rw [Nat.cast_sub (by have : d ^ 3 * 1 ≤ d ^ 3 * d := Nat.mul_le_mul_left _ (by omega); nlinarith)]; push_cast; ring
    rw [← hLcast, hnorm_nat] at huL
    set N := ∑ i : Fin d, (u i).natAbs ^ 2
    have hN_le : N ≤ d ^ 4 := by exact_mod_cast huR
    have hN_ge : d ^ 4 - d ^ 3 ≤ N := by exact_mod_cast huL
    have hk_le : N - (d ^ 4 - d ^ 3) ≤ d ^ 3 := by
      have : d ^ 3 ≤ d ^ 4 := by nlinarith
      omega
    have hdiv_le : (N - (d ^ 4 - d ^ 3)) / d ≤ d ^ 2 := by
      exact Nat.div_le_of_le_mul (by nlinarith [show d * d ^ 2 = d ^ 3 by ring])
    have hj_eq : (binOf u).val = (N - (d ^ 4 - d ^ 3)) / d := by
      simp [binOf, N, Nat.min_eq_left hdiv_le]
    rw [hj_eq, hnorm_nat]
    have hdiv_mul : ((N - (d ^ 4 - d ^ 3)) / d) * d ≤ N - (d ^ 4 - d ^ 3) :=
      Nat.div_mul_le_self _ _
    have hlt_mul : N - (d ^ 4 - d ^ 3) < ((N - (d ^ 4 - d ^ 3)) / d) * d + d := by
      have := Nat.lt_div_mul_add (a := N - (d ^ 4 - d ^ 3)) (b := d) (by omega)
      linarith
    constructor
    · exact_mod_cast (by omega : d ^ 4 - d ^ 3 + (N - (d ^ 4 - d ^ 3)) / d * d ≤ N)
    · have hlt_nat : N < (d ^ 4 - d ^ 3 + (N - (d ^ 4 - d ^ 3)) / d * d) + d := by omega
      have hcast : (N : ℝ) < (((d ^ 4 - d ^ 3 + (N - (d ^ 4 - d ^ 3)) / d * d) + d : ℕ) : ℝ) := by
        exact_mod_cast hlt_nat
      rw [Nat.cast_add] at hcast
      exact hcast
  -- Pigeonhole over Fin (d^2 + 1)
  have hsum_fib : ∑ j : Fin (d ^ 2 + 1), (A_d.filter fun u => binOf u = j).card = A_d.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext u; simp
    · intro j₁ _ j₂ _ hne
      exact Finset.disjoint_left.mpr fun u h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hex_j : ∃ j : Fin (d ^ 2 + 1),
      (A_d.card : ℝ) / ((d ^ 2 + 1 : ℕ) : ℝ) ≤ ((A_d.filter fun u => binOf u = j).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hlt : (∑ j : Fin (d ^ 2 + 1), ((A_d.filter fun u => binOf u = j).card : ℝ)) <
        ∑ _j : Fin (d ^ 2 + 1), (A_d.card : ℝ) / ((d ^ 2 + 1 : ℕ) : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => hall j)
    rw [← Nat.cast_sum, hsum_fib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (by positivity)] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨j, hj⟩ := hex_j
  let S := A_d.filter fun u => binOf u = j
  let M₀ : ℕ := d ^ 4 - d ^ 3 + j.val * d
  -- Membership in S depends only on intNormSq u
  have hS_norm_inv : ∀ u ∈ S, ∀ v : Fin d → ℤ, intNormSq v = intNormSq u → v ∈ S := by
    intro u hu v hv
    obtain ⟨huA, hubin⟩ := Finset.mem_filter.mp hu
    obtain ⟨huR, huL⟩ := Finset.mem_filter.mp huA
    have hvR : v ∈ latticeBall d R := by
      rw [mem_latticeBall_iff (by positivity)] at huR ⊢; linarith
    have hvA : v ∈ A_d := Finset.mem_filter.mpr ⟨hvR, by linarith⟩
    have hnat_eq : ∑ i : Fin d, (v i).natAbs ^ 2 = ∑ i : Fin d, (u i).natAbs ^ 2 := by
      have h1 := hnorm_nat v
      have h2 := hnorm_nat u
      exact_mod_cast (h1.symm.trans (hv.trans h2))
    have hvbin : binOf v = binOf u := by
      apply Fin.ext; simp [binOf, hnat_eq]
    exact Finset.mem_filter.mpr ⟨hvA, hvbin.trans hubin⟩
  have hS_flip : ∀ u ∈ S, ∀ i : Fin d, Function.update u i (-u i) ∈ S := by
    intro u hu i
    apply hS_norm_inv u hu
    unfold intNormSq
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hki : k = i
    · subst hki; simp
    · simp [Function.update_of_ne hki]
  have hS_perm : ∀ u ∈ S, ∀ σ : Equiv.Perm (Fin d), (u ∘ σ) ∈ S := by
    intro u hu σ
    apply hS_norm_inv u hu
    unfold intNormSq
    exact Equiv.sum_comp σ (fun k => ((u k : ℝ) ^ 2))
  -- Size of S ≥ n(R) / (5 d^2)
  have hS_card : (latticeBallCard d R : ℝ) / (5 * (d : ℝ) ^ 2) ≤ (S.card : ℝ) := by
    have h1 : (1 / 4 : ℝ) * (latticeBallCard d R : ℝ) ≤ (A_d.card : ℝ) := hAnn.trans hAd_card
    have h2 : ((d ^ 2 + 1 : ℕ) : ℝ) ≤ (5 / 4 : ℝ) * (d : ℝ) ^ 2 := by
      push_cast; nlinarith
    calc (latticeBallCard d R : ℝ) / (5 * (d : ℝ) ^ 2)
        = ((1 / 4 : ℝ) * (latticeBallCard d R : ℝ)) / ((5 / 4 : ℝ) * (d : ℝ) ^ 2) := by ring
      _ ≤ (A_d.card : ℝ) / ((d ^ 2 + 1 : ℕ) : ℝ) :=
          div_le_div₀ (by positivity) h1 (by positivity) h2
      _ ≤ (S.card : ℝ) := hj
  refine ⟨M₀, S, ?_, ?_, hS_flip, hS_perm, hS_card, ?_⟩
  · intro u hu
    obtain ⟨huA, hubin⟩ := Finset.mem_filter.mp hu
    have hb := hbin_bounds u huA
    rw [hubin] at hb
    exact hb
  · intro u hu
    have huR := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
    rw [mem_latticeBall_iff (by positivity)] at huR
    have : R ^ 2 = (d : ℝ) ^ 4 := by dsimp [R]; ring
    linarith
  · -- Second-moment truncation for every z ∈ {1,...,d}^d
    intro z hz
    dsimp only
    set Sz := S.filter fun u => |∑ i : Fin d, (u i : ℝ) * (z i : ℝ)| ≤ 2 * (d : ℝ) ^ 3
    -- Cross terms vanish by sign flip
    have hcross : ∀ i j : Fin d, i ≠ j → ∑ u ∈ S, (u i : ℝ) * (u j : ℝ) = 0 := by
      intro i j hij
      let flip : (Fin d → ℤ) → (Fin d → ℤ) := fun u => Function.update u i (-u i)
      have hsum_flip : ∑ u ∈ S, (u i : ℝ) * (u j : ℝ) = ∑ u ∈ S, ((flip u) i : ℝ) * ((flip u) j : ℝ) := by
        symm
        apply Finset.sum_nbij flip
        · intro u hu; exact hS_flip u hu i
        · intro u₁ _ u₂ _ heq
          have : flip (flip u₁) = flip (flip u₂) := congrArg flip heq
          have hinv : ∀ u : Fin d → ℤ, flip (flip u) = u := fun u => by
            funext k; by_cases hk : k = i <;> simp [flip, hk]
          rwa [hinv, hinv] at this
        · intro u hu
          refine ⟨flip u, hS_flip u hu i, ?_⟩
          funext k; by_cases hk : k = i <;> simp [flip, hk]
        · intro _ _; rfl
      have hneg : ∑ u ∈ S, ((flip u) i : ℝ) * ((flip u) j : ℝ) = -(∑ u ∈ S, (u i : ℝ) * (u j : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp [flip, Function.update_of_ne hij.symm]
      linarith
    -- Diagonal terms are all equal by permutation invariance
    have hdiag : ∀ i j : Fin d, ∑ u ∈ S, (u i : ℝ) ^ 2 = ∑ u ∈ S, (u j : ℝ) ^ 2 := by
      intro i j
      let σ := Equiv.swap i j
      symm
      apply Finset.sum_nbij (fun u => u ∘ σ)
      · intro u hu; exact hS_perm u hu σ
      · intro u₁ _ u₂ _ heq; funext k
        have := congrFun heq (σ.symm k)
        simpa [Function.comp_apply] using this
      · intro u hu
        refine ⟨u ∘ σ, hS_perm u hu σ, ?_⟩
        funext k; simp [Function.comp_apply, σ]
      · intro u _; simp [Function.comp_apply, σ]
    have hdiag_le : ∀ i : Fin d, ∑ u ∈ S, (u i : ℝ) ^ 2 ≤ (S.card : ℝ) * (d : ℝ) ^ 3 := by
      intro i
      have hsum_all : (d : ℝ) * ∑ u ∈ S, (u i : ℝ) ^ 2 = ∑ u ∈ S, intNormSq u := by
        unfold intNormSq
        rw [Finset.sum_comm]
        have : ∑ k : Fin d, ∑ u ∈ S, (u k : ℝ) ^ 2 = ∑ _k : Fin d, ∑ u ∈ S, (u i : ℝ) ^ 2 :=
          Finset.sum_congr rfl fun k _ => hdiag k i
        rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hnorm_le : ∑ u ∈ S, intNormSq u ≤ (S.card : ℝ) * (d : ℝ) ^ 4 := by
        calc ∑ u ∈ S, intNormSq u
            ≤ ∑ _u ∈ S, (d : ℝ) ^ 4 := by
              apply Finset.sum_le_sum; intro u hu
              have huR := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
              rw [mem_latticeBall_iff (by positivity)] at huR
              have : R ^ 2 = (d : ℝ) ^ 4 := by dsimp [R]; ring
              linarith
          _ = (S.card : ℝ) * (d : ℝ) ^ 4 := by simp
      nlinarith
    have hsec : ∑ u ∈ S, (∑ i : Fin d, (u i : ℝ) * (z i : ℝ)) ^ 2 ≤ (S.card : ℝ) * (d : ℝ) ^ 6 := by
      have hexp : ∀ u : Fin d → ℤ,
          (∑ i : Fin d, (u i : ℝ) * (z i : ℝ)) ^ 2 =
            ∑ i : Fin d, ∑ j : Fin d, (z i : ℝ) * (z j : ℝ) * ((u i : ℝ) * (u j : ℝ)) := by
        intro u
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      calc ∑ i : Fin d, ∑ u ∈ S, ∑ j : Fin d, (z i : ℝ) * (z j : ℝ) * ((u i : ℝ) * (u j : ℝ))
          = ∑ i : Fin d, ∑ j : Fin d, (z i : ℝ) * (z j : ℝ) * (∑ u ∈ S, (u i : ℝ) * (u j : ℝ)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
        _ = ∑ i : Fin d, (z i : ℝ) ^ 2 * (∑ u ∈ S, (u i : ℝ) ^ 2) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_eq_single i]
              · simp [sq]
              · intro j _ hji; rw [hcross i j hji.symm, mul_zero]
              · intro hi; exact absurd (Finset.mem_univ i) hi
        _ ≤ ∑ i : Fin d, (d : ℝ) ^ 2 * ((S.card : ℝ) * (d : ℝ) ^ 3) := by
              apply Finset.sum_le_sum; intro i _
              have hz1 : (1 : ℝ) ≤ (z i : ℝ) := by exact_mod_cast (hz i).1
              have hz2 : (z i : ℝ) ≤ (d : ℝ) := by exact_mod_cast (hz i).2
              have hzsq : (z i : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by nlinarith
              exact mul_le_mul hzsq (hdiag_le i) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        _ = (S.card : ℝ) * (d : ℝ) ^ 6 := by simp; ring
    -- Markov inequality on S \ Sz
    have hbad : ((S \ Sz).card : ℝ) * (2 * (d : ℝ) ^ 3) ^ 2 ≤
        ∑ u ∈ S, (∑ i : Fin d, (u i : ℝ) * (z i : ℝ)) ^ 2 := by
      calc ((S \ Sz).card : ℝ) * (2 * (d : ℝ) ^ 3) ^ 2
          = ∑ _u ∈ S \ Sz, (2 * (d : ℝ) ^ 3) ^ 2 := by simp
        _ ≤ ∑ u ∈ S \ Sz, (∑ i : Fin d, (u i : ℝ) * (z i : ℝ)) ^ 2 := by
            apply Finset.sum_le_sum; intro u hu
            have hnot : ¬ |∑ i : Fin d, (u i : ℝ) * (z i : ℝ)| ≤ 2 * (d : ℝ) ^ 3 := by
              intro hle; exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, hle⟩)
            push Not at hnot
            have hpos : (0 : ℝ) ≤ 2 * (d : ℝ) ^ 3 := by positivity
            have hsq : (2 * (d : ℝ) ^ 3) ^ 2 ≤ |∑ i : Fin d, (u i : ℝ) * (z i : ℝ)| ^ 2 := by nlinarith
            rwa [sq_abs] at hsq
        _ ≤ ∑ u ∈ S, (∑ i : Fin d, (u i : ℝ) * (z i : ℝ)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => sq_nonneg _)
    have hbad_le : ((S \ Sz).card : ℝ) ≤ (1 / 4 : ℝ) * (S.card : ℝ) := by
      have h1 : ((S \ Sz).card : ℝ) * (4 * (d : ℝ) ^ 6) ≤ (S.card : ℝ) * (d : ℝ) ^ 6 := by
        nlinarith [hbad, hsec]
      have hd6 : (0 : ℝ) < (d : ℝ) ^ 6 := by positivity
      nlinarith
    have hsplit : (Sz.card : ℝ) + ((S \ Sz).card : ℝ) = (S.card : ℝ) := by
      have hnat : (S \ Sz).card + Sz.card = S.card :=
        Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ S)
      have hnat' : Sz.card + (S \ Sz).card = S.card := by omega
      exact_mod_cast hnat'
    linarith

private lemma shannonEntropy_le_log2_card {τ : Type*} [Fintype τ] [Nonempty τ] (P : ProbDist τ) :
    shannonEntropy P ≤ log2 (Fintype.card τ : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard_pos : (0 : ℝ) < (Fintype.card τ : ℝ) := by exact_mod_cast Fintype.card_pos
  have hterm : ∀ x : τ, negPLogP (P.pmf x) - P.pmf x * log2 (Fintype.card τ : ℝ) ≤
      ((1 / (Fintype.card τ : ℝ)) - P.pmf x) / Real.log 2 := by
    intro x
    by_cases hx : P.pmf x ≤ 0
    · have hx0 : P.pmf x = 0 := le_antisymm hx (P.nonneg x)
      rw [hx0, negPLogP, if_pos le_rfl]; simp only [zero_mul, sub_zero]
      positivity
    · push Not at hx
      rw [negPLogP, if_neg (not_le.mpr hx)]
      have hlog := Real.log_le_sub_one_of_pos (div_pos (one_div_pos.mpr hcard_pos) hx)
      rw [Real.log_div (one_div_pos.mpr hcard_pos).ne' hx.ne',
        Real.log_div one_ne_zero hcard_pos.ne', Real.log_one, zero_sub] at hlog
      have hmul : P.pmf x * (-Real.log (Fintype.card τ : ℝ) - Real.log (P.pmf x)) ≤
          P.pmf x * (1 / (Fintype.card τ : ℝ) / P.pmf x - 1) :=
        mul_le_mul_of_nonneg_left hlog hx.le
      have hrhs : P.pmf x * (1 / (Fintype.card τ : ℝ) / P.pmf x - 1) =
          1 / (Fintype.card τ : ℝ) - P.pmf x := by
        field_simp [hx.ne']
      rw [hrhs] at hmul
      unfold log2
      rw [show -P.pmf x * (Real.log (P.pmf x) / Real.log 2) - P.pmf x * (Real.log (Fintype.card τ : ℝ) / Real.log 2) =
          (P.pmf x * (-Real.log (Fintype.card τ : ℝ) - Real.log (P.pmf x))) / Real.log 2 by ring]
      exact div_le_div_of_nonneg_right hmul hlog2_pos.le
  have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hterm x
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_one, one_mul,
    ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one_div_cancel hcard_pos.ne', P.sum_one, sub_self, zero_div] at hsum
  unfold shannonEntropy; linarith

private lemma stab_probDist_map_id {α : Type*} [Fintype α] (P : ProbDist α) : P.map id = P := by
  cases P
  simp only [ProbDist.map, ProbDist.mk.injEq]
  funext b
  rw [Finset.sum_eq_single b]
  · simp
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ b) h

private lemma stab_shannonEntropy_uniform {α : Type*} [Fintype α] [Nonempty α] :
    shannonEntropy (ProbDist.uniform (α := α)) = log2 (Fintype.card α : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold shannonEntropy ProbDist.uniform
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hinv_pos : (0 : ℝ) < 1 / (Fintype.card α : ℝ) := div_pos one_pos hcard_pos
  rw [negPLogP, if_neg (not_le.mpr hinv_pos), one_div, log2, log2, Real.log_inv]
  field_simp [hcard_pos.ne', hlog2_pos.ne']

set_option maxHeartbeats 4800000 in
/-- Step 3 & 4: For all sufficiently large `d`, there exists `h^(d) ∈ Γ*_4` with
`P(h^(d)) ≤ 8 log₂ d + 28`, `V(h^(d)) ≥ (1/2) d log₂ d - C_V d`, and
`H(h^(d)) ≤ C_H * d^d * d * log₂ d`. -/
lemma exists_packed_shell_vector :
    ∃ (C_V C_H : ℝ) (d₀ : ℕ), 0 < C_V ∧ 0 < C_H ∧ 16 ≤ d₀ ∧
      ∀ d ≥ d₀, ∃ h : Finset (Fin 4) → ℝ, IsEntropicVector 4 h ∧
        P4 h ≤ 8 * log2 (d : ℝ) + 28 ∧
        (1 / 2 : ℝ) * (d : ℝ) * log2 (d : ℝ) - C_V * (d : ℝ) ≤ V4 h ∧
        H4 h ≤ C_H * ((d : ℝ) ^ d) * (d : ℝ) * log2 (d : ℝ) := by
  classical
  obtain ⟨⟨C_n, hCn_pos, d₁, hn_asymp⟩, hAnn_ev, _, hPlus_ev, _⟩ := lemma_lattice_ball_asymptotics
  -- Extract d₂ such that for all d ≥ d₂, annulus ≥ 1/4 and n(R_+)/n(R) ≤ 16.
  have hAnn_14 : ∀ᶠ d : ℕ in atTop,
      (1 / 4 : ℝ) * (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) ≤
        (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) -
          (latticeBallCard d (Real.sqrt ((d : ℝ) ^ 4 - (d : ℝ) ^ 3)) : ℝ) := by
    have hgap : 0 < (1 - Real.exp (-(1 / 2 : ℝ))) - 1 / 4 := by
      linarith [lemma_lattice_ball_asymptotics.2.2.1]
    filter_upwards [hAnn_ev _ hgap, eventually_ge_atTop 4] with d hd hd4
    have hnpos : (0 : ℝ) < (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) := by
      have hR_ge : Real.sqrt d / 2 ≤ (d : ℝ) ^ 2 := by
        have hdR : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
        have : Real.sqrt d ≤ (d : ℝ) := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
        nlinarith
      have hsand := (lemma_lattice_ball_sandwich d (by omega) hR_ge).1
      have hden : 0 < (d : ℝ) ^ 2 - Real.sqrt d / 2 := by
        have hdR : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
        have : Real.sqrt d ≤ (d : ℝ) := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
        nlinarith
      exact lt_of_lt_of_le (ballVol_pos hden) hsand
    have h1 : (1 / 4 : ℝ) ≤
        ((latticeBallCard d ((d : ℝ) ^ 2) : ℝ) -
          (latticeBallCard d (Real.sqrt ((d : ℝ) ^ 4 - (d : ℝ) ^ 3)) : ℝ)) /
          (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) := by linarith
    exact (le_div_iff₀ hnpos).mp h1
  have hPlus_16 : ∀ᶠ d : ℕ in atTop,
      (latticeBallCard d (Real.sqrt ((d : ℝ) ^ 4 + 5 * (d : ℝ) ^ 3)) : ℝ) ≤
        16 * (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) := by
    have hgap : 0 < 16 - Real.exp (5 / 2 : ℝ) := by
      linarith [lemma_lattice_ball_asymptotics.2.2.2.2]
    filter_upwards [hPlus_ev _ hgap, eventually_ge_atTop 4] with d hd hd4
    have hnpos : (0 : ℝ) < (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) := by
      have hR_ge : Real.sqrt d / 2 ≤ (d : ℝ) ^ 2 := by
        have hdR : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
        have : Real.sqrt d ≤ (d : ℝ) := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
        nlinarith
      have hsand := (lemma_lattice_ball_sandwich d (by omega) hR_ge).1
      have hden : 0 < (d : ℝ) ^ 2 - Real.sqrt d / 2 := by
        have hdR : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd4
        have : Real.sqrt d ≤ (d : ℝ) := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
        nlinarith
      exact lt_of_lt_of_le (ballVol_pos hden) hsand
    have h1 : (latticeBallCard d (Real.sqrt ((d : ℝ) ^ 4 + 5 * (d : ℝ) ^ 3)) : ℝ) /
        (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) ≤ 16 := by linarith
    exact (div_le_iff₀ hnpos).mp h1
  obtain ⟨d₂, hd₂⟩ := Filter.eventually_atTop.mp (hAnn_14.and hPlus_16)
  let d₀ : ℕ := max (max d₁ d₂) 32
  refine ⟨C_n + 40, C_n + 20, d₀, by positivity, by positivity, by omega, ?_⟩
  intro d hd
  have hd16 : 16 ≤ d := by omega
  have hdR : (32 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 32 ≤ d by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogd_ge : 5 ≤ log2 (d : ℝ) := by
    have : (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
    unfold log2
    rw [le_div_iff₀ hlog2_pos]
    calc 5 * Real.log 2 = Real.log ((2 : ℝ) ^ (5 : ℕ)) := by rw [Real.log_pow]; norm_num
      _ = Real.log 32 := by rw [this]
      _ ≤ Real.log (d : ℝ) := Real.log_le_log (by norm_num) hdR
  have hlogd_le_d : log2 (d : ℝ) ≤ (d : ℝ) := by
    unfold log2
    rw [div_le_iff₀ hlog2_pos]
    have hpow : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.lt_two_pow_self.le
    calc Real.log (d : ℝ) ≤ Real.log ((2 : ℝ) ^ d) := Real.log_le_log (by linarith) hpow
      _ = (d : ℝ) * Real.log 2 := by rw [Real.log_pow]
  obtain ⟨hAnn, hPlus⟩ := hd₂ d (by omega)
  have hn_bound := hn_asymp d (by omega)
  -- Step 1: Greedy center packing
  obtain ⟨Z, hZ_box, hZ_sep, hK_lb, hK_ub⟩ := exists_greedy_center_packing d hd16
  set K := Z.card
  have hK_ge2 : 2 ≤ K := by
    have h1 : (2 : ℝ) ^ d ≤ (K : ℝ) :=
      le_trans (pow_le_pow_left₀ (by norm_num) (by linarith : (2 : ℝ) ≤ (d : ℝ) / 8) d) hK_lb
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
      have : 2 ≤ 2 ^ d := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
      exact_mod_cast this
    exact_mod_cast (h2.trans h1)
  -- Step 2: Annulus norm-bin and inner-product truncation
  obtain ⟨M₀, S, hS_bin, hS_norm, hS_flip, _, hS_card, hSz_card⟩ :=
    exists_annulus_bin_and_truncation d hd16 hAnn
  let Sz (z : Fin d → ℤ) : Finset (Fin d → ℤ) :=
    S.filter fun u => |∑ i : Fin d, (u i : ℝ) * (z i : ℝ)| ≤ 2 * (d : ℝ) ^ 3
  -- Notice S is nonempty (since n(R) > 0)
  have hnR_pos : (0 : ℝ) < (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) := by
    have h0mem : (0 : Fin d → ℤ) ∈ latticeBall d ((d : ℝ) ^ 2) := by
      rw [mem_latticeBall_iff (by positivity)]; simp [intNormSq]
    exact_mod_cast Finset.card_pos.mpr ⟨0, h0mem⟩
  have hS_pos : 0 < S.card := by
    have : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le (by positivity) hS_card
    exact_mod_cast this
  -- Step 3: Build Ω = {(z, u) : z ∈ Z, u ∈ Sz z}
  let Ω : Finset ((Fin d → ℤ) × (Fin d → ℤ)) := Z.sigma Sz |>.map ⟨fun p => (p.1, p.2), fun a b h => by
    cases a; cases b; simp only [Prod.mk.injEq] at h; exact Sigma.ext h.1 (heq_of_eq h.2)⟩
  have hmem_Ω : ∀ z u, (z, u) ∈ Ω ↔ z ∈ Z ∧ u ∈ Sz z := by
    intro z u
    simp only [Ω, Finset.mem_map, Finset.mem_sigma, Function.Embedding.coeFn_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨z', u'⟩, h1, rfl, rfl⟩; exact h1
    · intro h; exact ⟨⟨z, u⟩, h, rfl⟩
  have hΩ_card : Ω.card = ∑ z ∈ Z, (Sz z).card := by
    simp [Ω, Finset.card_sigma]
  have hΩ_pos : 0 < Ω.card := by
    rw [hΩ_card]
    have hne : Z.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨z₀, hz₀⟩ := hne
    have hSz0 : 0 < (Sz z₀).card := by
      have := hSz_card z₀ (hZ_box z₀ hz₀)
      have : (0 : ℝ) < ((Sz z₀).card : ℝ) := by
        have hSposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_pos
        linarith
      exact_mod_cast this
    exact lt_of_lt_of_le hSz0 (Finset.single_le_sum (f := fun z => (Sz z).card) (fun _ _ => Nat.zero_le _) hz₀)
  -- Every (z, u) ∈ Ω has z ± u ∈ latticeBall d R_+
  let Rp : ℝ := Real.sqrt ((d : ℝ) ^ 4 + 5 * (d : ℝ) ^ 3)
  have hpm_mem : ∀ z u, (z, u) ∈ Ω →
      z + u ∈ latticeBall d Rp ∧ z - u ∈ latticeBall d Rp := by
    intro z u hzu
    obtain ⟨hzZ, huSz⟩ := (hmem_Ω z u).mp hzu
    obtain ⟨huS, hdot⟩ := Finset.mem_filter.mp huSz
    have hz_norm : intNormSq z ≤ (d : ℝ) ^ 3 := by
      unfold intNormSq
      calc ∑ i : Fin d, (z i : ℝ) ^ 2
          ≤ ∑ _i : Fin d, (d : ℝ) ^ 2 := by
            apply Finset.sum_le_sum; intro i _
            have h1 : (1 : ℝ) ≤ (z i : ℝ) := by exact_mod_cast (hZ_box z hzZ i).1
            have h2 : (z i : ℝ) ≤ (d : ℝ) := by exact_mod_cast (hZ_box z hzZ i).2
            nlinarith
        _ = (d : ℝ) ^ 3 := by simp; ring
    have hu_norm := hS_norm u huS
    have hdot_le := abs_le.mp hdot
    have hexp_add : intNormSq (z + u) = intNormSq z + intNormSq u + 2 * ∑ i : Fin d, (u i : ℝ) * (z i : ℝ) := by
      unfold intNormSq
      have : ∀ i : Fin d, ((z + u) i : ℝ) ^ 2 = (z i : ℝ) ^ 2 + (u i : ℝ) ^ 2 + 2 * ((u i : ℝ) * (z i : ℝ)) := by
        intro i; simp only [Pi.add_apply, Int.cast_add]; ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hexp_sub : intNormSq (z - u) = intNormSq z + intNormSq u - 2 * ∑ i : Fin d, (u i : ℝ) * (z i : ℝ) := by
      unfold intNormSq
      have : ∀ i : Fin d, ((z - u) i : ℝ) ^ 2 = (z i : ℝ) ^ 2 + (u i : ℝ) ^ 2 - 2 * ((u i : ℝ) * (z i : ℝ)) := by
        intro i; simp only [Pi.sub_apply, Int.cast_sub]; ring
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [mem_latticeBall_iff (Real.sqrt_nonneg _), mem_latticeBall_iff (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
    constructor <;> linarith
  -- Define finite types α = β = latticeBall d Rp, γ = Z, and uniform law μ on Ω pushed to (z+u, z-u, z)
  let α := { x : Fin d → ℤ // x ∈ latticeBall d Rp }
  let γ := { z : Fin d → ℤ // z ∈ Z }
  letI : Nonempty { p : (Fin d → ℤ) × (Fin d → ℤ) // p ∈ Ω } :=
    ⟨⟨(Finset.card_pos.mp hΩ_pos).choose, (Finset.card_pos.mp hΩ_pos).choose_spec⟩⟩
  let toTriple (p : { p : (Fin d → ℤ) × (Fin d → ℤ) // p ∈ Ω }) : α × α × γ :=
    (⟨p.1.1 + p.1.2, (hpm_mem p.1.1 p.1.2 p.2).1⟩,
     ⟨p.1.1 - p.1.2, (hpm_mem p.1.1 p.1.2 p.2).2⟩,
     ⟨p.1.1, ((hmem_Ω p.1.1 p.1.2).mp p.2).1⟩)
  have htoTriple_inj : Function.Injective toTriple := by
    rintro ⟨⟨z₁, u₁⟩, h1⟩ ⟨⟨z₂, u₂⟩, h2⟩ heq
    have hz : z₁ = z₂ := congrArg (fun t : α × α × γ => t.2.2.1) heq
    have hadd : z₁ + u₁ = z₂ + u₂ := congrArg (fun t : α × α × γ => t.1.1) heq
    subst hz
    have hu : u₁ = u₂ := add_left_cancel hadd
    subst hu; rfl
  let μ : ProbDist (α × α × γ) := (ProbDist.uniform (α := { p // p ∈ Ω })).map toTriple
  -- Support characterization of μ
  have hsupp_μ : ∀ (x y : α) (z : γ),
      (x, y, z) ∈ probSupp μ ↔ ∃ u, (z.1, u) ∈ Ω ∧ x.1 = z.1 + u ∧ y.1 = z.1 - u := by
    intro x y z
    rw [probSupp_map_iff]
    constructor
    · rintro ⟨⟨⟨z', u'⟩, hmem⟩, _, heq⟩
      have h1 : z' + u' = x.1 := congrArg (fun t : α × α × γ => t.1.1) heq
      have h2 : z' - u' = y.1 := congrArg (fun t : α × α × γ => t.2.1.1) heq
      have h3 : z' = z.1 := congrArg (fun t : α × α × γ => t.2.2.1) heq
      subst h3; exact ⟨u', hmem, h1.symm, h2.symm⟩
    · rintro ⟨u, hmem, hx, hy⟩
      refine ⟨⟨(z.1, u), hmem⟩, ?_, ?_⟩
      · rw [mem_probSupp_iff]
        have hcard_pos : (0 : ℝ) < (Fintype.card { p // p ∈ Ω } : ℝ) := by
          rw [Fintype.card_coe]; exact_mod_cast hΩ_pos
        dsimp [ProbDist.uniform]; exact div_pos one_pos hcard_pos
      · exact Prod.ext (Subtype.ext hx.symm) (Prod.ext (Subtype.ext hy.symm) rfl)
  -- Triangle property (via parallelogram identity!)
  have htri : ∀ (x y : α) (z' : γ),
      (x, y) ∈ probSupp (μ.map (fun t => (t.1, t.2.1))) →
      (x, z') ∈ probSupp (μ.map (fun t => (t.1, t.2.2))) →
      (y, z') ∈ probSupp (μ.map (fun t => (t.2.1, t.2.2))) →
      (x, y, z') ∈ probSupp μ := by
    intro x y z' hxy hxz' hyz'
    obtain ⟨⟨x₁, y₁, z⟩, h1, hpair1⟩ := (probSupp_map_iff μ _ _).mp hxy
    obtain ⟨hx1e, hy1e⟩ := Prod.mk.inj hpair1
    obtain ⟨⟨x₂, y₂, z₂⟩, h2, hpair2⟩ := (probSupp_map_iff μ _ _).mp hxz'
    obtain ⟨hx2e, hz2e⟩ := Prod.mk.inj hpair2
    obtain ⟨⟨x₃, y₃, z₃⟩, h3, hpair3⟩ := (probSupp_map_iff μ _ _).mp hyz'
    obtain ⟨hy3e, hz3e⟩ := Prod.mk.inj hpair3
    dsimp only at hx1e hy1e hx2e hz2e hy3e hz3e
    rw [hx1e, hy1e] at h1
    rw [hx2e, hz2e] at h2
    rw [hy3e, hz3e] at h3
    obtain ⟨u, huΩ, hx1, hy1⟩ := (hsupp_μ x y z).mp h1
    obtain ⟨u₂, hu₂Ω, hx2, _⟩ := (hsupp_μ x y₂ z').mp h2
    obtain ⟨u₃, hu₃Ω, _, hy3⟩ := (hsupp_μ x₃ y z').mp h3
    have hu_bin := hS_bin u (Finset.mem_filter.mp ((hmem_Ω z.1 u).mp huΩ).2).1
    have hu₂_bin := hS_bin u₂ (Finset.mem_filter.mp ((hmem_Ω z'.1 u₂).mp hu₂Ω).2).1
    have hu₃_bin := hS_bin u₃ (Finset.mem_filter.mp ((hmem_Ω z'.1 u₃).mp hu₃Ω).2).1
    -- Parallelogram: ‖z - z'‖^2 = (1/2)(‖x - z'‖^2 + ‖y - z'‖^2) - ‖u‖^2 < (M₀ + d) - M₀ = d
    have hpara : intNormSq (z.1 - z'.1) =
        (1 / 2 : ℝ) * (intNormSq u₂ + intNormSq u₃) - intNormSq u := by
      have heq2 : u₂ = (z.1 - z'.1) + u := by
        funext i; have := congrFun (hx1.symm.trans hx2) i; simp only [Pi.add_apply] at this; simp; omega
      have heq3 : -u₃ = (z.1 - z'.1) - u := by
        funext i; have := congrFun (hy1.symm.trans hy3) i; simp only [Pi.sub_apply] at this; simp; omega
      have hnu3 : intNormSq (-u₃) = intNormSq u₃ := by
        unfold intNormSq; refine Finset.sum_congr rfl fun i _ => by simp
      rw [← hnu3, heq2, heq3]
      unfold intNormSq
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, Pi.sub_apply, Int.cast_add, Int.cast_sub]; ring
    have hlt_d : intNormSq (z.1 - z'.1) < (d : ℝ) := by linarith
    have hzz2 : z.1 = z'.1 := by
      by_contra hne
      have := hZ_sep z.1 z.2 z'.1 z'.2 hne
      linarith
    have hz_eq : z = z' := Subtype.ext hzz2
    rwa [← hz_eq]
  -- Pairwise determination: each pair determines the third on supp(μ)
  have hdet_of_inj : ∀ {β' : Type} [Fintype β'] (proj : α × α × γ → β'),
      (∀ t₁ ∈ probSupp μ, ∀ t₂ ∈ probSupp μ, proj t₁ = proj t₂ → t₁ = t₂) →
      shannonEntropy (μ.map proj) = shannonEntropy μ := by
    intro β' _ proj hinj
    -- μ.map proj = uniform.map (proj ∘ toTriple), and proj ∘ toTriple is injective!
    have hcomp : μ.map proj = (ProbDist.uniform (α := { p // p ∈ Ω })).map (proj ∘ toTriple) := by
      simp only [μ, ProbDist.map, ProbDist.mk.injEq]
      funext b
      simp only [Function.comp_apply]
      have hite : ∀ t : α × α × γ,
          (if proj t = b then ∑ p : {p // p ∈ Ω}, if toTriple p = t then (ProbDist.uniform (α := {p // p ∈ Ω})).pmf p else 0 else 0) =
          ∑ p : {p // p ∈ Ω}, if proj t = b ∧ toTriple p = t then (ProbDist.uniform (α := {p // p ∈ Ω})).pmf p else 0 := by
        intro t; by_cases h : proj t = b <;> simp [h]
      trans (∑ t : α × α × γ, ∑ p : {p // p ∈ Ω}, if proj t = b ∧ toTriple p = t then (ProbDist.uniform (α := {p // p ∈ Ω})).pmf p else 0)
      · refine Finset.sum_congr rfl fun t _ => by convert hite t
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single (toTriple p)]
      · simp
      · intro t _ hne; by_cases h : proj t = b
        · simp [h, Ne.symm hne]
        · simp [h]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hcard_pos : (0 : ℝ) < (Fintype.card { p // p ∈ Ω } : ℝ) := by
      rw [Fintype.card_coe]; exact_mod_cast hΩ_pos
    have hcomp_inj : Function.Injective (proj ∘ toTriple) := by
      intro p₁ p₂ heq
      have h1 : toTriple p₁ ∈ probSupp μ := (probSupp_map_iff _ _ _).mpr
        ⟨p₁, (mem_probSupp_iff _ _).mpr (by dsimp [ProbDist.uniform]; exact div_pos one_pos hcard_pos), rfl⟩
      have h2 : toTriple p₂ ∈ probSupp μ := (probSupp_map_iff _ _ _).mpr
        ⟨p₂, (mem_probSupp_iff _ _).mpr (by dsimp [ProbDist.uniform]; exact div_pos one_pos hcard_pos), rfl⟩
      exact htoTriple_inj (hinj _ h1 _ h2 heq)
    rw [hcomp, shannonEntropy_map_eq_obs, shannonEntropy_map_eq_obs]
    exact EntropyMaskLaws.obs_same _ (proj ∘ toTriple) toTriple (fun _ _ => by
      rw [hcomp_inj.eq_iff, htoTriple_inj.eq_iff])
  have hdetZ : shannonEntropy (μ.map (fun t => (t.1, t.2.1))) = shannonEntropy μ := by
    apply hdet_of_inj; intro ⟨x₁, y₁, z₁⟩ h1 ⟨x₂, y₂, z₂⟩ h2 heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨u₁, _, hx1, hy1⟩ := (hsupp_μ x₁ y₁ z₁).mp h1
    obtain ⟨u₂, _, hx2, hy2⟩ := (hsupp_μ x₁ y₁ z₂).mp h2
    have hz : z₁ = z₂ := Subtype.ext (funext fun i => by
      have h1' := congrFun (hx1.symm.trans hx2) i
      have h2' := congrFun (hy1.symm.trans hy2) i
      simp only [Pi.add_apply, Pi.sub_apply] at h1' h2'; omega)
    rw [hz]
  have hdetY : shannonEntropy (μ.map (fun t => (t.1, t.2.2))) = shannonEntropy μ := by
    apply hdet_of_inj; intro ⟨x₁, y₁, z₁⟩ h1 ⟨x₂, y₂, z₂⟩ h2 heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨u₁, _, hx1, hy1⟩ := (hsupp_μ x₁ y₁ z₁).mp h1
    obtain ⟨u₂, _, hx2, hy2⟩ := (hsupp_μ x₁ y₂ z₁).mp h2
    have hu : u₁ = u₂ := add_left_cancel (hx1.symm.trans hx2)
    subst hu
    have hy : y₁ = y₂ := Subtype.ext (hy1.trans hy2.symm)
    rw [hy]
  have hdetX : shannonEntropy (μ.map (fun t => (t.2.1, t.2.2))) = shannonEntropy μ := by
    apply hdet_of_inj; intro ⟨x₁, y₁, z₁⟩ h1 ⟨x₂, y₂, z₂⟩ h2 heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    obtain ⟨u₁, _, hx1, hy1⟩ := (hsupp_μ x₁ y₁ z₁).mp h1
    obtain ⟨u₂, _, hx2, hy2⟩ := (hsupp_μ x₂ y₁ z₁).mp h2
    have hu : u₁ = u₂ := sub_right_inj.mp (hy1.symm.trans hy2)
    subst hu
    have hx : x₁ = x₂ := Subtype.ext (hx1.trans hx2.symm)
    rw [hx]
  -- Endpoint symmetry: H(X) = H(Y) via involution (z, u) ↦ (z, -u) on Ω
  have hneg_Sz : ∀ z u, u ∈ Sz z → -u ∈ Sz z := by
    intro z u hu
    obtain ⟨huS, hdot⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · -- Flip all coordinates one by one, or note intNormSq (-u) = intNormSq u
      have hflip_all : ∀ (k : ℕ) (hk : k ≤ d) (v : Fin d → ℤ), v ∈ S →
          (fun i : Fin d => if i.val < k then -v i else v i) ∈ S := by
        intro k
        induction k with
        | zero => intro _ v hv; simpa using hv
        | succ k ih =>
          intro hk v hv
          have hv1 := ih (by omega) v hv
          have hv2 := hS_flip _ hv1 ⟨k, by omega⟩
          convert hv2 using 1
          funext i
          by_cases hi : i.val = k
          · have hfin : i = ⟨k, by omega⟩ := Fin.ext hi
            rw [hfin]; simp [Function.update]
          · have hne : i ≠ ⟨k, by omega⟩ := fun h => hi (congrArg Fin.val h)
            simp only [Function.update_of_ne hne]
            have hiff : (i.val < k + 1) ↔ (i.val < k) := by omega
            simp only [hiff]
      have := hflip_all d le_rfl u huS
      convert this using 1
      funext i; simp [i.isLt]
    · have : ∑ i : Fin d, ((-u) i : ℝ) * (z i : ℝ) = -(∑ i : Fin d, (u i : ℝ) * (z i : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by simp
      rw [this, abs_neg]; exact hdot
  have hsym : shannonEntropy (μ.map (fun t => t.1)) = shannonEntropy (μ.map (fun t => t.2.1)) := by
    have hpmf_eq : (μ.map (fun t => t.1)) = (μ.map (fun t => t.2.1)) := by
      simp only [μ, ProbDist.map, ProbDist.uniform, ProbDist.mk.injEq]
      funext x
      -- Both are (card {p ∈ Ω | z + u = x}) / Ω.card vs (card {p ∈ Ω | z - u = x}) / Ω.card
      have h1 : ∀ (proj : α × α × γ → α),
          (∑ t : α × α × γ, if proj t = x then
              ∑ p : {p // p ∈ Ω}, if toTriple p = t then (Fintype.card {p // p ∈ Ω} : ℝ)⁻¹ else 0
            else 0) =
          ∑ p : {p // p ∈ Ω}, if proj (toTriple p) = x then (Fintype.card {p // p ∈ Ω} : ℝ)⁻¹ else 0 := by
        intro proj
        have : ∀ t : α × α × γ,
            (if proj t = x then
              ∑ p : {p // p ∈ Ω}, if toTriple p = t then (Fintype.card {p // p ∈ Ω} : ℝ)⁻¹ else 0
            else 0) =
            ∑ p : {p // p ∈ Ω}, if proj t = x ∧ toTriple p = t then (Fintype.card {p // p ∈ Ω} : ℝ)⁻¹ else 0 := by
          intro t; by_cases h : proj t = x <;> simp [h]
        simp_rw [this]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single (toTriple p)]
        · simp
        · intro t _ hne; by_cases h : proj t = x
          · simp [h, Ne.symm hne]
          · simp [h]
        · simp
      simp only [one_div]
      rw [h1 (fun t => t.1), h1 (fun t => t.2.1)]
      apply Finset.sum_nbij (fun p : {p // p ∈ Ω} =>
        ⟨(p.1.1, -p.1.2), (hmem_Ω _ _).mpr ⟨((hmem_Ω _ _).mp p.2).1, hneg_Sz _ _ ((hmem_Ω _ _).mp p.2).2⟩⟩)
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ _ p₂ _ heq
        have hval := congrArg Subtype.val heq
        dsimp only at hval
        obtain ⟨h1, h2⟩ := Prod.mk.inj hval
        exact Subtype.ext (Prod.ext h1 (neg_inj.mp h2))
      · intro p _
        refine ⟨⟨(p.1.1, -p.1.2), (hmem_Ω _ _).mpr ⟨((hmem_Ω _ _).mp p.2).1, hneg_Sz _ _ ((hmem_Ω _ _).mp p.2).2⟩⟩,
          Finset.mem_univ _, by ext <;> simp⟩
      · intro p _
        have hiff : (toTriple p).1 = x ↔ (toTriple ⟨(p.1.1, -p.1.2),
            (hmem_Ω _ _).mpr ⟨((hmem_Ω _ _).mp p.2).1, hneg_Sz _ _ ((hmem_Ω _ _).mp p.2).2⟩⟩).2.1 = x := by
          simp only [toTriple, Subtype.ext_iff, sub_neg_eq_add]
        simp only [hiff]
    rw [hpmf_eq]
  -- Apply Proposition 1 with s = K and q = least power of 2 ≥ 3K
  let m : ℕ := Nat.clog 2 (3 * K)
  let q : ℕ := 2 ^ m
  have hm1 : 1 ≤ m := by
    have : 1 < 3 * K := by omega
    exact Nat.clog_pos (by decide) this
  have hq_ge : 3 * K ≤ q := Nat.le_pow_clog (by decide) (3 * K)
  have hq_le : q < 6 * K := by
    have h1 : 2 ^ (m - 1) < 3 * K := by
      by_contra hge; push Not at hge
      have := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hge
      omega
    have h2 : q = 2 * 2 ^ (m - 1) := by
      dsimp [q]; rw [← pow_succ', Nat.sub_add_cancel hm1]
    omega
  have hq_pp : IsPrimePow q := by
    rw [isPrimePow_nat_iff]; exact ⟨2, m, Nat.prime_two, hm1, rfl⟩
  have hsuppZ_le : (probSupp (μ.map (fun t => t.2.2))).card ≤ K := by
    calc (probSupp (μ.map (fun t => t.2.2))).card
        ≤ Fintype.card γ := Finset.card_le_univ _
      _ = K := Fintype.card_coe Z
  obtain ⟨h, hh_ent, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hP_eq, _, hV_eq, hH_eq, _⟩ :=
    prop_asymmetric_vandermonde_lift μ htri hdetZ hdetY hdetX hsym K hK_ge2
      (fun _ _ => (Finset.card_le_univ _).trans_eq (Fintype.card_coe Z))
      (fun _ _ => (Finset.card_le_univ _).trans_eq (Fintype.card_coe Z))
      q hq_pp (by linarith [hsuppZ_le, hq_ge])
  -- Entropy bounds: r, a, e, p, Q, T
  set r := shannonEntropy (μ.map (fun t => t.1))
  set a := shannonEntropy (μ.map (fun t => t.2.2))
  set e := shannonEntropy μ
  set p := r + a - e
  -- r ≤ log2 n(Rp) ≤ log2 n(R) + 4
  have hr_le : r ≤ log2 (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) + 4 := by
    have hne_α : Nonempty α := ⟨⟨0, by rw [mem_latticeBall_iff (Real.sqrt_nonneg _)]; simp [intNormSq]⟩⟩
    have h1 : r ≤ log2 (Fintype.card α : ℝ) := shannonEntropy_le_log2_card _
    have h2 : Fintype.card α = latticeBallCard d Rp := Fintype.card_coe _
    rw [h2] at h1
    have h3 : log2 (latticeBallCard d Rp : ℝ) ≤ log2 (16 * (latticeBallCard d ((d : ℝ) ^ 2) : ℝ)) := by
      unfold log2
      exact div_le_div_of_nonneg_right
        (Real.log_le_log (by exact_mod_cast (show 0 < latticeBallCard d Rp from h2 ▸ Fintype.card_pos)) hPlus)
        hlog2_pos.le
    have h4 : log2 (16 * (latticeBallCard d ((d : ℝ) ^ 2) : ℝ)) =
        log2 (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) + 4 := by
      unfold log2
      rw [Real.log_mul (by norm_num) hnR_pos.ne', show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
        Real.log_pow]
      field_simp [hlog2_pos.ne']; ring
    linarith
  -- a ≤ log2 K and a ≥ log2 K - log2(4/3)
  have ha_le : a ≤ log2 (K : ℝ) := by
    have hne_γ : Nonempty γ := ⟨⟨(Finset.card_pos.mp (by omega : 0 < Z.card)).choose,
      (Finset.card_pos.mp (by omega : 0 < Z.card)).choose_spec⟩⟩
    have h1 := shannonEntropy_le_log2_card (μ.map (fun t => t.2.2))
    rwa [Fintype.card_coe] at h1
  have ha_ge : log2 (K : ℝ) - log2 (4 / 3 : ℝ) ≤ a := by
    -- Every z ∈ γ has pmf ≤ 4 / (3 K), so -log2 (pmf z) ≥ log2 K - log2(4/3).
    have hΩ_lb : (3 / 4 : ℝ) * (K : ℝ) * (S.card : ℝ) ≤ (Ω.card : ℝ) := by
      rw [hΩ_card, Nat.cast_sum]
      calc (3 / 4 : ℝ) * (K : ℝ) * (S.card : ℝ)
          = ∑ _z ∈ Z, (3 / 4 : ℝ) * (S.card : ℝ) := by simp [K]; ring
        _ ≤ ∑ z ∈ Z, ((Sz z).card : ℝ) := Finset.sum_le_sum fun z hz => hSz_card z (hZ_box z hz)
    have hpmf_le : ∀ z : γ, (μ.map (fun t => t.2.2)).pmf z ≤ 4 / (3 * (K : ℝ)) := by
      intro z
      -- Compute (μ.map snd.snd).pmf z = (Sz z).card / Ω.card ≤ S.card / ((3/4) K S.card) = 4 / (3 K)
      have hval : (μ.map (fun t => t.2.2)).pmf z = ((Sz z.1).card : ℝ) / (Ω.card : ℝ) := by
        simp only [μ, ProbDist.map, ProbDist.uniform, one_div]
        have hcollapse : ∀ z' : γ,
            (∑ t : α × α × γ, if t.2.2 = z' then
              ∑ p : {p // p ∈ Ω}, if toTriple p = t then (Fintype.card {p // p ∈ Ω} : ℝ)⁻¹ else 0 else 0) =
            ∑ p : {p // p ∈ Ω}, if (toTriple p).2.2 = z' then (Fintype.card {p // p ∈ Ω} : ℝ)⁻¹ else 0 := by
          intro z'
          have : ∀ t : α × α × γ,
              (if t.2.2 = z' then
                ∑ p : {p // p ∈ Ω}, if toTriple p = t then (Fintype.card {p // p ∈ Ω} : ℝ)⁻¹ else 0 else 0) =
              ∑ p : {p // p ∈ Ω}, if t.2.2 = z' ∧ toTriple p = t then (Fintype.card {p // p ∈ Ω} : ℝ)⁻¹ else 0 := by
            intro t; by_cases h : t.2.2 = z' <;> simp [h]
          simp_rw [this]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_eq_single (toTriple p)]
          · simp
          · intro t _ hne; by_cases h : t.2.2 = z'
            · simp [h, Ne.symm hne]
            · simp [h]
          · simp
        rw [hcollapse z, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Fintype.card_coe]
        have hfib_card : (Finset.univ.filter fun p : {p // p ∈ Ω} => (toTriple p).2.2 = z).card = (Sz z.1).card := by
          apply Finset.card_nbij (fun p => p.1.2)
          · intro p hp
            have hz_eq : p.1.1 = z.1 := congrArg Subtype.val (Finset.mem_filter.mp hp).2
            rw [← hz_eq]; exact ((hmem_Ω _ _).mp p.2).2
          · intro p₁ hp₁ p₂ hp₂ hu
            have hz1 : p₁.1.1 = z.1 := congrArg Subtype.val (Finset.mem_filter.mp hp₁).2
            have hz2 : p₂.1.1 = z.1 := congrArg Subtype.val (Finset.mem_filter.mp hp₂).2
            exact Subtype.ext (Prod.ext (hz1.trans hz2.symm) hu)
          · intro u hu
            refine ⟨⟨(z.1, u), (hmem_Ω _ _).mpr ⟨z.2, hu⟩⟩, ?_, rfl⟩
            simp [toTriple]
        rw [hfib_card, div_eq_mul_inv]
      rw [hval]
      have hSz_le : ((Sz z.1).card : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ S)
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      have hSposR : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_pos
      calc ((Sz z.1).card : ℝ) / (Ω.card : ℝ)
          ≤ (S.card : ℝ) / ((3 / 4 : ℝ) * (K : ℝ) * (S.card : ℝ)) :=
            div_le_div₀ (by positivity) hSz_le (by positivity) hΩ_lb
        _ = 4 / (3 * (K : ℝ)) := by field_simp [hSposR.ne', hKpos.ne']
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hlog_eq : -log2 (4 / (3 * (K : ℝ))) = log2 (K : ℝ) - log2 (4 / 3 : ℝ) := by
      unfold log2
      have h1 : 4 / (3 * (K : ℝ)) = (4 / 3 : ℝ) / (K : ℝ) := by ring
      rw [h1, Real.log_div (by norm_num) hKpos.ne']; ring
    rw [← hlog_eq]
    dsimp only [a]; unfold shannonEntropy
    calc -log2 (4 / (3 * (K : ℝ)))
        = ∑ z : γ, (μ.map (fun t => t.2.2)).pmf z * (-log2 (4 / (3 * (K : ℝ)))) := by
          rw [← Finset.sum_mul, (μ.map (fun t => t.2.2)).sum_one, one_mul]
      _ ≤ ∑ z : γ, negPLogP ((μ.map (fun t => t.2.2)).pmf z) := by
          apply Finset.sum_le_sum; intro z _
          by_cases hp : (μ.map (fun t => t.2.2)).pmf z ≤ 0
          · have hp0 : (μ.map (fun t => t.2.2)).pmf z = 0 := le_antisymm hp ((μ.map _).nonneg z)
            simp [hp0, negPLogP]
          · push Not at hp
            rw [negPLogP, if_neg (not_le.mpr hp)]
            have hle : log2 ((μ.map (fun t => t.2.2)).pmf z) ≤ log2 (4 / (3 * (K : ℝ))) :=
              div_le_div_of_nonneg_right (Real.log_le_log hp (hpmf_le z)) hlog2_pos.le
            nlinarith
  -- e = log2 |Ω| ≥ log2 K + log2 n(R) - 2 log2 d - 3
  have he_eq : e = log2 (Ω.card : ℝ) := by
    have h1 : shannonEntropy μ = shannonEntropy (ProbDist.uniform (α := { p // p ∈ Ω })) := by
      have hid := stab_probDist_map_id (ProbDist.uniform (α := { p // p ∈ Ω }))
      calc shannonEntropy μ
          = shannonEntropy ((ProbDist.uniform (α := { p // p ∈ Ω })).map toTriple) := rfl
        _ = shannonEntropy ((ProbDist.uniform (α := { p // p ∈ Ω })).map id) := by
            rw [shannonEntropy_map_eq_obs, shannonEntropy_map_eq_obs]
            exact EntropyMaskLaws.obs_same _ toTriple id (fun _ _ => htoTriple_inj.eq_iff)
        _ = shannonEntropy (ProbDist.uniform (α := { p // p ∈ Ω })) := by rw [hid]
    rw [show e = shannonEntropy μ from rfl, h1, stab_shannonEntropy_uniform, Fintype.card_coe]
  have he_ge : log2 (K : ℝ) + log2 (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) - 2 * log2 (d : ℝ) - 3 ≤ e := by
    have hΩ_lb1 : (3 / 4 : ℝ) * (K : ℝ) * (S.card : ℝ) ≤ (Ω.card : ℝ) := by
      rw [hΩ_card, Nat.cast_sum]
      calc (3 / 4 : ℝ) * (K : ℝ) * (S.card : ℝ)
          = ∑ _z ∈ Z, (3 / 4 : ℝ) * (S.card : ℝ) := by simp [K]; ring
        _ ≤ ∑ z ∈ Z, ((Sz z).card : ℝ) := Finset.sum_le_sum fun z hz => hSz_card z (hZ_box z hz)
    have hΩ_lb2 : (1 / 8 : ℝ) * (K : ℝ) * (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) / (d : ℝ) ^ 2 ≤ (Ω.card : ℝ) := by
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      have h1 : (3 / 4 : ℝ) * (K : ℝ) * ((latticeBallCard d ((d : ℝ) ^ 2) : ℝ) / (5 * (d : ℝ) ^ 2)) ≤ (Ω.card : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_left hS_card (mul_nonneg (by norm_num) hKpos.le)) hΩ_lb1
      have h2 : (1 / 8 : ℝ) ≤ 3 / 20 := by norm_num
      have h3 : (1 / 8 : ℝ) * (K : ℝ) * (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) / (d : ℝ) ^ 2 ≤
          (3 / 4 : ℝ) * (K : ℝ) * ((latticeBallCard d ((d : ℝ) ^ 2) : ℝ) / (5 * (d : ℝ) ^ 2)) := by
        have : (3 / 4 : ℝ) * (K : ℝ) * ((latticeBallCard d ((d : ℝ) ^ 2) : ℝ) / (5 * (d : ℝ) ^ 2)) =
            (3 / 20 : ℝ) * (K : ℝ) * (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) / (d : ℝ) ^ 2 := by ring
        rw [this]
        exact div_le_div_of_nonneg_right (by nlinarith [mul_pos hKpos hnR_pos]) (by positivity)
      exact h3.trans h1
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    rw [he_eq]
    have hpos_lhs : (0 : ℝ) < (1 / 8 : ℝ) * (K : ℝ) * (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) / (d : ℝ) ^ 2 :=
      div_pos (mul_pos (mul_pos (by norm_num) hKpos) hnR_pos) (pow_pos (by linarith) 2)
    have hlog_le : log2 ((1 / 8 : ℝ) * (K : ℝ) * (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) / (d : ℝ) ^ 2) ≤
        log2 (Ω.card : ℝ) :=
      div_le_div_of_nonneg_right (Real.log_le_log hpos_lhs hΩ_lb2) hlog2_pos.le
    refine (le_of_eq ?_).trans hlog_le
    unfold log2
    have hnum_ne : ((1 / 8 : ℝ) * (K : ℝ) * (latticeBallCard d ((d : ℝ) ^ 2) : ℝ)) ≠ 0 :=
      (mul_pos (mul_pos (by norm_num) hKpos) hnR_pos).ne'
    have hden_ne : ((d : ℝ) ^ 2) ≠ 0 := (pow_pos (by linarith : (0 : ℝ) < (d : ℝ)) 2).ne'
    have h18K_ne : ((1 / 8 : ℝ) * (K : ℝ)) ≠ 0 := (mul_pos (by norm_num) hKpos).ne'
    rw [Real.log_div hnum_ne hden_ne, Real.log_mul h18K_ne hnR_pos.ne',
      Real.log_mul (by norm_num) hKpos.ne', Real.log_pow,
      show (1 / 8 : ℝ) = ((2 : ℝ) ^ (3 : ℕ))⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    field_simp [hlog2_pos.ne']; ring
  -- Combine for p ≤ 2 log2 d + 7 and P4 h ≤ 8 log2 d + 28
  have hp_le : p ≤ 2 * log2 (d : ℝ) + 7 := by dsimp [p]; linarith
  have hP_le : P4 h ≤ 8 * log2 (d : ℝ) + 28 := by rw [hP_eq]; linarith
  -- Lower bound on V4 h
  have hlogK_lb : (d : ℝ) * log2 (d : ℝ) - 3 * (d : ℝ) ≤ log2 (K : ℝ) := by
    have h1 : log2 (((d : ℝ) / 8) ^ d) ≤ log2 (K : ℝ) :=
      div_le_div_of_nonneg_right (Real.log_le_log (pow_pos (div_pos (by linarith) (by norm_num)) d) hK_lb) hlog2_pos.le
    refine (le_of_eq ?_).trans h1
    unfold log2
    rw [Real.log_pow, Real.log_div (by linarith) (by norm_num),
      show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
    field_simp [hlog2_pos.ne']; ring
  have hlog43_le1 : log2 (4 / 3 : ℝ) ≤ 1 := by
    unfold log2; rw [div_le_one hlog2_pos]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hlog1mq_ge : -1 ≤ log2 (1 - 1 / (q : ℝ)) := by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 ≤ q)
    have h12 : (1 / 2 : ℝ) ≤ 1 - 1 / (q : ℝ) := by
      have : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
      linarith
    have h1 := div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) h12) hlog2_pos.le
    have h2 : Real.log (1 / 2 : ℝ) / Real.log 2 = -1 := by
      rw [one_div, Real.log_inv, neg_div, div_self hlog2_pos.ne']
    unfold log2; linarith
  have hV_lb : (1 / 2 : ℝ) * (d : ℝ) * log2 (d : ℝ) - (C_n + 40) * (d : ℝ) ≤ V4 h := by
    rw [hV_eq]
    have hnr_ub : log2 (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) ≤ (3 / 2) * (d : ℝ) * log2 (d : ℝ) + C_n * (d : ℝ) :=
      by linarith [(abs_le.mp hn_bound).2]
    nlinarith
  -- Upper bound on H4 h
  have hH_ub : H4 h ≤ (C_n + 20) * ((d : ℝ) ^ d) * (d : ℝ) * log2 (d : ℝ) := by
    rw [hH_eq]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 ≤ q)
      linarith
    have hT_le_Q : log2 ((q : ℝ) - 1) ≤ log2 (q : ℝ) :=
      div_le_div_of_nonneg_right (Real.log_le_log hqm1_pos (by linarith)) hlog2_pos.le
    have hQ_le : log2 (q : ℝ) ≤ (d : ℝ) * log2 (d : ℝ) + 3 := by
      have hq_le' : (q : ℝ) ≤ 8 * (d : ℝ) ^ d := by
        have h1 : (q : ℝ) < 6 * (K : ℝ) := by exact_mod_cast hq_le
        linarith [hK_ub, show (0 : ℝ) ≤ (d : ℝ) ^ d from pow_nonneg (by linarith) d]
      have h1 : log2 (q : ℝ) ≤ log2 (8 * (d : ℝ) ^ d) :=
        div_le_div_of_nonneg_right (Real.log_le_log hq_pos hq_le') hlog2_pos.le
      refine h1.trans_eq ?_
      unfold log2
      rw [Real.log_mul (by norm_num) (pow_pos (by linarith) d).ne', Real.log_pow,
        show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
      field_simp [hlog2_pos.ne']; ring
    have he_le : e ≤ (d : ℝ) * log2 (d : ℝ) + (3 / 2) * (d : ℝ) * log2 (d : ℝ) + C_n * (d : ℝ) := by
      have hΩ_ub : (Ω.card : ℝ) ≤ (K : ℝ) * (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) := by
        rw [hΩ_card, Nat.cast_sum]
        calc ∑ z ∈ Z, ((Sz z).card : ℝ)
            ≤ ∑ _z ∈ Z, (S.card : ℝ) := Finset.sum_le_sum fun z _ =>
              by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ S)
          _ = (K : ℝ) * (S.card : ℝ) := by simp [K]
          _ ≤ (K : ℝ) * (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) := by
              apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
              have hS_sub : S ⊆ latticeBall d ((d : ℝ) ^ 2) := fun u hu =>
                (mem_latticeBall_iff (by positivity) u).mpr
                  (by rw [show ((d : ℝ) ^ 2) ^ 2 = (d : ℝ) ^ 4 by ring]; exact hS_norm u hu)
              exact_mod_cast Finset.card_le_card hS_sub
      have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      have h1 : log2 (Ω.card : ℝ) ≤ log2 ((K : ℝ) * (latticeBallCard d ((d : ℝ) ^ 2) : ℝ)) :=
        div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hΩ_pos) hΩ_ub) hlog2_pos.le
      have h2 : log2 ((K : ℝ) * (latticeBallCard d ((d : ℝ) ^ 2) : ℝ)) =
          log2 (K : ℝ) + log2 (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) := by
        unfold log2; rw [Real.log_mul hKpos.ne' hnR_pos.ne']; ring
      have hlogK_ub : log2 (K : ℝ) ≤ (d : ℝ) * log2 (d : ℝ) := by
        have := div_le_div_of_nonneg_right (Real.log_le_log hKpos hK_ub) hlog2_pos.le
        unfold log2 at this ⊢; rw [Real.log_pow, mul_div_assoc] at this; exact this
      have hnr_ub : log2 (latticeBallCard d ((d : ℝ) ^ 2) : ℝ) ≤ (3 / 2) * (d : ℝ) * log2 (d : ℝ) + C_n * (d : ℝ) :=
        by linarith [(abs_le.mp hn_bound).2]
      rw [he_eq]; linarith
    have h2K_le : ((2 * K - 1 : ℕ) : ℝ) ≤ 2 * (d : ℝ) ^ d := by
      have : (2 * K - 1 : ℕ) ≤ 2 * K := Nat.sub_le _ _
      have hcast : ((2 * K - 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast this
      linarith
    have hdd_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ d := one_le_pow₀ (by linarith)
    have hQ_nonneg : 0 ≤ log2 (q : ℝ) := div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))) hlog2_pos.le
    have hdlogd_ge : (1 : ℝ) ≤ (d : ℝ) * log2 (d : ℝ) := by
      have h1 : (1 : ℝ) ≤ log2 (d : ℝ) := by
        unfold log2; rw [one_le_div hlog2_pos]
        exact Real.log_le_log (by norm_num) (by linarith)
      nlinarith
    have h1 : ((2 * K - 1 : ℕ) : ℝ) * log2 (q : ℝ) ≤ (2 * (d : ℝ) ^ d) * ((d : ℝ) * log2 (d : ℝ) + 3) :=
      mul_le_mul h2K_le hQ_le hQ_nonneg (by positivity)
    have h2 : (2 * (d : ℝ) ^ d) * ((d : ℝ) * log2 (d : ℝ) + 3) ≤ 8 * ((d : ℝ) ^ d) * (d : ℝ) * log2 (d : ℝ) := by
      have : 3 ≤ 3 * ((d : ℝ) * log2 (d : ℝ)) := by linarith
      have := mul_le_mul_of_nonneg_left (show (d : ℝ) * log2 (d : ℝ) + 3 ≤ 4 * ((d : ℝ) * log2 (d : ℝ)) by linarith)
        (show (0 : ℝ) ≤ 2 * (d : ℝ) ^ d by linarith)
      linarith
    have h3 : log2 (q : ℝ) ≤ 4 * ((d : ℝ) ^ d) * (d : ℝ) * log2 (d : ℝ) := by
      have : (d : ℝ) * log2 (d : ℝ) + 3 ≤ 4 * ((d : ℝ) * log2 (d : ℝ)) := by linarith
      have := mul_le_mul_of_nonneg_right hdd_ge1 (show (0 : ℝ) ≤ 4 * ((d : ℝ) * log2 (d : ℝ)) by linarith)
      linarith
    have h4 : e ≤ (C_n + 4) * ((d : ℝ) ^ d) * (d : ℝ) * log2 (d : ℝ) := by
      have hlog1 : (1 : ℝ) ≤ log2 (d : ℝ) := by
        unfold log2; rw [one_le_div hlog2_pos]
        exact Real.log_le_log (by norm_num) (by linarith)
      have hCn_d : C_n * (d : ℝ) ≤ C_n * ((d : ℝ) * log2 (d : ℝ)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hCn_pos.le
      have he_le' : e ≤ (C_n + 4) * ((d : ℝ) * log2 (d : ℝ)) := by linarith
      have := mul_le_mul_of_nonneg_right hdd_ge1 (show (0 : ℝ) ≤ (C_n + 4) * ((d : ℝ) * log2 (d : ℝ)) by positivity)
      linarith
    linarith
  exact ⟨h, hh_ent, hP_le, hV_lb, hH_ub⟩

/-- **Theorem 1(b):** Asymptotic lower bound
`F_J(ε) ≥ F(ε) ≥ (1/16 - o(1)) * ε * log₂(1/ε) / log₂(log₂(1/ε))` as `ε ↓ 0`. -/
theorem thm_stability_lower :
    ∀ δ > 0, ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (1 / 16 - δ) * (ε * log2 (1 / ε) / log2 (log2 (1 / ε))) ≤ F_stab ε ∧
      F_stab ε ≤ FJ_stab ε := by
  intro δ hδ
  obtain ⟨C_V, C_H, d₀, hCV, hCH, hd₀16, hvec⟩ := exists_packed_shell_vector
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Helper: as L → ∞, d = ⌊L / log₂ L⌋ satisfies:
  -- 1. d ≥ d₀
  -- 2. H(α h^(d)) + ε < 1 (where α = ε / (8 log₂ d + 28))
  -- 3. ((1/2) d log₂ d - C_V d) / (8 log₂ d + 28) ≥ (1/16 - δ) * (L / log₂ L)
  -- Let's express these as `∀ᶠ L in atTop`!
  have hL_div_logL : Tendsto (fun L : ℝ => L / log2 L) atTop atTop := by
    have h1 : Tendsto (fun L : ℝ => Real.log L / L) atTop (𝓝 0) := by
      simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h2 : Tendsto (fun L : ℝ => L / Real.log L) atTop atTop := by
      have hpos : ∀ᶠ L : ℝ in atTop, 0 < Real.log L / L := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
        exact div_pos (Real.log_pos hL) (by linarith)
      have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h1 hpos)
      exact hinv.congr' (by filter_upwards [eventually_gt_atTop (1 : ℝ)] with L _; simp [inv_div])
    have h3 : Tendsto (fun L : ℝ => (L / Real.log L) * Real.log 2) atTop atTop :=
      h2.atTop_mul_const hlog2_pos
    exact h3.congr' (by filter_upwards [eventually_gt_atTop (1 : ℝ)] with L _; unfold log2; field_simp [hlog2_pos.ne'])
  have hlogL_top : Tendsto (fun L : ℝ => log2 L) atTop atTop :=
    Real.tendsto_log_atTop.atTop_div_const hlog2_pos
  have hloglogL_top : Tendsto (fun L : ℝ => log2 (log2 L)) atTop atTop :=
    hlogL_top.comp hlogL_top
  -- Condition 1: eventually ⌊L / log2 L⌋ ≥ d₀
  have hcond1 : ∀ᶠ L : ℝ in atTop, d₀ ≤ Nat.floor (L / log2 L) := by
    filter_upwards [hL_div_logL.eventually_ge_atTop (d₀ : ℝ)] with L hL
    exact Nat.le_floor hL
  -- Condition 2: eventually H(α h^(d)) + 2^(-L) < 1
  -- Since d ≤ L / log2 L, log2 d ≤ log2 L - log2(log2 L), so
  -- d * log2 d ≤ L - (d * log2(log2 L))? Even simpler:
  -- d^d = 2^(d log2 d) ≤ 2^(L - (L/2) * log2(log2 L) / log2 L) = 2^L * 2^(-(L/2) * log2(log2 L)/log2 L),
  -- wait: (L / log2 L) * log2(log2 L) → ∞ faster than log2(C_H * d * log2 d) = O(log2 L)!
  -- Specifically, since log2(log2 L) → ∞, eventually log2(log2 L) ≥ 8, and d ≥ L / (2 log2 L), so
  -- d * log2 d ≤ (L / log2 L) * (log2 L - log2(log2 L)) = L - L * log2(log2 L) / log2 L ≤ L - 8 * d!
  -- Then 2^(-L) * C_H * d^d * d * log2 d ≤ C_H * d^2 * 2^(-8 d) → 0!
  have hcond2 : ∀ᶠ L : ℝ in atTop,
      let d := Nat.floor (L / log2 L)
      (2 : ℝ) ^ (-L) * (C_H * ((d : ℝ) ^ d) * (d : ℝ) * log2 (d : ℝ)) + (2 : ℝ) ^ (-L) < 1 := by
    -- Eventually L ≥ 16, log2 L ≥ 4, log2(log2 L) ≥ 2, and C_H * d^2 * 2^(-d) < 1/2
    have hpow_vanish : Tendsto (fun d : ℕ => C_H * ((d : ℝ) ^ 2) / (2 : ℝ) ^ d) atTop (𝓝 0) := by
      have h1 : Tendsto (fun d : ℕ => ((d : ℝ) ^ 2) / (2 : ℝ) ^ d) atTop (𝓝 0) := by
        simpa using tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)
      simpa [mul_div_assoc] using h1.const_mul C_H
    obtain ⟨d₃, hd₃⟩ := Filter.eventually_atTop.mp
      (hpow_vanish.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    filter_upwards [hL_div_logL.eventually_ge_atTop (max (d₃ : ℝ) 16),
      hloglogL_top.eventually_ge_atTop 2,
      eventually_ge_atTop (16 : ℝ)] with L hL_d hllL hL16
    dsimp only
    set d := Nat.floor (L / log2 L)
    have hd_ge : max d₃ 16 ≤ d := by
      have : ((max d₃ 16 : ℕ) : ℝ) ≤ L / log2 L := by
        push_cast; exact hL_d
      exact Nat.le_floor this
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hlogL_pos : 0 < log2 L := by
      unfold log2; exact div_pos (Real.log_pos (by linarith)) hlog2_pos
    have hd_le : (d : ℝ) ≤ L / log2 L := Nat.floor_le (by positivity)
    have hlogd_le : log2 (d : ℝ) ≤ log2 L - log2 (log2 L) := by
      have h1 : log2 (d : ℝ) ≤ log2 (L / log2 L) :=
        div_le_div_of_nonneg_right (Real.log_le_log hd_pos hd_le) hlog2_pos.le
      refine h1.trans_eq ?_
      have hL0 : L ≠ 0 := by linarith
      have hl0 : Real.log L / Real.log 2 ≠ 0 := hlogL_pos.ne'
      unfold log2; rw [Real.log_div hL0 hl0]; ring
    have hdlogd_le : (d : ℝ) * log2 (d : ℝ) ≤ L - (d : ℝ) := by
      have h1 : (d : ℝ) * log2 (d : ℝ) ≤ (d : ℝ) * (log2 L - log2 (log2 L)) :=
        mul_le_mul_of_nonneg_left hlogd_le hd_pos.le
      have h2 : (d : ℝ) * log2 L ≤ L := (le_div_iff₀ hlogL_pos).mp hd_le
      nlinarith
    have hdd_le : (d : ℝ) ^ d ≤ (2 : ℝ) ^ (L - (d : ℝ)) := by
      have h1 : (d : ℝ) ^ d = (2 : ℝ) ^ ((d : ℝ) * log2 (d : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hd_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1; unfold log2; field_simp [hlog2_pos.ne']
      rw [h1]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hdlogd_le
    have hprod_le : (2 : ℝ) ^ (-L) * ((d : ℝ) ^ d) ≤ ((2 : ℝ) ^ d)⁻¹ := by
      calc (2 : ℝ) ^ (-L) * ((d : ℝ) ^ d)
          ≤ (2 : ℝ) ^ (-L) * (2 : ℝ) ^ (L - (d : ℝ)) := mul_le_mul_of_nonneg_left hdd_le (by positivity)
        _ = (2 : ℝ) ^ (-L + (L - (d : ℝ))) := (Real.rpow_add (by norm_num) _ _).symm
        _ = (2 : ℝ) ^ (-(d : ℝ)) := by ring_nf
        _ = ((2 : ℝ) ^ d)⁻¹ := by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have hlogd_le_d : log2 (d : ℝ) ≤ (d : ℝ) := by
      unfold log2; rw [div_le_iff₀ hlog2_pos]
      have hpow : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast Nat.lt_two_pow_self.le
      calc Real.log (d : ℝ) ≤ Real.log ((2 : ℝ) ^ d) := Real.log_le_log hd_pos hpow
        _ = (d : ℝ) * Real.log 2 := by rw [Real.log_pow]
    have hlogd_nn : 0 ≤ log2 (d : ℝ) := by
      unfold log2; exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))) hlog2_pos.le
    have hterm1 : (2 : ℝ) ^ (-L) * (C_H * ((d : ℝ) ^ d) * (d : ℝ) * log2 (d : ℝ)) < 1 / 2 := by
      calc (2 : ℝ) ^ (-L) * (C_H * ((d : ℝ) ^ d) * (d : ℝ) * log2 (d : ℝ))
          = C_H * ((2 : ℝ) ^ (-L) * ((d : ℝ) ^ d)) * ((d : ℝ) * log2 (d : ℝ)) := by ring
        _ ≤ C_H * ((2 : ℝ) ^ d)⁻¹ * ((d : ℝ) * (d : ℝ)) := by
            have h1 := mul_le_mul_of_nonneg_left hprod_le hCH.le
            have h2 := mul_le_mul_of_nonneg_left hlogd_le_d hd_pos.le
            exact mul_le_mul h1 h2 (mul_nonneg hd_pos.le hlogd_nn) (by positivity)
        _ = C_H * ((d : ℝ) ^ 2) / (2 : ℝ) ^ d := by ring
        _ < 1 / 2 := hd₃ d (by omega)
    have hterm2 : (2 : ℝ) ^ (-L) < 1 / 2 := by
      calc (2 : ℝ) ^ (-L) ≤ (2 : ℝ) ^ (-(16 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ < 1 / 2 := by
            rw [Real.rpow_neg (by norm_num), show (2 : ℝ) ^ (16 : ℝ) = (2 : ℝ) ^ (16 : ℕ) by norm_cast]
            norm_num
    linarith
  -- Condition 3: eventually ((1/2) d log₂ d - C_V d) / (8 log₂ d + 28) ≥ (1/16 - δ) * (L / log₂ L)
  have hcond3 : ∀ᶠ L : ℝ in atTop,
      let d := Nat.floor (L / log2 L)
      (1 / 16 - δ) * (L / log2 L) ≤
        ((1 / 2 : ℝ) * (d : ℝ) * log2 (d : ℝ) - C_V * (d : ℝ)) / (8 * log2 (d : ℝ) + 28) := by
    -- Simplify: we need ((1/2) - C_V / log₂ d) / (8 + 28 / log₂ d) * d ≥ (1/16 - δ) * (L / log₂ L).
    -- Since d / (L / log₂ L) → 1 and log₂ d → ∞, the ratio converges to (1/2) / 8 = 1/16 > 1/16 - δ!
    have hratio : Tendsto (fun L : ℝ =>
        let d := Nat.floor (L / log2 L)
        (((1 / 2 : ℝ) * (d : ℝ) * log2 (d : ℝ) - C_V * (d : ℝ)) / (8 * log2 (d : ℝ) + 28)) /
          (L / log2 L)) atTop (𝓝 (1 / 16 : ℝ)) := by
      have hd_top : Tendsto (fun L : ℝ => (Nat.floor (L / log2 L) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp hL_div_logL)
      have hlogd_top : Tendsto (fun L : ℝ => log2 (Nat.floor (L / log2 L) : ℝ)) atTop atTop :=
        hlogL_top.comp hd_top
      have h1 : Tendsto (fun L : ℝ => (Nat.floor (L / log2 L) : ℝ) / (L / log2 L)) atTop (𝓝 1) := by
        have hsub : Tendsto (fun L : ℝ => 1 / (L / log2 L)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hL_div_logL
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hsub)
          tendsto_const_nhds ?_ ?_
        · filter_upwards [hL_div_logL.eventually_gt_atTop 0] with L hL
          have hfl := Nat.lt_floor_add_one (L / log2 L)
          have hdiv := div_le_div_of_nonneg_right (by linarith : L / log2 L - 1 ≤ (Nat.floor (L / log2 L) : ℝ)) hL.le
          rw [sub_div, div_self hL.ne'] at hdiv
          simpa [one_div] using hdiv
        · filter_upwards [hL_div_logL.eventually_gt_atTop 0] with L hL
          exact (div_le_one hL).mpr (Nat.floor_le hL.le)
      have h2 : Tendsto (fun L : ℝ => (1 / 2 - C_V / log2 (Nat.floor (L / log2 L) : ℝ)) /
          (8 + 28 / log2 (Nat.floor (L / log2 L) : ℝ))) atTop (𝓝 ((1 / 2 - 0) / (8 + 0))) := by
        exact (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hlogd_top)).div
          (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hlogd_top)) (by norm_num)
      have h3 : Tendsto (fun L : ℝ =>
          ((1 / 2 - C_V / log2 (Nat.floor (L / log2 L) : ℝ)) /
            (8 + 28 / log2 (Nat.floor (L / log2 L) : ℝ))) *
          ((Nat.floor (L / log2 L) : ℝ) / (L / log2 L))) atTop (𝓝 (1 / 16 : ℝ)) := by
        have hmul := h2.mul h1
        rw [show ((1 / 2 - 0) / (8 + 0)) * (1 : ℝ) = 1 / 16 by norm_num] at hmul
        exact hmul
      refine h3.congr' ?_
      filter_upwards [hlogd_top.eventually_gt_atTop 0, hL_div_logL.eventually_gt_atTop 0] with L hld hL
      dsimp only
      field_simp [hld.ne', hL.ne', (show 8 * log2 (Nat.floor (L / log2 L) : ℝ) + 28 ≠ 0 by linarith)]
    filter_upwards [hratio.eventually (lt_mem_nhds (by linarith : 1 / 16 - δ < 1 / 16)),
      hL_div_logL.eventually_gt_atTop 0] with L hLrat hLpos
    exact (le_div_iff₀ hLpos).mp hLrat.le
  -- Combine all 3 conditions to get L₀
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.mp (hcond1.and (hcond2.and hcond3))
  let L₁ := max L₀ 4
  refine ⟨(2 : ℝ) ^ (-L₁), by positivity, ?_⟩
  intro ε hε0 hεle
  have hε1 : ε ≤ 1 := hεle.trans (by
    calc (2 : ℝ) ^ (-L₁) ≤ (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [le_max_right L₀ 4])
      _ = 1 := Real.rpow_zero _)
  refine ⟨?_, F_stab_le_FJ_stab hε0.le hε1⟩
  set L := log2 (1 / ε)
  have hL_ge : L₁ ≤ L := by
    have h1 : (2 : ℝ) ^ L₁ ≤ 1 / ε := by
      rw [le_div_iff₀ hε0]
      have h2 := mul_le_mul_of_nonneg_left hεle (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ L₁)
      have h3 : (2 : ℝ) ^ L₁ * (2 : ℝ) ^ (-L₁) = 1 := by
        rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
      linarith
    have h2 : Real.log ((2 : ℝ) ^ L₁) ≤ Real.log (1 / ε) := Real.log_le_log (by positivity) h1
    rw [Real.log_rpow (by norm_num)] at h2
    unfold L log2
    exact (le_div_iff₀ hlog2_pos).mpr h2
  have h2mL : (2 : ℝ) ^ (-L) = ε := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : Real.log 2 * L = Real.log (1 / ε) := by
      unfold L log2; field_simp [hlog2_pos.ne']
    rw [h1, Real.exp_log (by positivity), one_div, inv_inv]
  obtain ⟨hc1, hc2, hc3⟩ := hL₀ L (le_trans (le_max_left L₀ 4) hL_ge)
  set d := Nat.floor (L / log2 L)
  obtain ⟨hd_vec, hhd_ent, hP_le, hV_lb, hH_ub⟩ := hvec d hc1
  have hlogd_pos : 0 < log2 (d : ℝ) := by
    unfold log2; apply div_pos (Real.log_pos _) hlog2_pos
    exact_mod_cast (show 1 < d by omega)
  let α : ℝ := ε / (8 * log2 (d : ℝ) + 28)
  have hα_pos : 0 < α := div_pos hε0 (by linarith)
  have hP_α : P4 (α • hd_vec) ≤ ε := by
    rw [P4_smul]
    calc α * P4 hd_vec ≤ α * (8 * log2 (d : ℝ) + 28) := mul_le_mul_of_nonneg_left hP_le hα_pos.le
      _ = ε := div_mul_cancel₀ _ (by linarith)
  let β : ℝ := ε - P4 (α • hd_vec)
  have hβ_nonneg : 0 ≤ β := sub_nonneg.mpr hP_α
  have hβ_le : β ≤ ε := by
    have hP_nonneg : 0 ≤ P4 hd_vec := by
      have hp := isPolymatroid_of_isEntropicVector hhd_ent
      have hmi1 := hp.2.2 {0, 1} {1, 2}
      have hmi2 := hp.2.2 {0, 1} {0, 2}
      have hmi3 := hp.2.2 {0, 1} {1, 3}
      have hmi4 := hp.2.2 {0, 1} {0, 3}
      have e1 : ({0, 1} : Finset (Fin 4)) ∪ {1, 2} = {0, 1, 2} := by decide
      have e2 : ({0, 1} : Finset (Fin 4)) ∩ {1, 2} = {1} := by decide
      have e3 : ({0, 1} : Finset (Fin 4)) ∪ {0, 2} = {0, 1, 2} := by decide
      have e4 : ({0, 1} : Finset (Fin 4)) ∩ {0, 2} = {0} := by decide
      have e5 : ({0, 1} : Finset (Fin 4)) ∪ {1, 3} = {0, 1, 3} := by decide
      have e6 : ({0, 1} : Finset (Fin 4)) ∩ {1, 3} = {1} := by decide
      have e7 : ({0, 1} : Finset (Fin 4)) ∪ {0, 3} = {0, 1, 3} := by decide
      have e8 : ({0, 1} : Finset (Fin 4)) ∩ {0, 3} = {0} := by decide
      rw [e1, e2] at hmi1; rw [e3, e4] at hmi2; rw [e5, e6] at hmi3; rw [e7, e8] at hmi4
      unfold P4 cDef4 dDef4; linarith
    have : 0 ≤ P4 (α • hd_vec) := by rw [P4_smul]; exact mul_nonneg hα_pos.le hP_nonneg
    dsimp [β]; linarith
  have hH_α_le : H4 (α • hd_vec) + β < 1 := by
    rw [H4_smul]
    have h1 : α ≤ ε := by
      dsimp [α]; exact div_le_self hε0.le (by linarith)
    have h2 : α * H4 hd_vec ≤ ε * (C_H * ((d : ℝ) ^ d) * (d : ℝ) * log2 (d : ℝ)) := by
      have hH_nonneg : 0 ≤ H4 hd_vec := by
        have hp := isPolymatroid_of_isEntropicVector hhd_ent
        have := hp.2.1 ∅ {0, 1, 2, 3} (Finset.empty_subset _)
        rw [hp.1] at this; exact this
      exact mul_le_mul h1 hH_ub hH_nonneg hε0.le
    rw [← h2mL] at h2 hβ_le
    linarith [hc2]
  let γ : ℝ := 1 - H4 (α • hd_vec) - β
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  let h_pad := α • hd_vec + β • h_def + γ • h_norm
  have hh_pad : InAlmostEntropicCone 4 h_pad :=
    inAlmostEntropicCone_add
      (inAlmostEntropicCone_add
        (inAlmostEntropicCone_smul hα_pos.le (isEntropicVector_imp_inAlmostEntropicCone hhd_ent))
        (inAlmostEntropicCone_smul hβ_nonneg (isEntropicVector_imp_inAlmostEntropicCone h_def_mem)))
      (inAlmostEntropicCone_smul hγ_pos.le (isEntropicVector_imp_inAlmostEntropicCone h_norm_mem))
  have hH_pad : H4 h_pad = 1 := by
    simp only [h_pad, H4_add, H4_smul, h_def_values.1, h_norm_values.1, γ]; ring
  have hP_pad : P4 h_pad = ε := by
    simp only [h_pad, P4_add, P4_smul, h_def_values.2.2.1, h_norm_values.2.2.1, β]; ring
  have hV_pad : V4 h_pad = α * V4 hd_vec := by
    simp only [h_pad, V4_add, V4_smul, h_def_values.2.2.2, h_norm_values.2.2.2]; ring
  have hbdd : BddAbove { v : ℝ | ∃ h : Finset (Fin 4) → ℝ,
      InAlmostEntropicCone 4 h ∧ H4 h = 1 ∧ P4 h = ε ∧ V4 h = v } := by
    refine ⟨1, ?_⟩
    rintro v ⟨h', hh', hH', _, rfl⟩
    have h0 := (lemma_dfz_symmetrized h' hh').2.1 0
    norm_num at h0
    linarith [J4_le_H4 hh']
  have hle_sup : V4 h_pad ≤ F_stab ε := le_csSup hbdd ⟨h_pad, hh_pad, hH_pad, hP_pad, rfl⟩
  refine le_trans ?_ hle_sup
  rw [hV_pad]
  calc (1 / 16 - δ) * (ε * L / log2 L)
      = ε * ((1 / 16 - δ) * (L / log2 L)) := by ring
    _ ≤ ε * (((1 / 2 : ℝ) * (d : ℝ) * log2 (d : ℝ) - C_V * (d : ℝ)) / (8 * log2 (d : ℝ) + 28)) :=
        mul_le_mul_of_nonneg_left hc3 hε0.le
    _ = α * ((1 / 2 : ℝ) * (d : ℝ) * log2 (d : ℝ) - C_V * (d : ℝ)) := by dsimp [α]; ring
    _ ≤ α * V4 hd_vec := mul_le_mul_of_nonneg_left hV_lb hα_pos.le

end InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton
