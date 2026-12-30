import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.CitedInputs
import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.FourierEnergyExtra
import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.EnvelopeG

/-! Theorem 3(1) (Universal Bonami--Beckner upper bound `ln F_b(n, k) ≤ G(b ln 2, k)`)
and the self-contained binomial-entropy bounds (Cover & Thomas Lemma 17.5.1). -/

open Finset Real
open scoped BigOperators

namespace InfoTheory.PaperProofs.SparseParityBlackboardThresholds

noncomputable section

/-! ### Part 1: Universal Bonami--Beckner upper bound (Theorem 3(1)) -/

/-- Weighted Jensen for concave `p ↦ p^α` (`0 ≤ α ≤ 1`):
for `p_i ≥ 0` with `∑_{i ∈ s} p_i = 1`, `∑_{i ∈ s} p_i^α ≤ s.card^(1 - α)`. -/
private theorem sum_rpow_le_card_rpow {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (hp_nn : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∑ i ∈ s, (p i) ^ α ≤ (s.card : ℝ) ^ (1 - α) := by
  by_cases hs : s.Nonempty
  · rcases hα0.eq_or_lt with rfl | hαpos
    · simp only [rpow_zero, sum_const, nsmul_eq_mul, mul_one, sub_zero, rpow_one, le_refl]
    · rcases hα1.eq_or_lt with rfl | hαlt1
      · simp only [rpow_one, hp_sum, sub_self, rpow_zero, le_refl]
      · have hcard_pos : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
        have hpt (i : ι) (hi : i ∈ s) :
            ((s.card : ℝ) * p i) ^ α ≤ α * ((s.card : ℝ) * p i) + (1 - α) := by
          have hy := Real.geom_mean_le_arith_mean2_weighted hα0 (by linarith : 0 ≤ 1 - α)
            (mul_nonneg hcard_pos.le (hp_nn i hi)) zero_le_one (by ring : α + (1 - α) = 1)
          simpa using hy
        have hsum_le : ∑ i ∈ s, ((s.card : ℝ) * p i) ^ α ≤ (s.card : ℝ) := by
          calc
            ∑ i ∈ s, ((s.card : ℝ) * p i) ^ α
                ≤ ∑ i ∈ s, (α * ((s.card : ℝ) * p i) + (1 - α)) := sum_le_sum hpt
            _ = α * ((s.card : ℝ) * ∑ i ∈ s, p i) + (s.card : ℝ) * (1 - α) := by
                  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul]
            _ = (s.card : ℝ) := by rw [hp_sum]; ring
        have hfac : ∑ i ∈ s, ((s.card : ℝ) * p i) ^ α = (s.card : ℝ) ^ α * ∑ i ∈ s, (p i) ^ α := by
          rw [mul_sum]
          apply sum_congr rfl; intro i hi
          exact Real.mul_rpow hcard_pos.le (hp_nn i hi)
        rw [hfac] at hsum_le
        have hca_pos : 0 < (s.card : ℝ) ^ α := Real.rpow_pos_of_pos hcard_pos α
        have hdiv : ∑ i ∈ s, (p i) ^ α ≤ (s.card : ℝ) / (s.card : ℝ) ^ α :=
          (le_div_iff₀' hca_pos).mpr hsum_le
        have hR : (s.card : ℝ) / (s.card : ℝ) ^ α = (s.card : ℝ) ^ (1 - α) := by
          rw [Real.rpow_sub hcard_pos, Real.rpow_one]
        rwa [hR] at hdiv
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs] at hp_sum
    simp at hp_sum

/-- Revealing the label `Y` in addition to `M(X, Y)` can only increase `fourierEnergy`:
`fourierEnergy k M ≤ (1/2) ∑_{y : Bool} ∑_{S ∈ secrets n k} E_X[E_X[χ_S(X) | M(X, y)]²]`. -/
theorem fourierEnergy_le_reveal_label {n k : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (M : Example n → β) :
    fourierEnergy k M ≤
      (1 / 2 : ℝ) * ∑ y : Bool, ∑ S ∈ secrets n k,
        ∑ a : β,
          let A := (univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)
          if A.Nonempty then indicatorFourierCoeff A S ^ 2 / ((A.card : ℝ) / (2 : ℝ) ^ n)
          else 0 := by
  classical
  -- Step 1: For each S and each a, apply Cauchy-Schwarz over y ∈ Bool
  have hS_le (S : Finset (Fin n)) :
      messageEnergy (nullMass n) (labeledWalsh S) M ≤
        (1 / 2 : ℝ) * ∑ y : Bool, ∑ a : β,
          let A := (univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)
          if A.Nonempty then indicatorFourierCoeff A S ^ 2 / ((A.card : ℝ) / (2 : ℝ) ^ n)
          else 0 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    unfold messageEnergy
    refine sum_le_sum fun a _ => ?_
    let Af := (univ : Finset (Fin n → Bool)).filter (fun x => M (x, false) = a)
    let At := (univ : Finset (Fin n → Bool)).filter (fun x => M (x, true) = a)
    let pf : ℝ := (Af.card : ℝ) / (2 : ℝ) ^ n
    let pt : ℝ := (At.card : ℝ) / (2 : ℝ) ^ n
    let cf : ℝ := indicatorFourierCoeff Af S
    let ct : ℝ := indicatorFourierCoeff At S
    have hmass_eq : messageMass (nullMass n) M a = (1 / 2 : ℝ) * (pf + pt) := by
      unfold messageMass
      rw [sum_filter, Fintype.sum_prod_type_right, Fintype.sum_bool]
      simp only [nullMass, pow_succ]
      have hf : (∑ x : Fin n → Bool, if M (x, false) = a then 1 / ((2 : ℝ) ^ n * 2) else 0) =
          (1 / 2 : ℝ) * pf := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]; dsimp [pf, Af]; ring
      have ht : (∑ x : Fin n → Bool, if M (x, true) = a then 1 / ((2 : ℝ) ^ n * 2) else 0) =
          (1 / 2 : ℝ) * pt := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]; dsimp [pt, At]; ring
      linarith
    have hmom_eq : messageMoment (nullMass n) (labeledWalsh S) M a = (1 / 2 : ℝ) * (cf - ct) := by
      unfold messageMoment messageMass
      rw [sum_filter, Fintype.sum_prod_type_right, Fintype.sum_bool]
      simp only [nullMass, labeledWalsh, sign, Bool.false_eq_true, ↓reduceIte, pow_succ]
      have hf : (∑ x : Fin n → Bool,
          if M (x, false) = a then 1 / ((2 : ℝ) ^ n * 2) * (1 * walsh S x) else 0) =
          (1 / 2 : ℝ) * cf := by
        rw [← sum_filter]; dsimp [cf, Af]; unfold indicatorFourierCoeff
        rw [← mul_assoc, mul_sum]; apply sum_congr rfl; intro x _; ring
      have ht : (∑ x : Fin n → Bool,
          if M (x, true) = a then 1 / ((2 : ℝ) ^ n * 2) * (-1 * walsh S x) else 0) =
          -(1 / 2 : ℝ) * ct := by
        rw [← sum_filter]; dsimp [ct, At]; unfold indicatorFourierCoeff
        rw [← mul_assoc, mul_sum]; apply sum_congr rfl; intro x _; ring
      linarith
    have hpf_nn : 0 ≤ pf := by dsimp [pf]; positivity
    have hpt_nn : 0 ≤ pt := by dsimp [pt]; positivity
    have hRHS_eq :
        (1 / 2 : ℝ) * ∑ y : Bool,
          (let A := (univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)
           if A.Nonempty then indicatorFourierCoeff A S ^ 2 / ((A.card : ℝ) / (2 : ℝ) ^ n) else 0) =
        (1 / 2 : ℝ) * ((if Af.Nonempty then cf ^ 2 / pf else 0) +
          (if At.Nonempty then ct ^ 2 / pt else 0)) := by
      rw [Fintype.sum_bool]; dsimp [Af, At, pf, pt, cf, ct]; ring
    rw [hRHS_eq]
    by_cases hAf : Af.Nonempty <;> by_cases hAt : At.Nonempty
    · rw [if_pos hAf, if_pos hAt]
      have hpf_pos : 0 < pf := by dsimp [pf]; exact div_pos (by exact_mod_cast hAf.card_pos) (by positivity)
      have hpt_pos : 0 < pt := by dsimp [pt]; exact div_pos (by exact_mod_cast hAt.card_pos) (by positivity)
      have hmass_pos : 0 < messageMass (nullMass n) M a := by rw [hmass_eq]; positivity
      unfold messageMean
      rw [div_pow, ← mul_div_assoc, sq (messageMass (nullMass n) M a),
        mul_div_mul_left _ _ hmass_pos.ne', hmass_eq, hmom_eq]
      -- Need: ((1/2)(cf - ct))^2 / ((1/2)(pf + pt)) ≤ (1/2) (cf^2/pf + ct^2/pt)
      -- i.e. (cf - ct)^2 / (pf + pt) ≤ cf^2/pf + ct^2/pt
      -- Cross-multiply: (cf - ct)^2 * pf * pt ≤ (pf + pt) * (cf^2 * pt + ct^2 * pf)
      -- Difference = (cf * pt + ct * pf)^2 ≥ 0!
      rw [div_le_iff₀ (by positivity : 0 < (1 / 2 : ℝ) * (pf + pt))]
      have hcs : (cf - ct) ^ 2 ≤ (pf + pt) * (cf ^ 2 / pf + ct ^ 2 / pt) := by
        have h1 : (pf + pt) * (cf ^ 2 / pf + ct ^ 2 / pt) - (cf - ct) ^ 2 =
            (cf * pt + ct * pf) ^ 2 / (pf * pt) := by
          field_simp [hpf_pos.ne', hpt_pos.ne']; ring
        have hnn : 0 ≤ (cf * pt + ct * pf) ^ 2 / (pf * pt) := by positivity
        linarith
      nlinarith
    · have hAt_empty : At = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAt
      have hpt0 : pt = 0 := by simp [pt, hAt_empty]
      have hct0 : ct = 0 := by simp [ct, indicatorFourierCoeff, hAt_empty]
      rw [if_pos hAf, if_neg hAt, add_zero]
      have hpf_pos : 0 < pf := by dsimp [pf]; exact div_pos (by exact_mod_cast hAf.card_pos) (by positivity)
      have hmass_pos : 0 < messageMass (nullMass n) M a := by rw [hmass_eq, hpt0]; positivity
      unfold messageMean
      rw [div_pow, ← mul_div_assoc, sq (messageMass (nullMass n) M a),
        mul_div_mul_left _ _ hmass_pos.ne', hmass_eq, hmom_eq, hpt0, hct0, add_zero, sub_zero]
      field_simp [hpf_pos.ne']; linarith
    · have hAf_empty : Af = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAf
      have hpf0 : pf = 0 := by simp [pf, hAf_empty]
      have hcf0 : cf = 0 := by simp [cf, indicatorFourierCoeff, hAf_empty]
      rw [if_neg hAf, if_pos hAt, zero_add]
      have hpt_pos : 0 < pt := by dsimp [pt]; exact div_pos (by exact_mod_cast hAt.card_pos) (by positivity)
      have hmass_pos : 0 < messageMass (nullMass n) M a := by rw [hmass_eq, hpf0]; positivity
      unfold messageMean
      rw [div_pow, ← mul_div_assoc, sq (messageMass (nullMass n) M a),
        mul_div_mul_left _ _ hmass_pos.ne', hmass_eq, hmom_eq, hpf0, hcf0, zero_add, zero_sub]
      field_simp [hpt_pos.ne']; linarith
    · have hAf_empty : Af = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAf
      have hAt_empty : At = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAt
      have hpf0 : pf = 0 := by simp [pf, hAf_empty]
      have hpt0 : pt = 0 := by simp [pt, hAt_empty]
      rw [if_neg hAf, if_neg hAt, hmass_eq, hpf0, hpt0]
      norm_num
  unfold fourierEnergy
  calc
    ∑ S ∈ secrets n k, messageEnergy (nullMass n) (labeledWalsh S) M
        ≤ ∑ S ∈ secrets n k, (1 / 2 : ℝ) * ∑ y : Bool, ∑ a : β,
            let A := (univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)
            if A.Nonempty then indicatorFourierCoeff A S ^ 2 / ((A.card : ℝ) / (2 : ℝ) ^ n) else 0 :=
      sum_le_sum fun S _ => hS_le S
    _ = (1 / 2 : ℝ) * ∑ y : Bool, ∑ S ∈ secrets n k, ∑ a : β,
          let A := (univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)
          if A.Nonempty then indicatorFourierCoeff A S ^ 2 / ((A.card : ℝ) / (2 : ℝ) ^ n) else 0 := by
      rw [← mul_sum, sum_comm]

/-- Theorem 3(1): Universal Bonami--Beckner hypercontractive upper bound:
`ln F_b(n, k) ≤ G(b ln 2, k)` for all `1 ≤ k ≤ n` and `b ≥ 1`. -/
theorem log_F_le_G (hBB : BonamiBecknerHyp) {n k b : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hb : 1 ≤ b) :
    log (F n k b) ≤ G ((b : ℝ) * log 2) k := by
  classical
  have hB_pos : 0 < (b : ℝ) * log 2 := mul_pos (by exact_mod_cast hb) (Real.log_pos (by norm_num))
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  obtain ⟨hG_eq, _, z, hz, hz_att⟩ := G_eq_closedForm hB_pos hk_pos
  rw [hG_eq, ← hz_att]
  have hF_pos : 0 < F n k b := (by norm_num : (0 : ℝ) < 1).trans_le (one_le_F hkn hb)
  rw [Real.log_le_iff_le_exp hF_pos]
  obtain ⟨M, hM⟩ := F_attained n k b
  rw [← hM]
  -- Bound each y-slice by exp(Gobj B k z)
  have hslice (y : Bool) :
      (∑ S ∈ secrets n k, ∑ a : Fin (2 ^ b),
        let A := (univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)
        if A.Nonempty then indicatorFourierCoeff A S ^ 2 / ((A.card : ℝ) / (2 : ℝ) ^ n) else 0) ≤
      Real.exp (Gobj ((b : ℝ) * log 2) k z) := by
    let Lset : Finset (Fin (2 ^ b)) :=
      univ.filter (fun a => ((univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)).Nonempty)
    let pA (a : Fin (2 ^ b)) : ℝ :=
      (((univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)).card : ℝ) / (2 : ℝ) ^ n
    have hzk_pos : 0 < z ^ k := pow_pos hz.1 k
    have hcell (a : Fin (2 ^ b)) (ha : a ∈ Lset) :
        ∑ S ∈ secrets n k,
          indicatorFourierCoeff ((univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)) S ^ 2 /
            pA a ≤
        z ^ (-(k : ℝ)) * (pA a) ^ ((1 - z) / (1 + z)) := by
      let A := (univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)
      have hAne : A.Nonempty := (mem_filter.mp ha).2
      have hp_pos : 0 < pA a := div_pos (by exact_mod_cast hAne.card_pos) (by positivity)
      have hhyp := hBB.hypercontractive A hAne hz
      have hsub : z ^ k * ∑ S ∈ secrets n k, indicatorFourierCoeff A S ^ 2 ≤
          ∑ S : Finset (Fin n), z ^ S.card * indicatorFourierCoeff A S ^ 2 := by
        rw [mul_sum]
        calc
          ∑ S ∈ secrets n k, z ^ k * indicatorFourierCoeff A S ^ 2
              = ∑ S ∈ secrets n k, z ^ S.card * indicatorFourierCoeff A S ^ 2 :=
            sum_congr rfl fun S hS => by rw [(mem_powersetCard.mp hS).2]
          _ ≤ ∑ S ∈ (univ : Finset (Finset (Fin n))), z ^ S.card * indicatorFourierCoeff A S ^ 2 :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _)
              (fun S _ _ => mul_nonneg (pow_nonneg hz.1.le _) (sq_nonneg _))
      have h1 : z ^ k * ∑ S ∈ secrets n k, indicatorFourierCoeff A S ^ 2 ≤ (pA a) ^ (2 / (1 + z)) :=
        hsub.trans hhyp
      rw [← sum_div, div_le_iff₀ hp_pos]
      have hpow_k : z ^ (-(k : ℝ)) = (z ^ k)⁻¹ := by
        rw [Real.rpow_neg hz.1.le, Real.rpow_natCast]
      have hp_exp : (pA a) ^ ((1 - z) / (1 + z)) * pA a = (pA a) ^ (2 / (1 + z)) := by
        rw [← Real.rpow_add_one hp_pos.ne']
        congr 1
        have h1z : (1 + z : ℝ) ≠ 0 := by linarith [hz.1]
        field_simp [h1z]; ring
      rw [hpow_k, mul_assoc, hp_exp, inv_mul_eq_div, le_div_iff₀ hzk_pos, mul_comm]
      exact h1
    -- Sum over a ∈ Lset
    have hsum_p : ∑ a ∈ Lset, pA a = 1 := by
      have htot : ∑ a ∈ Lset, ((univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)).card =
          (univ : Finset (Fin n → Bool)).card := by
        rw [Finset.sum_subset (subset_univ Lset)]
        · exact (Finset.card_eq_sum_card_fiberwise (f := fun x => M (x, y)) (s := univ) (t := univ)
            (fun _ _ => mem_univ _)).symm
        · intro a _ ha
          have hnot : ¬ ((univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)).Nonempty :=
            fun hne => ha (mem_filter.mpr ⟨mem_univ _, hne⟩)
          rw [Finset.not_nonempty_iff_eq_empty.mp hnot, card_empty]
      unfold pA
      rw [← sum_div, ← Nat.cast_sum, htot]
      simp
    have hα0 : 0 ≤ (1 - z) / (1 + z) := div_nonneg (by linarith [hz.2]) (by linarith [hz.1])
    have hα1 : (1 - z) / (1 + z) ≤ 1 := (div_le_one (by linarith [hz.1])).2 (by linarith [hz.1])
    have hjensen := sum_rpow_le_card_rpow Lset pA (fun a _ => by dsimp [pA]; positivity) hsum_p hα0 hα1
    have hcard_le : (Lset.card : ℝ) ≤ (2 : ℝ) ^ b := by
      have h1 : Lset.card ≤ Fintype.card (Fin (2 ^ b)) := card_le_univ Lset
      simpa using (Nat.cast_le (α := ℝ)).mpr h1
    have hexp_1m : 1 - (1 - z) / (1 + z) = 2 * z / (1 + z) := by
      have h1z : (1 + z : ℝ) ≠ 0 := by linarith [hz.1]
      field_simp [h1z]; ring
    have hcard_rpow : (Lset.card : ℝ) ^ (1 - (1 - z) / (1 + z)) ≤
        Real.exp (2 * ((b : ℝ) * log 2) * z / (1 + z)) := by
      rw [hexp_1m]
      have h2z_nn : 0 ≤ 2 * z / (1 + z) := div_nonneg (by linarith [hz.1]) (by linarith [hz.1])
      calc
        (Lset.card : ℝ) ^ (2 * z / (1 + z))
            ≤ ((2 : ℝ) ^ b) ^ (2 * z / (1 + z)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le h2z_nn
        _ = Real.exp (2 * ((b : ℝ) * log 2) * z / (1 + z)) := by
          rw [← Real.rpow_natCast (2 : ℝ) b, ← Real.rpow_mul (by norm_num),
            Real.rpow_def_of_pos (by norm_num)]
          congr 1; ring
    have hswap :
        (∑ S ∈ secrets n k, ∑ a : Fin (2 ^ b),
          let A := (univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)
          if A.Nonempty then indicatorFourierCoeff A S ^ 2 / ((A.card : ℝ) / (2 : ℝ) ^ n) else 0) =
        ∑ a ∈ Lset, ∑ S ∈ secrets n k,
          indicatorFourierCoeff ((univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)) S ^ 2 /
            pA a := by
      rw [sum_comm]
      rw [← Finset.sum_subset (subset_univ Lset)]
      · apply sum_congr rfl; intro a ha
        simp only [if_pos (mem_filter.mp ha).2, pA]
      · intro a _ ha
        have hnot : ¬ ((univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)).Nonempty := by
          intro hne; exact ha (mem_filter.mpr ⟨mem_univ _, hne⟩)
        simp [if_neg hnot]
    rw [hswap]
    calc
      ∑ a ∈ Lset, ∑ S ∈ secrets n k,
          indicatorFourierCoeff ((univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)) S ^ 2 / pA a
          ≤ ∑ a ∈ Lset, z ^ (-(k : ℝ)) * (pA a) ^ ((1 - z) / (1 + z)) :=
        sum_le_sum fun a ha => hcell a ha
      _ = z ^ (-(k : ℝ)) * ∑ a ∈ Lset, (pA a) ^ ((1 - z) / (1 + z)) := by rw [← mul_sum]
      _ ≤ z ^ (-(k : ℝ)) * Real.exp (2 * ((b : ℝ) * log 2) * z / (1 + z)) :=
        mul_le_mul_of_nonneg_left (hjensen.trans hcard_rpow) (Real.rpow_nonneg hz.1.le _)
      _ = Real.exp (Gobj ((b : ℝ) * log 2) k z) := by
        rw [Real.rpow_def_of_pos hz.1, ← Real.exp_add]
        unfold Gobj; congr 1; ring
  calc
    fourierEnergy k M
        ≤ (1 / 2 : ℝ) * ∑ y : Bool, ∑ S ∈ secrets n k, ∑ a : Fin (2 ^ b),
            let A := (univ : Finset (Fin n → Bool)).filter (fun x => M (x, y) = a)
            if A.Nonempty then indicatorFourierCoeff A S ^ 2 / ((A.card : ℝ) / (2 : ℝ) ^ n) else 0 :=
      fourierEnergy_le_reveal_label M
    _ ≤ (1 / 2 : ℝ) * ∑ _y : Bool, Real.exp (Gobj ((b : ℝ) * log 2) k z) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => hslice y) (by norm_num)
    _ = Real.exp (Gobj ((b : ℝ) * log 2) k z) := by rw [Fintype.sum_bool]; ring

/-! ### Part 2: Binomial entropy bounds (Cover & Thomas Lemma 17.5.1) -/

/-- Upper bound: `C(d, t) ≤ exp(d * h_e(t / d))` for `0 ≤ t ≤ d`, `1 ≤ d`. -/
theorem choose_le_exp_entropy {d t : ℕ} (hd : 1 ≤ d) (ht : t ≤ d) :
    (d.choose t : ℝ) ≤ Real.exp ((d : ℝ) * binaryEntropyNats ((t : ℝ) / d)) := by
  by_cases ht0 : t = 0
  · subst ht0; simp [binaryEntropyNats]
  by_cases htd : t = d
  · rw [htd]
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    simp [binaryEntropyNats, div_self hd0]
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let p : ℝ := (t : ℝ) / d
  have hp_pos : 0 < p := div_pos (by exact_mod_cast Nat.pos_of_ne_zero ht0) hd_pos
  have h1p_pos : 0 < 1 - p := by
    have : t < d := lt_of_le_of_ne ht htd
    have : p < 1 := (div_lt_one hd_pos).2 (by exact_mod_cast this)
    linarith
  have hbinom : (d.choose t : ℝ) * p ^ t * (1 - p) ^ (d - t) ≤ 1 := by
    have hsum : ∑ j ∈ range (d + 1), (d.choose j : ℝ) * p ^ j * (1 - p) ^ (d - j) = 1 := by
      have h := add_pow p (1 - p) d
      rw [add_sub_cancel, one_pow] at h
      conv_rhs => rw [h]
      apply sum_congr rfl; intro j _; ring
    calc
      (d.choose t : ℝ) * p ^ t * (1 - p) ^ (d - t)
          ≤ ∑ j ∈ range (d + 1), (d.choose j : ℝ) * p ^ j * (1 - p) ^ (d - j) :=
        single_le_sum
          (fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp_pos.le _))
            (pow_nonneg h1p_pos.le _))
          (mem_range.mpr (Nat.lt_succ_of_le ht))
      _ = 1 := hsum
  have hexp_eq : p ^ t * (1 - p) ^ (d - t) = Real.exp (-((d : ℝ) * binaryEntropyNats p)) := by
    have hdt : ((d - t : ℕ) : ℝ) = (d : ℝ) - t := Nat.cast_sub ht
    rw [← Real.rpow_natCast p t, ← Real.rpow_natCast (1 - p) (d - t),
      Real.rpow_def_of_pos hp_pos, Real.rpow_def_of_pos h1p_pos, ← Real.exp_add, hdt]
    congr 1
    unfold binaryEntropyNats
    dsimp [p]
    field_simp [hd_pos.ne']
    ring
  rw [mul_assoc, hexp_eq, Real.exp_neg] at hbinom
  have hpos := Real.exp_pos ((d : ℝ) * binaryEntropyNats p)
  have hmul := mul_le_mul_of_nonneg_right hbinom hpos.le
  rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one, one_mul] at hmul
  exact hmul

/-- Lower bound: `exp(d * h_e(t / d)) / (d + 1) ≤ C(d, t)` for `0 ≤ t ≤ d`, `1 ≤ d`. -/
theorem exp_entropy_div_le_choose {d t : ℕ} (hd : 1 ≤ d) (ht : t ≤ d) :
    Real.exp ((d : ℝ) * binaryEntropyNats ((t : ℝ) / d)) / ((d : ℝ) + 1) ≤ (d.choose t : ℝ) := by
  by_cases ht0 : t = 0
  · subst ht0
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, zero_div, binaryEntropyNats,
      neg_zero, zero_mul, sub_zero, log_one, mul_zero, Real.exp_zero]
    exact (div_le_one (by positivity)).2 (by linarith)
  by_cases htd : t = d
  · rw [htd]
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    simp [binaryEntropyNats, div_self hd0]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let p : ℝ := (t : ℝ) / d
  have hp_pos : 0 < p := div_pos (by exact_mod_cast Nat.pos_of_ne_zero ht0) hd_pos
  have h1p_pos : 0 < 1 - p := by
    have : t < d := lt_of_le_of_ne ht htd
    have : p < 1 := (div_lt_one hd_pos).2 (by exact_mod_cast this)
    linarith
  let term (j : ℕ) : ℝ := (d.choose j : ℝ) * p ^ j * (1 - p) ^ (d - j)
  -- Show term j ≤ term t for all j ≤ d by adjacent ratio
  have hstep_inc : ∀ j < t, term j ≤ term (j + 1) := by
    intro j hj
    have hj_lt_d : j < d := hj.trans_le ht
    have hchoose : (d.choose (j + 1) : ℝ) * ((j : ℝ) + 1) = (d.choose j : ℝ) * ((d : ℝ) - j) := by
      have hnat := Nat.choose_succ_right_eq d j
      have hcast : ((d.choose (j + 1) * (j + 1) : ℕ) : ℝ) = ((d.choose j * (d - j) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub hj_lt_d.le] at hcast
      linarith
    have hpow1 : p ^ (j + 1) = p ^ j * p := pow_succ p j
    have hpow2 : (1 - p) ^ (d - j) = (1 - p) ^ (d - (j + 1)) * (1 - p) := by
      rw [← pow_succ, show d - (j + 1) + 1 = d - j by omega]
    have hmul_pos : 0 < (j : ℝ) + 1 := by positivity
    rw [← mul_le_mul_iff_left₀ hmul_pos]
    dsimp [term]
    rw [hpow1, hpow2]
    have hL : (d.choose j : ℝ) * p ^ j * ((1 - p) ^ (d - (j + 1)) * (1 - p)) * ((j : ℝ) + 1) =
        (d.choose j : ℝ) * p ^ j * (1 - p) ^ (d - (j + 1)) * (((j : ℝ) + 1) * (1 - p)) := by ring
    have hR : (d.choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (d - (j + 1)) * ((j : ℝ) + 1) =
        (d.choose j : ℝ) * p ^ j * (1 - p) ^ (d - (j + 1)) * (((d : ℝ) - j) * p) := by
      calc
        _ = ((d.choose (j + 1) : ℝ) * ((j : ℝ) + 1)) * p ^ j * (1 - p) ^ (d - (j + 1)) * p := by ring
        _ = ((d.choose j : ℝ) * ((d : ℝ) - j)) * p ^ j * (1 - p) ^ (d - (j + 1)) * p := by rw [hchoose]
        _ = _ := by ring
    rw [hL, hR]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    -- ((j + 1) * (1 - p)) ≤ ((d - j) * p) ↔ j + 1 ≤ d * p = t
    have hdp : (d : ℝ) * p = t := by dsimp [p]; field_simp [hd_pos.ne']
    have hj1 : (j : ℝ) + 1 ≤ t := by exact_mod_cast hj
    nlinarith [hdp, hj1]
  have hstep_dec : ∀ j, t ≤ j → j < d → term (j + 1) ≤ term j := by
    intro j htj hj_lt_d
    have hchoose : (d.choose (j + 1) : ℝ) * ((j : ℝ) + 1) = (d.choose j : ℝ) * ((d : ℝ) - j) := by
      have hnat := Nat.choose_succ_right_eq d j
      have hcast : ((d.choose (j + 1) * (j + 1) : ℕ) : ℝ) = ((d.choose j * (d - j) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub hj_lt_d.le] at hcast
      linarith
    have hpow1 : p ^ (j + 1) = p ^ j * p := pow_succ p j
    have hpow2 : (1 - p) ^ (d - j) = (1 - p) ^ (d - (j + 1)) * (1 - p) := by
      rw [← pow_succ, show d - (j + 1) + 1 = d - j by omega]
    have hmul_pos : 0 < (j : ℝ) + 1 := by positivity
    rw [← mul_le_mul_iff_left₀ hmul_pos]
    dsimp [term]
    rw [hpow1, hpow2]
    have hL : (d.choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (d - (j + 1)) * ((j : ℝ) + 1) =
        (d.choose j : ℝ) * p ^ j * (1 - p) ^ (d - (j + 1)) * (((d : ℝ) - j) * p) := by
      calc
        _ = ((d.choose (j + 1) : ℝ) * ((j : ℝ) + 1)) * p ^ j * (1 - p) ^ (d - (j + 1)) * p := by ring
        _ = ((d.choose j : ℝ) * ((d : ℝ) - j)) * p ^ j * (1 - p) ^ (d - (j + 1)) * p := by rw [hchoose]
        _ = _ := by ring
    have hR : (d.choose j : ℝ) * p ^ j * ((1 - p) ^ (d - (j + 1)) * (1 - p)) * ((j : ℝ) + 1) =
        (d.choose j : ℝ) * p ^ j * (1 - p) ^ (d - (j + 1)) * (((j : ℝ) + 1) * (1 - p)) := by ring
    rw [hL, hR]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hdp : (d : ℝ) * p = t := by dsimp [p]; field_simp [hd_pos.ne']
    have htj' : (t : ℝ) ≤ j := by exact_mod_cast htj
    nlinarith [hdp, htj']
  have hmax : ∀ j ≤ d, term j ≤ term t := by
    have hle_inc : ∀ a b, a ≤ b → b ≤ t → term a ≤ term b := by
      intro a b hab hbt
      induction hab with
      | refl => exact le_rfl
      | @step m _ ih => exact (ih (Nat.le_of_succ_le hbt)).trans (hstep_inc m (Nat.lt_of_succ_le hbt))
    have hle_dec : ∀ a b, t ≤ a → a ≤ b → b ≤ d → term b ≤ term a := by
      intro a b hta hab hbd
      induction hab with
      | refl => exact le_rfl
      | @step m hm ih =>
        exact (hstep_dec m (hta.trans hm) (Nat.lt_of_succ_le hbd)).trans (ih (Nat.le_of_succ_le hbd))
    intro j hjd
    rcases le_total j t with hjt | htj
    · exact hle_inc j t hjt le_rfl
    · exact hle_dec t j le_rfl htj hjd
  have hsum : ∑ j ∈ range (d + 1), term j = 1 := by
    have h := add_pow p (1 - p) d
    rw [add_sub_cancel, one_pow] at h
    conv_rhs => rw [h]
    apply sum_congr rfl; intro j _; dsimp [term]; ring
  have h1_le : 1 ≤ ((d : ℝ) + 1) * term t := by
    calc
      1 = ∑ j ∈ range (d + 1), term j := hsum.symm
      _ ≤ ∑ _j ∈ range (d + 1), term t := sum_le_sum fun j hj => hmax j (Nat.lt_succ_iff.mp (mem_range.mp hj))
      _ = ((d : ℝ) + 1) * term t := by simp [Nat.cast_add]
  have hexp_eq : p ^ t * (1 - p) ^ (d - t) = Real.exp (-((d : ℝ) * binaryEntropyNats p)) := by
    have hdt : ((d - t : ℕ) : ℝ) = (d : ℝ) - t := Nat.cast_sub ht
    rw [← Real.rpow_natCast p t, ← Real.rpow_natCast (1 - p) (d - t),
      Real.rpow_def_of_pos hp_pos, Real.rpow_def_of_pos h1p_pos, ← Real.exp_add, hdt]
    congr 1
    unfold binaryEntropyNats
    dsimp [p]
    field_simp [hd_pos.ne']
    ring
  dsimp [term] at h1_le
  rw [mul_assoc, hexp_eq, Real.exp_neg] at h1_le
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < d + 1)]
  have hpos := Real.exp_pos ((d : ℝ) * binaryEntropyNats p)
  have hmul := mul_le_mul_of_nonneg_right h1_le hpos.le
  rw [one_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at hmul
  linarith [hmul]

end

end InfoTheory.PaperProofs.SparseParityBlackboardThresholds
