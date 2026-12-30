import InfoTheory.Bridge.MrsGerber
import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.FourierEnergy

/-! Remaining clauses of Proposition 1:
- Randomized-channel inequality (conditional Jensen over private randomness)
- Walsh orthogonality, Bessel's inequality, and `F n k 1 = 1`. -/

open Finset Real InfoTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.SparseParityBlackboardThresholds

noncomputable section

/-! ### Part 1: Randomized-channel inequality (Proposition 1(1)) -/

/-- Weighted Cauchy--Schwarz in the conditional-Jensen form:
`(∑ u, w u * m u)^2 ≤ (∑ u, w u) * (∑ u, w u * m u ^ 2)` for `w ≥ 0`. -/
private theorem weighted_sq_sum_le {υ : Type*} [Fintype υ] (w m : υ → ℝ)
    (hw : ∀ u, 0 ≤ w u) :
    (∑ u, w u * m u) ^ 2 ≤ (∑ u, w u) * ∑ u, w u * m u ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset υ)
    (fun u => Real.sqrt (w u)) (fun u => Real.sqrt (w u) * m u)
  have h1 : (∑ u, Real.sqrt (w u) * (Real.sqrt (w u) * m u)) = ∑ u, w u * m u := by
    apply sum_congr rfl
    intro u _
    rw [← mul_assoc, Real.mul_self_sqrt (hw u)]
  have h2 : (∑ u, Real.sqrt (w u) ^ 2) = ∑ u, w u := by
    apply sum_congr rfl
    intro u _
    exact Real.sq_sqrt (hw u)
  have h3 : (∑ u, (Real.sqrt (w u) * m u) ^ 2) = ∑ u, w u * m u ^ 2 := by
    apply sum_congr rfl
    intro u _
    rw [mul_pow, Real.sq_sqrt (hw u)]
  rwa [h1, h2, h3] at h

/-- Conditioning on additional private randomness `U` can only increase
`messageEnergy` (discrete conditional Jensen inequality). -/
theorem messageEnergy_randomized_le {n : ℕ} {υ β : Type*} [Fintype υ] [Fintype β] [DecidableEq β]
    (pU : ProbDist υ) (f : Example n → ℝ) (hf : ∃ l u, ∀ z, f z ∈ Set.Icc l u)
    (M : Example n × υ → β) :
    messageEnergy (fun x : Example n × υ => nullMass n x.1 * pU.pmf x.2)
      (fun x => f x.1) M ≤
      ∑ u : υ, pU.pmf u * messageEnergy (nullMass n) f (fun z => M (z, u)) := by
  classical
  obtain ⟨l, hi, hfb⟩ := hf
  let qJU : Example n × υ → ℝ := fun x => nullMass n x.1 * pU.pmf x.2
  have hqJU : ∀ x, 0 ≤ qJU x := fun x => mul_nonneg (nullMass_nonneg n x.1) (pU.nonneg x.2)
  have hmass (a : β) :
      messageMass qJU M a =
        ∑ u : υ, pU.pmf u * messageMass (nullMass n) (fun z => M (z, u)) a := by
    unfold messageMass
    simp_rw [Finset.sum_filter, mul_sum]
    rw [Fintype.sum_prod_type_right]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro z _
    split <;> simp [qJU, mul_comm]
  have hmom (a : β) :
      messageMoment qJU (fun x => f x.1) M a =
        ∑ u : υ, pU.pmf u * messageMoment (nullMass n) f (fun z => M (z, u)) a := by
    unfold messageMoment messageMass
    simp_rw [Finset.sum_filter, mul_sum]
    rw [Fintype.sum_prod_type_right]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro z _
    split <;> simp [qJU] <;> ring
  have hterm (a : β) :
      messageMass qJU M a * messageMean qJU (fun x => f x.1) M a ^ 2 ≤
        ∑ u : υ, pU.pmf u * (messageMass (nullMass n) (fun z => M (z, u)) a *
          messageMean (nullMass n) f (fun z => M (z, u)) a ^ 2) := by
    let w : υ → ℝ := fun u => pU.pmf u * messageMass (nullMass n) (fun z => M (z, u)) a
    let m : υ → ℝ := fun u => messageMean (nullMass n) f (fun z => M (z, u)) a
    have hw : ∀ u, 0 ≤ w u := fun u =>
      mul_nonneg (pU.nonneg u) (messageMass_nonneg (nullMass_nonneg n) _ a)
    have hsumw : ∑ u, w u = messageMass qJU M a := (hmass a).symm
    have hsumwm : ∑ u, w u * m u = messageMoment qJU (fun x => f x.1) M a := by
      rw [hmom a]
      apply sum_congr rfl
      intro u _
      dsimp [w, m]
      rw [mul_assoc, messageMass_mul_mean (nullMass_nonneg n) _ a hfb]
    have hcs := weighted_sq_sum_le w m hw
    rw [hsumw, hsumwm] at hcs
    rcases (messageMass_nonneg hqJU M a).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
      exact sum_nonneg fun u _ => mul_nonneg (pU.nonneg u)
        (mul_nonneg (messageMass_nonneg (nullMass_nonneg n) _ a) (sq_nonneg _))
    · unfold messageMean
      rw [div_pow, ← mul_div_assoc, sq (messageMass qJU M a),
        mul_div_mul_left _ _ hpos.ne', div_le_iff₀ hpos]
      calc
        messageMoment qJU (fun x => f x.1) M a ^ 2
            ≤ messageMass qJU M a * ∑ u, w u * m u ^ 2 := hcs
        _ = (∑ u, pU.pmf u * (messageMass (nullMass n) (fun z => M (z, u)) a *
              messageMean (nullMass n) f (fun z => M (z, u)) a ^ 2)) *
              messageMass qJU M a := by
            rw [mul_comm]
            congr 1
            apply sum_congr rfl
            intro u _
            dsimp [w, m]
            ring
  unfold messageEnergy
  calc
    ∑ a : β, messageMass qJU M a * messageMean qJU (fun x => f x.1) M a ^ 2
        ≤ ∑ a : β, ∑ u : υ, pU.pmf u *
            (messageMass (nullMass n) (fun z => M (z, u)) a *
              messageMean (nullMass n) f (fun z => M (z, u)) a ^ 2) :=
      sum_le_sum fun a _ => hterm a
    _ = ∑ u : υ, pU.pmf u *
          ∑ a : β, messageMass (nullMass n) (fun z => M (z, u)) a *
            messageMean (nullMass n) f (fun z => M (z, u)) a ^ 2 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      rw [← mul_sum]

/-- Proposition 1(1): Any randomized `b`-bit channel (with finite private
randomness `U` independent of `(X, Y)`) has total level-`k` Fourier energy
at most `F n k b`. -/
theorem randomized_fourierEnergy_le_F {n k b : ℕ} {υ : Type*} [Fintype υ]
    (pU : ProbDist υ) (M : Example n × υ → Fin (2^b)) :
    (∑ S ∈ secrets n k,
      messageEnergy (fun x : Example n × υ => nullMass n x.1 * pU.pmf x.2)
        (fun x => labeledWalsh S x.1) M) ≤ F n k b := by
  calc
    _ ≤ ∑ S ∈ secrets n k, ∑ u : υ,
          pU.pmf u * messageEnergy (nullMass n) (labeledWalsh S) (fun z => M (z, u)) :=
      sum_le_sum fun S _ =>
        messageEnergy_randomized_le pU (labeledWalsh S) ⟨-1, 1, labeledWalsh_bounds S⟩ M
    _ = ∑ u : υ, pU.pmf u * fourierEnergy k (fun z => M (z, u)) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      unfold fourierEnergy
      rw [mul_sum]
    _ ≤ ∑ u : υ, pU.pmf u * F n k b :=
      sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (fourierEnergy_le_F n k b _) (pU.nonneg u)
    _ = F n k b := by rw [← sum_mul, pU.sum_one, one_mul]

/-! ### Part 2: Walsh orthogonality, Bessel's inequality, and `F n k 1 = 1` (Proposition 1(2)) -/

/-- Uniform average of a Walsh character on `Fin n → Bool` is `1` if `S = ∅` and `0` otherwise. -/
theorem walsh_sum_eq {n : ℕ} (S : Finset (Fin n)) :
    ∑ x : Fin n → Bool, walsh S x = if S = ∅ then (2 : ℝ)^n else 0 := by
  by_cases hS : S = ∅
  · subst hS
    simp [walsh]
  · rw [if_neg hS]
    obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun x => Function.update x i₀ (!x i₀)
        invFun := fun x => Function.update x i₀ (!x i₀)
        left_inv := fun x => by
          ext j; by_cases hj : j = i₀
          · subst hj; simp
          · simp [hj]
        right_inv := fun x => by
          ext j; by_cases hj : j = i₀
          · subst hj; simp
          · simp [hj] }
    have hneg : ∀ x, walsh S (flip x) = -walsh S x := by
      intro x
      unfold walsh
      rw [← Finset.mul_prod_erase _ _ hi₀, ← Finset.mul_prod_erase _ _ hi₀]
      have hrest : ∏ i ∈ S.erase i₀, sign (flip x i) = ∏ i ∈ S.erase i₀, sign (x i) := by
        apply Finset.prod_congr rfl
        intro i hi
        simp [flip, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      have hflip : sign (flip x i₀) = -sign (x i₀) := by
        change sign (Function.update x i₀ (!x i₀) i₀) = -sign (x i₀)
        rw [Function.update_self]
        cases x i₀ <;> norm_num [sign]
      rw [hrest, hflip, neg_mul]
    have hsum : ∑ x : Fin n → Bool, walsh S (flip x) = ∑ x : Fin n → Bool, walsh S x :=
      Fintype.sum_equiv flip _ _ (fun _ => rfl)
    simp_rw [hneg, Finset.sum_neg_distrib] at hsum
    linarith

/-- Product of two Walsh characters is the Walsh character of their symmetric difference. -/
theorem walsh_mul {n : ℕ} (S T : Finset (Fin n)) (x : Fin n → Bool) :
    walsh S x * walsh T x = walsh (symmDiff S T) x := by
  unfold walsh
  have hS : ∏ i ∈ S, sign (x i) = (∏ i ∈ S \ T, sign (x i)) * ∏ i ∈ S ∩ T, sign (x i) := by
    conv_lhs => rw [← Finset.sdiff_union_inter S T]
    exact Finset.prod_union (Finset.disjoint_sdiff_inter S T)
  have hT : ∏ i ∈ T, sign (x i) = (∏ i ∈ T \ S, sign (x i)) * ∏ i ∈ S ∩ T, sign (x i) := by
    conv_lhs => rw [← Finset.sdiff_union_inter T S]
    rw [Finset.prod_union (Finset.disjoint_sdiff_inter T S), Finset.inter_comm]
  have hSD : ∏ i ∈ symmDiff S T, sign (x i) = (∏ i ∈ S \ T, sign (x i)) * ∏ i ∈ T \ S, sign (x i) :=
    Finset.prod_union disjoint_sdiff_sdiff
  rw [hS, hT, hSD]
  have hsq : (∏ i ∈ S ∩ T, sign (x i)) * (∏ i ∈ S ∩ T, sign (x i)) = 1 := by
    rw [← sq, ← Finset.prod_pow]
    simp [sign_sq]
  calc
    (∏ i ∈ S \ T, sign (x i)) * (∏ i ∈ S ∩ T, sign (x i)) *
        ((∏ i ∈ T \ S, sign (x i)) * (∏ i ∈ S ∩ T, sign (x i)))
        = (∏ i ∈ S \ T, sign (x i)) * (∏ i ∈ T \ S, sign (x i)) *
            ((∏ i ∈ S ∩ T, sign (x i)) * (∏ i ∈ S ∩ T, sign (x i))) := by ring
    _ = (∏ i ∈ S \ T, sign (x i)) * (∏ i ∈ T \ S, sign (x i)) := by rw [hsq, mul_one]

/-- Orthonormality of `{labeledWalsh S}` in `L²(nullMass n)`. -/
theorem labeledWalsh_orthonormal {n : ℕ} (S T : Finset (Fin n)) :
    ∑ z : Example n, nullMass n z * (labeledWalsh S z * labeledWalsh T z) =
      if S = T then 1 else 0 := by
  have hpt (z : Example n) : labeledWalsh S z * labeledWalsh T z = walsh (symmDiff S T) z.1 := by
    unfold labeledWalsh
    calc
      sign z.2 * walsh S z.1 * (sign z.2 * walsh T z.1)
          = sign z.2 ^ 2 * (walsh S z.1 * walsh T z.1) := by ring
      _ = walsh (symmDiff S T) z.1 := by rw [sign_sq, one_mul, walsh_mul]
  simp_rw [hpt]
  rw [Fintype.sum_prod_type]
  simp only [nullMass, Fintype.sum_bool, ← mul_sum]
  have hdouble : (∑ i : Fin n → Bool, (walsh (symmDiff S T) i + walsh (symmDiff S T) i)) =
      2 * ∑ i : Fin n → Bool, walsh (symmDiff S T) i := by
    rw [Finset.sum_add_distrib]; ring
  rw [hdouble, walsh_sum_eq]
  by_cases h : S = T
  · subst h
    simp only [symmDiff_self, Finset.bot_eq_empty, ↓reduceIte, pow_succ]
    field_simp
  · have hne : symmDiff S T ≠ ∅ := fun he => h (symmDiff_eq_bot.mp he)
    simp [h, hne]

/-- Bessel's inequality for `{labeledWalsh S}_{S ∈ F}` in `L²(nullMass n)`. -/
theorem bessel_labeledWalsh {n : ℕ} (ℱ : Finset (Finset (Fin n))) (f : Example n → ℝ) :
    ∑ S ∈ ℱ, (∑ z : Example n, nullMass n z * f z * labeledWalsh S z) ^ 2 ≤
      ∑ z : Example n, nullMass n z * f z ^ 2 := by
  let c : Finset (Fin n) → ℝ := fun S => ∑ z : Example n, nullMass n z * f z * labeledWalsh S z
  have hnn : 0 ≤ ∑ z : Example n, nullMass n z * (f z - ∑ S ∈ ℱ, c S * labeledWalsh S z) ^ 2 :=
    sum_nonneg fun z _ => mul_nonneg (nullMass_nonneg n z) (sq_nonneg _)
  have hexp :
      ∑ z : Example n, nullMass n z * (f z - ∑ S ∈ ℱ, c S * labeledWalsh S z) ^ 2 =
        (∑ z : Example n, nullMass n z * f z ^ 2) - ∑ S ∈ ℱ, c S ^ 2 := by
    have hpt (z : Example n) :
        nullMass n z * (f z - ∑ S ∈ ℱ, c S * labeledWalsh S z) ^ 2 =
          nullMass n z * f z ^ 2 -
            2 * ∑ S ∈ ℱ, c S * (nullMass n z * f z * labeledWalsh S z) +
            ∑ S ∈ ℱ, ∑ T ∈ ℱ, c S * c T * (nullMass n z * (labeledWalsh S z * labeledWalsh T z)) := by
      rw [sub_sq, sq (∑ S ∈ ℱ, c S * labeledWalsh S z), Finset.sum_mul_sum]
      rw [mul_add, mul_sub]
      congr 1
      · congr 1
        rw [mul_left_comm, mul_sum, mul_sum, mul_sum]
        apply sum_congr rfl; intro S _; ring
      · rw [mul_sum]
        apply sum_congr rfl; intro S _
        rw [mul_sum]
        apply sum_congr rfl; intro T _; ring
    simp_rw [hpt, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    have hcross :
        ∑ z : Example n, ∑ S ∈ ℱ, c S * (nullMass n z * f z * labeledWalsh S z) =
          ∑ S ∈ ℱ, c S ^ 2 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro S _
      rw [← mul_sum, sq]
    have hdiag :
        ∑ z : Example n, ∑ S ∈ ℱ, ∑ T ∈ ℱ,
            c S * c T * (nullMass n z * (labeledWalsh S z * labeledWalsh T z)) =
          ∑ S ∈ ℱ, c S ^ 2 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro S hS
      rw [sum_comm]
      have hinner (T : Finset (Fin n)) :
          ∑ z : Example n, c S * c T * (nullMass n z * (labeledWalsh S z * labeledWalsh T z)) =
            if S = T then c S * c T else 0 := by
        rw [← mul_sum, labeledWalsh_orthonormal]
        split <;> ring
      simp_rw [hinner]
      simp [hS, sq]
    rw [hcross, hdiag]
    ring
  linarith

/-- Proposition 1(2) upper bound at `b = 1`: `F n k 1 ≤ 1`. -/
theorem F_one_le_one (n k : ℕ) : F n k 1 ≤ 1 := by
  obtain ⟨M, hM⟩ := F_attained n k 1
  rw [← hM]
  let a0 : Fin (2^1) := ⟨0, by norm_num⟩
  let a1 : Fin (2^1) := ⟨1, by norm_num⟩
  let p : ℝ := messageMass (nullMass n) M a0
  have hp0 : 0 ≤ p := messageMass_nonneg (nullMass_nonneg n) M a0
  have hsum_fin2 (g : Fin (2^1) → ℝ) : ∑ a : Fin (2^1), g a = g a0 + g a1 := by
    simpa [a0, a1] using Fin.sum_univ_two g
  have hp1 : messageMass (nullMass n) M a1 = 1 - p := by
    have htot := (messageMass_total (nullMass n) M).trans (nullMass_total n)
    rw [hsum_fin2] at htot
    dsimp [p]; linarith
  have hp_le : p ≤ 1 := by
    have := messageMass_nonneg (nullMass_nonneg n) M a1
    linarith
  by_cases hpzero : p = 0 ∨ p = 1
  · have hzero (S : Finset (Fin n)) : messageEnergy (nullMass n) (labeledWalsh S) M = 0 := by
      unfold messageEnergy
      rw [hsum_fin2]
      have hcent := lpnMessage_bias_centered S M
      rw [hsum_fin2] at hcent
      rcases hpzero with h0 | h1
      · have hq0 : messageMass (nullMass n) M a0 = 0 := h0
        have hq1 : messageMass (nullMass n) M a1 = 1 := by linarith
        rw [hq0, hq1, zero_mul, one_mul, zero_add] at hcent ⊢
        rw [hcent, zero_pow (by norm_num)]
      · have hq0 : messageMass (nullMass n) M a0 = 1 := h1
        have hq1 : messageMass (nullMass n) M a1 = 0 := by linarith
        rw [hq0, hq1, one_mul, zero_mul, add_zero] at hcent ⊢
        rw [hcent, zero_pow (by norm_num)]
    unfold fourierEnergy
    simp_rw [hzero, sum_const_zero]
    norm_num
  · push Not at hpzero
    have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpzero.1)
    have h1p_pos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp_le hpzero.2)
    let f : Example n → ℝ := fun z => if M z = a0 then 1 - p else -p
    have hf_norm : ∑ z : Example n, nullMass n z * f z ^ 2 = p * (1 - p) := by
      have hsplit : ∑ z : Example n, nullMass n z * f z ^ 2 =
          (∑ z ∈ univ.filter (fun z => M z = a0), nullMass n z * (1 - p) ^ 2) +
          (∑ z ∈ univ.filter (fun z => M z = a1), nullMass n z * (-p) ^ 2) := by
        have hdisj : Disjoint (univ.filter (fun z => M z = a0)) (univ.filter (fun z => M z = a1)) := by
          rw [Finset.disjoint_filter]
          intro z _ h0 h1
          rw [h0] at h1
          exact absurd h1 (by decide)
        have hunion : univ.filter (fun z => M z = a0) ∪ univ.filter (fun z => M z = a1) = univ := by
          ext z; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
          have hlt : (M z).val < 2 := (M z).isLt
          have h01 : (M z).val = 0 ∨ (M z).val = 1 := by omega
          rcases h01 with h0 | h1
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext h1)
        conv_lhs => rw [← hunion, Finset.sum_union hdisj]
        congr 1
        · apply sum_congr rfl; intro z hz; simp [f, (mem_filter.mp hz).2]
        · apply sum_congr rfl; intro z hz
          have hne : M z ≠ a0 := by rw [(mem_filter.mp hz).2]; decide
          simp [f, hne]
      rw [hsplit, ← sum_mul, ← sum_mul]
      change p * (1 - p) ^ 2 + messageMass (nullMass n) M a1 * (-p) ^ 2 = p * (1 - p)
      rw [hp1]
      ring
    have hf_inner (S : Finset (Fin n)) :
        ∑ z : Example n, nullMass n z * f z * labeledWalsh S z =
          messageMoment (nullMass n) (labeledWalsh S) M a0 := by
      have hpt (z : Example n) :
          nullMass n z * f z * labeledWalsh S z =
            (if M z = a0 then nullMass n z * labeledWalsh S z else 0) -
              p * (nullMass n z * labeledWalsh S z) := by
        dsimp [f]
        split <;> ring
      simp_rw [hpt, sum_sub_distrib, ← mul_sum, labeledWalsh_centered, mul_zero, sub_zero]
      unfold messageMoment messageMass
      rw [← sum_filter]
    have henergy (S : Finset (Fin n)) :
        messageEnergy (nullMass n) (labeledWalsh S) M =
          (∑ z : Example n, nullMass n z * f z * labeledWalsh S z) ^ 2 / (p * (1 - p)) := by
      rw [hf_inner S]
      unfold messageEnergy
      rw [hsum_fin2]
      have hcent := lpnMessage_bias_centered S M
      rw [hsum_fin2] at hcent
      have hm0 : messageMass (nullMass n) M a0 * messageMean (nullMass n) (labeledWalsh S) M a0 =
          messageMoment (nullMass n) (labeledWalsh S) M a0 :=
        messageMass_mul_mean (nullMass_nonneg n) M a0 (labeledWalsh_bounds S)
      have hm1 : messageMass (nullMass n) M a1 * messageMean (nullMass n) (labeledWalsh S) M a1 =
          -messageMoment (nullMass n) (labeledWalsh S) M a0 := by linarith
      have hu0 : messageMean (nullMass n) (labeledWalsh S) M a0 =
          messageMoment (nullMass n) (labeledWalsh S) M a0 / p := rfl
      have hu1 : messageMean (nullMass n) (labeledWalsh S) M a1 =
          -messageMoment (nullMass n) (labeledWalsh S) M a0 / (1 - p) := by
        rw [eq_div_iff h1p_pos.ne', ← hp1, mul_comm]
        exact hm1
      rw [hu0, hu1, hp1]
      change p * (messageMoment (nullMass n) (labeledWalsh S) M a0 / p) ^ 2 +
        (1 - p) * (-messageMoment (nullMass n) (labeledWalsh S) M a0 / (1 - p)) ^ 2 = _
      field_simp [hp_pos.ne', h1p_pos.ne']
      ring
    unfold fourierEnergy
    simp_rw [henergy, ← sum_div]
    rw [div_le_one (mul_pos hp_pos h1p_pos), ← hf_norm]
    exact bessel_labeledWalsh (secrets n k) f

/-- Proposition 1(2): Exact value `F n k 1 = 1` whenever `k ≤ n`. -/
theorem F_one_eq_one {n k : ℕ} (hk : k ≤ n) : F n k 1 = 1 :=
  le_antisymm (F_one_le_one n k) (one_le_F hk le_rfl)

end

end InfoTheory.PaperProofs.SparseParityBlackboardThresholds
