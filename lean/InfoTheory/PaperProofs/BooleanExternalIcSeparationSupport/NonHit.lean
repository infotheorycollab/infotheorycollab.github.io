import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.Budgets
import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.Level
import InfoTheory.PaperProofs.BooleanExternalIcSeparationSupport.Likelihood

/-! Heavy-coordinate lists and the pseudorandomness of non-hit pairs of slices. -/

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.BooleanExternalIcSeparation

noncomputable section

section Energy

variable {n Ω : Type*} [Fintype n] [DecidableEq n] [Fintype Ω] [DecidableEq Ω]

/-- The `λ`-weighted Efron--Stein energy at coordinate `i`. -/
def coordEnergy (lam : ℝ) (F : (n → Ω) → ℝ) (i : n) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset n => i ∈ S), lam ^ S.card * normSq (esComp S F)

/-- Coordinates of energy more than `2^{-3H}`. -/
def heavyList (lam : ℝ) (H : ℕ) (F : (n → Ω) → ℝ) : Finset n :=
  Finset.univ.filter (fun i => ((2 : ℝ) ^ (3 * H))⁻¹ < coordEnergy lam F i)

theorem sum_coordEnergy (lam : ℝ) (F : (n → Ω) → ℝ) :
    (∑ i, coordEnergy lam F i) =
      ∑ S : Finset n, (S.card : ℝ) * lam ^ S.card * normSq (esComp S F) := by
  simp only [coordEnergy, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  ring

theorem card_mul_pow_le {lam : ℝ} (h0 : 0 ≤ lam) (h : lam ≤ 1 / 2) (d : ℕ) :
    (d : ℝ) * lam ^ d ≤ 1 := by
  have h1 : lam ^ d ≤ (1 / 2) ^ d := pow_le_pow_left₀ h0 h d
  have h2 : (d : ℝ) ≤ 2 ^ d := by exact_mod_cast d.lt_two_pow_self.le
  calc (d : ℝ) * lam ^ d ≤ 2 ^ d * (1 / 2) ^ d :=
        mul_le_mul h2 h1 (pow_nonneg h0 d) (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num

/-- The heavy list has fewer than `2^{4H}` elements. -/
theorem heavyList_card_lt [Nonempty Ω] {lam : ℝ} (h0 : 0 ≤ lam) (h : lam ≤ 1 / 2) (H : ℕ)
    (F : (n → Ω) → ℝ) (hF : mean F = 1) (hN : normSq F ≤ 2 ^ H) :
    (heavyList lam H F).card < 2 ^ (4 * H) := by
  have hempty : normSq (esComp ∅ F) = 1 := by
    rw [esComp_empty, hF]
    simp [normSq, l2Inner, mean_const]
  have hsum : (∑ i, coordEnergy lam F i) ≤ normSq F - 1 := by
    rw [sum_coordEnergy, parseval F, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅),
      ← Finset.add_sum_erase Finset.univ (fun S => normSq (esComp S F)) (Finset.mem_univ ∅),
      hempty]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add, add_sub_cancel_left]
    refine Finset.sum_le_sum fun S _ => ?_
    exact mul_le_of_le_one_left (normSq_nonneg _) (card_mul_pow_le h0 h _)
  have hnonneg (i : n) : 0 ≤ coordEnergy lam F i :=
    Finset.sum_nonneg fun S _ => mul_nonneg (pow_nonneg h0 _) (normSq_nonneg _)
  have hlow : ((heavyList lam H F).card : ℝ) * ((2 : ℝ) ^ (3 * H))⁻¹ ≤
      ∑ i, coordEnergy lam F i := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2.le).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hnonneg i)
  have h3 : ((heavyList lam H F).card : ℝ) * ((2 : ℝ) ^ (3 * H))⁻¹ < 2 ^ H := by linarith
  rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity), ← pow_add] at h3
  rw [show 4 * H = H + 3 * H by ring]
  exact_mod_cast h3

/-- Contribution of the sets meeting the fixed coordinates `J` of one side, when those
coordinates are light for the other side. -/
theorem fixed_contribution {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (B H : ℕ)
    (F G : (n → Ω) → ℝ) (hN : normSq F ≤ 2 ^ H) (V J : Finset n) (hJ : J.card ≤ B)
    (hlight : ∀ i ∈ V, i ∈ J → i ∉ heavyList lam H G) :
    (∑ S ∈ V.powerset.filter (fun S => ¬ Disjoint S J),
      lam ^ S.card * (l2Norm (esComp S F) * l2Norm (esComp S G))) ≤
        Real.sqrt B * ((2 : ℝ) ^ H)⁻¹ := by
  set 𝒮 := V.powerset.filter (fun S => ¬ Disjoint S J) with h𝒮
  have hGsum : (∑ S ∈ 𝒮, lam ^ S.card * normSq (esComp S G)) ≤ B * ((2 : ℝ) ^ (3 * H))⁻¹ := by
    have hnn (S : Finset n) : 0 ≤ lam ^ S.card * normSq (esComp S G) :=
      mul_nonneg (pow_nonneg h0 _) (normSq_nonneg _)
    calc _ ≤ ∑ S ∈ 𝒮, ∑ i ∈ V ∩ J, if i ∈ S then lam ^ S.card * normSq (esComp S G) else 0 := by
          refine Finset.sum_le_sum fun S hS => ?_
          obtain ⟨hSV, hSJ⟩ := Finset.mem_filter.mp hS
          obtain ⟨i, hiS, hiJ⟩ := Finset.not_disjoint_iff.mp hSJ
          have hi : i ∈ V ∩ J := Finset.mem_inter.mpr ⟨Finset.mem_powerset.mp hSV hiS, hiJ⟩
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun j _ => ?_) hi)
          · simp [hiS]
          · split_ifs
            · exact hnn S
            · exact le_rfl
      _ = ∑ i ∈ V ∩ J, ∑ S ∈ 𝒮, if i ∈ S then lam ^ S.card * normSq (esComp S G) else 0 :=
          Finset.sum_comm
      _ ≤ ∑ _i ∈ V ∩ J, ((2 : ℝ) ^ (3 * H))⁻¹ := by
          refine Finset.sum_le_sum fun i hi => ?_
          obtain ⟨hiV, hiJ⟩ := Finset.mem_inter.mp hi
          have hl : coordEnergy lam G i ≤ ((2 : ℝ) ^ (3 * H))⁻¹ := by
            by_contra hcon
            exact hlight i hiV hiJ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hcon⟩)
          refine le_trans ?_ hl
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun S _ _ => hnn S
          intro S hS
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hS).2⟩
      _ = ((V ∩ J).card : ℝ) * ((2 : ℝ) ^ (3 * H))⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans hJ
  have hFsum : (∑ S ∈ 𝒮, lam ^ S.card * normSq (esComp S F)) ≤ 2 ^ H := by
    refine le_trans ?_ hN
    rw [parseval F]
    refine (Finset.sum_le_sum fun S _ =>
      mul_le_of_le_one_left (normSq_nonneg _) (pow_le_one₀ h0 h1)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun S _ _ => normSq_nonneg _
  have hterm (S : Finset n) : lam ^ S.card * (l2Norm (esComp S F) * l2Norm (esComp S G)) =
      (Real.sqrt (lam ^ S.card) * l2Norm (esComp S F)) *
        (Real.sqrt (lam ^ S.card) * l2Norm (esComp S G)) := by
    have := Real.mul_self_sqrt (pow_nonneg h0 S.card)
    calc _ = (Real.sqrt (lam ^ S.card) * Real.sqrt (lam ^ S.card)) *
          (l2Norm (esComp S F) * l2Norm (esComp S G)) := by rw [this]
      _ = _ := by ring
  have hsq (S : Finset n) (K : (n → Ω) → ℝ) :
      (Real.sqrt (lam ^ S.card) * l2Norm (esComp S K)) ^ 2 =
        lam ^ S.card * normSq (esComp S K) := by
    rw [mul_pow, Real.sq_sqrt (pow_nonneg h0 _), l2Norm_sq]
  simp only [hterm]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  simp only [hsq]
  calc _ ≤ Real.sqrt (2 ^ H) * Real.sqrt (B * ((2 : ℝ) ^ (3 * H))⁻¹) :=
        mul_le_mul (Real.sqrt_le_sqrt hFsum) (Real.sqrt_le_sqrt hGsum) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = Real.sqrt (B * (((2 : ℝ) ^ H)⁻¹) ^ 2) := by
        rw [← Real.sqrt_mul (by positivity)]
        congr 1
        rw [show 3 * H = H + 2 * H by ring, pow_add, pow_mul' (2 : ℝ) 2 H]
        field_simp
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- Contribution of the sets avoiding both fixed coordinate sets. -/
theorem free_contribution {lam R : ℝ} (h0 : 0 ≤ lam) (hR : 0 ≤ R) (hlam : lam * R ≤ 1 / 64)
    (F G : (n → Ω) → ℝ) (JF JG : Finset n)
    (hF : ∀ d, 1 ≤ d → (∑ S ∈ Finset.univ.filter (fun S : Finset n => S.card = d ∧ Disjoint S JF),
      normSq (esComp S F)) ≤ R ^ d)
    (hG : ∀ d, 1 ≤ d → (∑ S ∈ Finset.univ.filter (fun S : Finset n => S.card = d ∧ Disjoint S JG),
      normSq (esComp S G)) ≤ R ^ d) (𝒮 : Finset (Finset n))
    (h𝒮 : ∀ S ∈ 𝒮, S.Nonempty ∧ Disjoint S JF ∧ Disjoint S JG) :
    (∑ S ∈ 𝒮, lam ^ S.card * (l2Norm (esComp S F) * l2Norm (esComp S G))) ≤ 1 / 63 := by
  have hmaps : ∀ S ∈ 𝒮, S.card - 1 ∈ Finset.range (Fintype.card n + 1) := fun S _ =>
    Finset.mem_range.mpr (by have := S.card_le_univ; omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hlevel (d : ℕ) : (∑ S ∈ 𝒮.filter (fun S => S.card - 1 = d),
      lam ^ S.card * (l2Norm (esComp S F) * l2Norm (esComp S G))) ≤ (1 / 64) ^ (d + 1) := by
    have hcard (S : Finset n) (hS : S ∈ 𝒮.filter (fun S => S.card - 1 = d)) :
        S.card = d + 1 := by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hS
      have := (h𝒮 S h1).1.card_pos
      omega
    have hb (K : (n → Ω) → ℝ) (J : Finset n) (hJ : ∀ S ∈ 𝒮, Disjoint S J)
        (hK : (∑ S ∈ Finset.univ.filter (fun S : Finset n => S.card = d + 1 ∧ Disjoint S J),
          normSq (esComp S K)) ≤ R ^ (d + 1)) :
        Real.sqrt (∑ S ∈ 𝒮.filter (fun S => S.card - 1 = d), l2Norm (esComp S K) ^ 2) ≤
          Real.sqrt (R ^ (d + 1)) := by
      refine Real.sqrt_le_sqrt (le_trans ?_ hK)
      simp only [l2Norm_sq]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun S _ _ => normSq_nonneg _
      intro S hS
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard S hS,
        hJ S (Finset.mem_filter.mp hS).1⟩
    calc _ = lam ^ (d + 1) * ∑ S ∈ 𝒮.filter (fun S => S.card - 1 = d),
          l2Norm (esComp S F) * l2Norm (esComp S G) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun S hS => by rw [hcard S hS]
      _ ≤ lam ^ (d + 1) * (Real.sqrt (R ^ (d + 1)) * Real.sqrt (R ^ (d + 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg h0 _)
          refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
          exact mul_le_mul (hb F JF (fun S hS => (h𝒮 S hS).2.1) (hF _ (by omega)))
            (hb G JG (fun S hS => (h𝒮 S hS).2.2) (hG _ (by omega))) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = (lam * R) ^ (d + 1) := by
          rw [Real.mul_self_sqrt (pow_nonneg hR _), mul_pow]
      _ ≤ _ := pow_le_pow_left₀ (mul_nonneg h0 hR) hlam _
  refine (Finset.sum_le_sum fun d _ => hlevel d).trans ?_
  have hgeom (N : ℕ) : (∑ d ∈ Finset.range N, (1 / 64 : ℝ) ^ (d + 1)) =
      1 / 63 * (1 - (1 / 64) ^ N) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hgeom]
  have : (0 : ℝ) ≤ (1 / 64) ^ (Fintype.card n + 1) := by positivity
  linarith

end Energy

section NonHit

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : Type} [Fintype n] [DecidableEq n]

theorem gadgetNorm_le_half (hq : 2 ≤ Fintype.card ι) : gadgetNorm ι ≤ 1 / 2 := by
  have h : gadgetNorm ι ≤ (2 : ℝ) ^ (-1 : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hq
    linarith
  rwa [Real.rpow_neg_one, ← one_div] at h

/-- The locally computable heavy-coordinate list of a slice, `H = (q+2)B`. -/
def Slice.heavy (B : ℕ) (P : Slice n (GadgetInput ι)) : Finset n :=
  heavyList (gadgetNorm ι) ((Fintype.card ι + 2) * B) P.normalized

/-- Two slices hit `V` if a valid coordinate is fixed by one side and heavy for the other. -/
def IsHit (B : ℕ) (V : Finset n) (P Q : Slice n (GadgetInput ι)) : Prop :=
  (V ∩ ((P.J ∩ Q.heavy B) ∪ (Q.J ∩ P.heavy B))).Nonempty

/-- Lemma 4(a): the heavy list of a slice has fewer than `2^{4H}` elements. -/
theorem heavy_card_lt (hq : 2 ≤ Fintype.card ι) {B : ℕ} {P : Slice n (GadgetInput ι)}
    (hP : GoodSlice B P) : (P.heavy B).card < 2 ^ (4 * ((Fintype.card ι + 2) * B)) :=
  heavyList_card_lt gadgetNorm_pos.le (gadgetNorm_le_half hq) _ _ hP.mean_normalized
    (hP.normSq_le _ gadgetInput_card)

/-- Lemma 4(b): a non-hit pair of slices cannot distinguish the planted laws from the null law. -/
theorem nonhit_bound {C₀ : ℝ} (hC₀ : 0 < C₀) (hlevel : LevelConstant C₀)
    (hq : 2 ≤ Fintype.card ι) (D : ℕ)
    (hspec : 64 * C₀ * ((D + 16 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2))
    {P Q : Slice n (GadgetInput ι)} (hP : GoodSlice (D + 16) P) (hQ : GoodSlice (D + 16) Q)
    (V : Finset n) (hV : ¬ IsHit (D + 16) V P Q) (z : ZMod 2) :
    |nullMean (fun U W => P.normalized U * Q.normalized W * plantedLikelihood V U W z) - 1| <
      1 / 16 := by
  set B := D + 16 with hB
  set H := (Fintype.card ι + 2) * B with hH
  have hlam0 := (gadgetNorm_pos (ι := ι)).le
  have hlam := gadgetNorm_le_half hq
  have hBpos : (0 : ℝ) < B := by rw [hB]; positivity
  have hmul : gadgetNorm ι * (C₀ * B) ≤ 1 / 64 := by
    have h1 : gadgetNorm ι = ((2 : ℝ) ^ ((Fintype.card ι : ℝ) / 2))⁻¹ := by
      rw [gadgetNorm, neg_div, Real.rpow_neg two_pos.le]
    rw [h1, inv_mul_le_iff₀ (Real.rpow_pos_of_pos two_pos _)]
    linarith
  have hnot (i : n) (hi : i ∈ V) : ¬ (i ∈ P.J ∧ i ∈ Q.heavy B) ∧ ¬ (i ∈ Q.J ∧ i ∈ P.heavy B) := by
    constructor
    · intro h
      exact hV ⟨i, by simp [hi, h.1, h.2]⟩
    · intro h
      exact hV ⟨i, by simp [hi, h.1, h.2]⟩
  refine (likelihood_abs_bound V z _ _ hP.mean_normalized hQ.mean_normalized).trans_lt ?_
  have h1 := fixed_contribution hlam0 (hlam.trans (by norm_num)) B H P.normalized Q.normalized
    (hP.normSq_le _ gadgetInput_card) V P.J hP.card_le
    (fun i hi hiJ hh => (hnot i hi).1 ⟨hiJ, hh⟩)
  have h2 := fixed_contribution hlam0 (hlam.trans (by norm_num)) B H Q.normalized P.normalized
    (hQ.normSq_le _ gadgetInput_card) V Q.J hQ.card_le
    (fun i hi hiJ hh => (hnot i hi).2 ⟨hiJ, hh⟩)
  have h3 := free_contribution hlam0 (mul_pos hC₀ hBpos).le hmul P.normalized Q.normalized
    P.J Q.J (hlevel n _ D P hP) (hlevel n _ D Q hQ)
    ((V.powerset.erase ∅).filter (fun S => Disjoint S P.J ∧ Disjoint S Q.J)) (by
      intro S hS
      obtain ⟨hS1, hS2⟩ := Finset.mem_filter.mp hS
      exact ⟨Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hS1), hS2⟩)
  have hcomm (S : Finset n) : gadgetNorm ι ^ S.card *
      (l2Norm (esComp S Q.normalized) * l2Norm (esComp S P.normalized)) =
      gadgetNorm ι ^ S.card *
        (l2Norm (esComp S P.normalized) * l2Norm (esComp S Q.normalized)) := by ring
  simp only [hcomm] at h2
  have hnn (S : Finset n) : 0 ≤ gadgetNorm ι ^ S.card *
      (l2Norm (esComp S P.normalized) * l2Norm (esComp S Q.normalized)) :=
    mul_nonneg (pow_nonneg hlam0 _) (mul_nonneg (l2Norm_nonneg _) (l2Norm_nonneg _))
  have hsplit : (∑ S ∈ V.powerset.erase ∅, gadgetNorm ι ^ S.card *
      (l2Norm (esComp S P.normalized) * l2Norm (esComp S Q.normalized))) ≤
      1 / 63 + Real.sqrt B * ((2 : ℝ) ^ H)⁻¹ + Real.sqrt B * ((2 : ℝ) ^ H)⁻¹ := by
    refine le_trans ?_ (add_le_add (add_le_add h3 h1) h2)
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
    have hs (f : Finset n → ℝ) (hf : ∀ S, 0 ≤ f S) :
        (∑ S ∈ V.powerset.erase ∅, f S) ≤ ∑ S ∈ V.powerset, f S :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun S _ _ => hf S
    refine le_trans ?_ (add_le_add (add_le_add le_rfl
      (hs (fun S => if ¬ Disjoint S P.J then _ else 0)
        (fun S => by split_ifs <;> [exact le_rfl; exact hnn S])))
      (hs (fun S => if ¬ Disjoint S Q.J then _ else 0)
        (fun S => by split_ifs <;> [exact le_rfl; exact hnn S])))
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    have := hnn S
    by_cases ha : Disjoint S P.J <;> by_cases hb : Disjoint S Q.J <;> simp [ha, hb] <;> linarith
  have hs := (scalar_small_error B H (by omega) (by
    rw [hH]
    exact Nat.mul_le_mul_right _ (by omega))).1
  linarith

end NonHit

end

end InfoTheory.PaperProofs.BooleanExternalIcSeparation
