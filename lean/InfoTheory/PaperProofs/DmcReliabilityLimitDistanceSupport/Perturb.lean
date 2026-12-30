import InfoTheory.PaperProofs.DmcReliabilityLimitDistanceSupport.Basic

/-!
# Proposition 2(b): channel perturbation of both reliability branches
-/

open scoped BigOperators
open Filter Topology Set

namespace InfoTheory.PaperProofs.DmcReliabilityLimitDistance

open InfoTheory InfoTheory.Problems.DmcReliabilityLimitExistence

variable {α β : Type*} [Fintype α] [Fintype β]

/-- `a_{V,W} = min_{x,y} log₂ (V(y|x)/W(y|x))`. -/
noncomputable def aVW [Nonempty α] [Nonempty β] (V W : DMC α β) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun p : α × β => Real.logb 2 (V.trans p.1 p.2 / W.trans p.1 p.2))

/-- `b_{V,W} = max_{x,y} log₂ (V(y|x)/W(y|x))`. -/
noncomputable def bVW [Nonempty α] [Nonempty β] (V W : DMC α β) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : α × β => Real.logb 2 (V.trans p.1 p.2 / W.trans p.1 p.2))

section

variable [Nonempty α] [Nonempty β] (V W : DMC α β) (hV : V.IsPositive) (hW : W.IsPositive)
include hV hW

lemma trans_bounds (x : α) (y : β) :
    (2 : ℝ) ^ aVW V W * W.trans x y ≤ V.trans x y ∧ V.trans x y ≤ (2 : ℝ) ^ bVW V W * W.trans x y := by
  have hv := hV x y; have hw := hW x y
  have hr : (2 : ℝ) ^ Real.logb 2 (V.trans x y / W.trans x y) = V.trans x y / W.trans x y :=
    Real.rpow_logb (by norm_num) (by norm_num) (div_pos hv hw)
  have ha : aVW V W ≤ Real.logb 2 (V.trans x y / W.trans x y) :=
    Finset.inf'_le (fun p : α × β => Real.logb 2 (V.trans p.1 p.2 / W.trans p.1 p.2))
      (Finset.mem_univ (x, y))
  have hb : Real.logb 2 (V.trans x y / W.trans x y) ≤ bVW V W :=
    Finset.le_sup' (fun p : α × β => Real.logb 2 (V.trans p.1 p.2 / W.trans p.1 p.2))
      (Finset.mem_univ (x, y))
  have h1 := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) ha
  have h2 := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hb
  rw [hr] at h1 h2
  constructor
  · rw [le_div_iff₀ hw] at h1; linarith
  · rw [div_le_iff₀ hw] at h2; linarith

lemma power_bounds {n : ℕ} (u : Fin n → α) (y : Fin n → β) :
    (2 : ℝ) ^ ((n : ℝ) * aVW V W) * law W u y ≤ law V u y ∧
      law V u y ≤ (2 : ℝ) ^ ((n : ℝ) * bVW V W) * law W u y := by
  have hpow : ∀ t : ℝ, (2 : ℝ) ^ ((n : ℝ) * t) = ∏ _i : Fin n, (2 : ℝ) ^ t := by
    intro t
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num), mul_comm]
  simp only [law, DMC.power]
  rw [hpow, hpow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  constructor
  · exact Finset.prod_le_prod₀ (fun i _ => by have := hW (u i) (y i); positivity)
      (fun i _ => (trans_bounds V W hV hW _ _).1)
  · exact Finset.prod_le_prod₀ (fun i _ => V.nonneg _ _) (fun i _ => (trans_bounds V W hV hW _ _).2)

lemma dmcMinError_bounds [DecidableEq β] (n M : ℕ) :
    (2 : ℝ) ^ ((n : ℝ) * aVW V W) * dmcMinError W n M ≤ dmcMinError V n M ∧
      dmcMinError V n M ≤ (2 : ℝ) ^ ((n : ℝ) * bVW V W) * dmcMinError W n M := by
  have hcode : ∀ enc dec, (2 : ℝ) ^ ((n : ℝ) * aVW V W) * dmcAvgError W n M enc dec ≤
      dmcAvgError V n M enc dec ∧ dmcAvgError V n M enc dec ≤
        (2 : ℝ) ^ ((n : ℝ) * bVW V W) * dmcAvgError W n M enc dec := by
    intro enc dec
    unfold dmcAvgError
    split_ifs
    · simp
    · constructor
      · rw [← mul_assoc, mul_comm _ ((1 : ℝ) / M), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        split_ifs
        · exact (power_bounds V W hV hW (enc m) y).1
        · simp
      · rw [← mul_assoc, mul_comm _ ((1 : ℝ) / M), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        split_ifs
        · exact (power_bounds V W hV hW (enc m) y).2
        · simp
  have hbdd : ∀ U : DMC α β, BddBelow { e : ℝ | ∃ (enc : Fin M → Fin n → α)
      (dec : (Fin n → β) → Fin M), e = dmcAvgError U n M enc dec } := by
    intro U
    refine ⟨0, ?_⟩
    rintro _ ⟨enc, dec, rfl⟩
    unfold dmcAvgError
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun y _ =>
        by split_ifs; exact (U.power n).nonneg _ _; exact le_rfl)
  rcases Nat.eq_zero_or_pos M with hM0 | hMpos
  · subst hM0
    have : ∀ U : DMC α β, dmcMinError U n 0 = 0 := by
      intro U
      unfold dmcMinError
      have : { e : ℝ | ∃ (enc : Fin 0 → Fin n → α) (dec : (Fin n → β) → Fin 0),
          e = dmcAvgError U n 0 enc dec } = ∅ := by
        ext e; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨enc, dec, -⟩
        exact (dec (fun _ => Classical.arbitrary β)).elim0
      rw [this, Real.sInf_empty]
    simp [this]
  have hne' : ∀ U : DMC α β, ({ e : ℝ | ∃ (enc : Fin M → Fin n → α) (dec : (Fin n → β) → Fin M),
      e = dmcAvgError U n M enc dec }).Nonempty := fun U =>
    ⟨_, fun _ _ => Classical.arbitrary α, fun _ => ⟨0, hMpos⟩, rfl⟩
  have hk : ∀ t : ℝ, 0 < (2 : ℝ) ^ ((n : ℝ) * t) := fun t => by positivity
  unfold dmcMinError
  constructor
  · refine le_csInf (hne' V) ?_
    rintro _ ⟨enc, dec, rfl⟩
    exact (mul_le_mul_of_nonneg_left (csInf_le (hbdd W) ⟨enc, dec, rfl⟩) (hk _).le).trans
      (hcode enc dec).1
  · refine le_trans ?_ (le_of_eq (mul_comm _ _))
    rw [← div_le_iff₀ (hk _)]
    refine le_csInf (hne' W) ?_
    rintro _ ⟨enc, dec, rfl⟩
    rw [div_le_iff₀ (hk _)]
    exact (csInf_le (hbdd V) ⟨enc, dec, rfl⟩).trans ((hcode enc dec).2.trans (le_of_eq (mul_comm _ _)))

lemma en_bounds_perturb [DecidableEq β] {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 1 ≤ n) :
    en W R n - bVW V W ≤ en V R n ∧ en V R n ≤ en W R n - aVW V W := by
  have hM := two_le_Mn hn hR
  haveI : NeZero (Mn n R) := ⟨by omega⟩
  have hPV := dmcMinError_pos V hV (n := n) hM
  have hPW := dmcMinError_pos W hW (n := n) hM
  obtain ⟨h1, h2⟩ := dmcMinError_bounds V W hV hW n (Mn n R)
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have l1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
  have l2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hPV h2
  rw [Real.logb_mul (by positivity) hPW.ne', Real.logb_rpow (by norm_num) (by norm_num)] at l1 l2
  unfold en
  constructor
  · rw [← sub_nonneg]
    have : -Real.logb 2 (dmcMinError V n (Mn n R)) / n - (-Real.logb 2 (dmcMinError W n (Mn n R)) / n
        - bVW V W) = ((n : ℝ) * bVW V W + Real.logb 2 (dmcMinError W n (Mn n R)) -
          Real.logb 2 (dmcMinError V n (Mn n R))) / n := by field_simp; ring
    rw [this]; exact div_nonneg (by linarith) hn_r.le
  · rw [← sub_nonneg]
    have : -Real.logb 2 (dmcMinError W n (Mn n R)) / n - aVW V W -
        -Real.logb 2 (dmcMinError V n (Mn n R)) / n = (Real.logb 2 (dmcMinError V n (Mn n R)) -
          ((n : ℝ) * aVW V W + Real.logb 2 (dmcMinError W n (Mn n R)))) / n := by field_simp; ring
    rw [this]; exact div_nonneg (by linarith) hn_r.le

/-- **Proposition 2(b)** (channel perturbation). -/
theorem channel_perturbation [DecidableEq β] {R : ℝ} (hR : 0 < R) :
    (-bVW V W ≤ reliabilityFunction V R - reliabilityFunction W R ∧
      reliabilityFunction V R - reliabilityFunction W R ≤ -aVW V W) ∧
    (-bVW V W ≤ upperReliabilityFunction V R - upperReliabilityFunction W R ∧
      upperReliabilityFunction V R - upperReliabilityFunction W R ≤ -aVW V W) ∧
    |(upperReliabilityFunction V R - reliabilityFunction V R) -
      (upperReliabilityFunction W R - reliabilityFunction W R)| ≤ bVW V W - aVW V W := by
  rw [reliabilityFunction_eq_liminf V hV hR, reliabilityFunction_eq_liminf W hW hR,
    upperReliabilityFunction_eq_limsup V hV hR, upperReliabilityFunction_eq_limsup W hW hR]
  obtain ⟨bV1, bV2⟩ := isBounded_en V hV hR
  obtain ⟨bW1, bW2⟩ := isBounded_en W hW hR
  have ev : ∀ {p : ℕ → Prop}, (∀ n, 1 ≤ n → p n) → ∀ᶠ n in atTop, p n :=
    fun h => eventually_atTop.2 ⟨1, h⟩
  have hb := fun n (hn : 1 ≤ n) => en_bounds_perturb V W hV hW hR hn
  have shift : ∀ c : ℝ, IsBoundedUnder (· ≤ ·) atTop (fun n => en W R n + c) ∧
      IsBoundedUnder (· ≥ ·) atTop (fun n => en W R n + c) := by
    intro c
    obtain ⟨K1, hK1⟩ := bW1
    obtain ⟨K2, hK2⟩ := bW2
    refine ⟨⟨K1 + c, eventually_map.2 ?_⟩, ⟨K2 + c, eventually_map.2 ?_⟩⟩
    · filter_upwards [eventually_map.1 hK1] with n hn
      linarith
    · filter_upwards [eventually_map.1 hK2] with n hn
      linarith
  have li1 : liminf (fun n => en W R n + -bVW V W) atTop ≤ liminf (en V R) atTop :=
    liminf_le_liminf (ev fun n hn => by linarith [(hb n hn).1]) (shift _).2
      bV1.isCoboundedUnder_flip
  have li2 : liminf (en V R) atTop ≤ liminf (fun n => en W R n + -aVW V W) atTop :=
    liminf_le_liminf (ev fun n hn => by linarith [(hb n hn).2]) bV2
      (shift _).1.isCoboundedUnder_flip
  have ls1 : limsup (fun n => en W R n + -bVW V W) atTop ≤ limsup (en V R) atTop :=
    limsup_le_limsup (ev fun n hn => by linarith [(hb n hn).1]) (shift _).2.isCoboundedUnder_flip
      bV1
  have ls2 : limsup (en V R) atTop ≤ limsup (fun n => en W R n + -aVW V W) atTop :=
    limsup_le_limsup (ev fun n hn => by linarith [(hb n hn).2]) bV2.isCoboundedUnder_flip
      (shift _).1
  rw [liminf_add_const atTop _ _ bW1.isCoboundedUnder_flip bW2] at li1 li2
  rw [limsup_add_const atTop _ _ bW1 bW2.isCoboundedUnder_flip] at ls1 ls2
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_⟩
  rw [abs_le]; constructor <;> linarith

end

end InfoTheory.PaperProofs.DmcReliabilityLimitDistance
