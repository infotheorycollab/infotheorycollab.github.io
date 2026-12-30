import InfoTheory.PaperProofs.LessNoisyBcFourReceiversSupport.Interleave
import InfoTheory.PaperProofs.LessNoisyFourChainE

/-! Channels that reveal or scramble the input, and explicit chains beyond interleavability. -/

noncomputable section
namespace InfoTheory.PaperProofs.LessNoisyBcFourReceivers
open InfoTheory.Problems.LessNoisyBcFourReceivers InfoTheory.Bridge Set Filter Topology

variable {X Y Z Y₁ Y₂ Y₃ Y₄ D : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype Y₁]
  [Fintype Y₂] [Fintype Y₃] [Fintype Y₄] [Fintype D]

/-- Up to relabeling, `A` delivers the input with probability `1-e`, and otherwise passes it
through a BSC with crossover `r`; the output shows which case occurred. -/
def IsEBSC (A : DMC Bool Y) (e r : ℝ) : Prop := (0 ≤ e ∧ e ≤ 1) ∧ (0 ≤ r ∧ r ≤ 1/2) ∧
  ∃ i : Bool × Bool ≃ Y, ∀ x z, A.trans x (i (true, z)) = (if x = z then 1 - e else 0) ∧
    A.trans x (i (false, z)) = e * (if x = z then 1 - r else r)

lemma isBSC_bsc {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1/2) (h : p ≤ 1) : IsBSC (bsc p h0 h) p :=
  ⟨h0, h1, Equiv.refl _, fun _ _ => rfl⟩

lemma isErasure_bec {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) : IsErasure (bec e h0 h1) (1 - e) := by
  refine ⟨Equiv.refl _, fun _ => ?_, fun x z => ?_⟩
  · simp [bec]
  · simp only [bec, Equiv.refl_apply]
    split_ifs <;> rfl

/-- The profile of the flagged channel is a mixture. -/
lemma prof_ebsc {A : DMC Bool Y} {e r : ℝ} (h : IsEBSC A e r) {v : Bool → ℝ} (hv : 0 ≤ v) :
    prof A v = (1 - e) * ent v + e * prof (bsc r h.2.1.1 (by linarith [h.2.1.2])) v := by
  obtain ⟨⟨e0, e1⟩, ⟨r0, r1⟩, i, hi⟩ := h
  set B := bsc r r0 (by linarith) with hB
  have hBt (x z) : (if x = z then 1 - r else r) = B.trans x z := rfl
  simp only [hBt] at hi
  have o1 (z : Bool) : out A v (i (true, z)) = (1 - e) * v z := by
    simp only [out, (hi _ _).1]
    rw [Finset.sum_eq_single z]
    · simp [mul_comm]
    · intro b _ hb; simp [hb]
    · simp
  have o2 (z : Bool) : out A v (i (false, z)) = e * out B v z := by
    simp only [out, (hi _ _).2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have r' (x : Bool) : ∑ y, negPLogP (A.trans x y) =
      negPLogP (1 - e) + (e * ∑ z, negPLogP (B.trans x z) + negPLogP e) := by
    rw [← i.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [(hi _ _).1, (hi _ _).2]
    rw [sum_ph_mul e0 (B.nonneg x), B.sum_one, one_mul]
    congr 1
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb; simp [hb.symm, negPLogP]
    · simp
  unfold prof ent
  rw [← i.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [o1, o2, r']
  rw [sum_ph_mul (by linarith) hv, sum_ph_mul e0 (out_nonneg B hv), out_total]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_left_comm _ e, ← Finset.mul_sum]
  ring

/-- Contraction constant of the flagged channel. -/
lemma sdpi_ebsc {A : DMC Bool Y} {e r : ℝ} (h : IsEBSC A e r) :
    IsSDPI A ((1 - e) + e * (1 - 2*r)^2) := by
  apply sdpi_of_sup
  intro D _ u hu
  have B := sup_ent_sub_bsc (isBSC_bsc h.2.1.1 h.2.1.2 (by linarith [h.2.1.2])) le_rfl D u hu
  have := mul_nonneg h.1.1 B
  unfold gap at this ⊢
  beta_reduce at this ⊢
  rw [prof_ebsc h (Finset.sum_nonneg fun d _ => hu d)]
  simp only [prof_ebsc h (hu _)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at this ⊢
  linarith

lemma ln_ebsc_erasure {A : DMC Bool Y} {B : DMC Bool Z} {e r : ℝ} (hA : IsEBSC A e r)
    (hB : IsErasure B (1 - e)) : IsLessNoisy A B := by
  apply ln_of_sup
  intro D _ u hu
  have := mul_nonneg hA.1.1 (prof_sup (bsc r hA.2.1.1 (by linarith [hA.2.1.2])) D u hu)
  unfold gap at this ⊢
  beta_reduce at this ⊢
  rw [prof_ebsc hA (Finset.sum_nonneg fun d _ => hu d),
    prof_erasure hB (Finset.sum_nonneg fun d _ => hu d)]
  simp only [prof_ebsc hA (hu _), prof_erasure hB (hu _)]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at this ⊢
  linarith

lemma phi_ebsc {A : DMC Bool Y} {e r : ℝ} (h : IsEBSC A e r) :
    Phi A 1 = (1 - e) + e * (1 - 2*r)^2 := by
  obtain ⟨⟨e0, e1⟩, _, i, hi⟩ := h
  have g (a b : ℝ) (h : a + b ≠ 0 ∨ (a = 0 ∧ b = 0)) :
      (a + b)/2 * ((a - b)/(a + b))^2 = (a - b)^2 / (2 * (a + b)) := by
    rcases h with h | ⟨rfl, rfl⟩
    · field_simp
    · simp
  unfold Phi Mu del
  simp only [sub_self, zero_mul, sub_zero, div_one]
  rw [← i.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, (hi _ _).1, (hi _ _).2, Bool.false_eq_true, Bool.true_eq_false,
    if_true, if_false]
  rcases eq_or_ne e 1 with k | k
  · subst k
    simp only [sub_self, add_zero, zero_div, zero_mul, zero_add, one_mul]
    rw [show r + (1 - r) = 1 by ring, show 1 - r + r = 1 by ring]
    ring
  · have n : 1 - e ≠ 0 := sub_ne_zero.mpr k.symm
    have a1 : (0 - (1 - e)) / (0 + (1 - e)) = -1 := by rw [zero_sub, zero_add, neg_div, div_self n]
    have a2 : (1 - e - 0) / (1 - e + 0) = 1 := by rw [sub_zero, add_zero, div_self n]
    rw [a1, a2]
    rcases eq_or_ne e 0 with j | j
    · subst j; norm_num
    · have b1 : (e * r - e * (1 - r)) / (e * r + e * (1 - r)) = -(1 - 2*r) := by
        rw [show e * r + e * (1 - r) = e by ring]; field_simp; ring
      have b2 : (e * (1 - r) - e * r) / (e * (1 - r) + e * r) = 1 - 2*r := by
        rw [show e * (1 - r) + e * r = e by ring]; field_simp; ring
      rw [b1, b2]
      ring

/-- **Flagged family.** Capacity converse for `(EBSC(e,r), BEC(e), BSC(p₃), Y₄)`. -/
theorem converse_ebsc (W : BroadcastChannel4 Bool Y₁ Y₂ Y₃ Y₄) {e r p : ℝ}
    (h1 : IsEBSC (bc4Marg1 W) e r) (h2 : IsErasure (bc4Marg2 W) (1 - e))
    (h3 : IsBSC (bc4Marg3 W) p) (h34 : IsLessNoisy (bc4Marg3 W) (bc4Marg4 W)) (he : e < 1)
    (hc : max ((1 - 2*p) - (1 - e)) 0 * (e * (1 - 2*r)^2) ≤ (1 - e) * ((1 - e) - (1 - 2*p)^2)) :
    IsLessNoisyChain4 W ∧ bc4CapacityRegion W ⊆ supCoding4Region W := by
  have m0 : 0 < 1 - e := by linarith
  have b0 : 0 ≤ e * (1 - 2*r)^2 := mul_nonneg h1.1.1 (sq_nonneg _)
  have hd : (1 - 2*p)^2 ≤ 1 - e := by
    have a := (mul_nonneg (le_max_right ((1 - 2*p) - (1 - e)) 0) b0).trans hc
    have := nonneg_of_mul_nonneg_right a m0
    linarith
  have hW : IsLessNoisyChain4 W := ⟨ln_ebsc_erasure h1 h2, ln_erasure_bsc h2 h3 hd, h34⟩
  refine ⟨hW, converse_erasure W hW m0 h2 (sdpi_ebsc h1) (sdpi_bsc h3) (doeblin_bsc h3) ?_⟩
  rwa [show (1 - e) + e * (1 - 2*r)^2 - (1 - e) = e * (1 - 2*r)^2 by ring, max_eq_left b0]

/-- Data processing: every channel has contraction constant one. -/
lemma sdpi_one (A : DMC X Y) : IsSDPI A 1 := by
  classical
  intro k P
  let I : DMC X X := ⟨fun x z => if x = z then 1 else 0, fun x z => by split_ifs <;> norm_num,
    fun x => by simp⟩
  have h := ln_of_degraded (A := I) (B := A) ⟨A, fun x z => by simp [I]⟩ k P
  have e : mutualInfo (auxOutputJoint I P) = mutualInfo P := by
    rw [← mi_dist, ← mi_dist]
    congr 1
    funext u x
    simp [auxOutputJoint, I]
  rw [e] at h
  linarith

/-- A receiver that is noisier than an erasure channel inherits its contraction constant. -/
lemma sdpi_of_ln {A : DMC X Y} {B : DMC X Z} {m : ℝ} (hA : IsErasure A m) (h : IsLessNoisy A B) :
    IsSDPI B m := by
  intro k P
  refine (h k P).trans (le_of_eq ?_)
  have e : mutualInfo (auxOutputJoint A P) = mi (fun i => out A fun x => P.pmf (i, x)) := by
    rw [← mi_dist]; rfl
  have nn (i : Fin k) : 0 ≤ fun x => P.pmf (i, x) := fun x => P.nonneg _
  rw [e, ← gap_prof, ← mi_dist, ← gap_ent]
  unfold gap
  rw [prof_erasure hA (Finset.sum_nonneg fun i _ => nn i)]
  simp only [prof_erasure hA (nn _), ← Finset.mul_sum, ← mul_sub]

/-- **Arbitrary first receiver.** If receiver 2 is an erasure channel with survival probability
`m ≥ θ/(1 + θ - η)`, where `η` and `θ` are a contraction and a Doeblin constant of receiver 3,
superposition coding is optimal whatever the first and the last receivers are. -/
theorem converse_any_top (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) (hW : IsLessNoisyChain4 W)
    {m η θ : ℝ} (hm : 0 < m) (e2 : IsErasure (bc4Marg2 W) m) (s3 : IsSDPI (bc4Marg3 W) η)
    (d3 : IsDoeblin (bc4Marg3 W) θ) (hc : θ ≤ m * (1 + θ - η)) :
    bc4CapacityRegion W ⊆ supCoding4Region W := by
  rcases le_total θ m with h | h
  · refine converse_erasure W hW hm e2 (sdpi_one _) (sdpi_of_ln e2 hW.2.1) d3 ?_
    rw [max_eq_right (by linarith : θ - m ≤ 0)]
    simp
  · refine converse_erasure W hW hm e2 (sdpi_one _) s3 d3 ?_
    have m1 : m ≤ 1 := h.trans d3.2.1
    rw [max_eq_left (by linarith : 0 ≤ θ - m), max_eq_left (by linarith : 0 ≤ 1 - m)]
    linarith

/-- The rational dual certificate shared by both chains. -/
lemma certificate : ∀ d : ℝ, 0 ≤ d → d < 1 →
    0 ≤ hub (2/5) d - (22/25) * d^2 + (47/1000) * d^2 / (1 - d^2) :=
  fun d h0 h1 => LessNoisyFourChainE.dualF_nonneg_E d h0 h1

/-- Value of the certificate for the parameters of the last three receivers. -/
def certValue (m p₃ p₄ : ℝ) : ℝ := m * (1 - 2/5)^2 + (22/25) * (1 - 2*p₄)^2 -
  (47/1000) * ((1 - 2*p₃)^2 / (1 - (1 - 2*p₃)^2))

theorem not_interleavable {W₁ : DMC Bool Y₁} {W₂ : DMC Bool Y₂} {W₃ : DMC Bool Y₃}
    {W₄ : DMC Bool Y₄} {m p₃ p₄ : ℝ} (e2 : IsErasure W₂ m) (b3 : IsBSC W₃ p₃) (h3 : 0 < p₃)
    (b4 : IsBSC W₄ p₄) (h : Phi W₁ 1 < certValue m p₃ p₄) : ¬ IsInterleavable W₁ W₂ W₃ W₄ :=
  fun hI => absurd (interleavable_bound e2 b3 h3 b4 hI (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) certificate) (not_le.mpr h)

/-- **Chain B.** `(BEC(33/100), BEC(7/20), BSC(1/10), BSC(21/200))` is a less-noisy chain that is
not interleavable, and superposition coding is optimal for it. -/
theorem chain_B (W : BroadcastChannel4 Bool Y₁ Y₂ Y₃ Y₄)
    (h1 : IsErasure (bc4Marg1 W) (67/100)) (h2 : IsErasure (bc4Marg2 W) (13/20))
    (h3 : IsBSC (bc4Marg3 W) (1/10)) (h4 : IsBSC (bc4Marg4 W) (21/200)) :
    IsLessNoisyChain4 W ∧
    ¬ IsInterleavable (bc4Marg1 W) (bc4Marg2 W) (bc4Marg3 W) (bc4Marg4 W) ∧
    bc4CapacityRegion W ⊆ supCoding4Region W := by
  have hW : IsLessNoisyChain4 W := ⟨ln_of_degraded (degraded_erasure h1 h2 (by norm_num)),
    ln_erasure_bsc h2 h3 (by norm_num), ln_of_degraded (degraded_bsc h3 h4 (by norm_num))⟩
  refine ⟨hW, not_interleavable h2 h3 (by norm_num) h4 ?_,
    converse_bec_bsc W hW (Or.inl ⟨_, h1⟩) (Or.inl ⟨_, h2⟩) (Or.inr ⟨_, h3⟩)⟩
  rw [phi_erasure h1 one_pos]
  unfold certValue
  norm_num

/-- **An unrestricted first receiver.** Let receivers 2, 3 and 4 be `BEC(31/100)`, `BSC(1/10)` and
`BSC(21/200)`. Superposition coding is optimal for every first receiver that is less noisy than
receiver 2, and the chain is not interleavable whenever the second moment of the posterior bias of
the first receiver is below `357/500`. -/
theorem chain_any (W : BroadcastChannel4 Bool Y₁ Y₂ Y₃ Y₄)
    (h12 : IsLessNoisy (bc4Marg1 W) (bc4Marg2 W)) (h2 : IsErasure (bc4Marg2 W) (69/100))
    (h3 : IsBSC (bc4Marg3 W) (1/10)) (h4 : IsBSC (bc4Marg4 W) (21/200)) :
    IsLessNoisyChain4 W ∧ bc4CapacityRegion W ⊆ supCoding4Region W ∧
    (Phi (bc4Marg1 W) 1 < 357/500 →
      ¬ IsInterleavable (bc4Marg1 W) (bc4Marg2 W) (bc4Marg3 W) (bc4Marg4 W)) := by
  have hW : IsLessNoisyChain4 W := ⟨h12, ln_erasure_bsc h2 h3 (by norm_num),
    ln_of_degraded (degraded_bsc h3 h4 (by norm_num))⟩
  refine ⟨hW, converse_any_top W hW (by norm_num) h2 (sdpi_bsc h3) (doeblin_bsc h3) (by norm_num),
    fun h => not_interleavable h2 h3 (by norm_num) h4 (h.trans ?_)⟩
  unfold certValue
  norm_num

/-- **A neighborhood of chain E.** For all parameters near `(e,r,p₃,p₄) = (7/20,1/3,1/10,21/200)`,
the chain `(EBSC(e,r), BEC(e), BSC(p₃), BSC(p₄))` is less noisy, is not interleavable, and
superposition coding is optimal for it. -/
theorem chain_E_open : ∀ᶠ θ : ℝ × ℝ × ℝ × ℝ in 𝓝 (7/20, 1/3, 1/10, 21/200),
    ∀ (Y₁ Y₂ Y₃ Y₄ : Type) [Fintype Y₁] [Fintype Y₂] [Fintype Y₃] [Fintype Y₄]
      (W : BroadcastChannel4 Bool Y₁ Y₂ Y₃ Y₄), IsEBSC (bc4Marg1 W) θ.1 θ.2.1 →
      IsErasure (bc4Marg2 W) (1 - θ.1) → IsBSC (bc4Marg3 W) θ.2.2.1 →
      IsBSC (bc4Marg4 W) θ.2.2.2 →
      IsLessNoisyChain4 W ∧
      ¬ IsInterleavable (bc4Marg1 W) (bc4Marg2 W) (bc4Marg3 W) (bc4Marg4 W) ∧
      bc4CapacityRegion W ⊆ supCoding4Region W := by
  have c1 : ∀ᶠ θ : ℝ × ℝ × ℝ × ℝ in 𝓝 (7/20, 1/3, 1/10, 21/200), θ.1 < 1 :=
    (by fun_prop : Continuous fun θ : ℝ × ℝ × ℝ × ℝ => θ.1).continuousAt.eventually_lt
      continuousAt_const (by norm_num)
  have c2 : ∀ᶠ θ : ℝ × ℝ × ℝ × ℝ in 𝓝 (7/20, 1/3, 1/10, 21/200), 0 < θ.2.2.1 :=
    continuousAt_const.eventually_lt (Continuous.continuousAt (by fun_prop)) (by norm_num)
  have c3 : ∀ᶠ θ : ℝ × ℝ × ℝ × ℝ in 𝓝 (7/20, 1/3, 1/10, 21/200), θ.2.2.1 < θ.2.2.2 :=
    ContinuousAt.eventually_lt (Continuous.continuousAt (by fun_prop)) (Continuous.continuousAt (by fun_prop)) (by norm_num)
  have c4 : ∀ᶠ θ : ℝ × ℝ × ℝ × ℝ in 𝓝 (7/20, 1/3, 1/10, 21/200),
      max ((1 - 2*θ.2.2.1) - (1 - θ.1)) 0 * (θ.1 * (1 - 2*θ.2.1)^2) <
        (1 - θ.1) * ((1 - θ.1) - (1 - 2*θ.2.2.1)^2) :=
    ContinuousAt.eventually_lt (Continuous.continuousAt (by fun_prop)) (Continuous.continuousAt (by fun_prop)) (by norm_num)
  have c5 : ∀ᶠ θ : ℝ × ℝ × ℝ × ℝ in 𝓝 (7/20, 1/3, 1/10, 21/200),
      (1 - θ.1) + θ.1 * (1 - 2*θ.2.1)^2 < certValue (1 - θ.1) θ.2.2.1 θ.2.2.2 := by
    refine ContinuousAt.eventually_lt (Continuous.continuousAt (by fun_prop)) ?_ (by unfold certValue; norm_num)
    have k1 : Continuous fun θ : ℝ × ℝ × ℝ × ℝ =>
        (1 - θ.1) * (1 - 2/5)^2 + (22/25) * (1 - 2*θ.2.2.2)^2 := by fun_prop
    have k2 : Continuous fun θ : ℝ × ℝ × ℝ × ℝ => (1 - 2*θ.2.2.1)^2 := by fun_prop
    have k3 : Continuous fun θ : ℝ × ℝ × ℝ × ℝ => 1 - (1 - 2*θ.2.2.1)^2 := by fun_prop
    have k4 : ContinuousAt (fun θ : ℝ × ℝ × ℝ × ℝ => (1 - 2*θ.2.2.1)^2 / (1 - (1 - 2*θ.2.2.1)^2))
        (7/20, 1/3, 1/10, 21/200) := k2.continuousAt.div k3.continuousAt (by norm_num)
    have k5 : ContinuousAt (fun θ : ℝ × ℝ × ℝ × ℝ =>
        (47/1000 : ℝ) * ((1 - 2*θ.2.2.1)^2 / (1 - (1 - 2*θ.2.2.1)^2)))
        (7/20, 1/3, 1/10, 21/200) := k4.const_mul _
    exact k1.continuousAt.sub k5
  filter_upwards [c1, c2, c3, c4, c5] with θ h1 h2 h3 h4 h5
  intro Y₁ Y₂ Y₃ Y₄ _ _ _ _ W w1 w2 w3 w4
  obtain ⟨A, B⟩ := converse_ebsc W w1 w2 w3 (ln_of_degraded (degraded_bsc w3 w4 h3.le)) h1 h4.le
  exact ⟨A, not_interleavable w2 w3 h2 w4 (by rwa [phi_ebsc w1]), B⟩

/-! ### The families exist, and the cited input is not vacuous -/

/-- Broadcast channel with independent noise at the receivers. -/
def indep (A : DMC X Y₁) (B : DMC X Y₂) (C : DMC X Y₃) (E : DMC X Y₄) :
    BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄ where
  trans x y := A.trans x y.1 * (B.trans x y.2.1 * (C.trans x y.2.2.1 * E.trans x y.2.2.2))
  nonneg x y := mul_nonneg (A.nonneg _ _) (mul_nonneg (B.nonneg _ _)
    (mul_nonneg (C.nonneg _ _) (E.nonneg _ _)))
  sum_one x := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, DMC.sum_one, mul_one]

lemma dmc_ext {A B : DMC X Y} (h : ∀ x y, A.trans x y = B.trans x y) : A = B := by
  cases A; cases B
  simp only [DMC.mk.injEq]
  funext x y
  exact h x y

lemma marg_indep (A : DMC X Y₁) (B : DMC X Y₂) (C : DMC X Y₃) (E : DMC X Y₄) :
    bc4Marg1 (indep A B C E) = A ∧ bc4Marg2 (indep A B C E) = B ∧
    bc4Marg3 (indep A B C E) = C ∧ bc4Marg4 (indep A B C E) = E := by
  refine ⟨dmc_ext fun x y => ?_, dmc_ext fun x y => ?_, dmc_ext fun x y => ?_,
    dmc_ext fun x y => ?_⟩ <;>
  simp only [bc4Marg1, bc4Marg2, bc4Marg3, bc4Marg4, indep, ← Finset.mul_sum, ← Finset.sum_mul,
    DMC.sum_one, mul_one, one_mul]

/-- The flagged channel itself. -/
def ebsc (e r : ℝ) (e0 : 0 ≤ e) (e1 : e ≤ 1) (r0 : 0 ≤ r) (r1 : r ≤ 1) : DMC Bool (Bool × Bool) where
  trans x y := if y.1 then (if x = y.2 then 1 - e else 0) else e * (if x = y.2 then 1 - r else r)
  nonneg x y := by
    split_ifs
    · linarith
    · exact le_rfl
    · exact mul_nonneg e0 (by linarith)
    · exact mul_nonneg e0 r0
  sum_one x := by
    rw [Fintype.sum_prod_type]
    cases x <;> simp <;> ring

lemma isEBSC_ebsc {e r : ℝ} (e0 : 0 ≤ e) (e1 : e ≤ 1) (r0 : 0 ≤ r) (r1 : r ≤ 1/2) :
    IsEBSC (ebsc e r e0 e1 r0 (by linarith)) e r :=
  ⟨⟨e0, e1⟩, ⟨r0, r1⟩, Equiv.refl _, fun x z => by simp [ebsc]⟩

/-- Chain E exists, is less noisy and not interleavable, and its capacity region is the
superposition region once superposition coding is granted. -/
theorem chain_E : ∃ W : BroadcastChannel4 Bool (Bool × Bool) (Option Bool) Bool Bool,
    IsEBSC (bc4Marg1 W) (7/20) (1/3) ∧ IsErasure (bc4Marg2 W) (1 - 7/20) ∧
    IsBSC (bc4Marg3 W) (1/10) ∧ IsBSC (bc4Marg4 W) (21/200) ∧ IsLessNoisyChain4 W ∧
    ¬ IsInterleavable (bc4Marg1 W) (bc4Marg2 W) (bc4Marg3 W) (bc4Marg4 W) ∧
    bc4CapacityRegion W ⊆ supCoding4Region W ∧
    (SuperpositionAchievable W → bc4CapacityRegion W = supCoding4Region W) := by
  let W := indep (ebsc (7/20) (1/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (bec (7/20) (by norm_num) (by norm_num)) (bsc (1/10) (by norm_num) (by norm_num))
    (bsc (21/200) (by norm_num) (by norm_num))
  obtain ⟨m1, m2, m3, m4⟩ := marg_indep
    (ebsc (7/20) (1/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (bec (7/20) (by norm_num) (by norm_num)) (bsc (1/10) (by norm_num) (by norm_num))
    (bsc (21/200) (by norm_num) (by norm_num))
  have w1 : IsEBSC (bc4Marg1 W) (7/20) (1/3) := by
    rw [m1]; exact isEBSC_ebsc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have w2 : IsErasure (bc4Marg2 W) (1 - 7/20) := by
    rw [m2]; exact isErasure_bec (by norm_num) (by norm_num)
  have w3 : IsBSC (bc4Marg3 W) (1/10) := by
    rw [m3]; exact isBSC_bsc (by norm_num) (by norm_num) (by norm_num)
  have w4 : IsBSC (bc4Marg4 W) (21/200) := by
    rw [m4]; exact isBSC_bsc (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨A, B, C⟩ := chain_E_open.self_of_nhds _ _ _ _ W w1 w2 w3 w4
  exact ⟨W, w1, w2, w3, w4, A, B, C, fun h => capacity_eq W A h C⟩

end InfoTheory.PaperProofs.LessNoisyBcFourReceivers
end
