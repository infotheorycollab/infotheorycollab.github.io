import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ErasurePatterns
import InfoTheory.Core.Channels

/-! The product BEC realization and its uniform posterior on a coset. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory CssStabilizerGvBarriers
open Finset
open scoped BigOperators Classical

def erasedObservation {n : ℕ} (e : Fin n → Bool) (x : BitVector n) : Fin n → Option Bool :=
  fun i => if e i then none else some (decide (x i = 1))

def observationPattern {n : ℕ} (y : Fin n → Option Bool) : Fin n → Bool :=
  fun i => (y i).isNone

theorem observationPattern_erasedObservation {n : ℕ} (e : Fin n → Bool) (x : BitVector n) :
    observationPattern (erasedObservation e x) = e := by
  funext i
  cases h : e i <;> simp [observationPattern,erasedObservation,h]

private theorem binary_decide_eq_one_inj (a b : ZMod 2) :
    decide (a=1) = decide (b=1) → a=b := by
  fin_cases a <;> fin_cases b
  all_goals
    intro h
    first | rfl | contradiction

theorem erasedObservation_eq_iff {n : ℕ} (e : Fin n → Bool) (x y : BitVector n) :
    erasedObservation e x = erasedObservation e y ↔ ∀ i, e i = false → x i = y i := by
  constructor
  · intro h i hi
    apply binary_decide_eq_one_inj
    have he := congrFun h i
    simpa [erasedObservation,hi] using he
  · intro h
    funext i
    cases hi : e i
    · simp [erasedObservation,hi,h i hi]
    · simp [erasedObservation,hi]

noncomputable def observationFiberEquiv {n : ℕ} (C : BitSubspace n)
    (e : Fin n → Bool) (x₀ : C) :
    erasedSubcode C e ≃ {x : C // erasedObservation e x.val = erasedObservation e x₀.val} where
  toFun u :=
    ⟨⟨x₀.val + u.val, C.add_mem x₀.property u.property.1⟩,
      (erasedObservation_eq_iff _ _ _).2 (fun i hi => by
        change x₀.val i + u.val i = x₀.val i
        rw [u.property.2 i hi,add_zero])⟩
  invFun x :=
    ⟨x.val.val - x₀.val, C.sub_mem x.val.property x₀.property, fun i hi => by
      change x.val.val i - x₀.val i = 0
      exact sub_eq_zero.2 ((erasedObservation_eq_iff _ _ _).1 x.property i hi)⟩
  left_inv u := Subtype.ext (add_sub_cancel_left x₀.val u.val)
  right_inv x := Subtype.ext (Subtype.ext (by
    change x₀.val + (x.val.val - x₀.val) = x.val.val
    abel))

def codeBec {n : ℕ} (C : BitSubspace n) (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    DMC C (Fin n → Option Bool) where
  trans c y := (DMC.power (bec p hp.1 hp.2) n).trans (fun i => decide (c.val i = 1)) y
  nonneg c y := (DMC.power (bec p hp.1 hp.2) n).nonneg _ _
  sum_one c := (DMC.power (bec p hp.1 hp.2) n).sum_one _

theorem codeBec_trans {n : ℕ} (C : BitSubspace n)
    (p : ℝ) (hp : p ∈ Set.Icc 0 1) (c : C) (y : Fin n → Option Bool) :
    (codeBec C p hp).trans c y =
      if erasedObservation (observationPattern y) c.val = y then erasureMass p (observationPattern y)
      else 0 := by
  by_cases he : erasedObservation (observationPattern y) c.val = y
  · rw [ite_eq_left he]
    change (∏ i : Fin n, (bec p hp.1 hp.2).trans (decide (c.val i = 1)) (y i)) =
      ∏ i : Fin n, if (y i).isNone then p else 1-p
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hi : y i with
    | none => simp [bec,hi,observationPattern]
    | some v =>
      have h := congrFun he i
      have hv : decide (c.val i = 1) = v := by
        simpa [erasedObservation,observationPattern,hi] using h
      simp [bec,hi,observationPattern,hv]
  · rw [ite_eq_right he]
    obtain ⟨i,hi⟩ : ∃ i, erasedObservation (observationPattern y) c.val i ≠ y i := by
      by_contra! hn
      exact he (funext hn)
    unfold codeBec DMC.power
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hy : y i with
    | none => simp [erasedObservation,observationPattern,hy] at hi
    | some v =>
      have hbit : decide (c.val i = 1) ≠ v := by
        intro h
        exact hi (by simp [erasedObservation,observationPattern,hy,h])
      simp [bec,hy,hbit]

theorem codeBec_trans_observation {n : ℕ} (C : BitSubspace n)
    (p : ℝ) (hp : p ∈ Set.Icc 0 1) (e : Fin n → Bool) (c x₀ : C) :
    (codeBec C p hp).trans c (erasedObservation e x₀.val) =
      if erasedObservation e c.val = erasedObservation e x₀.val then erasureMass p e else 0 := by
  rw [codeBec_trans, observationPattern_erasedObservation]

noncomputable def codeBecJoint {n : ℕ} (C : BitSubspace n)
    (p : ℝ) (hp : p ∈ Set.Icc 0 1) : ProbDist (C × (Fin n → Option Bool)) :=
  (codeBec C p hp).joint ProbDist.uniform

theorem codeBecJoint_snd_observation {n : ℕ} (C : BitSubspace n) (p : ℝ)
    (hp : p ∈ Set.Icc 0 1) (e : Fin n → Bool) (x₀ : C) :
    (codeBecJoint C p hp).snd.pmf (erasedObservation e x₀.val) =
      (Fintype.card (erasedSubcode C e):ℝ) * (1/Fintype.card C * erasureMass p e) := by
  unfold codeBecJoint ProbDist.snd DMC.joint
  simp only [ProbDist.uniform, codeBec_trans_observation, mul_ite, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_subtype_eq_sum_filter]
  have hU : (Finset.univ : Finset {c : C // erasedObservation e c.val = erasedObservation e x₀.val}) =
      (Finset.univ : Finset C).subtype (fun c => erasedObservation e c.val = erasedObservation e x₀.val) := by
    ext c
    simp
  rw [← hU, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Fintype.card_congr (observationFiberEquiv C e x₀)]

theorem codeBecJoint_posterior_uniform {n : ℕ} (C : BitSubspace n) (p : ℝ)
    (hp : p ∈ Set.Icc 0 1) (e : Fin n → Bool) (x₀ c : C)
    (he : 0 < erasureMass p e) :
    (codeBecJoint C p hp).pmf (c, erasedObservation e x₀.val) /
      (codeBecJoint C p hp).snd.pmf (erasedObservation e x₀.val) =
      if erasedObservation e c.val = erasedObservation e x₀.val then
        1/(Fintype.card (erasedSubcode C e):ℝ) else 0 := by
  rw [codeBecJoint_snd_observation]
  unfold codeBecJoint DMC.joint
  simp only [ProbDist.uniform,codeBec_trans_observation]
  split_ifs
  · have hC : (Fintype.card C:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hD : (Fintype.card (erasedSubcode C e):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp [hC,hD,he.ne']
  · simp

private theorem condEntropy_eq_joint_log_sum {A B : Type*} [Fintype A] [Fintype B]
    (J : ProbDist (A × B)) :
    condEntropy J = ∑ y : B, ∑ x : A,
      J.pmf (x,y) * (log2 (J.snd.pmf y) - log2 (J.pmf (x,y))) := by
  have hneg (a : ℝ) (ha : 0 ≤ a) : negPLogP a = -a * log2 a := by
    unfold negPLogP
    rcases ha.eq_or_lt with he | hlt
    · subst a
      simp
    · rw [ite_eq_right (not_le_of_gt hlt)]
  unfold condEntropy shannonEntropy
  rw [Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp_rw [hneg _ (J.nonneg _),hneg _ (J.snd.nonneg y)]
  let a := J.snd.pmf y
  have ha : (∑ x : A, J.pmf (x,y)) = a := rfl
  calc
    _ = (∑ x : A, -(J.pmf (x,y)) * log2 (J.pmf (x,y))) +
        (∑ x : A, J.pmf (x,y)) * log2 a := by rw [ha]; ring
    _ = _ := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun x _ => by change _ = J.pmf (x,y) * (log2 a - _); ring)

private theorem sum_observation_patterns {n : ℕ} (x : BitVector n)
    (g : (Fin n → Option Bool) → ℝ) :
    (∑ y : Fin n → Option Bool,
      if erasedObservation (observationPattern y) x = y then g y else 0) =
      ∑ e : Fin n → Bool, g (erasedObservation e x) := by
  classical
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun e _ => erasedObservation e x) ?_ ?_ ?_ ?_
  · intro e _
    simp [observationPattern_erasedObservation]
  · intro e e' _ _ he
    simpa only [observationPattern_erasedObservation] using congrArg observationPattern he
  · intro y hy
    exact ⟨observationPattern y,Finset.mem_univ _,(Finset.mem_filter.1 hy).2⟩
  · intro _ _
    rfl

theorem codeBec_condEntropy_eq_kernel {n : ℕ} (C : BitSubspace n) (p : ℝ)
    (hp : p ∈ Set.Icc 0 1) :
    condEntropy (codeBecJoint C p hp) = conditionalErasureEntropy C p := by
  classical
  let J := codeBecJoint C p hp
  let massTerm (c : C) (y : Fin n → Option Bool) :=
    J.pmf (c,y) * (log2 (J.snd.pmf y) - log2 (J.pmf (c,y)))
  have hcompat (c : C) (e : Fin n → Bool) :
      J.pmf (c,erasedObservation e c.val) = (1/Fintype.card C) * erasureMass p e := by
    simp [J,codeBecJoint,DMC.joint,codeBec_trans_observation,ProbDist.uniform]
  have hlog (e : Fin n → Bool) : log2 (Fintype.card (erasedSubcode C e):ℝ) =
      (Module.finrank (ZMod 2) (erasedSubcode C e):ℝ) := by
    have hh := (Nat.card_eq_fintype_card (α := erasedSubcode C e)).symm.trans
      (bitSubspace_card (erasedSubcode C e))
    unfold log2
    rw [hh, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    field_simp [(Real.log_pos (by norm_num : (1:ℝ)<2)).ne']
  have hterm (c : C) (e : Fin n → Bool) :
      massTerm c (erasedObservation e c.val) =
        (1/Fintype.card C) * (erasureMass p e * (Module.finrank (ZMod 2) (erasedSubcode C e):ℝ)) := by
    unfold massTerm
    rw [hcompat,show J.snd.pmf (erasedObservation e c.val) =
        (Fintype.card (erasedSubcode C e):ℝ) * (1/Fintype.card C * erasureMass p e) from
      codeBecJoint_snd_observation C p hp e c]
    by_cases he : erasureMass p e = 0
    · simp [he]
    have hM : 0 < (1:ℝ)/Fintype.card C * erasureMass p e := by
      have hh : 0 < (Fintype.card C:ℝ) := by exact_mod_cast Fintype.card_pos
      exact mul_pos (one_div_pos.2 hh) (lt_of_le_of_ne (erasureMass_nonneg hp e) (Ne.symm he))
    have hcard : (Fintype.card (erasedSubcode C e):ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have hmul :
        log2 ((Fintype.card (erasedSubcode C e):ℝ) * (1/Fintype.card C * erasureMass p e)) -
          log2 (1/(Fintype.card C:ℝ) * erasureMass p e) =
          log2 (Fintype.card (erasedSubcode C e):ℝ) := by
      unfold log2
      rw [Real.log_mul hcard hM.ne']
      ring
    rw [hmul,hlog]
    ring
  have hsum (c : C) : (∑ y, massTerm c y) =
      (1/Fintype.card C) * conditionalErasureEntropy C p := by
    calc
      _ = ∑ y, if erasedObservation (observationPattern y) c.val = y then massTerm c y else 0 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : erasedObservation (observationPattern y) c.val = y
        · simp only [hy,ite_true]
        · have hz : J.pmf (c,y) = 0 := by
            simp [J,codeBecJoint,DMC.joint,codeBec_trans,hy]
          simp [massTerm,hy,hz]
      _ = ∑ e : Fin n → Bool, massTerm c (erasedObservation e c.val) :=
        sum_observation_patterns c.val (massTerm c)
      _ = _ := by
        simp_rw [hterm]
        rw [← Finset.mul_sum]
        rfl
  rw [condEntropy_eq_joint_log_sum, Finset.sum_comm]
  change (∑ c : C, ∑ y, massTerm c y) = _
  simp_rw [hsum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hC : (Fintype.card C:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp [hC]

open Lean in
run_cmd do
  for name in #[``observationPattern_erasedObservation, ``erasedObservation_eq_iff,
      ``codeBec_trans, ``codeBec_trans_observation, ``codeBecJoint_snd_observation, ``codeBecJoint_posterior_uniform,
      ``codeBec_condEntropy_eq_kernel] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
