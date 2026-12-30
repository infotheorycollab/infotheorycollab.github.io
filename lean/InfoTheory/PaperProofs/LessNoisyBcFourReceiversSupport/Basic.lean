import InfoTheory.Problems.LessNoisyBcFourReceivers
import InfoTheory.Bridge.ChannelCoding

/-!
Entropy functionals on finite nonnegative vectors. Working with unnormalized vectors avoids
conditioning on events of probability zero.
-/

noncomputable section
namespace InfoTheory.PaperProofs.LessNoisyBcFourReceivers
open InfoTheory.Problems.LessNoisyBcFourReceivers InfoTheory.Bridge

variable {X Y Z T D : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T] [Fintype D]

lemma sum_ph_mul {ι : Type} [Fintype ι] {c : ℝ} (hc : 0 ≤ c) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    ∑ i, negPLogP (c * a i) = c * ∑ i, negPLogP (a i) + (∑ i, a i) * negPLogP c := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => negPLogP_mul hc (ha i)

/-- Unnormalized mutual information of a nonnegative matrix. -/
def mi (m : D → Y → ℝ) : ℝ :=
  ∑ d, negPLogP (∑ y, m d y) + ∑ y, negPLogP (∑ d, m d y)
    - ∑ d, ∑ y, negPLogP (m d y) - negPLogP (∑ d, ∑ y, m d y)

lemma mi_comm (m : D → Y → ℝ) : mi m = mi (fun y d => m d y) := by
  unfold mi
  rw [Finset.sum_comm (f := fun d y => negPLogP (m d y)), Finset.sum_comm (f := fun d y => m d y)]
  ring

lemma mi_zero : mi (fun (_ : D) (_ : Y) => (0:ℝ)) = 0 := by
  simp [mi, negPLogP]

lemma mi_smul {c : ℝ} (hc : 0 ≤ c) {m : D → Y → ℝ} (hm : ∀ d y, 0 ≤ m d y) :
    mi (fun d y => c * m d y) = c * mi m := by
  unfold mi
  simp only [← Finset.mul_sum]
  rw [sum_ph_mul hc fun d => Finset.sum_nonneg fun y _ => hm d y,
    sum_ph_mul hc fun y => Finset.sum_nonneg fun d _ => hm d y,
    negPLogP_mul hc (Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun y _ => hm d y)]
  simp only [sum_ph_mul hc (hm _), Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [Finset.sum_comm (f := fun y d => m d y)]
  ring

lemma mi_dist (P : ProbDist (D × Y)) : mi (fun d y => P.pmf (d, y)) = mutualInfo P := by
  have h : ∑ d, ∑ y, P.pmf (d, y) = 1 := by
    rw [← Fintype.sum_prod_type]; exact P.sum_one
  unfold mi mutualInfo shannonEntropy
  rw [h, Fintype.sum_prod_type]
  simp [ProbDist.fst, ProbDist.snd, negPLogP, log2]

lemma mi_equiv {D' : Type} [Fintype D'] (e : D' ≃ D) (m : D → Y → ℝ) :
    mi (fun d y => m (e d) y) = mi m := by
  unfold mi
  rw [e.sum_comp (fun d => negPLogP (∑ y, m d y)),
    e.sum_comp (fun d => ∑ y, negPLogP (m d y)), e.sum_comp (fun d => ∑ y, m d y)]
  simp only [fun y => e.sum_comp (fun d => m d y)]

/-- Every nonzero nonnegative matrix is a positive multiple of a law on `Fin k × X`. -/
lemma normalize (u : D → X → ℝ) (hu : ∀ d x, 0 ≤ u d x) :
    (∀ d x, u d x = 0) ∨ ∃ t : ℝ, 0 < t ∧ ∃ P : ProbDist (Fin (Fintype.card D) × X),
      ∀ i x, u ((Fintype.equivFin D).symm i) x = t * P.pmf (i, x) := by
  let t := ∑ d, ∑ x, u d x
  have h0 : 0 ≤ t := Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun x _ => hu d x
  rcases h0.eq_or_lt with h | h
  · left
    intro d x
    have a := (Finset.sum_eq_zero_iff_of_nonneg fun d _ =>
      Finset.sum_nonneg fun x _ => hu d x).mp h.symm d (Finset.mem_univ d)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hu d x).mp a x (Finset.mem_univ x)
  · right
    refine ⟨t, h, ⟨fun p => u ((Fintype.equivFin D).symm p.1) p.2 / t,
      fun p => div_nonneg (hu _ _) h0, ?_⟩, fun i x => ?_⟩
    · rw [← Finset.sum_div, Fintype.sum_prod_type,
        (Fintype.equivFin D).symm.sum_comp (fun d => ∑ x, u d x)]
      exact div_self h.ne'
    · exact (mul_div_cancel₀ _ h.ne').symm

lemma mi_nonneg (m : D → Y → ℝ) (hm : ∀ d y, 0 ≤ m d y) : 0 ≤ mi m := by
  rcases normalize m hm with h | ⟨t, ht, P, hP⟩
  · have : m = fun _ _ => 0 := by funext d y; exact h d y
    rw [this, mi_zero]
  · rw [← mi_equiv (Fintype.equivFin D).symm]
    simp only [hP]
    rw [mi_smul ht.le fun _ _ => P.nonneg _, mi_dist]
    exact mul_nonneg ht.le (mutualInfo_nonneg P)

/-- Output vector of a channel. -/
def out (W : DMC X Y) (v : X → ℝ) (y : Y) : ℝ := ∑ x, v x * W.trans x y

lemma out_nonneg (W : DMC X Y) {v : X → ℝ} (hv : 0 ≤ v) (y : Y) : 0 ≤ out W v y :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hv x) (W.nonneg x y)

lemma out_total (W : DMC X Y) (v : X → ℝ) : ∑ y, out W v y = ∑ x, v x := by
  unfold out
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, W.sum_one, mul_one]

lemma out_sum (W : DMC X Y) (u : D → X → ℝ) (y : Y) :
    out W (∑ d, u d) y = ∑ d, out W (u d) y := by
  unfold out
  simp only [Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma out_smul (W : DMC X Y) (c : ℝ) (v : X → ℝ) (y : Y) : out W (c • v) y = c * out W v y := by
  simp only [out, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- The homogeneous extension of `p ↦ I(X;Y)`. -/
def prof (W : DMC X Y) (v : X → ℝ) : ℝ :=
  ∑ y, negPLogP (out W v y) - negPLogP (∑ x, v x) - ∑ x, v x * ∑ y, negPLogP (W.trans x y)

/-- The homogeneous extension of entropy. -/
def ent (v : X → ℝ) : ℝ := ∑ x, negPLogP (v x) - negPLogP (∑ x, v x)

/-- Loss of a functional when a vector is split. -/
def gap (F : (X → ℝ) → ℝ) (u : D → X → ℝ) : ℝ := F (∑ d, u d) - ∑ d, F (u d)

lemma gap_prof (W : DMC X Y) (u : D → X → ℝ) :
    gap (prof W) u = mi (fun d => out W (u d)) := by
  unfold gap prof mi
  simp only [out_total, out_sum, Finset.sum_sub_distrib, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun x d => u d x),
    Finset.sum_comm (f := fun x d => u d x * ∑ y, negPLogP (W.trans x y))]
  ring

lemma gap_ent (u : D → X → ℝ) : gap ent u = mi u := by
  unfold gap ent mi
  simp only [Finset.sum_sub_distrib, Finset.sum_apply]
  rw [Finset.sum_comm (f := fun x d => u d x)]
  ring

/-- Homogeneity of degree one on nonnegative vectors. -/
def Hom (F : (X → ℝ) → ℝ) : Prop := ∀ (c : ℝ) (v : X → ℝ), 0 ≤ c → 0 ≤ v → F (c • v) = c * F v

/-- Superadditivity, which together with homogeneity is concavity. -/
def Sup (F : (X → ℝ) → ℝ) : Prop :=
  ∀ (D : Type) [Fintype D] (u : D → X → ℝ), (∀ d, 0 ≤ u d) → 0 ≤ gap F u

lemma Hom.zero {F : (X → ℝ) → ℝ} (h : Hom F) : F 0 = 0 := by
  simpa using h 0 0 le_rfl le_rfl

lemma prof_hom (W : DMC X Y) : Hom (prof W) := by
  intro c v hc hv
  unfold prof
  simp only [out_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_assoc]
  rw [sum_ph_mul hc (out_nonneg W hv), out_total,
    negPLogP_mul hc (Finset.sum_nonneg fun x _ => hv x)]
  ring

lemma ent_hom : Hom (ent (X := X)) := by
  intro c v hc hv
  unfold ent
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [sum_ph_mul hc hv, negPLogP_mul hc (Finset.sum_nonneg fun x _ => hv x)]
  ring

lemma prof_sup (W : DMC X Y) : Sup (prof W) := fun D _ u hu => by
  rw [gap_prof]; exact mi_nonneg _ fun d => out_nonneg W (hu d)

lemma ent_sup : Sup (ent (X := X)) := fun D _ u hu => by
  rw [gap_ent]; exact mi_nonneg _ hu

lemma ph_le_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : negPLogP t ≤ 1 := by
  have a := Known.binaryEntropy_le_one h0 h1
  have b : 0 ≤ negPLogP (1 - t) := negPLogP_nonneg (by linarith)
  unfold binaryEntropy at a
  linarith

lemma ent_le {v : X → ℝ} (hv : 0 ≤ v) : ent v ≤ Fintype.card X * ∑ x, v x := by
  have h0 : 0 ≤ ∑ x, v x := Finset.sum_nonneg fun x _ => hv x
  rcases h0.eq_or_lt with h | h
  · have : v = 0 := by
      funext x
      exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hv x).mp h.symm x (Finset.mem_univ x)
    subst this
    simp [ent, negPLogP]
  · let t := ∑ x, v x
    let w : X → ℝ := t⁻¹ • v
    have hw : 0 ≤ w := smul_nonneg (inv_nonneg.mpr h0) hv
    have hs : ∑ x, w x = 1 := by
      simp only [w, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact inv_mul_cancel₀ h.ne'
    have hv' : v = t • w := by
      simp only [w, smul_smul]
      rw [mul_inv_cancel₀ h.ne', one_smul]
    have hb : ent w ≤ Fintype.card X := by
      unfold ent
      rw [hs]
      have : ∑ x, negPLogP (w x) ≤ ∑ _x : X, (1:ℝ) := Finset.sum_le_sum fun x _ =>
        ph_le_one (hw x) (hs ▸ Finset.single_le_sum (fun x _ => hw x) (Finset.mem_univ x))
      simpa [negPLogP, log2] using this
    calc ent v = t * ent w := by rw [hv', ent_hom t w h0 hw]
      _ ≤ t * Fintype.card X := mul_le_mul_of_nonneg_left hb h0
      _ = _ := mul_comm _ _

lemma prof_eq_ent (W : DMC X Y) (v : X → ℝ) :
    prof W v = ent (out W v) - ∑ x, v x * ∑ y, negPLogP (W.trans x y) := by
  unfold prof ent
  rw [out_total]

lemma trans_le_one (W : DMC X Y) (x : X) (y : Y) : W.trans x y ≤ 1 :=
  W.sum_one x ▸ Finset.single_le_sum (fun y _ => W.nonneg x y) (Finset.mem_univ y)

lemma prof_le (W : DMC X Y) {v : X → ℝ} (hv : 0 ≤ v) :
    prof W v ≤ Fintype.card Y * ∑ x, v x := by
  rw [prof_eq_ent]
  have a := ent_le (v := out W v) (out_nonneg W hv)
  rw [out_total] at a
  have b : 0 ≤ ∑ x, v x * ∑ y, negPLogP (W.trans x y) := Finset.sum_nonneg fun x _ =>
    mul_nonneg (hv x) (Finset.sum_nonneg fun y _ => negPLogP_nonneg (trans_le_one W x y))
  linarith

lemma prof_point [DecidableEq X] (W : DMC X Y) (x : X) {c : ℝ} (hc : 0 ≤ c) :
    prof W (Pi.single x c) = 0 := by
  have h (y : Y) : out W (Pi.single x c) y = c * W.trans x y := by
    simp [out, Pi.single_apply, ite_mul]
  unfold prof
  simp only [h]
  rw [sum_ph_mul hc (W.nonneg x), W.sum_one]
  simp [Pi.single_apply, ite_mul]

lemma prof_nonneg (W : DMC X Y) {v : X → ℝ} (hv : 0 ≤ v) : 0 ≤ prof W v := by
  classical
  have h := prof_sup W X (fun x => Pi.single x (v x)) fun x => by
    intro z
    by_cases e : z = x
    · subst e; simpa using hv z
    · simp [Pi.single_apply, e]
  have e : ∑ x, Pi.single x (v x) = v := by
    funext z; simp [Finset.sum_apply, Pi.single_apply]
  unfold gap at h
  rw [e] at h
  simpa [prof_point W _ (hv _)] using h

/-- Less-noisy order in unnormalized form, for auxiliaries on any finite type. -/
lemma ln_mi {A : DMC X Y} {B : DMC X Z} (h : IsLessNoisy A B) (u : D → X → ℝ)
    (hu : ∀ d, 0 ≤ u d) : mi (fun d => out B (u d)) ≤ mi (fun d => out A (u d)) := by
  rcases normalize u hu with h0 | ⟨t, ht, P, hP⟩
  · have e {V : Type} [Fintype V] (C : DMC X V) : (fun d => out C (u d)) = fun _ _ => 0 := by
      funext d y; simp [out, h0]
    rw [e, e, mi_zero, mi_zero]
  · have key {V : Type} [Fintype V] (C : DMC X V) :
        mi (fun d => out C (u d)) = t * mutualInfo (auxOutputJoint C P) := by
      rw [← mi_equiv (Fintype.equivFin D).symm, ← mi_dist, ← mi_smul ht.le fun _ _ => ProbDist.nonneg _ _]
      congr 1
      funext i y
      simp only [out, hP, auxOutputJoint, Finset.mul_sum, mul_assoc]
    rw [key, key]
    exact mul_le_mul_of_nonneg_left (h _ P) ht.le

/-- Splitting the current-letter vector by one past output. -/
def push (A : DMC X Y) (u : X → T → ℝ) (y : Y) : T → ℝ := ∑ x, A.trans x y • u x

lemma push_nonneg (A : DMC X Y) {u : X → T → ℝ} (hu : ∀ x, 0 ≤ u x) (y : Y) : 0 ≤ push A u y :=
  Finset.sum_nonneg fun x _ => smul_nonneg (A.nonneg x y) (hu x)

lemma push_total (A : DMC X Y) (u : X → T → ℝ) : ∑ y, push A u y = ∑ x, u x := by
  unfold push
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, A.sum_one, one_smul]

/-- `Dom F A B`: observing `A` reduces `F` at least as much as observing `B`, that is
`K_F(A) ≥ K_F(B)` for every pair of a past and a current letter. -/
def Dom (F : (X → ℝ) → ℝ) (A : DMC X Y) (B : DMC X Z) : Prop :=
  ∀ u : X → X → ℝ, (∀ x, 0 ≤ u x) → ∑ y, F (push A u y) ≤ ∑ z, F (push B u z)

/-- Less-noisy receivers dominate for every mutual-information functional. -/
lemma dom_prof (C : DMC X T) {A : DMC X Y} {B : DMC X Z} (h : IsLessNoisy A B) :
    Dom (prof C) A B := by
  intro u hu
  let w : T → X → ℝ := fun t x => out C (u x) t
  have key {V : Type} [Fintype V] (E : DMC X V) :
      gap (prof C) (push E u) = mi (fun t => out E (w t)) := by
    rw [gap_prof, mi_comm]
    congr 1
    funext t v
    simp only [out, push, w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have a := ln_mi h w fun t x => out_nonneg C (hu x) t
  rw [← key, ← key] at a
  unfold gap at a
  rw [push_total, push_total] at a
  linarith

/-- A stochastically degraded receiver is dominated for every concave functional. -/
lemma dom_degraded {F : (X → ℝ) → ℝ} (hF : Hom F) (hS : Sup F) {A : DMC X Y} {B : DMC X Z}
    (Q : DMC Y Z) (h : ∀ x z, B.trans x z = ∑ y, A.trans x y * Q.trans y z) : Dom F A B := by
  intro u hu
  have e (z : Z) : push B u z = ∑ y, Q.trans y z • push A u y := by
    unfold push
    simp only [h, Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  have k (z : Z) : ∑ y, Q.trans y z * F (push A u y) ≤ F (push B u z) := by
    have := hS Y (fun y => Q.trans y z • push A u y)
      fun y => smul_nonneg (Q.nonneg y z) (push_nonneg A hu y)
    unfold gap at this
    rw [← e] at this
    simp only [hF _ _ (Q.nonneg _ z) (push_nonneg A hu _)] at this
    linarith
  calc ∑ y, F (push A u y) = ∑ z, ∑ y, Q.trans y z * F (push A u y) := by
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, Q.sum_one, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun z _ => k z

end InfoTheory.PaperProofs.LessNoisyBcFourReceivers
end
