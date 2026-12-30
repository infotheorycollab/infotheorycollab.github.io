import InfoTheory.PaperProofs.LessNoisyBcFourReceiversSupport.Main

/-! Capacity region when receiver 2 is an erasure channel, over any finite alphabet. -/

noncomputable section
namespace InfoTheory.PaperProofs.LessNoisyBcFourReceivers
open InfoTheory.Problems.LessNoisyBcFourReceivers InfoTheory.Bridge

variable {X Y Z Y₁ Y₂ Y₃ Y₄ D : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype Y₁]
  [Fintype Y₂] [Fintype Y₃] [Fintype Y₄] [Fintype D]

open Classical in
/-- Up to relabeling its outputs, `A` delivers the input with probability `m` and otherwise
produces an erasure symbol. -/
def IsErasure (A : DMC X Y) (m : ℝ) : Prop := ∃ i : Option X ≃ Y,
  (∀ x, A.trans x (i none) = 1 - m) ∧ ∀ x z, A.trans x (i (some z)) = if x = z then m else 0

/-- `η` is a contraction constant of `A` in the strong data-processing inequality:
`I(U;Y) ≤ η I(U;X)` whenever `U — X — Y`. -/
def IsSDPI (A : DMC X Y) (η : ℝ) : Prop := ∀ (kU : ℕ) (P : ProbDist (Fin kU × X)),
  mutualInfo (auxOutputJoint A P) ≤ η * mutualInfo P

/-- `A` is degraded from the erasure channel with survival probability `θ`: with probability
`1-θ` its output does not depend on the input. -/
def IsDoeblin (A : DMC X Y) (θ : ℝ) : Prop := 0 ≤ θ ∧ θ ≤ 1 ∧
  ∃ (ν : ProbDist Y) (V : DMC X Y), ∀ x y, A.trans x y = (1 - θ) * ν.pmf y + θ * V.trans x y

lemma IsErasure.range {A : DMC X Y} {m : ℝ} (h : IsErasure A m) (x : X) : 0 ≤ m ∧ m ≤ 1 := by
  obtain ⟨i, h1, h2⟩ := h
  have a := A.nonneg x (i none)
  have b := A.nonneg x (i (some x))
  rw [h1] at a
  rw [h2, if_pos rfl] at b
  exact ⟨b, by linarith⟩

/-- The mutual information of an erasure channel is a multiple of the input entropy. -/
lemma prof_erasure {A : DMC X Y} {m : ℝ} (h : IsErasure A m) {v : X → ℝ} (hv : 0 ≤ v) :
    prof A v = m * ent v := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have : v = 0 := Subsingleton.elim _ _
    rw [this, (prof_hom A).zero, ent_hom.zero, mul_zero]
  obtain ⟨m0, m1⟩ := h.range x₀
  obtain ⟨i, h1, h2⟩ := h
  have o1 : out A v (i none) = (1 - m) * ∑ x, v x := by
    simp only [out, h1, ← Finset.sum_mul]; ring
  have o2 (z : X) : out A v (i (some z)) = m * v z := by
    simp [out, h2, mul_comm]
  have r (x : X) : ∑ y, negPLogP (A.trans x y) = negPLogP (1 - m) + negPLogP m := by
    rw [← i.sum_comp, Fintype.sum_option, h1]
    simp only [h2]
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb; simp [hb.symm, negPLogP]
    · simp
  unfold prof ent
  rw [← i.sum_comp, Fintype.sum_option, o1]
  simp only [o2, r]
  rw [sum_ph_mul m0 hv, negPLogP_mul (by linarith) (Finset.sum_nonneg fun x _ => hv x),
    ← Finset.sum_mul]
  ring

/-- An erased observation either reveals the past letter or nothing. -/
lemma erasure_push {A : DMC X Y} {m : ℝ} (h : IsErasure A m) {F : (X → ℝ) → ℝ} (hF : Hom F)
    (u : X → X → ℝ) (hu : ∀ x, 0 ≤ u x) :
    ∑ y, F (push A u y) = (1 - m) * F (∑ x, u x) + m * ∑ x, F (u x) := by
  classical
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · have z (v : X → ℝ) : F v = 0 := by
      rw [show v = 0 from Subsingleton.elim _ _, hF.zero]
    simp [z]
  obtain ⟨m0, m1⟩ := h.range x₀
  obtain ⟨i, h1, h2⟩ := h
  have o1 : push A u (i none) = (1 - m) • ∑ x, u x := by
    simp only [push, h1, Finset.smul_sum]
  have o2 (z : X) : push A u (i (some z)) = m • u z := by
    simp only [push, h2, ite_smul, zero_smul]
    simp
  rw [← i.sum_comp, Fintype.sum_option, o1, hF _ _ (by linarith) (Finset.sum_nonneg fun x _ => hu x)]
  simp only [o2, hF _ _ m0 (hu _), ← Finset.mul_sum]

/-- Strong data processing in unnormalized form. -/
lemma sdpi_mi {A : DMC X Y} {η : ℝ} (h : IsSDPI A η) (u : D → X → ℝ) (hu : ∀ d, 0 ≤ u d) :
    mi (fun d => out A (u d)) ≤ η * mi u := by
  rcases normalize u hu with h0 | ⟨t, ht, P, hP⟩
  · have e : (fun d => out A (u d)) = fun _ _ => 0 := by funext d y; simp [out, h0]
    have e' : u = fun _ _ => 0 := by funext d x; exact h0 d x
    rw [e, e', mi_zero, mi_zero, mul_zero]
  · have k1 : mi (fun d => out A (u d)) = t * mutualInfo (auxOutputJoint A P) := by
      rw [← mi_equiv (Fintype.equivFin D).symm, ← mi_dist,
        ← mi_smul ht.le fun _ _ => ProbDist.nonneg _ _]
      congr 1
      funext i y
      simp only [out, hP, auxOutputJoint, Finset.mul_sum, mul_assoc]
    have k2 : mi u = t * mutualInfo P := by
      rw [← mi_equiv (Fintype.equivFin D).symm, ← mi_dist,
        ← mi_smul ht.le fun _ _ => ProbDist.nonneg _ _]
      simp only [hP]
    rw [k1, k2]
    have := mul_le_mul_of_nonneg_left (h _ P) ht.le
    linarith

lemma sdpi_push {A : DMC X Y} {η : ℝ} (h : IsSDPI A η) (u : X → X → ℝ) (hu : ∀ x, 0 ≤ u x) :
    gap ent (push A u) ≤ η * gap ent u := by
  have e : mi (push A u) = mi (fun x => out A (fun x' => u x' x)) := by
    rw [mi_comm]
    congr 1
    funext x y
    simp only [push, out, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [gap_ent, gap_ent, e, mi_comm u]
  exact sdpi_mi h (fun x x' => u x' x) fun x x' => hu x' x

lemma doeblin_push {A : DMC X Y} {θ : ℝ} (h : IsDoeblin A θ) {F : (X → ℝ) → ℝ} (hF : Hom F)
    (hS : Sup F) (u : X → X → ℝ) (hu : ∀ x, 0 ≤ u x) : gap F (push A u) ≤ θ * gap F u := by
  obtain ⟨t0, t1, ν, V, hA⟩ := h
  have s0 : 0 ≤ ∑ x, u x := Finset.sum_nonneg fun x _ => hu x
  have e (y : Y) : push A u y = ∑ o : Option X,
      o.elim (((1 - θ) * ν.pmf y) • ∑ x, u x) fun x => (θ * V.trans x y) • u x := by
    rw [Fintype.sum_option]
    simp only [push, hA, add_smul, Finset.sum_add_distrib, Option.elim, Finset.smul_sum]
  have k (y : Y) : (1 - θ) * ν.pmf y * F (∑ x, u x) + ∑ x, θ * V.trans x y * F (u x) ≤
      F (push A u y) := by
    have a := hS (Option X) (fun o => o.elim (((1 - θ) * ν.pmf y) • ∑ x, u x)
      fun x => (θ * V.trans x y) • u x) (by
        rintro (_ | x)
        · exact smul_nonneg (mul_nonneg (by linarith) (ν.nonneg y)) s0
        · exact smul_nonneg (mul_nonneg t0 (V.nonneg x y)) (hu x))
    unfold gap at a
    rw [← e, Fintype.sum_option] at a
    simp only [Option.elim, hF _ _ (mul_nonneg (by linarith : 0 ≤ 1 - θ) (ν.nonneg y)) s0,
      hF _ _ (mul_nonneg t0 (V.nonneg _ y)) (hu _)] at a
    linarith
  have a := Finset.sum_le_sum (s := Finset.univ) fun y _ => k y
  rw [Finset.sum_add_distrib, Finset.sum_comm] at a
  simp only [← Finset.sum_mul, ← Finset.mul_sum, ν.sum_one, V.sum_one, mul_one] at a
  unfold gap
  rw [push_total]
  linarith

/-- The history condition for an erasure second receiver. -/
theorem dom_erasure {W₁ : DMC X Y₁} {W₂ : DMC X Y₂} {W₃ : DMC X Y₃} {m η₁ η₃ θ a₁ a₂ : ℝ}
    (hm : 0 < m) (e2 : IsErasure W₂ m) (s1 : IsSDPI W₁ η₁) (s3 : IsSDPI W₃ η₃)
    (d3 : IsDoeblin W₃ θ) (hc : max (θ - m) 0 * max (η₁ - m) 0 ≤ m * (m - η₃))
    (h1 : 0 ≤ a₁) (h12 : a₁ ≤ a₂) : Dom (pre W₁ W₂ a₁ a₂) W₂ W₃ := by
  have h2 := h1.trans h12
  have hn := diff_nice (W₁ := W₁) (W₂ := W₂) h1 h2
  intro u hu
  let F := pre W₁ W₂ a₁ a₂
  let g := env (diff W₁ W₂ a₁ a₂)
  let H := gap ent u
  let G := gap g u
  have H0 : 0 ≤ H := ent_sup X u hu
  have G0 : 0 ≤ G := env_sup hn X u hu
  have us : 0 ≤ ∑ x, u x := Finset.sum_nonneg fun x _ => hu x
  -- reserve: `K_g(X') ≤ λ₂ (η₁ - m)₊ K_H(X')`
  have R : G ≤ a₂ * max (η₁ - m) 0 * H := by
    refine env_reserve hn (mul_nonneg h2 (le_max_right _ _)) (fun D _ w hw => ?_) u hu
    have M0 : 0 ≤ mi w := mi_nonneg w hw
    have P0 : 0 ≤ mi (fun d => out W₁ (w d)) := mi_nonneg _ fun d => out_nonneg W₁ (hw d)
    have S := sdpi_mi s1 w hw
    have e : gap (diff W₁ W₂ a₁ a₂) w = a₁ * gap (prof W₁) w - a₂ * (m * gap ent w) := by
      unfold gap diff
      rw [prof_erasure e2 (Finset.sum_nonneg fun d _ => hw d)]
      simp only [prof_erasure e2 (hw _), Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [e, gap_prof, gap_ent]
    have x1 := mul_le_mul_of_nonneg_right h12 P0
    have x2 := mul_le_mul_of_nonneg_left S h2
    have x3 := mul_le_mul_of_nonneg_right (le_max_left (η₁ - m) 0) (mul_nonneg h2 M0)
    linarith
  have A := erasure_push e2 (pre_hom (W₁ := W₁) (W₂ := W₂) h1 h2) u hu
  have B1 := sdpi_push s3 u hu
  have B2 := doeblin_push d3 (env_hom hn) (env_sup hn) u hu
  have ge : gap F u = a₂ * m * H + G := by
    change gap (pre W₁ W₂ a₁ a₂) u = _
    rw [gap_pre]
    congr 1
    unfold gap
    rw [prof_erasure e2 us]
    simp only [prof_erasure e2 (hu _), ← Finset.mul_sum]
    simp only [H, gap]
    ring
  have ge3 : gap F (push W₃ u) = a₂ * m * gap ent (push W₃ u) + gap g (push W₃ u) := by
    change gap (pre W₁ W₂ a₁ a₂) _ = _
    rw [gap_pre]
    congr 1
    unfold gap
    rw [prof_erasure e2 (Finset.sum_nonneg fun y _ => push_nonneg W₃ hu y)]
    simp only [prof_erasure e2 (push_nonneg W₃ hu _), ← Finset.mul_sum]
    ring
  have K : gap F (push W₃ u) ≤ m * gap F u := by
    rw [ge, ge3]
    have b1 := mul_le_mul_of_nonneg_left B1 (mul_nonneg h2 hm.le)
    have y : (θ - m) * G ≤ a₂ * (m * (m - η₃)) * H := by
      have y1 : (θ - m) * G ≤ max (θ - m) 0 * G :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) G0
      have y2 := mul_le_mul_of_nonneg_left R (le_max_right (θ - m) 0)
      have y3 := mul_le_mul_of_nonneg_right hc (mul_nonneg h2 H0)
      linarith
    change _ ≤ θ * G at B2
    change _ ≤ a₂ * m * (η₃ * H) at b1
    linarith
  rw [A]
  unfold gap at K
  rw [push_total] at K
  change (1 - m) * F (∑ x, u x) + m * ∑ x, F (u x) ≤ ∑ y, F (push W₃ u y)
  linarith

/-- **Erasure second receiver.** Over any finite input alphabet, if receiver 2 is an erasure
channel with survival probability `m` and `m (m - η₃) ≥ (θ₃ - m)₊ (η₁ - m)₊`, superposition
coding is optimal. -/
theorem converse_erasure (W : BroadcastChannel4 X Y₁ Y₂ Y₃ Y₄) (hW : IsLessNoisyChain4 W)
    {m η₁ η₃ θ : ℝ} (hm : 0 < m) (e2 : IsErasure (bc4Marg2 W) m) (s1 : IsSDPI (bc4Marg1 W) η₁)
    (s3 : IsSDPI (bc4Marg3 W) η₃) (d3 : IsDoeblin (bc4Marg3 W) θ)
    (hc : max (θ - m) 0 * max (η₁ - m) 0 ≤ m * (m - η₃)) :
    bc4CapacityRegion W ⊆ supCoding4Region W :=
  capacity_subset W hW fun _ _ h1 h12 => dom_erasure hm e2 s1 s3 d3 hc h1 h12

end InfoTheory.PaperProofs.LessNoisyBcFourReceivers
end
