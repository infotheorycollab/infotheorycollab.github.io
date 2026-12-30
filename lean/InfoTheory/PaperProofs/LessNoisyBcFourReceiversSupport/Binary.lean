import InfoTheory.PaperProofs.LessNoisyBcFourReceiversSupport.Erasure

/-! Binary erasure and symmetric channels: curvature constants, orders, and all their chains. -/

noncomputable section
namespace InfoTheory.PaperProofs.LessNoisyBcFourReceivers
open InfoTheory.Problems.LessNoisyBcFourReceivers InfoTheory.Bridge Set

variable {X Y Z Y₁ Y₂ Y₃ Y₄ T D : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype Y₁]
  [Fintype Y₂] [Fintype Y₃] [Fintype Y₄] [Fintype T] [Fintype D]

/-- Binary input law with `P(true) = q`. -/
def bv (q : ℝ) : Bool → ℝ := fun b => if b then q else 1 - q

lemma bv_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : 0 ≤ bv q := by
  intro b; cases b <;> simp [bv] <;> linarith

lemma bv_mass (q : ℝ) : ∑ b, bv q b = 1 := by simp [bv]

/-- A homogeneous functional of a binary law is superadditive once it is concave in `P(true)`. -/
lemma sup_of_concave {F : (Bool → ℝ) → ℝ} (hF : Hom F)
    (h : ConcaveOn ℝ (Icc 0 1) fun q => F (bv q)) : Sup F := by
  intro D _ u hu
  let s (d : D) : ℝ := u d true + u d false
  have s0 (d) : 0 ≤ s d := add_nonneg (hu d _) (hu d _)
  let q (d : D) : ℝ := u d true / s d
  have q0 (d) : 0 ≤ q d := div_nonneg (hu d _) (s0 d)
  have q1 (d) : q d ≤ 1 := div_le_one_of_le₀ (by
    have := hu d false
    simp only [Pi.zero_apply] at this
    simp only [s]; linarith) (s0 d)
  have eu (d) : u d = s d • bv (q d) := by
    have t1 := hu d true
    have t2 := hu d false
    simp only [Pi.zero_apply] at t1 t2
    funext b
    simp only [Pi.smul_apply, smul_eq_mul]
    rcases (s0 d).eq_or_lt with e | e
    · have : u d true + u d false = 0 := e.symm
      cases b <;> rw [← e, zero_mul] <;> linarith
    · have k : s d * q d = u d true := mul_div_cancel₀ _ e.ne'
      cases b
      · simp only [bv, Bool.false_eq_true, if_false, mul_sub, k, mul_one, s]; ring
      · simp only [bv, if_true, k]
  let S := ∑ d, s d
  have S0 : 0 ≤ S := Finset.sum_nonneg fun d _ => s0 d
  unfold gap
  rcases S0.eq_or_lt with e | e
  · have z (d) : s d = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun d _ => s0 d).mp e.symm d
      (Finset.mem_univ d)
    simp [eu, z, hF.zero]
  · have w0 (d) : 0 ≤ s d / S := div_nonneg (s0 d) S0
    have w1 : ∑ d, s d / S = 1 := by rw [← Finset.sum_div]; exact div_self e.ne'
    have J := h.le_map_sum (t := Finset.univ) (w := fun d => s d / S) (p := q)
      (fun d _ => w0 d) w1 fun d _ => ⟨q0 d, q1 d⟩
    simp only [smul_eq_mul] at J
    let Qm := ∑ d, s d / S * q d
    have Q0 : 0 ≤ Qm := Finset.sum_nonneg fun d _ => mul_nonneg (w0 d) (q0 d)
    have Q1 : Qm ≤ 1 := w1 ▸ Finset.sum_le_sum fun d _ => mul_le_of_le_one_right (w0 d) (q1 d)
    have total : ∑ d, u d = S • bv Qm := by
      have k : S * Qm = ∑ d, s d * q d := by
        simp only [Qm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        field_simp
      funext b
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      conv_lhs => simp only [eu, Pi.smul_apply, smul_eq_mul]
      cases b
      · simp only [bv, Bool.false_eq_true, if_false, mul_sub, k, mul_one, Finset.sum_sub_distrib, S]
      · simp only [bv, if_true, k]
    rw [total, hF _ _ S0 (bv_nonneg Q0 Q1)]
    have M := mul_le_mul_of_nonneg_left J S0
    have L : ∑ d, F (u d) = S * ∑ d, s d / S * F (bv (q d)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      conv_lhs => rw [eu d]
      rw [hF _ _ (s0 d) (bv_nonneg (q0 d) (q1 d))]
      field_simp
    rw [L]
    linarith

lemma ln_of_sup {A : DMC X Y} {B : DMC X Z} (h : Sup fun v => prof A v - prof B v) :
    IsLessNoisy A B := by
  intro k P
  have a := h (Fin k) (fun i x => P.pmf (i, x)) fun i x => P.nonneg _
  have e : gap (fun v => prof A v - prof B v) (fun i x => P.pmf (i, x)) =
      gap (prof A) (fun i x => P.pmf (i, x)) - gap (prof B) (fun i x => P.pmf (i, x)) := by
    unfold gap; rw [Finset.sum_sub_distrib]; ring
  rw [e, gap_prof, gap_prof] at a
  have k1 {V : Type} [Fintype V] (C : DMC X V) : mi (fun i => out C fun x => P.pmf (i, x)) =
      mutualInfo (auxOutputJoint C P) := by
    rw [← mi_dist]; rfl
  rw [k1, k1] at a
  linarith

lemma sdpi_of_sup {A : DMC X Y} {η : ℝ} (h : Sup fun v => η * ent v - prof A v) : IsSDPI A η := by
  intro k P
  have a := h (Fin k) (fun i x => P.pmf (i, x)) fun i x => P.nonneg _
  have e : gap (fun v => η * ent v - prof A v) (fun i x => P.pmf (i, x)) =
      η * gap ent (fun i x => P.pmf (i, x)) - gap (prof A) (fun i x => P.pmf (i, x)) := by
    unfold gap; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  rw [e, gap_prof, gap_ent, mi_dist] at a
  have k1 : mi (fun i => out A fun x => P.pmf (i, x)) = mutualInfo (auxOutputJoint A P) := by
    rw [← mi_dist]; rfl
  rw [k1] at a
  linarith

/-- Less noisy implies more capable, in unnormalized form. -/
lemma ln_prof {A : DMC X Y} {B : DMC X Z} (h : IsLessNoisy A B) {v : X → ℝ} (hv : 0 ≤ v) :
    prof B v ≤ prof A v := by
  classical
  have a := ln_mi h (fun x => Pi.single x (v x)) fun x => Pi.single_nonneg.mpr (hv x)
  have e : ∑ x, Pi.single x (v x) = v := by
    funext z; simp [Finset.sum_apply, Pi.single_apply]
  rw [← gap_prof, ← gap_prof] at a
  unfold gap at a
  rw [e] at a
  simpa [prof_point _ _ (hv _)] using a

lemma ln_of_degraded {A : DMC X Y} {B : DMC X Z} (h : IsDegraded A B) : IsLessNoisy A B := by
  obtain ⟨Q, hQ⟩ := h
  apply ln_of_sup
  intro D _ u hu
  have e : gap (fun v => prof A v - prof B v) u = gap (prof A) u - gap (prof B) u := by
    unfold gap; rw [Finset.sum_sub_distrib]; ring
  rw [e, gap_prof, gap_prof, mi_comm, mi_comm (fun d => out B (u d)), ← gap_ent, ← gap_ent]
  -- columns of the degraded output are mixtures of columns of the better output
  let w : Y → D → ℝ := fun y d => out A (u d) y
  have hw (y) : 0 ≤ w y := fun d => out_nonneg A (hu d) y
  have c (z : Z) : (fun d => out B (u d) z) = push Q w z := by
    funext d
    simp only [push, w, out, hQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have k (z : Z) : ∑ y, Q.trans y z * ent (w y) ≤ ent (push Q w z) := by
    have := ent_sup Y (fun y => Q.trans y z • w y) fun y => smul_nonneg (Q.nonneg y z) (hw y)
    unfold gap at this
    simp only [ent_hom _ _ (Q.nonneg _ z) (hw _)] at this
    unfold push
    linarith
  have s := Finset.sum_le_sum (s := Finset.univ) fun z _ => k z
  rw [Finset.sum_comm] at s
  simp only [← Finset.sum_mul, Q.sum_one, one_mul] at s
  change 0 ≤ gap ent w - gap ent (fun z d => out B (u d) z)
  rw [show (fun z d => out B (u d) z) = push Q w from funext c]
  unfold gap
  rw [push_total]
  change 0 ≤ ent (∑ y, w y) - ∑ y, ent (w y) - _
  linarith

/-- Up to relabeling its outputs, `A` is a binary symmetric channel with crossover `p ≤ 1/2`. -/
def IsBSC (A : DMC Bool Y) (p : ℝ) : Prop := 0 ≤ p ∧ p ≤ 1/2 ∧
  ∃ i : Bool ≃ Y, ∀ x z, A.trans x (i z) = if x = z then 1 - p else p

lemma ent_bv {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : ent (bv q) = Real.binEntropy q / Real.log 2 := by
  rw [← Known.binaryEntropy_eq_binEntropy h0 h1]
  have o : negPLogP 1 = 0 := by simp [negPLogP, log2]
  unfold ent binaryEntropy
  rw [bv_mass, o, sub_zero, Fintype.sum_bool]
  simp only [bv, if_true, Bool.false_eq_true, if_false]

lemma prof_bsc {A : DMC Bool Y} {p : ℝ} (h : IsBSC A p) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    prof A (bv q) = (Real.binEntropy (p + (1 - 2*p) * q) - Real.binEntropy p) / Real.log 2 := by
  obtain ⟨p0, p1, i, hi⟩ := h
  have r0 : 0 ≤ p + (1 - 2*p) * q := add_nonneg p0 (mul_nonneg (by linarith) h0)
  have r1 : p + (1 - 2*p) * q ≤ 1 := by nlinarith
  rw [sub_div, ← Known.binaryEntropy_eq_binEntropy r0 r1,
    ← Known.binaryEntropy_eq_binEntropy p0 (by linarith)]
  unfold prof
  rw [bv_mass, ← i.sum_comp]
  simp only [← i.sum_comp (fun y => negPLogP (A.trans _ y)), out, hi, Fintype.sum_bool, bv,
    binaryEntropy]
  have o1 : negPLogP 1 = 0 := by simp [negPLogP, log2]
  have e1 : q * (1 - p) + (1 - q) * p = p + (1 - 2*p) * q := by ring
  have e2 : q * p + (1 - q) * (1 - p) = 1 - (p + (1 - 2*p) * q) := by ring
  simp [o1, e1, e2]
  ring

lemma mono_quad {p q : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1/2) :
    q * (1 - q) ≤ (p + (1 - 2*p) * q) * (1 - (p + (1 - 2*p) * q)) := by
  have : (p + (1 - 2*p) * q) * (1 - (p + (1 - 2*p) * q)) - q * (1 - q) =
      p * (1 - p) * (1 - 2*q)^2 := by ring
  have := mul_nonneg (mul_nonneg p0 (by linarith : (0:ℝ) ≤ 1 - p)) (sq_nonneg (1 - 2*q))
  linarith

lemma curv_id {c d q r : ℝ} (q0 : q ≠ 0) (q1 : 1 - q ≠ 0) (r0 : r ≠ 0) (r1 : 1 - r ≠ 0) :
    c * (-1 / (1 - q) - 1 / q) - (-d / (1 - r) - d / r) * d =
      d^2 / (r * (1 - r)) - c / (q * (1 - q)) := by
  field_simp
  ring

/-- Curvature comparison of the BSC output entropy with the input entropy. -/
lemma bsc_concave {p c : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1/2) (hc : (1 - 2*p)^2 ≤ c) :
    ConcaveOn ℝ (Icc 0 1) fun q =>
      c * Real.binEntropy q - Real.binEntropy (p + (1 - 2*p) * q) := by
  have rng {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : 0 < q * (1 - q) := mul_pos hq.1 (by linarith [hq.2])
  have ne {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : p + (1 - 2*p) * q ≠ 0 ∧ p + (1 - 2*p) * q ≠ 1 := by
    have h := lt_of_lt_of_le (rng hq) (mono_quad (q := q) p0 p1)
    constructor
    · intro e; rw [e] at h; simp at h
    · intro e; rw [e] at h; simp at h
  have d1 {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : HasDerivAt
      (fun q => c * Real.binEntropy q - Real.binEntropy (p + (1 - 2*p) * q))
      (c * (Real.log (1 - q) - Real.log q) - (Real.log (1 - (p + (1 - 2*p) * q)) -
        Real.log (p + (1 - 2*p) * q)) * (1 - 2*p)) q := by
    have a := (Real.hasDerivAt_binEntropy hq.1.ne' hq.2.ne).const_mul c
    have l : HasDerivAt (fun q => p + (1 - 2*p) * q) (1 - 2*p) q := by
      simpa using ((hasDerivAt_id q).const_mul (1 - 2*p)).const_add p
    have b := (Real.hasDerivAt_binEntropy (ne hq).1 (ne hq).2).comp q l
    exact a.sub b
  have d2 {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : HasDerivAt
      (fun q => c * (Real.log (1 - q) - Real.log q) - (Real.log (1 - (p + (1 - 2*p) * q)) -
        Real.log (p + (1 - 2*p) * q)) * (1 - 2*p))
      (c * (-1 / (1 - q) - 1 / q) - (-(1 - 2*p) / (1 - (p + (1 - 2*p) * q)) -
        (1 - 2*p) / (p + (1 - 2*p) * q)) * (1 - 2*p)) q := by
    have l : HasDerivAt (fun q => p + (1 - 2*p) * q) (1 - 2*p) q := by
      simpa using ((hasDerivAt_id q).const_mul (1 - 2*p)).const_add p
    have l1 : HasDerivAt (fun q : ℝ => 1 - q) (-1) q := by
      simpa using (hasDerivAt_id q).const_sub 1
    exact (((l1.log (by linarith [hq.2])).sub ((hasDerivAt_id q).log hq.1.ne')).const_mul c).sub
      ((((l.const_sub 1).log (sub_ne_zero.mpr (ne hq).2.symm)).sub (l.log (ne hq).1)).mul_const _)
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
    (f' := fun q => c * (Real.log (1 - q) - Real.log q) - (Real.log (1 - (p + (1 - 2*p) * q)) -
        Real.log (p + (1 - 2*p) * q)) * (1 - 2*p))
    (f'' := fun q => c * (-1 / (1 - q) - 1 / q) - (-(1 - 2*p) / (1 - (p + (1 - 2*p) * q)) -
        (1 - 2*p) / (p + (1 - 2*p) * q)) * (1 - 2*p)) (by fun_prop) ?_ ?_ ?_
  · intro q hq; rw [interior_Icc] at hq ⊢; exact (d1 hq).hasDerivWithinAt
  · intro q hq; rw [interior_Icc] at hq ⊢; exact (d2 hq).hasDerivWithinAt
  · intro q hq
    rw [interior_Icc] at hq
    have r := rng hq
    have m := mono_quad (q := q) p0 p1
    have r' := lt_of_lt_of_le r m
    have q0 := hq.1.ne'
    have q1 : 1 - q ≠ 0 := by linarith [hq.2]
    have n0 := (ne hq).1
    have n1 : 1 - (p + (1 - 2*p) * q) ≠ 0 := sub_ne_zero.mpr (ne hq).2.symm
    have e : c * (-1 / (1 - q) - 1 / q) - (-(1 - 2*p) / (1 - (p + (1 - 2*p) * q)) -
        (1 - 2*p) / (p + (1 - 2*p) * q)) * (1 - 2*p) =
        (1 - 2*p)^2 / ((p + (1 - 2*p) * q) * (1 - (p + (1 - 2*p) * q))) - c / (q * (1 - q)) :=
      curv_id q0 q1 n0 n1
    rw [e, sub_nonpos]
    exact div_le_div₀ ((sq_nonneg _).trans hc) hc r m

lemma log2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

lemma sup_ent_sub_bsc {A : DMC Bool Y} {p c : ℝ} (h : IsBSC A p) (hc : (1 - 2*p)^2 ≤ c) :
    Sup fun v => c * ent v - prof A v := by
  apply sup_of_concave
  · intro a v ha hv
    dsimp only
    rw [ent_hom a v ha hv, prof_hom A a v ha hv]; ring
  · have k := (bsc_concave h.1 h.2.1 hc).smul (inv_nonneg.mpr log2_pos.le)
    have k' := k.add (concaveOn_const (Real.binEntropy p / Real.log 2) (convex_Icc (0:ℝ) 1))
    refine k'.congr fun q hq => ?_
    simp only [Pi.add_apply, smul_eq_mul]
    rw [ent_bv hq.1 hq.2, prof_bsc h hq.1 hq.2]
    ring

/-- The contraction constant of a BSC. -/
theorem sdpi_bsc {A : DMC Bool Y} {p : ℝ} (h : IsBSC A p) : IsSDPI A ((1 - 2*p)^2) :=
  sdpi_of_sup (sup_ent_sub_bsc h le_rfl)

/-- A BSC is degraded from the erasure channel with survival probability `1 - 2p`. -/
lemma doeblin_bsc {A : DMC Bool Y} {p : ℝ} (h : IsBSC A p) : IsDoeblin A (1 - 2*p) := by
  classical
  obtain ⟨p0, p1, i, hi⟩ := h
  refine ⟨by linarith, by linarith, ⟨fun _ => 1/2, fun _ => by norm_num, ?_⟩,
    ⟨fun x y => if i x = y then 1 else 0, fun x y => by split_ifs <;> norm_num, fun x => by simp⟩, ?_⟩
  · rw [← i.sum_comp]; simp
  · intro x y
    obtain ⟨z, rfl⟩ := i.surjective y
    rw [hi]
    by_cases e : x = z
    · simp only [e, if_true]; ring
    · simp only [e, i.injective.eq_iff, if_false]; ring

lemma ln_erasure_bsc {A : DMC Bool Y} {B : DMC Bool Z} {m p : ℝ} (hA : IsErasure A m)
    (hB : IsBSC B p) (h : (1 - 2*p)^2 ≤ m) : IsLessNoisy A B := by
  apply ln_of_sup
  intro D _ u hu
  have := sup_ent_sub_bsc hB h D u hu
  unfold gap at this ⊢
  beta_reduce at this ⊢
  rw [prof_erasure hA (Finset.sum_nonneg fun d _ => hu d)]
  simpa only [prof_erasure hA (hu _)] using this

lemma degraded_const {A : DMC Bool Y} {B : DMC Bool Z}
    (h : ∀ x x' z, B.trans x z = B.trans x' z) : IsDegraded A B := by
  refine ⟨⟨fun _ z => B.trans true z, fun _ z => B.nonneg true z, fun _ => B.sum_one true⟩,
    fun x z => ?_⟩
  dsimp only
  rw [← Finset.sum_mul, A.sum_one, one_mul, h x true]

lemma const_erasure {B : DMC Bool Z} (h : IsErasure B 0) : ∀ x x' z, B.trans x z = B.trans x' z := by
  obtain ⟨i, h1, h2⟩ := h
  intro x x' z
  obtain ⟨o, rfl⟩ := i.surjective z
  cases o
  · rw [h1, h1]
  · rw [h2, h2]; simp

lemma const_bsc {B : DMC Bool Z} (h : IsBSC B (1/2)) : ∀ x x' z, B.trans x z = B.trans x' z := by
  obtain ⟨_, _, i, hi⟩ := h
  intro x x' z
  obtain ⟨o, rfl⟩ := i.surjective z
  rw [hi, hi]
  split_ifs <;> norm_num

lemma degraded_noiseless {A : DMC Bool Y} {B : DMC Bool Z} (h : IsBSC A 0) : IsDegraded A B := by
  obtain ⟨_, _, i, hi⟩ := h
  refine ⟨⟨fun y z => B.trans (i.symm y) z, fun _ _ => B.nonneg _ _, fun _ => B.sum_one _⟩,
    fun x z => ?_⟩
  rw [← i.sum_comp]
  simp [hi]

lemma degraded_erasure {A : DMC Bool Y} {B : DMC Bool Z} {m m' : ℝ} (hA : IsErasure A m)
    (hB : IsErasure B m') (h : m' ≤ m) : IsDegraded A B := by
  classical
  obtain ⟨m0, m1⟩ := hA.range true
  obtain ⟨m0', _⟩ := hB.range true
  obtain ⟨i, h1, h2⟩ := hA
  obtain ⟨j, k1, k2⟩ := hB
  let t := m' / m
  have t0 : 0 ≤ t := div_nonneg m0' m0
  have t1 : t ≤ 1 := div_le_one_of_le₀ h m0
  have mt : m * t = m' := by
    rcases m0.eq_or_lt with e | e
    · have : m' = 0 := le_antisymm (e ▸ h) m0'
      rw [← e, this, zero_mul]
    · exact mul_div_cancel₀ _ e.ne'
  let K : Option Bool → Option Bool → ℝ
    | none, none => 1
    | none, some _ => 0
    | some _, none => 1 - t
    | some a, some b => if a = b then t else 0
  refine ⟨⟨fun y z => K (i.symm y) (j.symm z), fun y z => ?_, fun y => ?_⟩, fun x z => ?_⟩
  · rcases i.symm y with _ | a <;> rcases j.symm z with _ | b <;> simp only [K]
    · exact zero_le_one
    · exact le_rfl
    · linarith
    · split_ifs
      · exact t0
      · exact le_rfl
  · rw [← j.sum_comp]
    rcases i.symm y with _ | a <;> simp [K, Fintype.sum_option]
  · obtain ⟨o, rfl⟩ := j.surjective z
    rw [← i.sum_comp]
    rcases o with _ | b
    · simp only [k1, Fintype.sum_option, h1, h2, Equiv.symm_apply_apply, K]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      linarith
    · simp only [k2, Fintype.sum_option, h1, h2, Equiv.symm_apply_apply, K]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      by_cases e : x = b <;> simp [e, mt]

lemma degraded_bsc {A : DMC Bool Y} {B : DMC Bool Z} {p p' : ℝ} (hA : IsBSC A p)
    (hB : IsBSC B p') (h : p ≤ p') : IsDegraded A B := by
  classical
  rcases hA.2.1.eq_or_lt with e | e
  · have : p' = 1/2 := le_antisymm hB.2.1 (e ▸ h)
    subst this
    exact degraded_const (const_bsc hB)
  · obtain ⟨p0, p1, i, hi⟩ := hA
    obtain ⟨_, p1', j, hj⟩ := hB
    have d : 0 < 1 - 2*p := by linarith
    let q := (p' - p) / (1 - 2*p)
    have q0 : 0 ≤ q := div_nonneg (by linarith) d.le
    have q1 : q ≤ 1 := div_le_one_of_le₀ (by linarith) d.le
    have dq : (1 - 2*p) * q = p' - p := mul_div_cancel₀ _ d.ne'
    refine ⟨⟨fun y z => if i.symm y = j.symm z then 1 - q else q, fun y z => ?_, fun y => ?_⟩,
      fun x z => ?_⟩
    · split_ifs <;> linarith
    · rw [← j.sum_comp]; cases i.symm y <;> simp
    · obtain ⟨o, rfl⟩ := j.surjective z
      rw [← i.sum_comp]
      cases x <;> cases o <;> simp [hi, hj] <;> linarith

/-- Mutual informations at the uniform input. -/
lemma half_bsc {A : DMC Bool Y} {p : ℝ} (h : IsBSC A p) :
    prof A (bv (1/2)) = (Real.log 2 - Real.binEntropy p) / Real.log 2 := by
  rw [prof_bsc h (by norm_num) (by norm_num)]
  rw [show p + (1 - 2*p) * (1/2) = 2⁻¹ by ring, Real.binEntropy_two_inv]

lemma half_erasure {A : DMC Bool Y} {m : ℝ} (h : IsErasure A m) : prof A (bv (1/2)) = m := by
  rw [prof_erasure h (bv_nonneg (by norm_num) (by norm_num)), ent_bv (by norm_num) (by norm_num),
    one_div, Real.binEntropy_two_inv, div_self log2_pos.ne', mul_one]

/-- A noisy BSC is never less noisy than an informative erasure channel. -/
lemma bsc_not_ln {A : DMC Bool Y} {B : DMC Bool Z} {p m : ℝ} (hA : IsBSC A p) (hp : 0 < p)
    (hB : IsErasure B m) (h : IsLessNoisy A B) : m = 0 := by
  by_contra hm
  have m0 : 0 < m := lt_of_le_of_ne (hB.range true).1 (Ne.symm hm)
  have p1 := hA.2.1
  let L := (1 - 2*p) * (Real.log (1 - p) - Real.log p)
  have L0 : 0 ≤ L := mul_nonneg (by linarith)
    (sub_nonneg.mpr (Real.log_le_log hp (by linarith)))
  let K := L / m + 1
  have K0 : 0 < K := by positivity
  let q := Real.exp (-K)
  have q0 : 0 < q := Real.exp_pos _
  have q1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have a := ln_prof h (bv_nonneg q0.le q1.le)
  rw [prof_erasure hB (bv_nonneg q0.le q1.le), ent_bv q0.le q1.le, prof_bsc hA q0.le q1.le,
    ← mul_div_assoc, div_le_div_iff_of_pos_right log2_pos] at a
  have b : q * K ≤ Real.binEntropy q := by
    have e : Real.binEntropy q = q * K - (1 - q) * Real.log (1 - q) := by
      rw [Real.binEntropy, Real.log_inv, Real.log_inv, Real.log_exp]; ring
    have : Real.log (1 - q) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    rw [e]
    nlinarith
  -- Gibbs' inequality at the output
  let r := p + (1 - 2*p) * q
  have r0 : 0 < r := by have := mul_nonneg (by linarith : 0 ≤ 1 - 2*p) q0.le; simp only [r]; linarith
  have r1 : r < 1 := by simp only [r]; nlinarith
  have g (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : x * Real.log y - x * Real.log x ≤ y - x := by
    have := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at this
    have := mul_le_mul_of_nonneg_left this hx.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hx.ne', mul_one] at this
    exact this
  have c : Real.binEntropy r - Real.binEntropy p ≤ q * L := by
    have g1 := g r p r0 hp
    have g2 := g (1 - r) (1 - p) (by linarith) (by linarith)
    simp only [Real.binEntropy, Real.log_inv]
    have : q * L = (r - p) * (Real.log (1 - p) - Real.log p) := by simp only [r, L]; ring
    rw [this]
    linarith
  have d := (mul_le_mul_of_nonneg_left b m0.le).trans (a.trans c)
  have e : m * K = L + m := by simp only [K]; field_simp
  have f : q * (L + m) ≤ q * L := by rw [← e]; linarith
  nlinarith [mul_pos q0 m0]

/-- The channel is a binary erasure channel or a binary symmetric channel. -/
def IsBecOrBsc (A : DMC Bool Y) : Prop := (∃ m, IsErasure A m) ∨ ∃ p, IsBSC A p

/-- **All BEC/BSC chains.** Superposition coding is optimal for every less-noisy chain of four
binary erasure or symmetric channels. -/
theorem converse_bec_bsc (W : BroadcastChannel4 Bool Y₁ Y₂ Y₃ Y₄) (hW : IsLessNoisyChain4 W)
    (h1 : IsBecOrBsc (bc4Marg1 W)) (h2 : IsBecOrBsc (bc4Marg2 W)) (h3 : IsBecOrBsc (bc4Marg3 W)) :
    bc4CapacityRegion W ⊆ supCoding4Region W := by
  have hb : 0 ≤ bv (1/2) := bv_nonneg (by norm_num) (by norm_num)
  have u12 := ln_prof hW.1 hb
  have u23 := ln_prof hW.2.1 hb
  rcases h2 with ⟨m2, e2⟩ | ⟨p2, b2⟩
  · rcases h3 with ⟨m3, e3⟩ | ⟨p3, b3⟩
    · rw [half_erasure e2, half_erasure e3] at u23
      exact converse_of_degraded W hW (degraded_erasure e2 e3 u23)
    · rcases (e2.range true).1.eq_or_lt with e | e
      · rw [half_erasure e2, half_bsc b3, ← e, div_le_iff₀ log2_pos, zero_mul] at u23
        have : p3 = 2⁻¹ := Real.binEntropy_eq_log_two.mp
          (le_antisymm Real.binEntropy_le_log_two (by linarith))
        rw [show p3 = 1/2 by rw [this]; norm_num] at b3
        exact converse_of_degraded W hW (degraded_const (const_bsc b3))
      · have fin {c : ℝ} (hc : ∀ v : Bool → ℝ, 0 ≤ v → prof (bc4Marg1 W) v = c * ent v) :
            bc4CapacityRegion W ⊆ supCoding4Region W := by
          refine converse_of_proportional W hW (κ := c / m2) fun P => ?_
          rw [← prof_joint, ← prof_joint, hc _ P.nonneg, prof_erasure e2 P.nonneg]
          field_simp
        rcases h1 with ⟨m1, e1⟩ | ⟨p1, b1⟩
        · exact fin fun v hv => prof_erasure e1 hv
        · rcases b1.1.eq_or_lt with z | z
          · subst z
            refine fin (c := 1) fun v hv => ?_
            refine hom_ext (G := fun v => 1 * ent v) (prof_hom _) (fun c v hc hv => by
              dsimp only; rw [ent_hom c v hc hv]; ring) (fun P => ?_) hv
            have hP : P.pmf = bv (P.pmf true) := by
              have := P.sum_one
              rw [Fintype.sum_bool] at this
              funext b; cases b
              · simp only [bv, Bool.false_eq_true, if_false]; linarith
              · simp [bv]
            have q0 := P.nonneg true
            have q1 : P.pmf true ≤ 1 := by
              have := P.sum_one
              rw [Fintype.sum_bool] at this
              linarith [P.nonneg false]
            rw [hP, prof_bsc b1 q0 q1, ent_bv q0 q1]
            simp
          · exact absurd (bsc_not_ln b1 z e2 hW.1) e.ne'
  · rcases b2.1.eq_or_lt with z | z
    · subst z
      exact converse_of_degraded W hW (degraded_noiseless b2)
    rcases h3 with ⟨m3, e3⟩ | ⟨p3, b3⟩
    · have : m3 = 0 := bsc_not_ln b2 z e3 hW.2.1
      subst this
      exact converse_of_degraded W hW (degraded_const (const_erasure e3))
    · rw [half_bsc b2, half_bsc b3, div_le_div_iff_of_pos_right log2_pos] at u23
      have m2 : p2 ∈ Icc (0:ℝ) 2⁻¹ := ⟨b2.1, by linarith [b2.2.1]⟩
      have m3 : p3 ∈ Icc (0:ℝ) 2⁻¹ := ⟨b3.1, by linarith [b3.2.1]⟩
      have := (Real.binEntropy_strictMonoOn.le_iff_le m2 m3).mp (by linarith)
      exact converse_of_degraded W hW (degraded_bsc b2 b3 this)

end InfoTheory.PaperProofs.LessNoisyBcFourReceivers
end
