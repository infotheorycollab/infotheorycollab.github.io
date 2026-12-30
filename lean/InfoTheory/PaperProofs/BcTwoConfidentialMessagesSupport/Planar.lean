import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Attain

/-! The one-dimensional envelope-width lemma in homogeneous form: for binary inputs, the gap between
the upper and lower envelopes of `G` never exceeds the larger of the two one-sided gaps. No
continuity is used. -/

set_option linter.unusedSectionVars false

noncomputable section
namespace InfoTheory.PaperProofs.BcTwoConfidentialMessages
open InfoTheory InfoTheory.Bridge

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Orientation of two vectors of the quadrant. -/
def dt (u v : Bool → ℝ) : ℝ := u false * v true - u true * v false

lemma mass_bool (v : Bool → ℝ) : mass v = v false + v true := by
  simp [mass, add_comm]

lemma dt_cramer (a b c : Bool → ℝ) : dt a b • c = dt c b • a + dt a c • b := by
  funext x; cases x <;> simp [dt] <;> ring

lemma dt_mass (u q z : Bool → ℝ) : dt u z * mass q = dt q z * mass u + dt u q * mass z := by
  simp only [mass_bool, dt]; ring

lemma dt_self (u : Bool → ℝ) : dt u u = 0 := by unfold dt; ring
lemma dt_swap (u v : Bool → ℝ) : dt u v = -dt v u := by unfold dt; ring

lemma parallel_of_dt {q v : Bool → ℝ} (hq : 0 < mass q) (h : dt v q = 0) :
    v = (mass v / mass q) • q := by
  have h1 := mass_bool q; have h2 := mass_bool v
  unfold dt at h
  funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hq.ne', h1, h2]
  cases x
  · linear_combination h
  · linear_combination -h

/-- Two-point splittings control all splittings. -/
lemma split_two {G : (Bool → ℝ) → ℝ} (hG : Hom G) {q : Bool → ℝ} {T : ℝ} (hq : 0 < mass q)
    (h : ∀ v w, 0 ≤ v → 0 ≤ w → v + w = q → G v + G w ≤ T) {m : ι → Bool → ℝ}
    (hm : ∀ i, 0 ≤ m i) (hs : ∑ i, m i = q) : ∑ i, G (m i) ≤ T := by
  classical
  have q0 : 0 ≤ q := hs ▸ sum_nonneg_fun _ hm
  have hG0 : G 0 = 0 := by simpa using hG 0 le_rfl 0 le_rfl
  have hGq : G q ≤ T := by have := h q 0 q0 le_rfl (add_zero q); rwa [hG0, add_zero] at this
  have hsm : ∑ i, mass (m i) = mass q := by rw [← hs, mass_sum]
  set δ : ι → ℝ := fun i => dt q (m i)
  have hδ : ∑ i, δ i = 0 := by
    have : ∑ i, δ i = dt q (∑ i, m i) := by
      simp only [δ, dt, Finset.sum_apply, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [this, hs, dt_self]
  -- pairwise bound
  have pair : ∀ i j, δ i ≤ 0 → 0 ≤ δ j → (δ j * G (m i) - δ i * G (m j)) * mass q ≤
      (δ j * mass (m i) - δ i * mass (m j)) * T := by
    intro i j hi hj
    set c := δ j * mass (m i) - δ i * mass (m j) with hc
    have c0 : 0 ≤ c := by
      have := mul_nonneg hj (mass_nonneg (hm i))
      have := mul_nonneg (neg_nonneg.mpr hi) (mass_nonneg (hm j))
      rw [hc]; linarith
    have vec : mass q • (δ j • m i + (-δ i) • m j) = c • q := by
      have e := dt_cramer (m i) (m j) q
      have e' : dt q (m j) • m i + dt (m i) q • m j = dt (m i) (m j) • q := e.symm
      have e2 : dt (m i) q = -δ i := dt_swap _ _
      rw [e2] at e'
      rw [show δ j • m i + (-δ i) • m j = dt (m i) (m j) • q from e', smul_smul, mul_comm,
        dt_mass (m i) q (m j), e2]
      congr 1; rw [hc]; ring
    rcases c0.eq_or_lt with hz | hp
    · have a : δ j * mass (m i) = 0 := by
        have := mul_nonneg hj (mass_nonneg (hm i))
        have := mul_nonneg (neg_nonneg.mpr hi) (mass_nonneg (hm j))
        linarith
      have b : δ i * mass (m j) = 0 := by linarith
      have a' : δ j * G (m i) = 0 := by
        rcases mul_eq_zero.mp a with k | k
        · rw [k, zero_mul]
        · rw [eq_zero_of_mass (hm i) k, hG0, mul_zero]
      have b' : δ i * G (m j) = 0 := by
        rcases mul_eq_zero.mp b with k | k
        · rw [k, zero_mul]
        · rw [eq_zero_of_mass (hm j) k, hG0, mul_zero]
      rw [a', b', ← hz]; simp
    · have k1 : 0 ≤ mass q * δ j / c := div_nonneg (mul_nonneg hq.le hj) hp.le
      have k2 : 0 ≤ mass q * (-δ i) / c := div_nonneg (mul_nonneg hq.le (neg_nonneg.mpr hi)) hp.le
      have key := h ((mass q * δ j / c) • m i) ((mass q * (-δ i) / c) • m j)
        (smul_nonneg k1 (hm i)) (smul_nonneg k2 (hm j)) (by
          have : c⁻¹ • (mass q • (δ j • m i + (-δ i) • m j)) = q := by
            rw [vec, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
          refine Eq.trans ?_ this
          funext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
      rw [hG _ k1 _ (hm i), hG _ k2 _ (hm j)] at key
      have := mul_le_mul_of_nonneg_left key hp.le
      have e : c * (mass q * δ j / c * G (m i) + mass q * -δ i / c * G (m j)) =
          (δ j * G (m i) - δ i * G (m j)) * mass q := by field_simp; ring
      rw [e] at this; exact this
  set N := Finset.univ.filter fun i => δ i < 0
  set Q := Finset.univ.filter fun i => 0 < δ i
  set Z := Finset.univ.filter fun i => δ i = 0
  have part : ∀ F : ι → ℝ, ∑ i, F i = ∑ i ∈ N, F i + ∑ i ∈ Q, F i + ∑ i ∈ Z, F i := by
    intro F
    have e : ∀ i, F i = (if δ i < 0 then F i else 0) + (if 0 < δ i then F i else 0)
        + (if δ i = 0 then F i else 0) := by
      intro i
      rcases lt_trichotomy (δ i) 0 with k | k | k
      · simp [k, k.ne, k.le, not_lt.mpr k.le]
      · simp [k]
      · simp [k, k.ne', not_lt.mpr k.le]
    simp only [N, Q, Z, Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => e i
  have zpart : ∑ i ∈ Z, G (m i) * mass q ≤ ∑ i ∈ Z, mass (m i) * T := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hi0 : δ i = 0 := (Finset.mem_filter.mp hi).2
    have hpar := parallel_of_dt hq (show dt (m i) q = 0 by rw [dt_swap]; simpa using hi0)
    have hr : 0 ≤ mass (m i) / mass q := div_nonneg (mass_nonneg (hm i)) hq.le
    have : G (m i) = mass (m i) / mass q * G q := by
      conv_lhs => rw [hpar]
      exact hG _ hr _ q0
    rw [this, show mass (m i) / mass q * G q * mass q = mass (m i) * G q by field_simp]
    exact mul_le_mul_of_nonneg_left hGq (mass_nonneg (hm i))
  set A := ∑ j ∈ Q, δ j with hA
  have hAN : ∑ i ∈ N, δ i = -A := by
    have := part δ
    rw [hδ, show ∑ i ∈ Z, δ i = 0 from Finset.sum_eq_zero fun i hi => (Finset.mem_filter.mp hi).2]
      at this
    linarith
  have dbl := Finset.sum_le_sum fun i (hi : i ∈ N) => Finset.sum_le_sum fun j (hj : j ∈ Q) =>
    pair i j (Finset.mem_filter.mp hi).2.le (Finset.mem_filter.mp hj).2.le
  have exp : ∀ F : ι → ℝ, ∑ i ∈ N, ∑ j ∈ Q, (δ j * F i - δ i * F j) =
      A * (∑ i ∈ N, F i + ∑ j ∈ Q, F j) := by
    intro F
    simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hAN, ← hA]; ring
  simp only [← Finset.sum_mul] at dbl zpart
  rw [exp, exp] at dbl
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun j hj => (Finset.mem_filter.mp hj).2.le
  have goal' : (∑ i, G (m i)) * mass q ≤ T * mass q := by
    rw [part, ← hsm, part (fun i => mass (m i))]
    rw [← hsm, part (fun i => mass (m i))] at zpart dbl
    rcases hA0.eq_or_lt with hz | hp
    · have hQ : Q = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have := (Finset.sum_eq_zero_iff_of_nonneg fun j hj => (Finset.mem_filter.mp hj).2.le).mp
          hz.symm j hj
        exact (Finset.mem_filter.mp hj).2.ne' this
      have hN : N = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        have h1 : ∑ i ∈ N, -δ i = 0 := by rw [Finset.sum_neg_distrib, hAN, ← hz]; simp
        have := (Finset.sum_eq_zero_iff_of_nonneg fun j hj =>
          (neg_pos.mpr (Finset.mem_filter.mp hj).2).le).mp h1 j hj
        have := (Finset.mem_filter.mp hj).2
        linarith
      rw [hN, hQ] at zpart ⊢
      simp only [Finset.sum_empty, zero_add] at zpart ⊢
      linarith
    · have := le_of_mul_le_mul_left (by simpa only [mul_assoc] using dbl) hp
      linarith
  exact le_of_mul_le_mul_right goal' hq

/-- Comparison of two two-point splittings of the same vector. -/
lemma two_chords {G : (Bool → ℝ) → ℝ} (hG : Hom G) {C₁ C₂ M : ℝ} (hM1 : C₁ ≤ M) (hM2 : C₂ ≤ M)
    (h1 : ∀ a b, 0 ≤ a → 0 ≤ b → G (a + b) - G a - G b ≤ C₁ * mass (a + b))
    (h2 : ∀ a b, 0 ≤ a → 0 ≤ b → G a + G b - G (a + b) ≤ C₂ * mass (a + b))
    {q v w v' w' : Bool → ℝ} (hq : 0 < mass q) (hv : 0 ≤ v) (hw : 0 ≤ w) (hv' : 0 ≤ v')
    (hw' : 0 ≤ w') (e : v + w = q) (e' : v' + w' = q) :
    G v + G w - (G v' + G w') ≤ M * mass q := by
  -- orient both splittings
  wlog o : 0 ≤ dt v w generalizing v w
  · have := this hw hv (by rw [add_comm]; exact e) (by rw [dt_swap]; linarith [not_le.mp o])
    linarith
  wlog o' : 0 ≤ dt v' w' generalizing v' w'
  · have := this hw' hv' (by rw [add_comm]; exact e') (by rw [dt_swap]; linarith [not_le.mp o'])
    linarith
  have mv := mass_nonneg hv; have mw := mass_nonneg hw
  have mv' := mass_nonneg hv'; have mw' := mass_nonneg hw'
  have q0 : 0 ≤ q := e ▸ add_nonneg hv hw
  have mq1 : mass v + mass w = mass q := by rw [← e]; simp only [mass_bool, Pi.add_apply]; ring
  have mq2 : mass v' + mass w' = mass q := by rw [← e']; simp only [mass_bool, Pi.add_apply]; ring
  have upM : ∀ {C x : ℝ}, C ≤ M → 0 ≤ x → C * x ≤ M * x := fun h hx =>
    mul_le_mul_of_nonneg_right h hx
  -- degenerate splittings
  have deg : ∀ {a b : Bool → ℝ}, 0 ≤ a → 0 ≤ b → a + b = q → dt a b = 0 → G a + G b = G q := by
    intro a b ha hb hab hd
    have da : dt a q = 0 := by rw [← hab]; unfold dt at hd ⊢; simp only [Pi.add_apply]; linarith
    have db : dt b q = 0 := by rw [← hab]; unfold dt at hd ⊢; simp only [Pi.add_apply]; linarith
    have pa := parallel_of_dt hq da
    have pb := parallel_of_dt hq db
    have ga : G a = mass a / mass q * G q := by
      conv_lhs => rw [pa]
      exact hG _ (div_nonneg (mass_nonneg ha) hq.le) _ q0
    have gb : G b = mass b / mass q * G q := by
      conv_lhs => rw [pb]
      exact hG _ (div_nonneg (mass_nonneg hb) hq.le) _ q0
    have mm : mass a + mass b = mass q := by
      rw [← hab]; simp only [mass_bool, Pi.add_apply]; ring
    rw [ga, gb, ← add_mul, ← add_div, mm, div_self hq.ne', one_mul]
  rcases o.eq_or_lt with z | p1
  · have := h1 v' w' hv' hw'
    rw [e'] at this
    rw [deg hv hw e z.symm]
    linarith [upM hM1 hq.le]
  rcases o'.eq_or_lt with z | p2
  · have := h2 v w hv hw
    rw [e] at this
    rw [deg hv' hw' e' z.symm]
    linarith [upM hM2 hq.le]
  -- scaled forms of the two hypotheses
  have H1 : ∀ {d a b : ℝ} {r x y : Bool → ℝ}, 0 ≤ d → 0 ≤ a → 0 ≤ b → 0 ≤ r → 0 ≤ x → 0 ≤ y →
      d • r = a • x + b • y → d * G r - a * G x - b * G y ≤ C₁ * (d * mass r) := by
    intro d a b r x y hd ha hb hr hx hy h
    have := h1 (a • x) (b • y) (smul_nonneg ha hx) (smul_nonneg hb hy)
    rwa [← h, hG _ hd _ hr, hG _ ha _ hx, hG _ hb _ hy, mass_smul] at this
  have H2 : ∀ {d a b : ℝ} {r x y : Bool → ℝ}, 0 ≤ d → 0 ≤ a → 0 ≤ b → 0 ≤ r → 0 ≤ x → 0 ≤ y →
      d • r = a • x + b • y → a * G x + b * G y - d * G r ≤ C₂ * (d * mass r) := by
    intro d a b r x y hd ha hb hr hx hy h
    have := h2 (a • x) (b • y) (smul_nonneg ha hx) (smul_nonneg hb hy)
    rwa [← h, hG _ hd _ hr, hG _ ha _ hx, hG _ hb _ hy, mass_smul] at this
  have dvq : dt v q = dt v w := by rw [← e]; simp only [dt, Pi.add_apply]; ring
  have dqw : dt q w = dt v w := by rw [← e]; simp only [dt, Pi.add_apply]; ring
  have dvq' : dt v' q = dt v' w' := by rw [← e']; simp only [dt, Pi.add_apply]; ring
  have dqw' : dt q w' = dt v' w' := by rw [← e']; simp only [dt, Pi.add_apply]; ring
  have x1 : 0 ≤ dt v w' := by
    have := dt_mass v q w'
    rw [dqw', dvq] at this
    have h3 : 0 ≤ dt v w' * mass q := by rw [this]; positivity
    exact nonneg_of_mul_nonneg_left h3 hq
  have x2 : 0 ≤ dt v' w := by
    have := dt_mass v' q w
    rw [dqw, dvq'] at this
    have h3 : 0 ≤ dt v' w * mass q := by rw [this]; positivity
    exact nonneg_of_mul_nonneg_left h3 hq
  have s1 : dt v w' + dt w w' = dt v' w' := by
    rw [← dqw', ← e]; simp only [dt, Pi.add_apply]; ring
  have s2 : dt v' v + dt v' w = dt v' w' := by
    rw [← dvq', ← e]; simp only [dt, Pi.add_apply]; ring
  have s3 : dt v v' + dt v w' = dt v w := by
    rw [← dvq, ← e']; simp only [dt, Pi.add_apply]; ring
  have s4 : dt v' w + dt w' w = dt v w := by
    rw [← dqw, ← e']; simp only [dt, Pi.add_apply]; ring
  have sw1 := dt_swap v v'
  have sw2 := dt_swap w w'
  rcases le_total 0 (dt v' v) with a | a
  · rcases le_total 0 (dt w w') with b | b
    · -- `v', w'` outside
      have k1 := H1 (r := v) (x := v') (y := w') p2.le x1 a hv hv' hw' (dt_cramer v' w' v)
      have k2 := H1 (r := w) (x := v') (y := w') p2.le b x2 hw hv' hw' (dt_cramer v' w' w)
      have : dt v' w' * (G v + G w - (G v' + G w')) ≤ dt v' w' * (C₁ * mass q) := by
        rw [← mq1]
        have t1 : dt v' w' * G v' = (dt v w' + dt w w') * G v' := by rw [s1]
        have t2 : dt v' w' * G w' = (dt v' v + dt v' w) * G w' := by rw [s2]
        linarith
      linarith [le_of_mul_le_mul_left this p2, upM hM1 hq.le]
    · -- crossing: `v' ≤ v ≤ q ≤ w' ≤ w`
      have b' : 0 ≤ dt w' w := by linarith
      have k1 := H1 (r := v) (x := v') (y := w') p2.le x1 a hv hv' hw' (dt_cramer v' w' v)
      have k2 := H2 (r := w') (x := v) (y := w) p1.le b' x1 hw' hv hw (dt_cramer v w w')
      have pos : 0 < dt v w' := by
        have := dt_mass v q w'
        rw [dqw', dvq] at this
        have : 0 < dt v w' * mass q := by
          rw [this]
          rcases mv.eq_or_lt with z | z
          · have : dt v w = 0 := by rw [eq_zero_of_mass hv z.symm]; simp [dt]
            linarith
          · have := mul_pos p2 z
            have := mul_nonneg p1.le mw'
            linarith
        exact pos_of_mul_pos_left this hq.le
      have ml := dt_mass v q w'
      rw [dqw', dvq] at ml
      have : dt v w' * (G v + G w - (G v' + G w')) ≤ dt v w' * (M * mass q) := by
        have t1 : dt v' w' * G v + dt w' w * G v = dt v w' * G v := by
          rw [← add_mul]; congr 1; linarith
        have t2 : dt v w * G w' + dt v' v * G w' = dt v w' * G w' := by
          rw [← add_mul]; congr 1; linarith
        have u1 := upM hM1 (mul_nonneg p2.le mv)
        have u2 := upM hM2 (mul_nonneg p1.le mw')
        have : dt v w' * (M * mass q) = M * (dt v' w' * mass v) + M * (dt v w * mass w') := by
          linear_combination M * ml
        rw [this]; linarith
      exact le_of_mul_le_mul_left this pos
  · have a' : 0 ≤ dt v v' := by linarith
    rcases le_total 0 (dt w w') with b | b
    · -- crossing: `v ≤ v' ≤ q ≤ w ≤ w'`
      have k1 := H2 (r := v') (x := v) (y := w) p1.le x2 a' hv' hv hw (dt_cramer v w v')
      have k2 := H1 (r := w) (x := v') (y := w') p2.le b x2 hw hv' hw' (dt_cramer v' w' w)
      have ml := dt_mass v' q w
      rw [dqw, dvq'] at ml
      have pos : 0 < dt v' w := by
        have : 0 < dt v' w * mass q := by
          rw [ml]
          rcases mv'.eq_or_lt with z | z
          · have : dt v' w' = 0 := by rw [eq_zero_of_mass hv' z.symm]; simp [dt]
            linarith
          · have := mul_pos p1 z
            have := mul_nonneg p2.le mw
            linarith
        exact pos_of_mul_pos_left this hq.le
      have : dt v' w * (G v + G w - (G v' + G w')) ≤ dt v' w * (M * mass q) := by
        have t1 : dt v' w' * G w + dt v v' * G w = dt v' w * G w := by
          rw [← add_mul]; congr 1; linarith
        have t2 : dt v w * G v' + dt w w' * G v' = dt v' w * G v' := by
          rw [← add_mul]; congr 1; linarith
        have u1 := upM hM2 (mul_nonneg p1.le mv')
        have u2 := upM hM1 (mul_nonneg p2.le mw)
        have : dt v' w * (M * mass q) = M * (dt v w * mass v') + M * (dt v' w' * mass w) := by
          linear_combination M * ml
        rw [this]; linarith
      exact le_of_mul_le_mul_left this pos
    · -- `v, w` outside
      have b' : 0 ≤ dt w' w := by linarith
      have k1 := H2 (r := v') (x := v) (y := w) p1.le x2 a' hv' hv hw (dt_cramer v w v')
      have k2 := H2 (r := w') (x := v) (y := w) p1.le b' x1 hw' hv hw (dt_cramer v w w')
      have : dt v w * (G v + G w - (G v' + G w')) ≤ dt v w * (C₂ * mass q) := by
        rw [← mq2]
        have t1 : dt v w * G v = (dt v' w + dt w' w) * G v := by rw [s4]
        have t2 : dt v w * G w = (dt v v' + dt v w') * G w := by rw [s3]
        linarith
      linarith [le_of_mul_le_mul_left this p1, upM hM2 hq.le]

/-- **Envelope-width lemma for binary inputs.** -/
theorem width_binary {G : (Bool → ℝ) → ℝ} (hG : Hom G) {C₁ C₂ M : ℝ} (hM1 : C₁ ≤ M)
    (hM2 : C₂ ≤ M) (h1 : ∀ a b, 0 ≤ a → 0 ≤ b → G (a + b) - G a - G b ≤ C₁ * mass (a + b))
    (h2 : ∀ a b, 0 ≤ a → 0 ≤ b → G a + G b - G (a + b) ≤ C₂ * mass (a + b))
    {m : ι → Bool → ℝ} {n : κ → Bool → ℝ} (hm : ∀ i, 0 ≤ m i) (hn : ∀ j, 0 ≤ n j)
    (hs : ∑ i, m i = ∑ j, n j) :
    ∑ i, G (m i) - ∑ j, G (n j) ≤ M * mass (∑ i, m i) := by
  set q := ∑ i, m i with hqd
  have q0 : 0 ≤ q := sum_nonneg_fun _ hm
  rcases (mass_nonneg q0).eq_or_lt with z | hq
  · have hG0 : G 0 = 0 := by simpa using hG 0 le_rfl 0 le_rfl
    have zm : ∀ i, m i = 0 := fun i => eq_zero_of_mass (hm i)
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mass_nonneg (hm i)).mp
        (by rw [← mass_sum, ← hqd]; exact z.symm) i (Finset.mem_univ i))
    have zn : ∀ i, n i = 0 := fun i => eq_zero_of_mass (hn i)
      ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mass_nonneg (hn i)).mp
        (by rw [← mass_sum, ← hs]; exact z.symm) i (Finset.mem_univ i))
    rw [← z]; simp [zm, zn, hG0]
  have hneg : Hom fun v => -G v := fun c hc v hv => by dsimp only; rw [hG c hc v hv]; ring
  have a := split_two hG hq (T := ∑ j, G (n j) + M * mass q) (fun v w hv hw e => by
    have b := split_two hneg hq (T := M * mass q - (G v + G w)) (fun v' w' hv' hw' e' => by
      have := two_chords hG hM1 hM2 h1 h2 hq hv hw hv' hw' e e'
      linarith) hn hs.symm
    simp only [Finset.sum_neg_distrib] at b
    linarith) hm rfl
  linarith

end InfoTheory.PaperProofs.BcTwoConfidentialMessages
