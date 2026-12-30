import Mathlib

/-!
# The capacity profile `F_K` (Lemma 1, part 1)

`FK K P N d` is the three-piece profile of equation (FK-profile) of the paper, in bits:

* `d ≤ (K-1)N`:            `½ log₂((T+d)/(N+d))`,
* `(K-1)N < d < (K-1)T`:  `½ log₂(T+d) - (K-1)/(2K) log₂(Kd/(K-1)) - 1/(2K) log₂(KN)`,
* `d ≥ (K-1)T`:            `1/(2K) log₂(T/N)`,

with `T = P + N`.  `F2` is the two-receiver profile `F` written with a square root.
-/

open Real Set

namespace InfoTheory.PaperProofs.CarbonCopyingDirtyPaper

/-- First branch of `F_K`. -/
noncomputable def fkLow (P N d : ℝ) : ℝ := 1 / 2 * logb 2 ((P + N + d) / (N + d))

/-- Middle branch of `F_K`. -/
noncomputable def fkMid (K : ℕ) (P N d : ℝ) : ℝ :=
  1 / 2 * logb 2 (P + N + d) - ((K : ℝ) - 1) / (2 * K) * logb 2 ((K : ℝ) * d / ((K : ℝ) - 1))
    - 1 / (2 * (K : ℝ)) * logb 2 ((K : ℝ) * N)

/-- Time-sharing value `1/(2K) log₂(T/N)`. -/
noncomputable def fkTS (K : ℕ) (P N : ℝ) : ℝ := 1 / (2 * (K : ℝ)) * logb 2 ((P + N) / N)

/-- The capacity profile `F_K(d)` of the paper (bits). -/
noncomputable def FK (K : ℕ) (P N d : ℝ) : ℝ :=
  if d ≤ ((K : ℝ) - 1) * N then fkLow P N d
  else if d < ((K : ℝ) - 1) * (P + N) then fkMid K P N d
  else fkTS K P N

/-- The two-receiver profile `F(q)` of the paper, written as in equation (F-profile). -/
noncomputable def F2 (P N q : ℝ) : ℝ :=
  if q ≤ N then 1 / 2 * logb 2 ((P + N + q) / (N + q))
  else if q < P + N then 1 / 2 * logb 2 ((P + N + q) / (2 * Real.sqrt (N * q)))
  else 1 / 4 * logb 2 ((P + N) / N)

section
variable {K : ℕ} {P N : ℝ}

lemma K_sub_one_pos (hK : 2 ≤ K) : (0 : ℝ) < (K : ℝ) - 1 := by
  have : (2 : ℝ) ≤ K := by exact_mod_cast hK
  linarith

lemma K_pos (hK : 2 ≤ K) : (0 : ℝ) < (K : ℝ) := by
  have : (2 : ℝ) ≤ K := by exact_mod_cast hK
  linarith

/-- Value at the left breakpoint: the low and middle branches agree at `d = (K-1)N`. -/
lemma fkMid_left (hK : 2 ≤ K) (hP : 0 < P) (hN : 0 < N) :
    fkMid K P N (((K : ℝ) - 1) * N) = fkLow P N (((K : ℝ) - 1) * N) := by
  have h1 := K_sub_one_pos hK
  have h0 := K_pos hK
  unfold fkMid fkLow
  have e1 : (K : ℝ) * (((K : ℝ) - 1) * N) / ((K : ℝ) - 1) = (K : ℝ) * N := by
    field_simp
  have e2 : N + ((K : ℝ) - 1) * N = (K : ℝ) * N := by ring
  rw [e1, e2, logb_div (by positivity) (by positivity)]
  field_simp
  ring

/-- Value at the right breakpoint: the middle branch equals the time-sharing value at `d = (K-1)T`. -/
lemma fkMid_right (hK : 2 ≤ K) (hP : 0 < P) (hN : 0 < N) :
    fkMid K P N (((K : ℝ) - 1) * (P + N)) = fkTS K P N := by
  have h1 := K_sub_one_pos hK
  have h0 := K_pos hK
  unfold fkMid fkTS
  have e1 : (K : ℝ) * (((K : ℝ) - 1) * (P + N)) / ((K : ℝ) - 1) = (K : ℝ) * (P + N) := by
    field_simp
  have e2 : P + N + ((K : ℝ) - 1) * (P + N) = (K : ℝ) * (P + N) := by ring
  rw [e1, e2, logb_div (by positivity) (by positivity),
    logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity)]
  field_simp
  ring

/-- `F_K(0) = ½ log₂(1 + P/N)`. -/
theorem FK_zero (hK : 2 ≤ K) (hP : 0 < P) (hN : 0 < N) :
    FK K P N 0 = 1 / 2 * logb 2 (1 + P / N) := by
  have h1 := K_sub_one_pos hK
  unfold FK fkLow
  rw [if_pos (by positivity)]
  congr 2
  field_simp
  ring

/-- `F_K` is constant, equal to `1/(2K) log₂(1 + P/N)`, on `[(K-1)T, ∞)`. -/
theorem FK_of_ge (hK : 2 ≤ K) (hP : 0 < P) (hN : 0 < N) {d : ℝ}
    (hd : ((K : ℝ) - 1) * (P + N) ≤ d) :
    FK K P N d = 1 / (2 * (K : ℝ)) * logb 2 (1 + P / N) := by
  have h1 := K_sub_one_pos hK
  have hlt : ((K : ℝ) - 1) * N < d := by nlinarith
  unfold FK fkTS
  rw [if_neg (not_le.mpr hlt), if_neg (not_lt.mpr hd)]
  congr 2
  field_simp
  ring

lemma fkLow_continuousOn (hN : 0 < N) (hP : 0 < P) : ContinuousOn (fkLow P N) (Ici 0) := by
  have hc : ContinuousOn (fun d : ℝ => (P + N + d) / (N + d)) (Ici 0) := by
    refine ContinuousOn.div (continuousOn_const.add continuousOn_id)
      (continuousOn_const.add continuousOn_id) ?_
    intro x hx
    have : (0 : ℝ) ≤ x := hx
    show N + x ≠ 0
    positivity
  have hl : ContinuousOn (fun d : ℝ => Real.log ((P + N + d) / (N + d))) (Ici 0) := by
    refine hc.log ?_
    intro x hx
    have : (0 : ℝ) ≤ x := hx
    show (P + N + x) / (N + x) ≠ 0
    positivity
  have : fkLow P N = fun d => 1 / 2 * (Real.log ((P + N + d) / (N + d)) / Real.log 2) := by
    funext d; simp [fkLow, Real.logb]
  rw [this]
  exact continuousOn_const.mul (hl.div_const (Real.log 2))

lemma fkMid_continuousOn (hK : 2 ≤ K) (hN : 0 < N) (hP : 0 < P) :
    ContinuousOn (fkMid K P N) (Ioi 0) := by
  have h1 := K_sub_one_pos hK
  have h0 := K_pos hK
  have hA : ContinuousOn (fun d : ℝ => Real.log (P + N + d)) (Ioi 0) := by
    refine ContinuousOn.log (continuousOn_const.add continuousOn_id) ?_
    intro x hx
    have : (0 : ℝ) < x := hx
    show P + N + x ≠ 0
    positivity
  have hB : ContinuousOn (fun d : ℝ => Real.log ((K : ℝ) * d / ((K : ℝ) - 1))) (Ioi 0) := by
    refine ContinuousOn.log ((continuousOn_const.mul continuousOn_id).div_const _) ?_
    intro x hx
    have : (0 : ℝ) < x := hx
    show (K : ℝ) * x / ((K : ℝ) - 1) ≠ 0
    positivity
  have : fkMid K P N = fun d => 1 / 2 * (Real.log (P + N + d) / Real.log 2)
      - ((K : ℝ) - 1) / (2 * K) * (Real.log ((K : ℝ) * d / ((K : ℝ) - 1)) / Real.log 2)
      - 1 / (2 * (K : ℝ)) * logb 2 ((K : ℝ) * N) := by
    funext d; simp [fkMid, Real.logb]
  rw [this]
  exact ((continuousOn_const.mul (hA.div_const _)).sub
    (continuousOn_const.mul (hB.div_const _))).sub continuousOn_const

/-- Lemma 1(1), continuity: `F_K` is continuous on `[0, ∞)`. -/
theorem FK_continuousOn (hK : 2 ≤ K) (hP : 0 < P) (hN : 0 < N) :
    ContinuousOn (FK K P N) (Ici 0) := by
  have h1 := K_sub_one_pos hK
  have hac : ((K : ℝ) - 1) * N < ((K : ℝ) - 1) * (P + N) := by nlinarith
  unfold FK
  apply ContinuousOn.if
  · intro a ha
    have hfa : a ∈ {b : ℝ | b = ((K : ℝ) - 1) * N} :=
      frontier_le_subset_eq continuous_id continuous_const ha.2
    simp only [mem_setOf_eq] at hfa
    subst hfa
    rw [if_pos hac, fkMid_left hK hP hN]
  · apply (fkLow_continuousOn hN hP).mono
    exact inter_subset_left
  · -- inner `if` on `[0,∞) ∩ closure {d | ¬ d ≤ (K-1)N}`
    have hsub : Ici (0 : ℝ) ∩ closure {a : ℝ | ¬a ≤ ((K : ℝ) - 1) * N} ⊆
        Ici (((K : ℝ) - 1) * N) := by
      intro x hx
      have : x ∈ closure {a : ℝ | ((K : ℝ) - 1) * N < a} := by
        simpa only [not_le] using hx.2
      exact closure_lt_subset_le continuous_const continuous_id this
    apply ContinuousOn.mono _ hsub
    apply ContinuousOn.if
    · intro a ha
      have hfa : a ∈ {b : ℝ | b = ((K : ℝ) - 1) * (P + N)} :=
        frontier_lt_subset_eq continuous_id continuous_const ha.2
      simp only [mem_setOf_eq] at hfa
      subst hfa
      exact fkMid_right hK hP hN
    · apply (fkMid_continuousOn hK hN hP).mono
      intro x hx
      have hx1 : ((K : ℝ) - 1) * N ≤ x := hx.1
      have : 0 < ((K : ℝ) - 1) * N := by positivity
      show (0 : ℝ) < x
      linarith
    · exact continuousOn_const

lemma fkLow_strictAntiOn (hP : 0 < P) (hN : 0 < N) : StrictAntiOn (fkLow P N) (Ici 0) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  unfold fkLow
  have : (P + N + y) / (N + y) < (P + N + x) / (N + x) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have := logb_lt_logb (b := 2) (by norm_num) (by positivity) this
  linarith

/-- Derivative of the middle branch. -/
lemma fkMid_hasDerivAt (hK : 2 ≤ K) (hP : 0 < P) (hN : 0 < N) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fkMid K P N)
      (1 / 2 * (1 / (P + N + x) / Real.log 2)
        - ((K : ℝ) - 1) / (2 * K) * (1 / x / Real.log 2)) x := by
  have h1 := K_sub_one_pos hK
  have h0 := K_pos hK
  unfold fkMid
  have hA : HasDerivAt (fun d : ℝ => logb 2 (P + N + d)) (1 / (P + N + x) / Real.log 2) x := by
    have := ((hasDerivAt_id' x).const_add (P + N)).log (by positivity)
    simp only [Real.logb]
    convert this.div_const (Real.log 2) using 1
  have hB : HasDerivAt (fun d : ℝ => logb 2 ((K : ℝ) * d / ((K : ℝ) - 1)))
      (1 / x / Real.log 2) x := by
    have hlin : HasDerivAt (fun d : ℝ => (K : ℝ) * d / ((K : ℝ) - 1)) ((K : ℝ) / ((K : ℝ) - 1)) x := by
      simpa using ((hasDerivAt_id x).const_mul (K : ℝ)).div_const ((K : ℝ) - 1)
    have := hlin.log (by positivity)
    simp only [Real.logb]
    convert this.div_const (Real.log 2) using 1
    field_simp
  have := ((hA.const_mul (1 / 2)).sub (hB.const_mul (((K : ℝ) - 1) / (2 * K)))).sub_const
    (1 / (2 * (K : ℝ)) * logb 2 ((K : ℝ) * N))
  simpa using this

lemma fkMid_strictAntiOn (hK : 2 ≤ K) (hP : 0 < P) (hN : 0 < N) :
    StrictAntiOn (fkMid K P N) (Icc (((K : ℝ) - 1) * N) (((K : ℝ) - 1) * (P + N))) := by
  have h1 := K_sub_one_pos hK
  have h0 := K_pos hK
  have hpos : 0 < ((K : ℝ) - 1) * N := by positivity
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · apply (fkMid_continuousOn hK hN hP).mono
    intro x hx; exact lt_of_lt_of_le hpos hx.1
  · intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := lt_trans hpos hx.1
    rw [(fkMid_hasDerivAt hK hP hN hx0).deriv]
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have key : 1 / (P + N + x) < ((K : ℝ) - 1) / K * (1 / x) := by
      rw [div_lt_iff₀ (by positivity)]
      field_simp
      nlinarith [hx.2]
    have : 1 / 2 * (1 / (P + N + x) / Real.log 2) - ((K : ℝ) - 1) / (2 * K) * (1 / x / Real.log 2)
        = (1 / (P + N + x) - ((K : ℝ) - 1) / K * (1 / x)) / (2 * Real.log 2) := by
      field_simp
    rw [this]
    apply div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- Lemma 1(1), strict monotonicity: `F_K` is strictly decreasing on `[0, (K-1)T]`. -/
theorem FK_strictAntiOn (hK : 2 ≤ K) (hP : 0 < P) (hN : 0 < N) :
    StrictAntiOn (FK K P N) (Icc 0 (((K : ℝ) - 1) * (P + N))) := by
  have h1 := K_sub_one_pos hK
  set a := ((K : ℝ) - 1) * N with ha
  set c := ((K : ℝ) - 1) * (P + N) with hc
  have hapos : 0 < a := by positivity
  have hac : a < c := by rw [ha, hc]; nlinarith
  -- `FK` on `[0, c]` agrees with a function that is `fkLow` below `a` and `fkMid` above.
  have hval : ∀ x ∈ Icc 0 c, FK K P N x = if x ≤ a then fkLow P N x else fkMid K P N x := by
    intro x hx
    unfold FK
    by_cases hxa : x ≤ a
    · rw [if_pos hxa, if_pos hxa]
    · rw [if_neg hxa, if_neg hxa]
      rcases lt_or_eq_of_le hx.2 with h | h
      · rw [if_pos h]
      · rw [if_neg (by rw [h]; exact lt_irrefl _), h]
        exact (fkMid_right hK hP hN).symm
  have hmid := fkMid_strictAntiOn hK hP hN
  have hlow := fkLow_strictAntiOn hP hN
  have hjoin : fkMid K P N a = fkLow P N a := fkMid_left hK hP hN
  intro x hx y hy hxy
  rw [hval x hx, hval y hy]
  by_cases hya : y ≤ a
  · rw [if_pos (le_trans hxy.le hya), if_pos hya]
    exact hlow (mem_Ici.mpr hx.1) (mem_Ici.mpr hy.1) hxy
  · rw [if_neg hya]
    have hyI : y ∈ Icc a c := ⟨le_of_lt (not_le.mp hya), hy.2⟩
    by_cases hxa : x ≤ a
    · rw [if_pos hxa]
      have h2 : fkMid K P N y < fkMid K P N a := hmid ⟨le_rfl, hac.le⟩ hyI (not_le.mp hya)
      rcases lt_or_eq_of_le hxa with h | h
      · have h3 : fkLow P N a < fkLow P N x := hlow (mem_Ici.mpr hx.1) (mem_Ici.mpr hapos.le) h
        linarith
      · rw [h]; linarith
    · rw [if_neg hxa]
      exact hmid ⟨le_of_lt (not_le.mp hxa), hx.2⟩ hyI hxy

lemma fkMid_two (hP : 0 < P) (hN : 0 < N) {q : ℝ} (hq : 0 < q) :
    fkMid 2 P N q = 1 / 2 * logb 2 ((P + N + q) / (2 * Real.sqrt (N * q))) := by
  have e : ((2 : ℕ) : ℝ) = 2 := by norm_num
  unfold fkMid
  rw [e]
  have e1 : (2 : ℝ) * q / (2 - 1) = 2 * q := by norm_num
  have hs : Real.sqrt (N * q) ≠ 0 := by positivity
  have hsq : logb 2 (Real.sqrt (N * q)) = 1 / 2 * logb 2 (N * q) := by
    rw [Real.sqrt_eq_rpow, logb_rpow_eq_mul_logb_of_pos (by positivity)]
  rw [e1, logb_div (x := P + N + q) (y := 2 * Real.sqrt (N * q)) (by positivity) (by positivity),
    logb_mul (x := (2 : ℝ)) (y := Real.sqrt (N * q)) (by norm_num) hs, hsq,
    logb_mul (x := N) (y := q) (by positivity) (by positivity),
    logb_mul (x := (2 : ℝ)) (y := q) (by norm_num) (by positivity),
    logb_mul (x := (2 : ℝ)) (y := N) (by norm_num) (by positivity)]
  ring

/-- Lemma 1(1), the two-receiver profile: `F_2 = F` on `[0, ∞)`. -/
theorem FK_two_eq_F2 (hP : 0 < P) (hN : 0 < N) {q : ℝ} (hq : 0 ≤ q) :
    FK 2 P N q = F2 P N q := by
  have e : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
  have e2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  unfold FK F2
  rw [e, one_mul, one_mul]
  by_cases h1 : q ≤ N
  · rw [if_pos h1, if_pos h1]; rfl
  · rw [if_neg h1, if_neg h1]
    have hq0 : 0 < q := lt_of_lt_of_le hN (le_of_lt (not_le.mp h1))
    by_cases h2 : q < P + N
    · rw [if_pos h2, if_pos h2, fkMid_two hP hN hq0]
    · rw [if_neg h2, if_neg h2]
      unfold fkTS
      rw [e2]
      ring

end

end InfoTheory.PaperProofs.CarbonCopyingDirtyPaper
