import InfoTheory.PaperProofs.JohnsonLpTransitionSupport.Rows

/-!
# Upper bound and uniqueness in the simplex (Section III, "Upper bound and uniqueness")
-/

namespace InfoTheory.PaperProofs.JohnsonLpTransition

open Finset

section
variable {n w k : ℕ}

lemma Ac_zero : Ac n w k 0 = 0 := by simp [Ac, Xh_zero]
lemma Gc_zero : Gc n w k 0 = 0 := by simp [Gc, Xh_zero]

lemma Uc_pos (hs : Std n w k) : 0 < Uc n w k := by
  unfold Uc; have := hs.D_ge; have := hs.Q_ge
  have : 0 < Dr w k - 1 := by linarith
  positivity

lemma Hc_pos (hs : Std n w k) : 0 < Hc n w k := by
  unfold Hc; have := hs.D_ge; have := hs.Q_ge
  have : 0 < Dr w k - 2 := by linarith
  have : 0 < Qr n k - 2 := by linarith
  positivity

lemma Gc_pos (hs : Std n w k) {h : ℕ} (hh : 1 ≤ h) : 0 < Gc n w k h := by
  unfold Gc
  have := Uc_pos hs; have := Xh_pos hs hh; have := hs.Q_ge
  have : 0 < Qr n k + Xh n k h := by linarith
  positivity

lemma Xh_lt (hs : Std n w k) {h h' : ℕ} (hlt : h < h') : Xh n k h < Xh n k h' := by
  unfold Xh
  have := hs.Q_ge
  have : (h : ℝ) + 1 ≤ h' := by exact_mod_cast hlt
  have h0 : (0 : ℝ) ≤ h := by positivity
  nlinarith

lemma Vc_lt (hs : Std n w k) {h h' : ℕ} (hlt : h < h') : Vc n w k h' < Vc n w k h := by
  unfold Vc
  have hH := Hc_pos hs
  have hD := hs.D_ge
  have hX := Xh_lt hs hlt
  have hX0 := Xh_nonneg hs h
  have hQ := hs.Q_ge
  have hnum : 0 < Hc n w k * (Dr w k - 1) ^ 2 := by
    have : 0 < Dr w k - 1 := by linarith
    positivity
  apply div_lt_div_of_pos_left hnum (by linarith) (by linarith)

lemma Ac_one_pos (hs : Std n w k) : 0 < Ac n w k 1 := by
  unfold Ac
  rw [Xh_one]
  have := hs.D_ge; have := hs.Q_ge; have := hs.k_ge
  have : 1 - (Qr n k + 2 - Qr n k - 2) / (((k : ℝ) - 1) * (Dr w k + 1) ^ 2) = 1 := by ring
  rw [this, mul_one]
  have : 0 < Qr n k + 2 := by linarith
  positivity

/-- The bracket of `A_h` decreases in `h`; if `A_k > 0` then `A_h > 0` for `1 ≤ h ≤ k`. -/
lemma Ac_pos_of (hs : Std n w k) (hAk : 0 < Ac n w k k) {h : ℕ} (h1 : 1 ≤ h) (hhk : h ≤ k) :
    0 < Ac n w k h := by
  have hD := hs.D_ge; have hQ := hs.Q_ge; have hk := hs.k_ge
  have hc : 0 < ((k : ℝ) - 1) * (Dr w k + 1) ^ 2 := by
    have : 0 < (k : ℝ) - 1 := by linarith
    positivity
  have hpre : 0 < (Dr w k + 1) * Xh n k k / (Dr w k ^ 2 * k) := by
    have := Xh_pos hs (show 1 ≤ k by have := hs.hk; omega)
    positivity
  have hpre' : 0 < (Dr w k + 1) * Xh n k h / (Dr w k ^ 2 * k) := by
    have := Xh_pos hs h1
    positivity
  unfold Ac at hAk ⊢
  have hbk : 0 < 1 - (Xh n k k - Qr n k - 2) / (((k : ℝ) - 1) * (Dr w k + 1) ^ 2) := by
    by_contra hcon
    push_neg at hcon
    have := mul_nonpos_of_nonneg_of_nonpos hpre.le hcon
    linarith
  have hXle : Xh n k h ≤ Xh n k k := by
    rcases eq_or_lt_of_le hhk with he | hl
    · rw [he]
    · exact (Xh_lt hs hl).le
  have : 1 - (Xh n k k - Qr n k - 2) / (((k : ℝ) - 1) * (Dr w k + 1) ^ 2) ≤
      1 - (Xh n k h - Qr n k - 2) / (((k : ℝ) - 1) * (Dr w k + 1) ^ 2) := by
    have := div_le_div_of_nonneg_right (show Xh n k h - Qr n k - 2 ≤ Xh n k k - Qr n k - 2 by
      linarith) hc.le
    linarith
  exact mul_pos hpre' (by linarith)

lemma Ac_nonneg_of (hs : Std n w k) (hAk : 0 < Ac n w k k) {h : ℕ} (hhk : h ≤ k) :
    0 ≤ Ac n w k h := by
  rcases Nat.eq_zero_or_pos h with h0 | h0
  · subst h0; rw [Ac_zero]
  · exact (Ac_pos_of hs hAk h0 hhk).le

/-- Concavity selection: if `A_k/G_k > m = A_1/G_1` then `A_h - m G_h > 0` for `2 ≤ h ≤ k`. -/
lemma concavity (hs : Std n w k) (hend : mc n w k < Ac n w k k / Gc n w k k) {h : ℕ}
    (h2 : 2 ≤ h) (hhk : h ≤ k) : 0 < Ac n w k h - mc n w k * Gc n w k h := by
  have hD := hs.D_ge; have hQ := hs.Q_ge; have hk := hs.k_ge
  have hU := Uc_pos hs
  set c2 := ((k : ℝ) - 1) * (Dr w k + 1) ^ 2 with hc2
  have hc : 0 < c2 := by
    have : 0 < (k : ℝ) - 1 := by linarith
    positivity
  set κ := (Dr w k + 1) / (Dr w k ^ 2 * k * Uc n w k) with hκ
  have hκpos : 0 < κ := by positivity
  set φ : ℝ → ℝ := fun X => (Qr n k + X) * (1 - (X - Qr n k - 2) / c2) with hφ
  -- A_h / G_h = κ φ(X_h) for h ≥ 1
  have ratio : ∀ h, 1 ≤ h → Ac n w k h = κ * φ (Xh n k h) * Gc n w k h := by
    intro h hh
    have hX := Xh_pos hs hh
    simp only [hφ, hκ, Ac, Gc]
    rw [← hc2]
    field_simp
    try ring
  have hG1 := Gc_pos hs (show 1 ≤ 1 by norm_num)
  have hGk := Gc_pos hs (show 1 ≤ k by have := hs.hk; omega)
  have hGh := Gc_pos hs (show 1 ≤ h by omega)
  have hm : mc n w k = κ * φ (Xh n k 1) := by
    unfold mc; rw [ratio 1 le_rfl]; field_simp
  have hendφ : φ (Xh n k 1) < φ (Xh n k k) := by
    rw [hm, ratio k (by have := hs.hk; omega), mul_div_assoc, div_self hGk.ne', mul_one] at hend
    exact lt_of_mul_lt_mul_left hend hκpos.le
  rw [ratio h (by omega), hm]
  have hX1 : Xh n k 1 < Xh n k h := Xh_lt hs (by omega)
  have hXk : Xh n k h ≤ Xh n k k := by
    rcases eq_or_lt_of_le hhk with he | hl
    · rw [he]
    · exact (Xh_lt hs hl).le
  -- φ(X_h) > φ(X_1)
  have key : φ (Xh n k 1) < φ (Xh n k h) := by
    set a := Xh n k 1; set b := Xh n k k; set x := Xh n k h
    have hab : a < b := lt_of_lt_of_le hX1 hXk
    -- φ(x) - φ(a) = (x-a) * [ (φ b - φ a)/(b-a) + (b-x)/c2 ]
    have iden : φ x - φ a = (x - a) * ((φ b - φ a) / (b - a) + (b - x) / c2) := by
      simp only [hφ]
      field_simp
      ring
    have : 0 < (x - a) * ((φ b - φ a) / (b - a) + (b - x) / c2) := by
      apply mul_pos (by linarith)
      have : 0 < (φ b - φ a) / (b - a) := div_pos (by linarith) (by linarith)
      have : 0 ≤ (b - x) / c2 := div_nonneg (by linarith) hc.le
      linarith
    linarith
  have : κ * φ (Xh n k h) * Gc n w k h - κ * φ (Xh n k 1) * Gc n w k h =
      κ * Gc n w k h * (φ (Xh n k h) - φ (Xh n k 1)) := by ring
  rw [this]
  exact mul_pos (mul_pos hκpos hGh) (by linarith)

/-- Optimization in the simplex. -/
theorem simplex_opt (hs : Std n w k) {p : ℕ → ℝ}
    (hp0 : ∀ h, h ≤ k → 0 ≤ p h) (hp1 : ∑ h ∈ range (k + 1), p h = 1)
    (R1 : ∑ h ∈ range (k + 1), Ac n w k h * p h ≤ 1)
    (R2 : fc n w k ≤ ∑ h ∈ range (k + 1), Gc n w k h * p h)
    (R3 : 0 ≤ r2 w k - Hc n w k * r1 w k + ∑ h ∈ range (k + 1), Vc n w k h * p h)
    (hmix : bc n w k < zc n w k → mc n w k < Ac n w k k / Gc n w k k) :
    p k ≤ xc n w k ∧ (p k = xc n w k → ∀ h, h ≤ k → p h = pstar n w k h) := by
  have hk2 := hs.hk
  -- split off the top index
  have split : ∀ g : ℕ → ℝ, ∑ h ∈ range (k + 1), g h * p h =
      g k * p k + ∑ h ∈ range k, g h * p h := by
    intro g; rw [Finset.sum_range_succ]; ring
  have hp1' : ∑ h ∈ range k, p h = 1 - p k := by
    rw [Finset.sum_range_succ] at hp1; linarith
  -- p_h = 0 for 1 ≤ h < k from a vanishing weighted sum with positive weights
  have kill : ∀ g : ℕ → ℝ, (∀ h, h < k → 0 ≤ g h * p h) → (∀ h, 1 ≤ h → h < k → 0 < g h) →
      ∑ h ∈ range k, g h * p h ≤ 0 → ∀ h, 1 ≤ h → h < k → p h = 0 := by
    intro g hnn hpos hsum h h1 hk
    have hz : ∑ h ∈ range k, g h * p h = 0 :=
      le_antisymm hsum (Finset.sum_nonneg (fun i hi => hnn i (by simpa using hi)))
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => hnn i (by simpa using hi))).1 hz h
      (by simpa using hk)
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 (hpos h h1 hk).ne'
    · exact h0
  have hVk := Vc_lt hs (show 0 < k by omega)
  -- S-bound
  have Sbound : p k * (Vc n w k 0 - Vc n w k k) ≤ r2 w k - Hc n w k * r1 w k + Vc n w k 0 -
      ∑ h ∈ range k, (Vc n w k 0 - Vc n w k h) * p h := by
    rw [split] at R3
    have : ∑ h ∈ range k, (Vc n w k 0 - Vc n w k h) * p h =
        Vc n w k 0 * (1 - p k) - ∑ h ∈ range k, Vc n w k h * p h := by
      rw [← hp1', Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro _ _; ring
    rw [this]; linarith
  have Vnn : ∀ h, h < k → 0 ≤ (Vc n w k 0 - Vc n w k h) * p h := by
    intro h hh
    apply mul_nonneg _ (hp0 h hh.le)
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · subst h0; simp
    · linarith [Vc_lt hs h0]
  have Vpos : ∀ h, 1 ≤ h → h < k → 0 < Vc n w k 0 - Vc n w k h := by
    intro h h1 _; linarith [Vc_lt hs (show 0 < h by omega)]
  have hsumV := Finset.sum_nonneg (fun i (hi : i ∈ range k) => Vnn i (by simpa using hi))
  have pS : p k ≤ Sc n w k := by
    unfold Sc; rw [le_div_iff₀ (by linarith)]; linarith
  -- P-bound
  have pk1 : p k ≤ 1 := by
    have := Finset.sum_nonneg (fun i (hi : i ∈ range k) => hp0 i (by simp at hi; omega))
    linarith
  have pP : p k ≤ Pc n w k := by
    unfold Pc
    by_cases hA : Ac n w k k ≤ 1
    · rw [max_eq_left hA]; simpa using pk1
    · push_neg at hA
      rw [max_eq_right hA.le, le_div_iff₀ (by linarith)]
      rw [split] at R1
      have := Finset.sum_nonneg (fun i (hi : i ∈ range k) =>
        mul_nonneg (Ac_nonneg_of hs (by linarith) (show i ≤ k by simp at hi; omega))
          (hp0 i (by simp at hi; omega)))
      linarith
  have pb : p k ≤ bc n w k := le_min pP pS
  by_cases hbr : zc n w k ≤ bc n w k
  · -- two-degree branch
    have hx : xc n w k = bc n w k := by unfold xc; rw [if_pos hbr]
    have hy : yc n w k = 0 := by unfold yc; rw [if_pos hbr]
    refine ⟨hx ▸ pb, fun heq => ?_⟩
    rw [hx] at heq
    have hmid : ∀ h, 1 ≤ h → h < k → p h = 0 := by
      by_cases hSP : Sc n w k ≤ Pc n w k
      · have hb : bc n w k = Sc n w k := min_eq_right hSP
        apply kill (fun h => Vc n w k 0 - Vc n w k h) Vnn Vpos
        have : p k * (Vc n w k 0 - Vc n w k k) = r2 w k - Hc n w k * r1 w k + Vc n w k 0 := by
          rw [heq, hb]; unfold Sc; field_simp
        linarith
      · push_neg at hSP
        have hb : bc n w k = Pc n w k := min_eq_left hSP.le
        by_cases hA : Ac n w k k ≤ 1
        · have hpk : p k = 1 := by
            rw [heq, hb]; unfold Pc; rw [max_eq_left hA]; norm_num
          intro h h1 hk
          have hz : ∑ h ∈ range k, p h = 0 := by rw [hp1', hpk]; ring
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => hp0 i (by simp at hi; omega))).1
            hz h (by simpa using hk)
        · push_neg at hA
          apply kill (fun h => Ac n w k h)
            (fun h hh => mul_nonneg (Ac_nonneg_of hs (by linarith) hh.le) (hp0 h hh.le))
            (fun h h1 hk => Ac_pos_of hs (by linarith) h1 hk.le)
          rw [split] at R1
          have : Ac n w k k * p k = 1 := by
            rw [heq, hb]; unfold Pc; rw [max_eq_right hA.le]; field_simp
          linarith
    intro h hh
    unfold pstar
    rw [hx, hy]
    by_cases hk' : h = k
    · subst hk'; simp [heq]
    · rw [if_neg hk']
      by_cases h1 : h = 1
      · subst h1; simp only [if_true]; exact hmid 1 le_rfl (by omega)
      · rw [if_neg h1]
        by_cases h0 : h = 0
        · subst h0
          simp only [if_true]
          have : ∑ h ∈ range k, p h = p 0 := by
            rw [Finset.sum_eq_single 0]
            · intro b hb hb0; simp at hb; exact hmid b (by omega) hb
            · intro h; simp at h; omega
          linarith
        · rw [if_neg h0]; exact hmid h (by omega) (by omega)
  · -- mixed branch
    push_neg at hbr
    have hend := hmix hbr
    have hx : xc n w k = (1 - mc n w k * fc n w k) / (Ac n w k k - mc n w k * Gc n w k k) := by
      unfold xc; rw [if_neg (not_le.2 hbr)]
    have hy : yc n w k = (fc n w k - Gc n w k k * xc n w k) / Gc n w k 1 := by
      unfold yc; rw [if_neg (not_le.2 hbr)]
    have hG1 := Gc_pos hs (show 1 ≤ 1 by norm_num)
    have hGk := Gc_pos hs (show 1 ≤ k by omega)
    have hm : 0 < mc n w k := div_pos (Ac_one_pos hs) hG1
    have hcostk : 0 < Ac n w k k - mc n w k * Gc n w k k := by
      have := concavity hs hend (show 2 ≤ k by omega) le_rfl
      exact this
    have cost1 : Ac n w k 1 - mc n w k * Gc n w k 1 = 0 := by
      unfold mc; field_simp; ring
    have costnn : ∀ h, h < k → 0 ≤ (Ac n w k h - mc n w k * Gc n w k h) * p h := by
      intro h hh
      apply mul_nonneg _ (hp0 h hh.le)
      rcases Nat.lt_or_ge h 2 with h2 | h2
      · interval_cases h
        · simp [Ac_zero, Gc_zero]
        · rw [cost1]
      · exact (concavity hs hend h2 hh.le).le
    -- combine rows
    have comb : (Ac n w k k - mc n w k * Gc n w k k) * p k +
        ∑ h ∈ range k, (Ac n w k h - mc n w k * Gc n w k h) * p h ≤ 1 - mc n w k * fc n w k := by
      have e : ∑ h ∈ range (k + 1), (Ac n w k h - mc n w k * Gc n w k h) * p h =
          ∑ h ∈ range (k + 1), Ac n w k h * p h -
            mc n w k * ∑ h ∈ range (k + 1), Gc n w k h * p h := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro _ _; ring
      rw [split] at e
      have := mul_le_mul_of_nonneg_left R2 hm.le
      linarith
    have hsum := Finset.sum_nonneg (fun i (hi : i ∈ range k) => costnn i (by simpa using hi))
    have pkx : p k ≤ xc n w k := by
      rw [hx, le_div_iff₀ hcostk]; linarith
    refine ⟨pkx, fun heq => ?_⟩
    have hxeq : (Ac n w k k - mc n w k * Gc n w k k) * p k = 1 - mc n w k * fc n w k := by
      rw [heq, hx]; field_simp
    have hmid : ∀ h, 2 ≤ h → h < k → p h = 0 := by
      intro h h2 hk
      have hz : ∑ h ∈ range k, (Ac n w k h - mc n w k * Gc n w k h) * p h = 0 := by linarith
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i hi => costnn i (by simpa using hi))).1 hz h
        (by simpa using hk)
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 (concavity hs hend h2 hk.le).ne'
      · exact h0
    -- both rows tight
    have hGsum : ∑ h ∈ range (k + 1), Gc n w k h * p h = Gc n w k k * p k + Gc n w k 1 * p 1 := by
      rw [split]
      congr 1
      rw [Finset.sum_eq_single 1]
      · intro b hb hb1; simp at hb
        rcases Nat.lt_or_ge b 2 with h2 | h2
        · interval_cases b
          · simp [Gc_zero]
          · exact absurd rfl hb1
        · rw [hmid b h2 hb]; ring
      · intro h; simp at h; omega
    have hAsum : ∑ h ∈ range (k + 1), Ac n w k h * p h = Ac n w k k * p k + Ac n w k 1 * p 1 := by
      rw [split]
      congr 1
      rw [Finset.sum_eq_single 1]
      · intro b hb hb1; simp at hb
        rcases Nat.lt_or_ge b 2 with h2 | h2
        · interval_cases b
          · simp [Ac_zero]
          · exact absurd rfl hb1
        · rw [hmid b h2 hb]; ring
      · intro h; simp at h; omega
    have hA1 : Ac n w k 1 = mc n w k * Gc n w k 1 := by linarith
    have tightG : Gc n w k k * p k + Gc n w k 1 * p 1 = fc n w k := by
      rw [hAsum] at R1; rw [hGsum] at R2
      rw [hA1] at R1
      have hneg : mc n w k * (Gc n w k k * p k + Gc n w k 1 * p 1 - fc n w k) ≤ 0 := by
        linarith
      have h2 : Gc n w k k * p k + Gc n w k 1 * p 1 - fc n w k ≤ 0 := by
        by_contra hc; push_neg at hc; have := mul_pos hm hc; linarith
      linarith
    have hp1v : p 1 = yc n w k := by
      rw [hy, ← heq, eq_div_iff hG1.ne']; linarith
    intro h hh
    unfold pstar
    by_cases hk' : h = k
    · subst hk'; simp [heq]
    · rw [if_neg hk']
      by_cases h1 : h = 1
      · subst h1; simp only [if_true]; exact hp1v
      · rw [if_neg h1]
        by_cases h0 : h = 0
        · subst h0
          simp only [if_true]
          have : ∑ h ∈ range k, p h = p 0 + p 1 := by
            rw [← Finset.sum_range_add_sum_Ico _ (show 2 ≤ k by omega)]
            rw [Finset.sum_eq_zero (s := Finset.Ico 2 k) (fun i hi => by
              simp at hi; exact hmid i hi.1 hi.2)]
            simp [Finset.sum_range_succ]
          rw [← heq, ← hp1v]; linarith
        · rw [if_neg h0]; exact hmid h (by omega) (by omega)

end

end InfoTheory.PaperProofs.JohnsonLpTransition
