import InfoTheory.PaperProofs.CommConstrainedClosenessTestingSupport.SignedCountProtocol

open scoped BigOperators

namespace InfoTheory.PaperProofs.CommConstrainedClosenessTesting

/-! ### Idealized Poissonized soundness (fixed `buck, σ`) -/

/-- Expected signed-collision statistic `m = ∑_j g(x_j) u_j^2` for fixed `(P, Q, buck, σ, t)`. -/
noncomputable def idealMeanZ {k b : ℕ} (P Q : Dist k) (buck : Fin k → Fin b)
    (σ : Fin k → Bool) (t : ℝ) : ℝ :=
  ∑ j : Fin b,
    let Sj := ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i + Q i)
    let Wj := ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), signVal (σ i) * (P i - Q i)
    let uj := if Sj = 0 then 0 else Wj / Sj
    gEnv (t * Sj) * uj ^ 2

/-- Expected repeat-bucket count `D = ∑_j Pr[T_j ≥ 2]` for fixed `(P, Q, buck, t)`. -/
noncomputable def idealMeanN {k b : ℕ} (P Q : Dist k) (buck : Fin k → Fin b) (t : ℝ) : ℝ :=
  ∑ j : Fin b,
    poisGeTwo (t * ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i + Q i))

/-- Partition-level signal energy `R(buck) = ∑_j t^2 (∑_{i ∈ B_j} d_i^2) / (1 + x_j)`. -/
noncomputable def signalEnergy {k b : ℕ} (P Q : Dist k) (buck : Fin k → Fin b) (t : ℝ) : ℝ :=
  ∑ j : Fin b,
    let Sj := ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i + Q i)
    (t ^ 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i - Q i) ^ 2) / (1 + t * Sj)

/-- Off-diagonal collision energy `Q_off(buck)`. -/
noncomputable def offDiagEnergy {k b : ℕ} (P Q : Dist k) (buck : Fin k → Fin b) (t : ℝ) : ℝ :=
  ∑ j : Fin b,
    let Sj := ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i + Q i)
    let Bj := Finset.univ.filter (fun i : Fin k => buck i = j)
    (t ^ 2 * ∑ i ∈ Bj, ∑ i' ∈ Bj.erase i, (P i + Q i) * (P i' + Q i')) / (1 + t * Sj)

/-- Deterministic Cauchy–Schwarz lower bound on `R(buck)`. -/
lemma signalEnergy_ge {k b : ℕ} (P Q : Dist k) {ε t : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ tvDist P Q) (ht : 0 < t)
    (hb : 1 ≤ b) (π : Equiv.Perm (Fin k)) :
    4 * t ^ 2 * ε ^ 2 / ((k : ℝ) + 2 * t * (ceilDiv k b : ℝ)) ≤
      signalEnergy P Q (permBucket hb π) t := by
  classical
  let buck := permBucket hb π
  -- Cauchy-Schwarz: `(∑_i |d_i|)^2 ≤ (∑_j |B_j| (1 + x_j)) * (∑_j (∑_{i ∈ B_j} d_i^2) / (1 + x_j))`
  let w : Fin k → ℝ := fun i => 1 + t * ∑ x ∈ Finset.univ.filter (fun x : Fin k => buck x = buck i), (P x + Q x)
  have hw_pos : ∀ i : Fin k, 0 < w i := fun i => by
    have : 0 ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin k => buck x = buck i), (P x + Q x) :=
      Finset.sum_nonneg fun x _ => add_nonneg (P.nonneg x) (Q.nonneg x)
    linarith [mul_nonneg ht.le this]
  have hcs : (∑ i : Fin k, |P i - Q i|) ^ 2 ≤
      (∑ i : Fin k, w i) * (∑ i : Fin k, (P i - Q i) ^ 2 / w i) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
      (fun i => Real.sqrt (w i)) (fun i => |P i - Q i| / Real.sqrt (w i))
    have h1 : ∀ i : Fin k, Real.sqrt (w i) * (|P i - Q i| / Real.sqrt (w i)) = |P i - Q i| := fun i =>
      mul_div_cancel₀ _ (Real.sqrt_pos.mpr (hw_pos i)).ne'
    have h2 : ∀ i : Fin k, Real.sqrt (w i) ^ 2 = w i := fun i => Real.sq_sqrt (hw_pos i).le
    have h3 : ∀ i : Fin k, (|P i - Q i| / Real.sqrt (w i)) ^ 2 = (P i - Q i) ^ 2 / w i := fun i => by
      rw [div_pow, sq_abs, Real.sq_sqrt (hw_pos i).le]
    simpa [h1, h2, h3] using h
  -- Rewrite `∑ i, (P i - Q i)^2 / w i` as `signalEnergy / t^2`
  have hsig : t ^ 2 * (∑ i : Fin k, (P i - Q i) ^ 2 / w i) = signalEnergy P Q buck t := by
    unfold signalEnergy
    rw [← Finset.sum_fiberwise_of_maps_to (g := buck) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i - Q i) ^ 2 / w i =
        (∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i - Q i) ^ 2) /
          (1 + t * ∑ x ∈ Finset.univ.filter (fun x : Fin k => buck x = j), (P x + Q x)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hij : buck i = j := (Finset.mem_filter.mp hi).2
      simp only [w, hij]
    rw [hcongr, mul_div_assoc]
  -- Bound `∑ i, w i ≤ k + 2 * t * ceilDiv k b`
  have hsum_w : ∑ i : Fin k, w i ≤ (k : ℝ) + 2 * t * (ceilDiv k b : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := buck) (fun _ _ => Finset.mem_univ _)]
    have hfib : ∀ j : Fin b,
        ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), w i =
        ((Finset.univ.filter (fun i : Fin k => buck i = j)).card : ℝ) *
          (1 + t * ∑ x ∈ Finset.univ.filter (fun x : Fin k => buck x = j), (P x + Q x)) := by
      intro j
      have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), w i =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin k => buck i = j),
            (1 + t * ∑ x ∈ Finset.univ.filter (fun x : Fin k => buck x = j), (P x + Q x)) :=
        Finset.sum_congr rfl fun i hi => by simp only [w, (Finset.mem_filter.mp hi).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.sum_congr rfl (fun j _ => hfib j)]
    simp_rw [mul_add, mul_one]; rw [Finset.sum_add_distrib]
    have hc_sum : ∑ j : Fin b, ((Finset.univ.filter (fun i : Fin k => buck i = j)).card : ℝ) = (k : ℝ) := by
      have hnat := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin k)))
        (t := (Finset.univ : Finset (Fin b))) (f := buck) (fun _ _ => Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at hnat
      have := congrArg (fun m : ℕ => (m : ℝ)) hnat
      push_cast at this; exact this.symm
    have hx_sum : ∑ j : Fin b, ((Finset.univ.filter (fun i : Fin k => buck i = j)).card : ℝ) *
        (t * ∑ x ∈ Finset.univ.filter (fun x : Fin k => buck x = j), (P x + Q x)) ≤
        2 * t * (ceilDiv k b : ℝ) := by
      calc
        _ ≤ ∑ j : Fin b, (ceilDiv k b : ℝ) *
              (t * ∑ x ∈ Finset.univ.filter (fun x : Fin k => buck x = j), (P x + Q x)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          apply mul_le_mul_of_nonneg_right
          · exact_mod_cast card_permBucket_le hb π j
          · exact mul_nonneg ht.le (Finset.sum_nonneg fun x _ => add_nonneg (P.nonneg x) (Q.nonneg x))
        _ = (ceilDiv k b : ℝ) * t * ∑ j : Fin b, ∑ x ∈ Finset.univ.filter (fun x : Fin k => buck x = j), (P x + Q x) := by
          simp_rw [← mul_assoc, ← Finset.mul_sum]
        _ = (ceilDiv k b : ℝ) * t * ∑ x : Fin k, (P x + Q x) := by
          congr 1; exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
        _ = 2 * t * (ceilDiv k b : ℝ) := by
          rw [Finset.sum_add_distrib, P.sum_eq_one, Q.sum_eq_one]; ring
    linarith
  have h2ε : 2 * ε ≤ ∑ i : Fin k, |P i - Q i| := by unfold tvDist at hε; linarith
  have hden_pos : 0 < (k : ℝ) + 2 * t * (ceilDiv k b : ℝ) := by
    have hw_sum_pos : 0 < ∑ i : Fin k, w i := by
      have h1 : 1 ≤ ∑ i : Fin k, (P i + Q i) := by rw [Finset.sum_add_distrib, P.sum_eq_one, Q.sum_eq_one]; norm_num
      have hk_ne : k ≠ 0 := by
        intro hk0; subst hk0; simp at h1; norm_num at h1
      have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk_ne⟩⟩
      exact Finset.sum_pos (fun i _ => hw_pos i) Finset.univ_nonempty
    linarith
  rw [div_le_iff₀ hden_pos, ← hsig]
  have h4ε : 4 * ε ^ 2 ≤ (∑ i : Fin k, |P i - Q i|) ^ 2 := by
    calc 4 * ε ^ 2 = (2 * ε) ^ 2 := by ring
      _ ≤ (∑ i : Fin k, |P i - Q i|) ^ 2 := pow_le_pow_left₀ (by linarith) h2ε 2
  have hprod : 4 * ε ^ 2 ≤ ((k : ℝ) + 2 * t * (ceilDiv k b : ℝ)) * (∑ i : Fin k, (P i - Q i) ^ 2 / w i) := by
    have hsum_nn : 0 ≤ ∑ i : Fin k, (P i - Q i) ^ 2 / w i :=
      Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hw_pos i).le
    calc 4 * ε ^ 2 ≤ (∑ i : Fin k, |P i - Q i|) ^ 2 := h4ε
      _ ≤ (∑ i : Fin k, w i) * (∑ i : Fin k, (P i - Q i) ^ 2 / w i) := hcs
      _ ≤ ((k : ℝ) + 2 * t * (ceilDiv k b : ℝ)) * (∑ i : Fin k, (P i - Q i) ^ 2 / w i) :=
          mul_le_mul_of_nonneg_right hsum_w hsum_nn
  have := mul_le_mul_of_nonneg_left hprod (sq_nonneg t)
  linarith

/-- Deterministic upper bounds on `D = idealMeanN`:
    `0 ≤ D ≤ b` and `D ≤ R + 4 * t * (1 - ε) + Q_off`. -/
lemma idealMeanN_bounds {k b : ℕ} (P Q : Dist k) (buck : Fin k → Fin b)
    {ε t : ℝ} (hε : ε ≤ tvDist P Q) (ht : 0 < t) :
    0 ≤ idealMeanN P Q buck t ∧
    idealMeanN P Q buck t ≤ (b : ℝ) ∧
    idealMeanN P Q buck t ≤ signalEnergy P Q buck t + 4 * t * (1 - ε) + offDiagEnergy P Q buck t := by
  classical
  have hterm_nn : ∀ j : Fin b,
      0 ≤ poisGeTwo (t * ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i + Q i)) := by
    intro j
    have hx : 0 ≤ t * ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i + Q i) :=
      mul_nonneg ht.le (Finset.sum_nonneg fun i _ => add_nonneg (P.nonneg i) (Q.nonneg i))
    exact tsum_nonneg fun r => by split_ifs <;> [exact poisPMF_nonneg hx r; exact le_rfl]
  have hterm_le1 : ∀ j : Fin b,
      poisGeTwo (t * ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i + Q i)) ≤ 1 := by
    intro j
    set x := t * ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i + Q i)
    have hx : 0 ≤ x := mul_nonneg ht.le (Finset.sum_nonneg fun i _ => add_nonneg (P.nonneg i) (Q.nonneg i))
    have hsum1 : Summable (fun r : ℕ => if 2 ≤ r then poisPMF x r else 0) :=
      Summable.of_nonneg_of_le (fun r => by split_ifs <;> [exact poisPMF_nonneg hx r; exact le_rfl])
        (fun r => by split_ifs <;> [exact le_rfl; exact poisPMF_nonneg hx r]) (summable_poisPMF x)
    calc
      poisGeTwo x ≤ ∑' r : ℕ, poisPMF x r :=
        hsum1.tsum_le_tsum (fun r => by split_ifs <;> [exact le_rfl; exact poisPMF_nonneg hx r]) (summable_poisPMF x)
      _ = 1 := (hasSum_poisPMF x).tsum_eq
  refine ⟨Finset.sum_nonneg fun j _ => hterm_nn j, ?_, ?_⟩
  · calc
      idealMeanN P Q buck t ≤ ∑ _j : Fin b, (1 : ℝ) := Finset.sum_le_sum fun j _ => hterm_le1 j
      _ = (b : ℝ) := by simp
  · -- `poisGeTwo x_j ≤ gEnv x_j ≤ x_j^2 / (1 + x_j)`, then expand `x_j^2 = diag + offDiag`
    have hD_le : idealMeanN P Q buck t ≤
        ∑ j : Fin b,
          let Sj := ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i + Q i)
          (t * Sj) ^ 2 / (1 + t * Sj) := by
      refine Finset.sum_le_sum fun j _ => ?_
      set x := t * ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i + Q i)
      have hx : 0 ≤ x := mul_nonneg ht.le (Finset.sum_nonneg fun i _ => add_nonneg (P.nonneg i) (Q.nonneg i))
      exact le_trans (poisGeTwo_le_gEnv hx) (gEnv_upper hx)
    have hsplit_sq : ∀ j : Fin b,
        let Sj := ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i + Q i)
        let Bj := Finset.univ.filter (fun i : Fin k => buck i = j)
        (t * Sj) ^ 2 / (1 + t * Sj) ≤
        (t ^ 2 * ∑ i ∈ Bj, (P i - Q i) ^ 2) / (1 + t * Sj) +
        4 * t * (∑ i ∈ Bj, min (P i) (Q i)) +
        (t ^ 2 * ∑ i ∈ Bj, ∑ i' ∈ Bj.erase i, (P i + Q i) * (P i' + Q i')) / (1 + t * Sj) := by
      intro j
      dsimp only
      set Bj := Finset.univ.filter (fun i : Fin k => buck i = j)
      set Sj := ∑ i ∈ Bj, (P i + Q i)
      have hSj_nn : 0 ≤ Sj := Finset.sum_nonneg fun i _ => add_nonneg (P.nonneg i) (Q.nonneg i)
      have hden_pos : 0 < 1 + t * Sj := by linarith [mul_nonneg ht.le hSj_nn]
      have hsq : Sj ^ 2 = (∑ i ∈ Bj, (P i + Q i) ^ 2) +
          ∑ i ∈ Bj, ∑ i' ∈ Bj.erase i, (P i + Q i) * (P i' + Q i') := by
        rw [sq, Finset.sum_mul]
        have h1 : ∀ i ∈ Bj, (P i + Q i) * ∑ i' ∈ Bj, (P i' + Q i') =
            (P i + Q i) ^ 2 + ∑ i' ∈ Bj.erase i, (P i + Q i) * (P i' + Q i') := by
          intro i hi; rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ hi, sq]
        rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
      have hdiag : (t ^ 2 * ∑ i ∈ Bj, (P i + Q i) ^ 2) / (1 + t * Sj) ≤
          (t ^ 2 * ∑ i ∈ Bj, (P i - Q i) ^ 2) / (1 + t * Sj) + 4 * t * ∑ i ∈ Bj, min (P i) (Q i) := by
        have hdiff_id : ∀ i ∈ Bj, (P i + Q i) ^ 2 - (P i - Q i) ^ 2 ≤ 4 * (P i + Q i) * min (P i) (Q i) := by
          intro i _
          have h1 : (P i + Q i) ^ 2 - (P i - Q i) ^ 2 = 4 * (P i * Q i) := by ring
          rw [h1]
          by_cases hPQ : P i ≤ Q i
          · rw [min_eq_left hPQ]; nlinarith [P.nonneg i, Q.nonneg i]
          · have hQP : Q i ≤ P i := le_of_not_ge hPQ
            rw [min_eq_right hQP]; nlinarith [P.nonneg i, Q.nonneg i]
        have hsub : (t ^ 2 * ∑ i ∈ Bj, (P i + Q i) ^ 2) / (1 + t * Sj) -
            (t ^ 2 * ∑ i ∈ Bj, (P i - Q i) ^ 2) / (1 + t * Sj) =
            ∑ i ∈ Bj, t ^ 2 * ((P i + Q i) ^ 2 - (P i - Q i) ^ 2) / (1 + t * Sj) := by
          rw [← sub_div, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
        have hbound : ∑ i ∈ Bj, t ^ 2 * ((P i + Q i) ^ 2 - (P i - Q i) ^ 2) / (1 + t * Sj) ≤
            4 * t * ∑ i ∈ Bj, min (P i) (Q i) := by
          rw [Finset.mul_sum (s := Bj) (a := 4 * t)]
          refine Finset.sum_le_sum fun i hi => ?_
          have hsi_le : P i + Q i ≤ Sj :=
            Finset.single_le_sum (f := fun x => P x + Q x) (fun x _ => add_nonneg (P.nonneg x) (Q.nonneg x)) hi
          have hfrac_le : t * (P i + Q i) / (1 + t * Sj) ≤ 1 := by
            rw [div_le_one hden_pos]; nlinarith
          calc
            t ^ 2 * ((P i + Q i) ^ 2 - (P i - Q i) ^ 2) / (1 + t * Sj)
              ≤ t ^ 2 * (4 * (P i + Q i) * min (P i) (Q i)) / (1 + t * Sj) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hdiff_id i hi) (sq_nonneg t)) hden_pos.le
            _ = (4 * t * min (P i) (Q i)) * (t * (P i + Q i) / (1 + t * Sj)) := by ring
            _ ≤ (4 * t * min (P i) (Q i)) * 1 :=
                mul_le_mul_of_nonneg_left hfrac_le (mul_nonneg (by positivity) (le_min (P.nonneg i) (Q.nonneg i)))
            _ = 4 * t * min (P i) (Q i) := mul_one _
        linarith
      have hexp_eq : (t * Sj) ^ 2 / (1 + t * Sj) =
          (t ^ 2 * ∑ i ∈ Bj, (P i + Q i) ^ 2) / (1 + t * Sj) +
          (t ^ 2 * ∑ i ∈ Bj, ∑ i' ∈ Bj.erase i, (P i + Q i) * (P i' + Q i')) / (1 + t * Sj) := by
        rw [mul_pow, hsq, mul_add, add_div]
      linarith
    have hsum_min : ∑ j : Fin b, ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), min (P i) (Q i) ≤ 1 - ε := by
      rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
      have htv := tvDist_eq_one_sub_sum_min P Q
      linarith
    calc
      idealMeanN P Q buck t
        ≤ ∑ j : Fin b,
            ((t ^ 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i - Q i) ^ 2) /
              (1 + t * ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i + Q i)) +
             4 * t * (∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), min (P i) (Q i)) +
             (t ^ 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j),
                ∑ i' ∈ (Finset.univ.filter (fun i : Fin k => buck i = j)).erase i, (P i + Q i) * (P i' + Q i')) /
              (1 + t * ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i + Q i))) :=
          le_trans hD_le (Finset.sum_le_sum fun j _ => hsplit_sq j)
      _ = signalEnergy P Q buck t +
          4 * t * (∑ j : Fin b, ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), min (P i) (Q i)) +
          offDiagEnergy P Q buck t := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
      _ ≤ signalEnergy P Q buck t + 4 * t * (1 - ε) + offDiagEnergy P Q buck t := by
          nlinarith

/-- Expected off-diagonal energy over uniform `π ∈ S_k` is at most `4 t^2 / b` for `1 ≤ b ≤ k - 1`,
    and identically `0` when `b = k`. -/
lemma avg_offDiagEnergy_le {k b : ℕ} (P Q : Dist k) (hb : 1 ≤ b) (hbk : b ≤ k - 1)
    {t : ℝ} (ht : 0 < t) :
    (∑ π : Equiv.Perm (Fin k), offDiagEnergy P Q (permBucket hb π) t) /
      (Fintype.card (Equiv.Perm (Fin k)) : ℝ) ≤ 4 * t ^ 2 / (b : ℝ) := by
  classical
  have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin k)) : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]; positivity
  -- Drop denominators `1 + t S_j ≥ 1`
  have hdrop : ∀ π : Equiv.Perm (Fin k),
      offDiagEnergy P Q (permBucket hb π) t ≤
      t ^ 2 * ∑ i : Fin k, ∑ i' ∈ Finset.univ.erase i,
        if permBucket hb π i = permBucket hb π i' then (P i + Q i) * (P i' + Q i') else 0 := by
    intro π
    unfold offDiagEnergy
    calc
      _ ≤ ∑ j : Fin b,
            t ^ 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin k => permBucket hb π i = j),
              ∑ i' ∈ (Finset.univ.filter (fun i : Fin k => permBucket hb π i = j)).erase i,
                (P i + Q i) * (P i' + Q i') := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hSj : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => permBucket hb π i = j), (P i + Q i) :=
          Finset.sum_nonneg fun i _ => add_nonneg (P.nonneg i) (Q.nonneg i)
        have hnum : 0 ≤ t ^ 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin k => permBucket hb π i = j),
            ∑ i' ∈ (Finset.univ.filter (fun i : Fin k => permBucket hb π i = j)).erase i,
              (P i + Q i) * (P i' + Q i') :=
          mul_nonneg (sq_nonneg t) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun i' _ =>
            mul_nonneg (add_nonneg (P.nonneg i) (Q.nonneg i)) (add_nonneg (P.nonneg i') (Q.nonneg i')))
        exact div_le_self hnum (by linarith [mul_nonneg ht.le hSj])
      _ = t ^ 2 * ∑ i : Fin k, ∑ i' ∈ Finset.univ.erase i,
            if permBucket hb π i = permBucket hb π i' then (P i + Q i) * (P i' + Q i') else 0 := by
        rw [← Finset.mul_sum]; congr 1
        rw [← Finset.sum_fiberwise_of_maps_to (g := permBucket hb π) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
        have hij : permBucket hb π i = j := (Finset.mem_filter.mp hi).2
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext i'; simp [Finset.mem_erase, Finset.mem_filter, hij, eq_comm]
  calc
    (∑ π : Equiv.Perm (Fin k), offDiagEnergy P Q (permBucket hb π) t) / (Fintype.card (Equiv.Perm (Fin k)) : ℝ)
      ≤ (∑ π : Equiv.Perm (Fin k), t ^ 2 * ∑ i : Fin k, ∑ i' ∈ Finset.univ.erase i,
          if permBucket hb π i = permBucket hb π i' then (P i + Q i) * (P i' + Q i') else 0) /
        (Fintype.card (Equiv.Perm (Fin k)) : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun π _ => hdrop π) hperm_pos.le
    _ = t ^ 2 * ∑ i : Fin k, ∑ i' ∈ Finset.univ.erase i,
          ((Finset.univ.filter (fun π : Equiv.Perm (Fin k) => permBucket hb π i = permBucket hb π i')).card : ℝ) /
            (Fintype.card (Equiv.Perm (Fin k)) : ℝ) * ((P i + Q i) * (P i' + Q i')) := by
        rw [← Finset.mul_sum, mul_div_assoc]; congr 1
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_div_right_comm]
    _ ≤ t ^ 2 * ∑ i : Fin k, ∑ i' ∈ Finset.univ.erase i, (1 / (b : ℝ)) * ((P i + Q i) * (P i' + Q i')) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun i' hi' => ?_
        have hne : i ≠ i' := (Finset.mem_erase.mp hi').1.symm
        exact mul_le_mul_of_nonneg_right (perm_pair_collision_le hb hbk hne)
          (mul_nonneg (add_nonneg (P.nonneg i) (Q.nonneg i)) (add_nonneg (P.nonneg i') (Q.nonneg i')))
    _ ≤ t ^ 2 * ∑ i : Fin k, ∑ i' : Fin k, (1 / (b : ℝ)) * ((P i + Q i) * (P i' + Q i')) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
        refine Finset.sum_le_sum fun i _ => ?_
        exact Finset.sum_le_univ_sum_of_nonneg fun i' =>
          mul_nonneg (by positivity) (mul_nonneg (add_nonneg (P.nonneg i) (Q.nonneg i)) (add_nonneg (P.nonneg i') (Q.nonneg i')))
    _ = 4 * t ^ 2 / (b : ℝ) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        have h2 : ∑ i : Fin k, (P i + Q i) = 2 := by rw [Finset.sum_add_distrib, P.sum_eq_one, Q.sum_eq_one]; norm_num
        rw [h2]; ring

/-- When `b = k`, `offDiagEnergy = 0` deterministically. -/
lemma offDiagEnergy_eq_zero_of_eq {k : ℕ} (P Q : Dist k) (hk : 1 ≤ k) (π : Equiv.Perm (Fin k)) (t : ℝ) :
    offDiagEnergy P Q (permBucket hk π) t = 0 := by
  unfold offDiagEnergy
  refine Finset.sum_eq_zero fun j _ => ?_
  have hsub : (Finset.univ.filter (fun i : Fin k => permBucket hk π i = j)).card ≤ 1 := by
    have h1 := card_permBucket_le hk π j
    have hceil : ceilDiv k k = 1 := by unfold ceilDiv; exact Nat.div_eq_of_lt_le (by omega) (by omega)
    omega
  have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => permBucket hk π i = j),
      ∑ i' ∈ (Finset.univ.filter (fun i : Fin k => permBucket hk π i = j)).erase i,
        (P i + Q i) * (P i' + Q i') = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hemp : (Finset.univ.filter (fun i : Fin k => permBucket hk π i = j)).erase i = ∅ := by
      rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hi]; omega
    rw [hemp, Finset.sum_empty]
  dsimp only; rw [h0, mul_zero, zero_div]

/-- Paley–Zygmund lower bound on `m(σ) ≥ (1/4) * R(buck)` over uniform Rademacher signs `σ`. -/
lemma rademacher_good_frac_ge {k b : ℕ} (P Q : Dist k) (buck : Fin k → Fin b)
    {t : ℝ} (ht : 0 < t) :
    (1 / 12 : ℝ) ≤
      ((Finset.univ.filter (fun σ : Fin k → Bool =>
        (1 / 4 : ℝ) * signalEnergy P Q buck t ≤ idealMeanZ P Q buck σ t)).card : ℝ) /
      (Fintype.card (Fin k → Bool) : ℝ) := by
  classical
  -- Write `idealMeanZ P Q buck σ t = ∑ j, w_j * W_j(σ)^2` where `w_j ≥ 0` does not depend on `σ`.
  let S : Fin b → ℝ := fun j => ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i + Q i)
  let w : Fin b → ℝ := fun j => if S j = 0 then 0 else gEnv (t * S j) / (S j) ^ 2
  let W : Fin b → (Fin k → Bool) → ℝ := fun j σ =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), signVal (σ i) * (P i - Q i)
  have hw_nn : ∀ j, 0 ≤ w j := fun j => by
    simp only [w]; split_ifs
    · exact le_rfl
    · have hS : 0 ≤ S j := Finset.sum_nonneg fun i _ => add_nonneg (P.nonneg i) (Q.nonneg i)
      have hg : 0 ≤ gEnv (t * S j) := le_trans (by positivity) (gEnv_lower (mul_nonneg ht.le hS))
      exact div_nonneg hg (sq_nonneg _)
  have hm_eq : ∀ σ, idealMeanZ P Q buck σ t = ∑ j : Fin b, w j * (W j σ) ^ 2 := by
    intro σ; unfold idealMeanZ
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [w, W, S]
    split_ifs <;> ring
  -- Expectation of `W_j^2` is `∑_{i ∈ B_j} d_i^2`, and `E[m] ≥ (1/2) * R(buck)`.
  have hE_m : (∑ σ : Fin k → Bool, idealMeanZ P Q buck σ t) / (Fintype.card (Fin k → Bool) : ℝ) =
      ∑ j : Fin b, w j * (∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i - Q i) ^ 2) := by
    have hcard : (Fintype.card (Fin k → Bool) : ℝ) = (2 : ℝ) ^ k := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
    rw [hcard, div_eq_inv_mul]
    simp_rw [hm_eq]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, mul_left_comm]
    congr 1
    exact (rademacher_moments (Finset.univ.filter (fun i : Fin k => buck i = j)) (fun i => P i - Q i)).1
  have hE_m_ge : (1 / 2 : ℝ) * signalEnergy P Q buck t ≤
      (∑ σ : Fin k → Bool, idealMeanZ P Q buck σ t) / (Fintype.card (Fin k → Bool) : ℝ) := by
    rw [hE_m]; unfold signalEnergy; rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    simp only [w, S]
    by_cases hS0 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i + Q i) = 0
    · rw [if_pos hS0, zero_mul]
      have hd0 : ∀ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), P i - Q i = 0 := by
        intro i hi
        have hs0 : P i + Q i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => add_nonneg (P.nonneg x) (Q.nonneg x))).mp hS0 i hi
        linarith [P.nonneg i, Q.nonneg i]
      have hsum0 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i - Q i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hd0 i hi, zero_pow two_ne_zero]
      rw [hsum0, mul_zero, zero_div, mul_zero]
    · rw [if_neg hS0]
      have hSpos : 0 < ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i + Q i) :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => add_nonneg (P.nonneg i) (Q.nonneg i)) (Ne.symm hS0)
      have hgl := gEnv_lower (mul_nonneg ht.le hSpos.le)
      have hdiv : (1 / 2 : ℝ) * (t ^ 2 / (1 + t * ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i + Q i))) ≤
          gEnv (t * ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i + Q i)) /
            (∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i + Q i)) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hSpos)]
        have hEq : (1 / 2 : ℝ) * (t ^ 2 / (1 + t * ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i + Q i))) *
            (∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i + Q i)) ^ 2 =
            (1 / 2 : ℝ) * ((t * ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i + Q i)) ^ 2 /
              (1 + t * ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i + Q i))) := by ring
        linarith
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i - Q i) ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      have := mul_le_mul_of_nonneg_right hdiv hsum_nn
      linarith [show (1 / 2 : ℝ) * (t ^ 2 / (1 + t * ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i + Q i))) *
          (∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i - Q i) ^ 2) =
          (1 / 2 : ℝ) * (t ^ 2 * (∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i - Q i) ^ 2) /
            (1 + t * ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i + Q i))) by ring]
  -- Second moment `E[m^2] ≤ 3 * (E[m])^2` using independence of `W_j` across disjoint buckets `B_j`!
  have hE_m2 : (∑ σ : Fin k → Bool, (idealMeanZ P Q buck σ t) ^ 2) / (Fintype.card (Fin k → Bool) : ℝ) ≤
      3 * ((∑ σ : Fin k → Bool, idealMeanZ P Q buck σ t) / (Fintype.card (Fin k → Bool) : ℝ)) ^ 2 := by
    have hcard : (Fintype.card (Fin k → Bool) : ℝ) = (2 : ℝ) ^ k := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
    rw [hE_m, hcard, div_eq_inv_mul]
    simp_rw [hm_eq]
    have hsq_exp : ∀ σ, (∑ j : Fin b, w j * (W j σ) ^ 2) ^ 2 =
        ∑ j1 : Fin b, ∑ j2 : Fin b, w j1 * w j2 * ((W j1 σ) ^ 2 * (W j2 σ) ^ 2) := by
      intro σ; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j1 _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j2 _ => by ring
    simp_rw [hsq_exp]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hpair : ∀ j1 : Fin b,
        ((2 : ℝ) ^ k)⁻¹ * ∑ σ : Fin k → Bool, ∑ j2 : Fin b, w j1 * w j2 * ((W j1 σ) ^ 2 * (W j2 σ) ^ 2) ≤
        ∑ j2 : Fin b, 3 * (w j1 * (∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j1), (P i - Q i) ^ 2)) *
          (w j2 * (∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j2), (P i - Q i) ^ 2)) := by
      intro j1
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun j2 _ => ?_
      rw [← Finset.mul_sum, mul_left_comm]
      by_cases hjj : j1 = j2
      · subst hjj
        have h4 := (rademacher_moments (Finset.univ.filter (fun i : Fin k => buck i = j1)) (fun i => P i - Q i)).2
        have hpow4 : ∀ σ, (W j1 σ) ^ 2 * (W j1 σ) ^ 2 = (W j1 σ) ^ 4 := fun σ => by ring
        simp_rw [hpow4]
        have hmul := mul_le_mul_of_nonneg_left h4 (mul_nonneg (hw_nn j1) (hw_nn j1))
        linarith
      · -- Disjoint buckets `B_{j1}` and `B_{j2}`: `E[W_{j1}^2 W_{j2}^2] = E[W_{j1}^2] * E[W_{j2}^2]`!
        have hdisj : Disjoint (Finset.univ.filter (fun i : Fin k => buck i = j1))
            (Finset.univ.filter (fun i : Fin k => buck i = j2)) :=
          Finset.disjoint_filter.mpr fun i _ h1 h2 => hjj (h1.symm.trans h2)
        have hindep : ((2 : ℝ) ^ k)⁻¹ * ∑ σ : Fin k → Bool, (W j1 σ) ^ 2 * (W j2 σ) ^ 2 =
            (∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j1), (P i - Q i) ^ 2) *
            (∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j2), (P i - Q i) ^ 2) := by
          -- Split `Fin k → Bool` via `Finset.filter (buck = j1)` and its complement!
          let S1 := Finset.univ.filter (fun i : Fin k => buck i = j1)
          let S2 := Finset.univ.filter (fun i : Fin k => buck i = j2)
          let e : (Fin k → Bool) ≃ ({ i : Fin k // i ∈ S1 } → Bool) × ({ i : Fin k // i ∉ S1 } → Bool) :=
            { toFun := fun σ => (fun i => σ i.1, fun i => σ i.1)
              invFun := fun p i => if hi : i ∈ S1 then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
              left_inv := fun σ => by funext i; dsimp only; split_ifs <;> rfl
              right_inv := fun p => by
                rcases p with ⟨a, c⟩; ext ⟨i, hi⟩
                · simp [hi]
                · simp [hi] }
          have hW1 : ∀ p, W j1 (e.symm p) = ∑ i : { i : Fin k // i ∈ S1 }, signVal (p.1 i) * (P i.1 - Q i.1) := by
            intro p; unfold W
            rw [← Finset.sum_attach S1]
            refine Finset.sum_congr rfl fun i _ => by simp [e, i.2]
          have hW2 : ∀ p, W j2 (e.symm p) = ∑ i : { i : Fin k // i ∈ S2 }, signVal (p.2 ⟨i.1, Finset.disjoint_left.mp hdisj.symm i.2⟩) * (P i.1 - Q i.1) := by
            intro p; unfold W
            rw [← Finset.sum_attach S2]
            refine Finset.sum_congr rfl fun i _ => by
              have hnot : i.1 ∉ S1 := Finset.disjoint_left.mp hdisj.symm i.2
              simp [e, hnot]
          -- Simpler: directly expand `(W j1 σ)^2 * (W j2 σ)^2`?
          -- Wait: even simpler! `e` ALREADY splits `∑ σ` into `(∑ σ1) * (∑ σ2)`!
          rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
          have hfact : ∑ σ1 : { i : Fin k // i ∈ S1 } → Bool, ∑ σ2 : { i : Fin k // i ∉ S1 } → Bool,
              W j1 (e.symm (σ1, σ2)) ^ 2 * W j2 (e.symm (σ1, σ2)) ^ 2 =
              (∑ σ1 : { i : Fin k // i ∈ S1 } → Bool, (∑ i : { i : Fin k // i ∈ S1 }, signVal (σ1 i) * (P i.1 - Q i.1)) ^ 2) *
              (∑ σ2 : { i : Fin k // i ∉ S1 } → Bool, (∑ i : { i : Fin k // i ∈ S2 }, signVal (σ2 ⟨i.1, Finset.disjoint_left.mp hdisj.symm i.2⟩) * (P i.1 - Q i.1)) ^ 2) := by
            simp_rw [hW1, hW2, ← Finset.mul_sum, ← Finset.sum_mul]
          rw [hfact]
          -- Evaluate both factors via `rademacher_moments` on `Fin S1.card` and `Fin (k - S1.card)`!
          have h1 : (∑ σ1 : { i : Fin k // i ∈ S1 } → Bool, (∑ i : { i : Fin k // i ∈ S1 }, signVal (σ1 i) * (P i.1 - Q i.1)) ^ 2) =
              (2 : ℝ) ^ S1.card * ∑ i ∈ S1, (P i - Q i) ^ 2 := by
            let e1 : Fin S1.card ≃ { i : Fin k // i ∈ S1 } := (Fintype.equivFinOfCardEq (by simp)).symm
            have hrm := (rademacher_moments (Finset.univ : Finset (Fin S1.card)) (fun r => P (e1 r).1 - Q (e1 r).1)).1
            have hsum_eq : ∑ σ1 : { i : Fin k // i ∈ S1 } → Bool, (∑ i : { i : Fin k // i ∈ S1 }, signVal (σ1 i) * (P i.1 - Q i.1)) ^ 2 =
                ∑ τ : Fin S1.card → Bool, (∑ r : Fin S1.card, signVal (τ r) * (P (e1 r).1 - Q (e1 r).1)) ^ 2 := by
              refine Fintype.sum_equiv (Equiv.arrowCongr e1.symm (Equiv.refl Bool)) _ _ fun σ1 => ?_
              congr 1; rw [← Equiv.sum_comp e1]; refine Finset.sum_congr rfl fun r _ => by simp
            have hsq_eq : ∑ r : Fin S1.card, (P (e1 r).1 - Q (e1 r).1) ^ 2 = ∑ i ∈ S1, (P i - Q i) ^ 2 := by
              rw [Equiv.sum_comp e1 (fun i : { i : Fin k // i ∈ S1 } => (P i.1 - Q i.1) ^ 2),
                Finset.sum_coe_sort S1 (fun i => (P i - Q i) ^ 2)]
            rw [hsum_eq, ← hsq_eq]
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ S1.card := by positivity
            have := congrArg (fun x => (2 : ℝ) ^ S1.card * x) hrm
            field_simp [h2pos.ne'] at this; linarith
          have h2 : (∑ σ2 : { i : Fin k // i ∉ S1 } → Bool,
              (∑ i : { i : Fin k // i ∈ S2 }, signVal (σ2 ⟨i.1, Finset.disjoint_left.mp hdisj.symm i.2⟩) * (P i.1 - Q i.1)) ^ 2) =
              (2 : ℝ) ^ (k - S1.card) * ∑ i ∈ S2, (P i - Q i) ^ 2 := by
            have hcard_c : Fintype.card { i : Fin k // i ∉ S1 } = k - S1.card := by
              rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin]
            let e2 : Fin (k - S1.card) ≃ { i : Fin k // i ∉ S1 } := (Fintype.equivFinOfCardEq hcard_c).symm
            let T2 : Finset (Fin (k - S1.card)) := Finset.univ.filter (fun r => (e2 r).1 ∈ S2)
            have hrm := (rademacher_moments T2 (fun r => P (e2 r).1 - Q (e2 r).1)).1
            have hsum_eq : ∑ σ2 : { i : Fin k // i ∉ S1 } → Bool,
                (∑ i : { i : Fin k // i ∈ S2 }, signVal (σ2 ⟨i.1, Finset.disjoint_left.mp hdisj.symm i.2⟩) * (P i.1 - Q i.1)) ^ 2 =
                ∑ τ : Fin (k - S1.card) → Bool, (∑ r ∈ T2, signVal (τ r) * (P (e2 r).1 - Q (e2 r).1)) ^ 2 := by
              refine Fintype.sum_equiv (Equiv.arrowCongr e2.symm (Equiv.refl Bool)) _ _ fun σ2 => ?_
              congr 1
              refine Finset.sum_bij (fun i _ => e2.symm ⟨i.1, Finset.disjoint_left.mp hdisj.symm i.2⟩) ?_ ?_ ?_ ?_
              · intro i _; simp [T2, i.2]
              · intro a _ c _ heq; exact Subtype.ext (by simpa using congrArg Subtype.val (e2.symm.injective heq))
              · intro r hr; refine ⟨⟨(e2 r).1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, by simp⟩
              · intro i _; simp
            have hsq_eq : ∑ r ∈ T2, (P (e2 r).1 - Q (e2 r).1) ^ 2 = ∑ i ∈ S2, (P i - Q i) ^ 2 := by
              refine Finset.sum_bij (fun r _ => (e2 r).1) ?_ ?_ ?_ ?_
              · intro r hr; exact (Finset.mem_filter.mp hr).2
              · intro r1 _ r2 _ heq; exact e2.injective (Subtype.ext heq)
              · intro i hi; refine ⟨e2.symm ⟨i, Finset.disjoint_left.mp hdisj.symm hi⟩, by simp [T2, hi], by simp⟩
              · intro r _; rfl
            rw [hsum_eq, ← hsq_eq]
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k - S1.card) := by positivity
            have := congrArg (fun x => (2 : ℝ) ^ (k - S1.card) * x) hrm
            field_simp [h2pos.ne'] at this; linarith
          rw [h1, h2]
          have hpow : (2 : ℝ) ^ S1.card * (2 : ℝ) ^ (k - S1.card) = (2 : ℝ) ^ k := by
            rw [← pow_add, Nat.add_sub_of_le (Finset.card_le_univ S1 |>.trans (by simp))]
          calc
            ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ S1.card * (∑ i ∈ S1, (P i - Q i) ^ 2) * ((2 : ℝ) ^ (k - S1.card) * ∑ i ∈ S2, (P i - Q i) ^ 2))
              = (((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ S1.card * (2 : ℝ) ^ (k - S1.card))) *
                ((∑ i ∈ S1, (P i - Q i) ^ 2) * ∑ i ∈ S2, (P i - Q i) ^ 2) := by ring
            _ = _ := by rw [hpow, inv_mul_cancel₀ (by positivity), one_mul]
        rw [hindep]
        have hnn : 0 ≤ w j1 * w j2 * ((∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j1), (P i - Q i) ^ 2) *
            ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j2), (P i - Q i) ^ 2) :=
          mul_nonneg (mul_nonneg (hw_nn j1) (hw_nn j2))
            (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        linarith
    calc
      _ ≤ ∑ j1 : Fin b, ∑ j2 : Fin b,
            3 * (w j1 * (∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j1), (P i - Q i) ^ 2)) *
            (w j2 * (∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j2), (P i - Q i) ^ 2)) :=
        Finset.sum_le_sum fun j1 _ => hpair j1
      _ = 3 * (∑ j : Fin b, w j * (∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i - Q i) ^ 2)) ^ 2 := by
        set A : Fin b → ℝ := fun j => w j * (∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i - Q i) ^ 2)
        change ∑ j1 : Fin b, ∑ j2 : Fin b, 3 * A j1 * A j2 = 3 * (∑ j : Fin b, A j) ^ 2
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j1 _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j2 _ => by ring
  -- Apply `paley_zygmund_third`
  have hpz := paley_zygmund_third (fun σ : Fin k → Bool => idealMeanZ P Q buck σ t)
    (fun σ => by rw [hm_eq]; exact Finset.sum_nonneg fun j _ => mul_nonneg (hw_nn j) (sq_nonneg _))
    hE_m2
  refine le_trans hpz ?_
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsub : Finset.univ.filter (fun σ : Fin k → Bool =>
      (1 / 2 : ℝ) * ((∑ τ : Fin k → Bool, idealMeanZ P Q buck τ t) / (Fintype.card (Fin k → Bool) : ℝ)) ≤
        idealMeanZ P Q buck σ t) ⊆
      Finset.univ.filter (fun σ : Fin k → Bool =>
        (1 / 4 : ℝ) * signalEnergy P Q buck t ≤ idealMeanZ P Q buck σ t) := by
    intro σ hσ
    have h1 := (Finset.mem_filter.mp hσ).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
  exact_mod_cast Finset.card_le_card hsub

/-! ### Idealized `H_1` soundness on good `(buck, σ)` and averaging -/

/-- Helper: product of `m` probability distributions on `α` sums to `1`. -/
private lemma hasSum_fin_prod_pmf {α : Type*} {m : ℕ} (p : Fin m → α → ℝ)
    (hp0 : ∀ j x, 0 ≤ p j x) (hp1 : ∀ j, HasSum (p j) 1) :
    HasSum (fun c : Fin m → α => ∏ j : Fin m, p j (c j)) 1 := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact hasSum_unique _
  | succ m ih =>
    let e : (Fin (m + 1) → α) ≃ (Fin m → α) × α :=
      { toFun := fun c => (fun j => c j.castSucc, c (Fin.last m))
        invFun := fun q j => if hj : j.1 < m then q.1 ⟨j.1, hj⟩ else q.2
        left_inv := fun c => by
          funext j; dsimp only; split_ifs with hj
          · rfl
          · have : j = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
            rw [this]
        right_inv := fun q => by
          rcases q with ⟨a, c⟩; ext j
          · simp [j.2]
          · simp [Fin.last] }
    rw [← e.symm.hasSum_iff]
    have hprev := ih (fun j => p j.castSucc) (fun j => hp0 j.castSucc) (fun j => hp1 j.castSucc)
    have hmul := hasSum_prod_mul hprev (hp1 (Fin.last m))
      (fun c => Finset.prod_nonneg fun j _ => hp0 j.castSucc (c j)) (hp0 (Fin.last m))
    rw [mul_one] at hmul
    refine hmul.congr_fun fun z => ?_
    simp only [Function.comp_apply, Fin.prod_univ_castSucc, e, Equiv.coe_fn_symm_mk]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => by simp [j.2]
    · simp [Fin.last]

/-- Helper: marginalization of a single coordinate function `f (c j0)` under a product PMF. -/
private lemma hasSum_fin_prod_coord {α : Type*} {m : ℕ} (p : Fin m → α → ℝ)
    (hp0 : ∀ j x, 0 ≤ p j x) (hp1 : ∀ j, HasSum (p j) 1)
    (j0 : Fin m) (f : α → ℝ) {val : ℝ} (hf : HasSum (fun x => p j0 x * f x) val)
    (hf_abs : Summable (fun x => |p j0 x * f x|)) :
    HasSum (fun c : Fin m → α => (∏ j : Fin m, p j (c j)) * f (c j0)) val := by
  classical
  -- Split `Fin m → α` into `(Fin (m - 1) → α) × α` separating coordinate `j0`
  let e : (Fin m → α) ≃ ({ j : Fin m // j ≠ j0 } → α) × α :=
    { toFun := fun c => (fun j => c j.1, c j0)
      invFun := fun q j => if hj : j = j0 then q.2 else q.1 ⟨j, hj⟩
      left_inv := fun c => by
        funext j; dsimp only; split_ifs with hj
        · rw [hj]
        · rfl
      right_inv := fun q => by
        rcases q with ⟨a, x⟩; ext j
        · simp [j.2]
        · simp }
  rw [← e.symm.hasSum_iff]
  have hcard : Fintype.card { j : Fin m // j ≠ j0 } = m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  let eIdx : Fin (m - 1) ≃ { j : Fin m // j ≠ j0 } := (Fintype.equivFinOfCardEq hcard).symm
  have hrest_has : HasSum (fun a : { j : Fin m // j ≠ j0 } → α => ∏ j : { j : Fin m // j ≠ j0 }, p j.1 (a j)) 1 := by
    let eFun : (Fin (m - 1) → α) ≃ ({ j : Fin m // j ≠ j0 } → α) :=
      Equiv.arrowCongr eIdx (Equiv.refl α)
    rw [← eFun.hasSum_iff]
    have h1 := hasSum_fin_prod_pmf (fun r => p (eIdx r).1) (fun r => hp0 (eIdx r).1) (fun r => hp1 (eIdx r).1)
    refine h1.congr_fun fun a => ?_
    simp only [Function.comp_apply, eFun, Equiv.arrowCongr_apply, Equiv.refl_apply]
    rw [← Equiv.prod_comp eIdx]
    refine Finset.prod_congr rfl fun r _ => by simp
  have hprod_sum : HasSum (fun q : ({ j : Fin m // j ≠ j0 } → α) × α =>
      (∏ j : { j : Fin m // j ≠ j0 }, p j.1 (q.1 j)) * (p j0 q.2 * f q.2)) (1 * val) := by
    -- Split `f = f^+ - f^-` or use `HasSum.mul` via `Summable.hasSum_iff`?
    -- Directly: `hasSum_prod_mul` works for nonnegative; split `p j0 x * f x = max 0 _ - max 0 (- _)`!
    let gP : α → ℝ := fun x => max (p j0 x * f x) 0
    let gN : α → ℝ := fun x => max (-(p j0 x * f x)) 0
    have hgP_nn : ∀ x, 0 ≤ gP x := fun _ => le_max_right _ _
    have hgN_nn : ∀ x, 0 ≤ gN x := fun _ => le_max_right _ _
    have hgP_sum : Summable gP :=
      Summable.of_nonneg_of_le hgP_nn (fun x => max_le (le_abs_self _) (abs_nonneg _)) hf_abs
    have hgN_sum : Summable gN :=
      Summable.of_nonneg_of_le hgN_nn (fun x => max_le (neg_le_abs _) (abs_nonneg _)) hf_abs
    have hsub_eq : ∀ x, p j0 x * f x = gP x - gN x := fun x => by
      simp only [gP, gN]
      rcases le_total 0 (p j0 x * f x) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have hval_eq : (∑' x, gP x) - (∑' x, gN x) = val := by
      rw [← hgP_sum.tsum_sub hgN_sum]
      exact (hf.congr_fun fun x => (hsub_eq x).symm).tsum_eq
    have hP := hasSum_prod_mul hrest_has hgP_sum.hasSum
      (fun a => Finset.prod_nonneg fun j _ => hp0 j.1 (a j)) hgP_nn
    have hN := hasSum_prod_mul hrest_has hgN_sum.hasSum
      (fun a => Finset.prod_nonneg fun j _ => hp0 j.1 (a j)) hgN_nn
    have hdiff := hP.sub hN
    rw [← mul_sub, hval_eq] at hdiff
    refine hdiff.congr_fun fun q => ?_
    rw [hsub_eq q.2, mul_sub]
  rw [one_mul] at hprod_sum
  refine hprod_sum.congr_fun fun q => ?_
  simp only [Function.comp_apply, e, Equiv.coe_fn_symm_mk]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j0)]
  have h2 : ∏ j ∈ Finset.univ.erase j0, p j (if hj : j = j0 then q.2 else q.1 ⟨j, hj⟩) =
      ∏ j : { j : Fin m // j ≠ j0 }, p j.1 (q.1 j) := by
    refine Finset.prod_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ c _ heq; exact congrArg Subtype.val heq
    · intro j _; exact ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩
    · intro j hj; simp [(Finset.mem_erase.mp hj).1]
  simp only [↓reduceDIte]
  rw [h2]; ring

/-- Helper: signed product of two absolutely summable series. -/
private lemma hasSum_prod_mul_signed {β γ : Type*} {F : β → ℝ} {G : γ → ℝ} {sF sG : ℝ}
    (hF : HasSum F sF) (hFa : Summable (fun b => |F b|))
    (hG : HasSum G sG) (hGa : Summable (fun g => |G g|)) :
    HasSum (fun q : β × γ => F q.1 * G q.2) (sF * sG) := by
  let FP : β → ℝ := fun b => max (F b) 0
  let FN : β → ℝ := fun b => max (-F b) 0
  let GP : γ → ℝ := fun g => max (G g) 0
  let GN : γ → ℝ := fun g => max (-G g) 0
  have hFP_nn : ∀ b, 0 ≤ FP b := fun _ => le_max_right _ _
  have hFN_nn : ∀ b, 0 ≤ FN b := fun _ => le_max_right _ _
  have hGP_nn : ∀ g, 0 ≤ GP g := fun _ => le_max_right _ _
  have hGN_nn : ∀ g, 0 ≤ GN g := fun _ => le_max_right _ _
  have hFP_s : Summable FP := Summable.of_nonneg_of_le hFP_nn (fun b => max_le (le_abs_self _) (abs_nonneg _)) hFa
  have hFN_s : Summable FN := Summable.of_nonneg_of_le hFN_nn (fun b => max_le (neg_le_abs _) (abs_nonneg _)) hFa
  have hGP_s : Summable GP := Summable.of_nonneg_of_le hGP_nn (fun g => max_le (le_abs_self _) (abs_nonneg _)) hGa
  have hGN_s : Summable GN := Summable.of_nonneg_of_le hGN_nn (fun g => max_le (neg_le_abs _) (abs_nonneg _)) hGa
  have hF_eq : ∀ b, F b = FP b - FN b := fun b => by
    simp only [FP, FN]; rcases le_total 0 (F b) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hG_eq : ∀ g, G g = GP g - GN g := fun g => by
    simp only [GP, GN]; rcases le_total 0 (G g) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hsF : (∑' b, FP b) - (∑' b, FN b) = sF := by
    rw [← hFP_s.tsum_sub hFN_s]; exact (hF.congr_fun fun b => (hF_eq b).symm).tsum_eq
  have hsG : (∑' g, GP g) - (∑' g, GN g) = sG := by
    rw [← hGP_s.tsum_sub hGN_s]; exact (hG.congr_fun fun g => (hG_eq g).symm).tsum_eq
  have hPP := hasSum_prod_mul hFP_s.hasSum hGP_s.hasSum hFP_nn hGP_nn
  have hPN := hasSum_prod_mul hFP_s.hasSum hGN_s.hasSum hFP_nn hGN_nn
  have hNP := hasSum_prod_mul hFN_s.hasSum hGP_s.hasSum hFN_nn hGP_nn
  have hNN := hasSum_prod_mul hFN_s.hasSum hGN_s.hasSum hFN_nn hGN_nn
  have hall := (hPP.sub hPN).sub (hNP.sub hNN)
  have hval : ((∑' b, FP b) * (∑' g, GP g) - (∑' b, FP b) * (∑' g, GN g)) -
      ((∑' b, FN b) * (∑' g, GP g) - (∑' b, FN b) * (∑' g, GN g)) = sF * sG := by
    rw [← hsF, ← hsG]; ring
  rw [hval] at hall
  refine hall.congr_fun fun q => by rw [hF_eq q.1, hG_eq q.2]; ring

/-- Helper: product of two distinct coordinates `f1 (c j1) * f2 (c j2)` under a product PMF has
    expectation `v1 * v2`. -/
private lemma hasSum_fin_prod_two_coords {α : Type*} {m : ℕ} (p : Fin m → α → ℝ)
    (hp0 : ∀ j x, 0 ≤ p j x) (hp1 : ∀ j, HasSum (p j) 1)
    {j1 j2 : Fin m} (hne : j1 ≠ j2)
    (f1 f2 : α → ℝ) {v1 v2 : ℝ}
    (hf1 : HasSum (fun x => p j1 x * f1 x) v1) (hf1_abs : Summable (fun x => |p j1 x * f1 x|))
    (hf2 : HasSum (fun x => p j2 x * f2 x) v2) (hf2_abs : Summable (fun x => |p j2 x * f2 x|)) :
    HasSum (fun c : Fin m → α => (∏ j : Fin m, p j (c j)) * (f1 (c j1) * f2 (c j2))) (v1 * v2) := by
  classical
  let S : Finset (Fin m) := {j1, j2}
  let e : (Fin m → α) ≃ (({ j : Fin m // j ∉ S } → α) × α) × α :=
    { toFun := fun c => ((fun j => c j.1, c j1), c j2)
      invFun := fun q j =>
        if h1 : j = j1 then q.1.2
        else if h2 : j = j2 then q.2
        else q.1.1 ⟨j, by simp [S, h1, h2]⟩
      left_inv := fun c => by
        funext j; dsimp only; split_ifs with h1 h2
        · rw [h1]
        · rw [h2]
        · rfl
      right_inv := fun q => by
        rcases q with ⟨⟨a, x1⟩, x2⟩
        apply Prod.ext
        · apply Prod.ext
          · funext j
            have h1 : j.1 ≠ j1 := fun h => j.2 (by simp [S, h])
            have h2 : j.1 ≠ j2 := fun h => j.2 (by simp [S, h])
            simp [h1, h2]
          · simp
        · simp [hne.symm] }
  rw [← e.symm.hasSum_iff]
  have hcard : Fintype.card { j : Fin m // j ∉ S } = m - 2 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_pair hne, Fintype.card_fin]
  let eIdx : Fin (m - 2) ≃ { j : Fin m // j ∉ S } := (Fintype.equivFinOfCardEq hcard).symm
  have hrest_has : HasSum (fun a : { j : Fin m // j ∉ S } → α => ∏ j : { j : Fin m // j ∉ S }, p j.1 (a j)) 1 := by
    let eFun : (Fin (m - 2) → α) ≃ ({ j : Fin m // j ∉ S } → α) :=
      Equiv.arrowCongr eIdx (Equiv.refl α)
    rw [← eFun.hasSum_iff]
    have h1 := hasSum_fin_prod_pmf (fun r => p (eIdx r).1) (fun r => hp0 (eIdx r).1) (fun r => hp1 (eIdx r).1)
    refine h1.congr_fun fun a => ?_
    simp only [Function.comp_apply, eFun, Equiv.arrowCongr_apply, Equiv.refl_apply]
    rw [← Equiv.prod_comp eIdx]
    refine Finset.prod_congr rfl fun r _ => by simp
  have h1 := hasSum_prod_mul_signed hrest_has
    (hrest_has.summable.congr fun a => (abs_of_nonneg (Finset.prod_nonneg fun j _ => hp0 j.1 (a j))).symm)
    hf1 hf1_abs
  have h1_abs : Summable (fun q : ({ j : Fin m // j ∉ S } → α) × α =>
      |(∏ j : { j : Fin m // j ∉ S }, p j.1 (q.1 j)) * (p j1 q.2 * f1 q.2)|) := by
    have h := (hasSum_prod_mul hrest_has hf1_abs.hasSum
      (fun a => Finset.prod_nonneg fun j _ => hp0 j.1 (a j)) (fun _ => abs_nonneg _)).summable
    refine h.congr fun q => ?_
    rw [abs_mul (∏ j : { j : Fin m // j ∉ S }, p j.1 (q.1 j)),
      abs_of_nonneg (Finset.prod_nonneg fun j _ => hp0 j.1 (q.1 j))]
  have h2 := hasSum_prod_mul_signed h1 h1_abs hf2 hf2_abs
  rw [one_mul] at h2
  refine h2.congr_fun fun q => ?_
  simp only [Function.comp_apply, e, Equiv.coe_fn_symm_mk]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j1)]
  have hj2 : j2 ∈ Finset.univ.erase j1 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j2⟩
  rw [← Finset.mul_prod_erase _ _ hj2]
  have hrest_eq : ∏ j ∈ (Finset.univ.erase j1).erase j2,
      p j (if h1 : j = j1 then q.1.2 else if h2 : j = j2 then q.2 else q.1.1 ⟨j, by simp [S, h1, h2]⟩) =
      ∏ j : { j : Fin m // j ∉ S }, p j.1 (q.1.1 j) := by
    refine Finset.prod_bij (fun j hj => ⟨j, by
        have h2' : j ≠ j2 := (Finset.mem_erase.mp hj).1
        have h1' : j ≠ j1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp [S, h1', h2']⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ c _ heq; exact congrArg Subtype.val heq
    · intro j _
      have h1' : j.1 ≠ j1 := fun h => j.2 (by simp [S, h])
      have h2' : j.1 ≠ j2 := fun h => j.2 (by simp [S, h])
      exact ⟨j.1, Finset.mem_erase.mpr ⟨h2', Finset.mem_erase.mpr ⟨h1', Finset.mem_univ _⟩⟩, rfl⟩
    · intro j hj
      have h2' : j ≠ j2 := (Finset.mem_erase.mp hj).1
      have h1' : j ≠ j1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [h1', h2']
  simp only [↓reduceDIte, hne.symm]
  rw [hrest_eq]; ring

/-- Single-bucket Poissonized moments for `Z_j` and `1_{T_j ≥ 2}` under `Poi(lamP) × Poi(lamM)`. -/
private lemma single_bucket_pois_moments {lamP lamM : ℝ} (hP : 0 ≤ lamP) (hM : 0 ≤ lamM) :
    let x := lamP + lamM
    let u := if x = 0 then 0 else (lamP - lamM) / x
    let z1 : ℕ × ℕ → ℝ := fun p =>
      if 2 ≤ p.1 + p.2 then (((p.1 : ℝ) - (p.2 : ℝ)) ^ 2 - ((p.1 + p.2 : ℕ) : ℝ)) / ((p.1 + p.2 : ℕ) : ℝ) else 0
    HasSum (fun p : ℕ × ℕ => poisPMF lamP p.1 * poisPMF lamM p.2 * (if 2 ≤ p.1 + p.2 then (1 : ℝ) else 0)) (poisGeTwo x) ∧
    HasSum (fun p : ℕ × ℕ => poisPMF lamP p.1 * poisPMF lamM p.2 * z1 p) (gEnv x * u ^ 2) ∧
    Summable (fun p : ℕ × ℕ => |poisPMF lamP p.1 * poisPMF lamM p.2 * (z1 p - gEnv x * u ^ 2)|) ∧
    Summable (fun p : ℕ × ℕ => poisPMF lamP p.1 * poisPMF lamM p.2 * (z1 p - gEnv x * u ^ 2) ^ 2) ∧
    (∑' p : ℕ × ℕ, poisPMF lamP p.1 * poisPMF lamM p.2 * (z1 p - gEnv x * u ^ 2) ^ 2) ≤
      6 * (gEnv x * u ^ 2) + 2 * poisGeTwo x := by
  classical
  intro x u z1
  have hx : 0 ≤ x := by linarith
  have hu1 : -1 ≤ u := by
    simp only [u]; split_ifs with h0
    · norm_num
    · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
      rw [le_div_iff₀ hxpos]; linarith
  have hu2 : u ≤ 1 := by
    simp only [u]; split_ifs with h0
    · norm_num
    · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
      rw [div_le_iff₀ hxpos]; linarith
  -- Partition `ℕ × ℕ` by `r = p.1 + p.2` via `ePair : (ℕ × ℕ) ≃ Σ r : ℕ, Fin (r + 1)`
  let ePair : (ℕ × ℕ) ≃ Σ r : ℕ, Fin (r + 1) :=
    { toFun := fun p => ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
      invFun := fun s => (s.2.1, s.1 - s.2.1)
      left_inv := fun p => by ext <;> simp
      right_inv := fun s => by
        rcases s with ⟨r, ⟨a, ha⟩⟩
        have har : a ≤ r := Nat.lt_succ_iff.mp ha
        have hadd : a + (r - a) = r := Nat.add_sub_of_le har
        refine Sigma.ext hadd ?_
        exact (Fin.heq_ext_iff (congrArg (· + 1) hadd)).mpr rfl }
  -- Helper: any function `F : ℕ × ℕ → ℝ` bounded by `C * (1 + (p.1 + p.2)^2)` is absolutely summable against `poisPMF lamP * poisPMF lamM`
  have habs_of_quad : ∀ (F : ℕ × ℕ → ℝ) (C : ℝ), 0 ≤ C →
      (∀ p, |F p| ≤ C * (1 + ((p.1 + p.2 : ℕ) : ℝ) ^ 2)) →
      Summable (fun p : ℕ × ℕ => |poisPMF lamP p.1 * poisPMF lamM p.2 * F p|) := by
    intro F C hC hF
    have hdom_r : Summable (fun r : ℕ => C * (poisPMF x r + poisPMF x r * (r : ℝ) ^ 2)) :=
      ((hasSum_poisPMF x).summable.add (hasSum_poisPMF_mul_sq x).summable).mul_left C
    rw [← ePair.symm.summable_iff]
    change Summable (fun s : (Σ r : ℕ, Fin (r + 1)) =>
      |poisPMF lamP (ePair.symm s).1 * poisPMF lamM (ePair.symm s).2 * F (ePair.symm s)|)
    rw [summable_sigma_of_nonneg (fun _ => abs_nonneg _)]
    refine ⟨fun r => hasSum_fintype _ |>.summable, ?_⟩
    refine Summable.of_nonneg_of_le
      (fun r => tsum_nonneg fun _ => abs_nonneg _)
      (fun r => ?_) hdom_r
    rw [tsum_fintype]
    calc
      ∑ a : Fin (r + 1), |poisPMF lamP a.1 * poisPMF lamM (r - a.1) * F (a.1, r - a.1)|
        ≤ ∑ a : Fin (r + 1), poisPMF lamP a.1 * poisPMF lamM (r - a.1) * (C * (1 + (r : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul, abs_of_nonneg (mul_nonneg (poisPMF_nonneg hP _) (poisPMF_nonneg hM _))]
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (poisPMF_nonneg hP _) (poisPMF_nonneg hM _))
          have hadd : a.1 + (r - a.1) = r := Nat.add_sub_of_le (Nat.lt_succ_iff.mp a.2)
          simpa [hadd] using hF (a.1, r - a.1)
      _ = (∑ a ∈ Finset.range (r + 1), poisPMF lamP a * poisPMF lamM (r - a) * 1) * (C * (1 + (r : ℝ) ^ 2)) := by
          rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun a => poisPMF lamP a * poisPMF lamM (r - a))]
          simp
      _ = poisPMF x r * (C * (1 + (r : ℝ) ^ 2)) := by
          have h1 := single_bucket_pois_to_binom hP hM r (fun _ _ => (1 : ℝ))
          simp only [mul_one] at h1
          simp_rw [mul_one]
          rw [h1, sum_signProdProb, mul_one]
      _ = C * (poisPMF x r + poisPMF x r * (r : ℝ) ^ 2) := by ring
  -- Helper: `HasSum` for `F` by summing fiberwise over `r = p.1 + p.2`
  have hfiber_hasSum : ∀ (F : ℕ × ℕ → ℝ) (G : ℕ → ℝ) (val : ℝ),
      Summable (fun p : ℕ × ℕ => |poisPMF lamP p.1 * poisPMF lamM p.2 * F p|) →
      (∀ r : ℕ, ∑ a ∈ Finset.range (r + 1), poisPMF lamP a * poisPMF lamM (r - a) * F (a, r - a) = G r) →
      HasSum G val →
      HasSum (fun p : ℕ × ℕ => poisPMF lamP p.1 * poisPMF lamM p.2 * F p) val := by
    intro F G val hsum_abs hG hGval
    have hsum : Summable (fun p : ℕ × ℕ => poisPMF lamP p.1 * poisPMF lamM p.2 * F p) :=
      Summable.of_abs hsum_abs
    rw [← ePair.symm.hasSum_iff]
    have hsig := (ePair.symm.summable_iff.mpr hsum).tsum_sigma' (fun r => (hasSum_fintype _).summable)
    have htsum_eq : ∑' s : (Σ r : ℕ, Fin (r + 1)),
        ((fun p : ℕ × ℕ => poisPMF lamP p.1 * poisPMF lamM p.2 * F p) ∘ ePair.symm) s = val := by
      rw [hsig]
      have hr_eq : ∀ r : ℕ, (∑' a : Fin (r + 1), poisPMF lamP a.1 * poisPMF lamM (r - a.1) * F (a.1, r - a.1)) = G r := by
        intro r
        rw [tsum_fintype, Fin.sum_univ_eq_sum_range (fun a => poisPMF lamP a * poisPMF lamM (r - a) * F (a, r - a))]
        exact hG r
      simp_rw [Function.comp_apply, ePair, Equiv.coe_fn_symm_mk, hr_eq]
      exact hGval.tsum_eq
    rw [← htsum_eq]
    exact (ePair.symm.summable_iff.mpr hsum).hasSum
  -- Bound `|z1 p| ≤ (p.1 + p.2 : ℝ)`
  have hz1_bound : ∀ p : ℕ × ℕ, |z1 p| ≤ ((p.1 + p.2 : ℕ) : ℝ) := by
    intro p
    simp only [z1]
    split_ifs with h2
    · have hr : (0 : ℝ) < ((p.1 + p.2 : ℕ) : ℝ) := by positivity
      rw [abs_div, abs_of_pos hr, div_le_iff₀ hr, abs_le]
      have ha : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
      have hd : (0 : ℝ) ≤ (p.2 : ℝ) := Nat.cast_nonneg _
      have hcast : ((p.1 + p.2 : ℕ) : ℝ) = (p.1 : ℝ) + (p.2 : ℝ) := by push_cast; rfl
      have h2r : (2 : ℝ) ≤ (p.1 : ℝ) + (p.2 : ℝ) := by exact_mod_cast h2
      rw [hcast]
      constructor <;> nlinarith
    · simp; positivity
  -- 1. `HasSum` for `1_{p.1 + p.2 ≥ 2}`
  have hD_has : HasSum (fun p : ℕ × ℕ => poisPMF lamP p.1 * poisPMF lamM p.2 * (if 2 ≤ p.1 + p.2 then (1 : ℝ) else 0)) (poisGeTwo x) := by
    refine hfiber_hasSum _ (fun r => if 2 ≤ r then poisPMF x r else 0) (poisGeTwo x) ?_ ?_ ?_
    · exact habs_of_quad _ 1 (by norm_num) fun p => by split_ifs <;> simp <;> positivity
    · intro r
      have h1 := single_bucket_pois_to_binom hP hM r (fun a d => if 2 ≤ a + d then (1 : ℝ) else 0)
      rw [h1]
      have h2 : ∀ ξ : Fin r → Bool,
          (if 2 ≤ (Finset.univ.filter (fun i : Fin r => ξ i = true)).card +
              (r - (Finset.univ.filter (fun i : Fin r => ξ i = true)).card) then (1 : ℝ) else 0) =
          if 2 ≤ r then 1 else 0 := by
        intro ξ
        have hle : (Finset.univ.filter (fun i : Fin r => ξ i = true)).card ≤ r :=
          (Finset.card_filter_le _ _).trans (by simp)
        rw [Nat.add_sub_of_le hle]
      simp_rw [h2, ← Finset.sum_mul, sum_signProdProb, one_mul]
      split_ifs <;> simp [x]
    · unfold poisGeTwo
      exact (Summable.of_nonneg_of_le
        (fun r => by split_ifs <;> [exact poisPMF_nonneg hx r; exact le_rfl])
        (fun r => by split_ifs <;> [exact le_rfl; exact poisPMF_nonneg hx r])
        (summable_poisPMF x)).hasSum
  -- Helper relating `z1 (card true, r - card true)` to `bucketStat ξ`
  have hz1_bucket : ∀ (r : ℕ) (ξ : Fin r → Bool),
      z1 ((Finset.univ.filter (fun i : Fin r => ξ i = true)).card,
          r - (Finset.univ.filter (fun i : Fin r => ξ i = true)).card) = bucketStat ξ := by
    intro r ξ
    set a := (Finset.univ.filter (fun i : Fin r => ξ i = true)).card
    have har : a ≤ r := (Finset.card_filter_le _ _).trans (by simp)
    have hsum_sign : ∑ i : Fin r, signVal (ξ i) = (a : ℝ) - ((r - a : ℕ) : ℝ) := by
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin r))
        (fun i => ξ i = true) (fun i => signVal (ξ i))
      have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin r => ξ i = true), signVal (ξ i) = (a : ℝ) := by
        have hc : ∑ i ∈ Finset.univ.filter (fun i : Fin r => ξ i = true), signVal (ξ i) =
            ∑ _i ∈ Finset.univ.filter (fun i : Fin r => ξ i = true), (1 : ℝ) :=
          Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]; rfl
        rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one]
      have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin r => ¬ ξ i = true), signVal (ξ i) = -((r - a : ℕ) : ℝ) := by
        have hc : ∑ i ∈ Finset.univ.filter (fun i : Fin r => ¬ ξ i = true), signVal (ξ i) =
            ∑ _i ∈ Finset.univ.filter (fun i : Fin r => ¬ ξ i = true), (-1 : ℝ) :=
          Finset.sum_congr rfl fun i hi => by
            have hf : ξ i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
            rw [hf]; rfl
        have hcard2 : (Finset.univ.filter (fun i : Fin r => ¬ ξ i = true)).card = r - a := by
          have hadd : (Finset.univ.filter (fun i : Fin r => ξ i = true)).card +
              (Finset.univ.filter (fun i : Fin r => ¬ ξ i = true)).card = r := by
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
            have hun : Finset.univ.filter (fun i : Fin r => ξ i = true) ∪
                Finset.univ.filter (fun i : Fin r => ¬ ξ i = true) = Finset.univ := by
              ext i; simp [em]
            rw [hun, Finset.card_univ, Fintype.card_fin]
          omega
        rw [hc, Finset.sum_const, hcard2, nsmul_eq_mul]; ring
      linarith
    simp only [z1, bucketStat, Nat.add_sub_of_le har, hsum_sign]
  -- 2. `HasSum` for `z1`
  have hZ_has : HasSum (fun p : ℕ × ℕ => poisPMF lamP p.1 * poisPMF lamM p.2 * z1 p) (gEnv x * u ^ 2) := by
    refine hfiber_hasSum _ (fun r => poisPMF x r * (clipCount r * u ^ 2)) (gEnv x * u ^ 2) ?_ ?_ ?_
    · exact habs_of_quad z1 1 (by norm_num) fun p => by
        have h1 := hz1_bound p
        have h2 : ((p.1 + p.2 : ℕ) : ℝ) ≤ 1 + ((p.1 + p.2 : ℕ) : ℝ) ^ 2 := by
          nlinarith [sq_nonneg (((p.1 + p.2 : ℕ) : ℝ) - 1)]
        linarith
    · intro r
      have h1 := single_bucket_pois_to_binom hP hM r (fun a d => z1 (a, d))
      rw [h1]
      simp_rw [hz1_bucket r]
      change poisPMF x r * ∑ ξ : Fin r → Bool, signProdProb u ξ * bucketStat ξ = _
      rw [(bucketStat_mean_and_var hu1 hu2 r).1]
    · have hmean := (lemma_poisson_env hx).1
      -- `poisClipMean x = gEnv x`
      have hclip_has : HasSum (fun r : ℕ => poisPMF x r * clipCount r) (gEnv x) := by
        have hsum_clip : Summable (fun r : ℕ => poisPMF x r * clipCount r) := by
          refine Summable.of_nonneg_of_le (fun r => mul_nonneg (poisPMF_nonneg hx r) (le_max_right _ _))
            (fun r => mul_le_mul_of_nonneg_left (max_le (by linarith) (Nat.cast_nonneg r)) (poisPMF_nonneg hx r))
            (hasSum_poisPMF_mul_nat x).summable
        rw [← hmean]; exact hsum_clip.hasSum
      simpa [mul_assoc] using hclip_has.mul_right (u ^ 2)
  -- 3. Absolute summability of `z1 - gEnv x * u^2`
  have hZ_abs : Summable (fun p : ℕ × ℕ => |poisPMF lamP p.1 * poisPMF lamM p.2 * (z1 p - gEnv x * u ^ 2)|) := by
    refine habs_of_quad (fun p => z1 p - gEnv x * u ^ 2) (1 + |gEnv x * u ^ 2|) (by positivity) fun p => ?_
    have h1 := hz1_bound p
    have h2 : ((p.1 + p.2 : ℕ) : ℝ) ≤ 1 + ((p.1 + p.2 : ℕ) : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (((p.1 + p.2 : ℕ) : ℝ) - 1)]
    have htri : |z1 p - gEnv x * u ^ 2| ≤ |z1 p| + |gEnv x * u ^ 2| := abs_sub _ _
    have hsq_nn : (0 : ℝ) ≤ ((p.1 + p.2 : ℕ) : ℝ) ^ 2 := sq_nonneg _
    nlinarith [abs_nonneg (gEnv x * u ^ 2)]
  -- 4. Variance bound `≤ 6 * gEnv x * u^2 + 2 * poisGeTwo x`
  have hVar_sum_abs : Summable (fun p : ℕ × ℕ => |poisPMF lamP p.1 * poisPMF lamM p.2 * (z1 p - gEnv x * u ^ 2) ^ 2|) := by
    refine habs_of_quad (fun p => (z1 p - gEnv x * u ^ 2) ^ 2) (2 + 2 * (gEnv x * u ^ 2) ^ 2) (by positivity) fun p => ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    have h1 := hz1_bound p
    have hsq : (z1 p) ^ 2 ≤ ((p.1 + p.2 : ℕ) : ℝ) ^ 2 := by
      rw [← sq_abs (z1 p)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [sq_nonneg (z1 p + gEnv x * u ^ 2), sq_nonneg (gEnv x * u ^ 2)]
  have hVar_sum : Summable (fun p : ℕ × ℕ => poisPMF lamP p.1 * poisPMF lamM p.2 * (z1 p - gEnv x * u ^ 2) ^ 2) :=
    Summable.of_abs hVar_sum_abs
  have hVar_le : (∑' p : ℕ × ℕ, poisPMF lamP p.1 * poisPMF lamM p.2 * (z1 p - gEnv x * u ^ 2) ^ 2) ≤
      6 * (gEnv x * u ^ 2) + 2 * poisGeTwo x := by
    rw [← ePair.symm.tsum_eq]
    change (∑' s : (Σ r : ℕ, Fin (r + 1)),
      ((fun p : ℕ × ℕ => poisPMF lamP p.1 * poisPMF lamM p.2 * (z1 p - gEnv x * u ^ 2) ^ 2) ∘ ePair.symm) s) ≤ _
    rw [(ePair.symm.summable_iff.mpr hVar_sum).tsum_sigma' (fun r => (hasSum_fintype _).summable)]
    have hfiber_le : ∀ r : ℕ,
        (∑' a : Fin (r + 1), poisPMF lamP a.1 * poisPMF lamM (r - a.1) * (z1 (a.1, r - a.1) - gEnv x * u ^ 2) ^ 2) ≤
        poisPMF x r * (4 * clipCount r * u ^ 2 + 2 * (if 2 ≤ r then (1 : ℝ) else 0) +
          u ^ 4 * (clipCount r - gEnv x) ^ 2) := by
      intro r
      rw [tsum_fintype, Fin.sum_univ_eq_sum_range
        (fun a => poisPMF lamP a * poisPMF lamM (r - a) * (z1 (a, r - a) - gEnv x * u ^ 2) ^ 2)]
      rw [single_bucket_pois_to_binom hP hM r (fun a d => (z1 (a, d) - gEnv x * u ^ 2) ^ 2)]
      apply mul_le_mul_of_nonneg_left _ (poisPMF_nonneg hx r)
      simp_rw [hz1_bucket r]
      -- Expand `(bucketStat ξ - gEnv x * u^2)^2 = (bucketStat ξ - clipCount r * u^2)^2 + 2*(...)*(...) + (...)^2`
      have hexp : ∀ ξ : Fin r → Bool,
          (bucketStat ξ - gEnv x * u ^ 2) ^ 2 =
          (bucketStat ξ - clipCount r * u ^ 2) ^ 2 +
          2 * (clipCount r * u ^ 2 - gEnv x * u ^ 2) * (bucketStat ξ - clipCount r * u ^ 2) +
          u ^ 4 * (clipCount r - gEnv x) ^ 2 := fun ξ => by ring
      simp_rw [hexp, mul_add, Finset.sum_add_distrib]
      have hcross : ∑ ξ : Fin r → Bool,
          signProdProb u ξ * (2 * (clipCount r * u ^ 2 - gEnv x * u ^ 2) * (bucketStat ξ - clipCount r * u ^ 2)) = 0 := by
        have hrew : ∀ ξ : Fin r → Bool, signProdProb u ξ * (2 * (clipCount r * u ^ 2 - gEnv x * u ^ 2) * (bucketStat ξ - clipCount r * u ^ 2)) =
            2 * (clipCount r * u ^ 2 - gEnv x * u ^ 2) *
              (signProdProb u ξ * bucketStat ξ - signProdProb u ξ * (clipCount r * u ^ 2)) := fun ξ => by ring
        simp_rw [hrew, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul,
          (bucketStat_mean_and_var hu1 hu2 r).1, sum_signProdProb, one_mul, sub_self, mul_zero]
      have hconst : ∑ ξ : Fin r → Bool, signProdProb u ξ * (u ^ 4 * (clipCount r - gEnv x) ^ 2) =
          u ^ 4 * (clipCount r - gEnv x) ^ 2 := by
        rw [← Finset.sum_mul, sum_signProdProb, one_mul]
      linarith [(bucketStat_mean_and_var hu1 hu2 r).2, hcross, hconst]
    have hsum_clip : Summable (fun r : ℕ => poisPMF x r * clipCount r) :=
      Summable.of_nonneg_of_le (fun r => mul_nonneg (poisPMF_nonneg hx r) (le_max_right _ _))
        (fun r => mul_le_mul_of_nonneg_left (max_le (by linarith) (Nat.cast_nonneg r)) (poisPMF_nonneg hx r))
        (hasSum_poisPMF_mul_nat x).summable
    have hsum_ge2 : Summable (fun r : ℕ => if 2 ≤ r then poisPMF x r else 0) :=
      Summable.of_nonneg_of_le
        (fun r => by split_ifs <;> [exact poisPMF_nonneg hx r; exact le_rfl])
        (fun r => by split_ifs <;> [exact le_rfl; exact poisPMF_nonneg hx r])
        (summable_poisPMF x)
    have hsum_cvar : Summable (fun r : ℕ => poisPMF x r * (clipCount r - gEnv x) ^ 2) := by
      have hdom : Summable (fun r : ℕ => poisPMF x r * (2 * (r : ℝ) ^ 2 + 2 * (gEnv x) ^ 2)) := by
        have h1 := (hasSum_poisPMF_mul_sq x).summable.mul_left 2
        have h2 := (summable_poisPMF x).mul_right (2 * (gEnv x) ^ 2)
        refine (h1.add h2).congr fun r => by ring
      refine Summable.of_nonneg_of_le
        (fun r => mul_nonneg (poisPMF_nonneg hx r) (sq_nonneg _))
        (fun r => mul_le_mul_of_nonneg_left ?_ (poisPMF_nonneg hx r)) hdom
      have hc0 : 0 ≤ clipCount r := le_max_right _ _
      have hcr : clipCount r ≤ (r : ℝ) := max_le (by linarith) (Nat.cast_nonneg r)
      nlinarith [sq_nonneg (clipCount r + gEnv x)]
    have hrhs_sum : Summable (fun r : ℕ => poisPMF x r * (4 * clipCount r * u ^ 2 +
        2 * (if 2 ≤ r then (1 : ℝ) else 0) + u ^ 4 * (clipCount r - gEnv x) ^ 2)) := by
      have h1 := (hsum_clip.mul_left 4).mul_right (u ^ 2)
      have h2 := hsum_ge2.mul_left 2
      have h3 := hsum_cvar.mul_left (u ^ 4)
      refine ((h1.add h2).add h3).congr fun r => by split_ifs <;> ring
    have hlhs_sum : Summable (fun r : ℕ => ∑' a : Fin (r + 1),
        poisPMF lamP a.1 * poisPMF lamM (r - a.1) * (z1 (a.1, r - a.1) - gEnv x * u ^ 2) ^ 2) :=
      Summable.of_nonneg_of_le
        (fun r => tsum_nonneg fun a => mul_nonneg (mul_nonneg (poisPMF_nonneg hP _) (poisPMF_nonneg hM _)) (sq_nonneg _))
        hfiber_le hrhs_sum
    have htsum_rhs : (∑' r : ℕ, poisPMF x r * (4 * clipCount r * u ^ 2 +
        2 * (if 2 ≤ r then (1 : ℝ) else 0) + u ^ 4 * (clipCount r - gEnv x) ^ 2)) =
        4 * gEnv x * u ^ 2 + 2 * poisGeTwo x + u ^ 4 * poisClipVar x := by
      have h1 := (hsum_clip.mul_left 4).mul_right (u ^ 2)
      have h2 := hsum_ge2.mul_left 2
      have h3 := hsum_cvar.mul_left (u ^ 4)
      have heq : (fun r : ℕ => poisPMF x r * (4 * clipCount r * u ^ 2 +
          2 * (if 2 ≤ r then (1 : ℝ) else 0) + u ^ 4 * (clipCount r - gEnv x) ^ 2)) =
          fun r => (4 * (poisPMF x r * clipCount r) * u ^ 2 + 2 * (if 2 ≤ r then poisPMF x r else 0)) +
            u ^ 4 * (poisPMF x r * (clipCount r - gEnv x) ^ 2) := by
        funext r; split_ifs <;> ring
      rw [heq, (h1.add h2).tsum_add h3, h1.tsum_add h2, tsum_mul_right, tsum_mul_left, tsum_mul_left, tsum_mul_left]
      have hmean := (lemma_poisson_env hx).1
      have hvar_eq : (∑' r : ℕ, poisPMF x r * (clipCount r - gEnv x) ^ 2) = poisClipVar x := by
        unfold poisClipVar; rw [hmean]
      rw [hvar_eq]
      change 4 * poisClipMean x * u ^ 2 + 2 * poisGeTwo x + u ^ 4 * poisClipVar x = _
      rw [hmean]
    have hstep := hlhs_sum.tsum_le_tsum hfiber_le hrhs_sum
    have hvar_bd := (lemma_poisson_env hx).2.2.2
    have hu4 : u ^ 4 ≤ u ^ 2 := by
      have husq : u ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg u]
    have hg_nn : 0 ≤ gEnv x := le_trans (by positivity) (gEnv_lower hx)
    calc
      _ ≤ ∑' r : ℕ, poisPMF x r * (4 * clipCount r * u ^ 2 +
            2 * (if 2 ≤ r then (1 : ℝ) else 0) + u ^ 4 * (clipCount r - gEnv x) ^ 2) := hstep
      _ = 4 * gEnv x * u ^ 2 + 2 * poisGeTwo x + u ^ 4 * poisClipVar x := htsum_rhs
      _ ≤ 4 * gEnv x * u ^ 2 + 2 * poisGeTwo x + u ^ 4 * (2 * gEnv x) := by
          have : 0 ≤ u ^ 4 := by positivity
          nlinarith
      _ ≤ 6 * (gEnv x * u ^ 2) + 2 * poisGeTwo x := by nlinarith
  exact ⟨hD_has, hZ_has, hZ_abs, hVar_sum, hVar_le⟩

/-- **Soundness on a good `(buck, σ)`**: if `2e4 ≤ m` and `1e6 * (1 + D) ≤ m^2`,
    then `idealRejectProb P Q buck σ t ≥ 9/10`. -/
lemma idealRejectProb_H1_good_ge {k b : ℕ} (P Q : Dist k) (buck : Fin k → Fin b)
    (σ : Fin k → Bool) {t : ℝ} (ht : 0 < t)
    (hm : 2e4 ≤ idealMeanZ P Q buck σ t)
    (hsnr : 1e6 * (1 + idealMeanN P Q buck t) ≤ (idealMeanZ P Q buck σ t) ^ 2) :
    (9 / 10 : ℝ) ≤ idealRejectProb P Q buck σ t := by
  classical
  set m := idealMeanZ P Q buck σ t
  set D := idealMeanN P Q buck t
  let lamP : Fin b → ℝ := fun j =>
    t * ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), if σ i then P i else Q i
  let lamM : Fin b → ℝ := fun j =>
    t * ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), if σ i then Q i else P i
  have hlamP_nn : ∀ j, 0 ≤ lamP j := fun j =>
    mul_nonneg ht.le (Finset.sum_nonneg fun i _ => by split_ifs <;> [exact P.nonneg i; exact Q.nonneg i])
  have hlamM_nn : ∀ j, 0 ≤ lamM j := fun j =>
    mul_nonneg ht.le (Finset.sum_nonneg fun i _ => by split_ifs <;> [exact Q.nonneg i; exact P.nonneg i])
  have hlam_add : ∀ j, lamP j + lamM j =
      t * ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i + Q i) := by
    intro j; simp only [lamP, lamM, ← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => by cases σ i <;> simp <;> ring
  have hlam_sub : ∀ j, lamP j - lamM j =
      t * ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), signVal (σ i) * (P i - Q i) := by
    intro j; simp only [lamP, lamM, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => by cases σ i <;> simp [signVal] <;> ring
  let pBuck : Fin b → ℕ × ℕ → ℝ := fun j p => poisPMF (lamP j) p.1 * poisPMF (lamM j) p.2
  have hpBuck_nn : ∀ j p, 0 ≤ pBuck j p := fun j p =>
    mul_nonneg (poisPMF_nonneg (hlamP_nn j) p.1) (poisPMF_nonneg (hlamM_nn j) p.2)
  have hpBuck_has : ∀ j, HasSum (pBuck j) 1 := fun j => by
    have h := hasSum_prod_mul (hasSum_poisPMF (lamP j)) (hasSum_poisPMF (lamM j))
      (poisPMF_nonneg (hlamP_nn j)) (poisPMF_nonneg (hlamM_nn j))
    rw [mul_one] at h; exact h
  have hpmf_eq : poisBucketPMF P Q buck σ t = fun c => ∏ j : Fin b, pBuck j (c j) := rfl
  have hpmf_nn : ∀ c, 0 ≤ poisBucketPMF P Q buck σ t c := fun c =>
    Finset.prod_nonneg fun j _ => hpBuck_nn j (c j)
  have hpmf_has : HasSum (poisBucketPMF P Q buck σ t) 1 := by
    rw [hpmf_eq]; exact hasSum_fin_prod_pmf pBuck hpBuck_nn hpBuck_has
  -- Per-bucket mean `μ_j` and `d_j`
  let μj : Fin b → ℝ := fun j =>
    let x := lamP j + lamM j
    let u := if x = 0 then 0 else (lamP j - lamM j) / x
    gEnv x * u ^ 2
  let dj : Fin b → ℝ := fun j => poisGeTwo (lamP j + lamM j)
  have hsum_μ : ∑ j : Fin b, μj j = m := by
    unfold m idealMeanZ
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [μj, hlam_add j, hlam_sub j]
    congr 1
    by_cases hS : ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i + Q i) = 0
    · simp [hS]
    · have htS : t * ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), (P i + Q i) ≠ 0 :=
        mul_ne_zero ht.ne' hS
      simp only [htS, hS, ↓reduceIte]
      rw [mul_div_mul_left _ _ ht.ne']
  have hsum_d : ∑ j : Fin b, dj j = D := by
    unfold D idealMeanN
    refine Finset.sum_congr rfl fun j _ => by simp only [dj, hlam_add j]
  have hD_nn : 0 ≤ D := by
    rw [← hsum_d]
    refine Finset.sum_nonneg fun j _ => tsum_nonneg fun r => ?_
    split_ifs <;> [exact poisPMF_nonneg (by linarith [hlamP_nn j, hlamM_nn j]) r; exact le_rfl]
  -- 1. Markov bound on `N(c) > 20 * D`: `Pr[20 * D < N c] ≤ 1/20`
  let Nof : (Fin b → ℕ × ℕ) → ℕ := fun c =>
    (Finset.univ.filter (fun j : Fin b => 2 ≤ (c j).1 + (c j).2)).card
  have hEN_has : HasSum (fun c : Fin b → ℕ × ℕ => poisBucketPMF P Q buck σ t c * (Nof c : ℝ)) D := by
    rw [← hsum_d]
    have hcoord : ∀ j : Fin b,
        HasSum (fun c : Fin b → ℕ × ℕ => poisBucketPMF P Q buck σ t c * (if 2 ≤ (c j).1 + (c j).2 then (1 : ℝ) else 0)) (dj j) := by
      intro j
      have hm1 := (single_bucket_pois_moments (hlamP_nn j) (hlamM_nn j)).1
      have habs : Summable (fun p : ℕ × ℕ => |pBuck j p * (if 2 ≤ p.1 + p.2 then (1 : ℝ) else 0)|) :=
        hm1.summable.congr fun p => (abs_of_nonneg (mul_nonneg (hpBuck_nn j p) (by split_ifs <;> norm_num))).symm
      exact hasSum_fin_prod_coord pBuck hpBuck_nn hpBuck_has j (fun p => if 2 ≤ p.1 + p.2 then (1 : ℝ) else 0) hm1 habs
    have htot := hasSum_sum (s := (Finset.univ : Finset (Fin b))) fun j _ => hcoord j
    refine htot.congr_fun fun c => ?_
    rw [← Finset.mul_sum]; congr 1
    simp [Nof, Finset.sum_boole]
  have hmarkov : (∑' c : Fin b → ℕ × ℕ, if 20 * D < (Nof c : ℝ) then poisBucketPMF P Q buck σ t c else 0) ≤ 1 / 20 := by
    have hsum_ev : Summable (fun c : Fin b → ℕ × ℕ => if 20 * D < (Nof c : ℝ) then poisBucketPMF P Q buck σ t c else 0) :=
      Summable.of_nonneg_of_le (fun c => by split_ifs <;> [exact hpmf_nn c; exact le_rfl])
        (fun c => by split_ifs <;> [exact le_rfl; exact hpmf_nn c]) hpmf_has.summable
    by_cases hD0 : D = 0
    · have hzero : ∀ c : Fin b → ℕ × ℕ,
          (if 20 * D < (Nof c : ℝ) then poisBucketPMF P Q buck σ t c else 0) = 0 := by
        intro c
        split_ifs with hlt
        · have hEN0 : poisBucketPMF P Q buck σ t c * (Nof c : ℝ) = 0 := by
            have hle : poisBucketPMF P Q buck σ t c * (Nof c : ℝ) ≤ D := by
              rw [← hEN_has.tsum_eq]
              exact hEN_has.summable.le_tsum c (fun c' _ => mul_nonneg (hpmf_nn c') (Nat.cast_nonneg _))
            have hnn : 0 ≤ poisBucketPMF P Q buck σ t c * (Nof c : ℝ) := mul_nonneg (hpmf_nn c) (Nat.cast_nonneg _)
            linarith
          have hNpos : (0 : ℝ) < (Nof c : ℝ) := by linarith
          exact (mul_eq_zero.mp hEN0).resolve_right hNpos.ne'
        · rfl
      simp [hzero]
    · have hDpos : 0 < D := lt_of_le_of_ne hD_nn (Ne.symm hD0)
      calc
        _ ≤ ∑' c : Fin b → ℕ × ℕ, (poisBucketPMF P Q buck σ t c * (Nof c : ℝ)) / (20 * D) := by
          refine hsum_ev.tsum_le_tsum (fun c => ?_) (hEN_has.summable.div_const (20 * D))
          split_ifs with hlt
          · rw [le_div_iff₀ (by positivity)]
            exact mul_le_mul_of_nonneg_left hlt.le (hpmf_nn c)
          · exact div_nonneg (mul_nonneg (hpmf_nn c) (Nat.cast_nonneg _)) (by positivity)
        _ = D / (20 * D) := by rw [tsum_div_const, hEN_has.tsum_eq]
        _ = 1 / 20 := by field_simp [hDpos.ne']
  -- 2. Chebyshev bound on `Z(c) ≤ m / 2`: `Pr[signedStat c ≤ m / 2] ≤ 1/20`
  let z1 : ℕ × ℕ → ℝ := fun p =>
    if 2 ≤ p.1 + p.2 then (((p.1 : ℝ) - (p.2 : ℝ)) ^ 2 - ((p.1 + p.2 : ℕ) : ℝ)) / ((p.1 + p.2 : ℕ) : ℝ) else 0
  have hVar_tot : HasSum (fun c : Fin b → ℕ × ℕ => poisBucketPMF P Q buck σ t c * (signedStat c - m) ^ 2)
      (∑ j : Fin b, ∑' p : ℕ × ℕ, pBuck j p * (z1 p - μj j) ^ 2) := by
    -- Expand `(signedStat c - m)^2 = ∑ j1, ∑ j2, (z1 (c j1) - μj j1) * (z1 (c j2) - μj j2)`
    have hpair : ∀ j1 j2 : Fin b,
        HasSum (fun c : Fin b → ℕ × ℕ => poisBucketPMF P Q buck σ t c * ((z1 (c j1) - μj j1) * (z1 (c j2) - μj j2)))
          (if j1 = j2 then ∑' p : ℕ × ℕ, pBuck j1 p * (z1 p - μj j1) ^ 2 else 0) := by
      intro j1 j2
      by_cases hjj : j1 = j2
      · subst hjj; rw [if_pos rfl]
        have hm := single_bucket_pois_moments (hlamP_nn j1) (hlamM_nn j1)
        have hsq_s := hm.2.2.2.1
        have hsq_abs : Summable (fun p : ℕ × ℕ => |pBuck j1 p * (z1 p - μj j1) ^ 2|) :=
          hsq_s.congr fun p => (abs_of_nonneg (mul_nonneg (hpBuck_nn j1 p) (sq_nonneg _))).symm
        have h := hasSum_fin_prod_coord pBuck hpBuck_nn hpBuck_has j1 (fun p => (z1 p - μj j1) ^ 2) hsq_s.hasSum hsq_abs
        exact h.congr_fun fun c => by rw [hpmf_eq]; ring
      · rw [if_neg hjj]
        have hm1 := single_bucket_pois_moments (hlamP_nn j1) (hlamM_nn j1)
        have hm2 := single_bucket_pois_moments (hlamP_nn j2) (hlamM_nn j2)
        have h0_1 : HasSum (fun p : ℕ × ℕ => pBuck j1 p * (z1 p - μj j1)) 0 := by
          have := hm1.2.1.sub ((hpBuck_has j1).mul_right (μj j1))
          rw [one_mul, sub_self] at this
          exact this.congr_fun fun p => by ring
        have h0_2 : HasSum (fun p : ℕ × ℕ => pBuck j2 p * (z1 p - μj j2)) 0 := by
          have := hm2.2.1.sub ((hpBuck_has j2).mul_right (μj j2))
          rw [one_mul, sub_self] at this
          exact this.congr_fun fun p => by ring
        have h := hasSum_fin_prod_two_coords pBuck hpBuck_nn hpBuck_has hjj
          (fun p => z1 p - μj j1) (fun p => z1 p - μj j2) h0_1 hm1.2.2.1 h0_2 hm2.2.2.1
        rw [zero_mul] at h; exact h
    have hsum2 := hasSum_sum (s := (Finset.univ : Finset (Fin b))) fun j1 _ =>
      hasSum_sum (s := (Finset.univ : Finset (Fin b))) fun j2 _ => hpair j1 j2
    have hval_eq : (∑ j1 : Fin b, ∑ j2 : Fin b,
        if j1 = j2 then ∑' p : ℕ × ℕ, pBuck j1 p * (z1 p - μj j1) ^ 2 else 0) =
        ∑ j : Fin b, ∑' p : ℕ × ℕ, pBuck j p * (z1 p - μj j) ^ 2 := by
      refine Finset.sum_congr rfl fun j1 _ => by simp
    rw [hval_eq] at hsum2
    refine hsum2.congr_fun fun c => ?_
    have hdiff : signedStat c - m = ∑ j : Fin b, (z1 (c j) - μj j) := by
      rw [← hsum_μ]; unfold signedStat; rw [← Finset.sum_sub_distrib]
    rw [hdiff, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j1 _ => ?_
    rw [Finset.mul_sum]
    exact Finset.mul_sum Finset.univ _ _
  have hVar_le : (∑ j : Fin b, ∑' p : ℕ × ℕ, pBuck j p * (z1 p - μj j) ^ 2) ≤ 6 * m + 2 * D := by
    calc
      _ ≤ ∑ j : Fin b, (6 * μj j + 2 * dj j) :=
        Finset.sum_le_sum fun j _ => (single_bucket_pois_moments (hlamP_nn j) (hlamM_nn j)).2.2.2.2
      _ = 6 * m + 2 * D := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_μ, hsum_d]
  have hcheb : (∑' c : Fin b → ℕ × ℕ, if signedStat c ≤ m / 2 then poisBucketPMF P Q buck σ t c else 0) ≤ 1 / 20 := by
    have hsum_ev : Summable (fun c : Fin b → ℕ × ℕ => if signedStat c ≤ m / 2 then poisBucketPMF P Q buck σ t c else 0) :=
      Summable.of_nonneg_of_le (fun c => by split_ifs <;> [exact hpmf_nn c; exact le_rfl])
        (fun c => by split_ifs <;> [exact le_rfl; exact hpmf_nn c]) hpmf_has.summable
    have hm_pos : 0 < m := by linarith
    calc
      _ ≤ ∑' c : Fin b → ℕ × ℕ, (poisBucketPMF P Q buck σ t c * (signedStat c - m) ^ 2) / (m / 2) ^ 2 := by
        refine hsum_ev.tsum_le_tsum (fun c => ?_) (hVar_tot.summable.div_const ((m / 2) ^ 2))
        split_ifs with hle
        · rw [le_div_iff₀ (by positivity)]
          have hsq : (m / 2) ^ 2 ≤ (signedStat c - m) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_left hsq (hpmf_nn c)
        · exact div_nonneg (mul_nonneg (hpmf_nn c) (sq_nonneg _)) (by positivity)
      _ = (∑ j : Fin b, ∑' p : ℕ × ℕ, pBuck j p * (z1 p - μj j) ^ 2) / (m / 2) ^ 2 := by
        rw [tsum_div_const, hVar_tot.tsum_eq]
      _ ≤ (6 * m + 2 * D) / (m / 2) ^ 2 := div_le_div_of_nonneg_right hVar_le (by positivity)
      _ ≤ 1 / 20 := by
        rw [div_le_iff₀ (by positivity)]
        -- `20 * (6m + 2D) ≤ m^2 / 4` i.e. `480 m + 160 D ≤ m^2`
        -- Since `m ≥ 2e4`, `480 m ≤ 0.024 m^2`, and `160 D ≤ 160 (1 + D) ≤ 160e-6 m^2`!
        nlinarith
  -- 3. Combine: `¬ trialRejects c → 20 * D < Nof c ∨ signedStat c ≤ m / 2`
  have himpl : ∀ c : Fin b → ℕ × ℕ, ¬ trialRejects c → 20 * D < (Nof c : ℝ) ∨ signedStat c ≤ m / 2 := by
    intro c hnot
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨hN_le, hZ_gt⟩
    apply hnot
    unfold trialRejects
    have h1N : 1 + (Nof c : ℝ) ≤ 20 * (1 + D) := by linarith
    have hsq : (100 * Real.sqrt (1 + (Nof c : ℝ))) ^ 2 < (m / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      -- `10000 * (1 + N) ≤ 200000 * (1 + D) < 250000 * (1 + D) ≤ m^2 / 4`!
      nlinarith
    have hlt : 100 * Real.sqrt (1 + (Nof c : ℝ)) < m / 2 := by
      nlinarith [sq_nonneg (100 * Real.sqrt (1 + (Nof c : ℝ)) - m / 2),
        Real.sqrt_nonneg (1 + (Nof c : ℝ))]
    exact lt_trans hlt hZ_gt
  have hsum_acc : Summable (fun c : Fin b → ℕ × ℕ => if ¬ trialRejects c then poisBucketPMF P Q buck σ t c else 0) :=
    Summable.of_nonneg_of_le (fun c => by split_ifs <;> [exact le_rfl; exact hpmf_nn c])
      (fun c => by split_ifs <;> [exact hpmf_nn c; exact le_rfl]) hpmf_has.summable
  have hsum_rej : Summable (fun c : Fin b → ℕ × ℕ => if trialRejects c then poisBucketPMF P Q buck σ t c else 0) :=
    Summable.of_nonneg_of_le (fun c => by split_ifs <;> [exact hpmf_nn c; exact le_rfl])
      (fun c => by split_ifs <;> [exact le_rfl; exact hpmf_nn c]) hpmf_has.summable
  have hsum_1 : Summable (fun c : Fin b → ℕ × ℕ => if 20 * D < (Nof c : ℝ) then poisBucketPMF P Q buck σ t c else 0) :=
    Summable.of_nonneg_of_le (fun c => by split_ifs <;> [exact hpmf_nn c; exact le_rfl])
      (fun c => by split_ifs <;> [exact le_rfl; exact hpmf_nn c]) hpmf_has.summable
  have hsum_2 : Summable (fun c : Fin b → ℕ × ℕ => if signedStat c ≤ m / 2 then poisBucketPMF P Q buck σ t c else 0) :=
    Summable.of_nonneg_of_le (fun c => by split_ifs <;> [exact hpmf_nn c; exact le_rfl])
      (fun c => by split_ifs <;> [exact le_rfl; exact hpmf_nn c]) hpmf_has.summable
  have hacc_le : (∑' c : Fin b → ℕ × ℕ, if ¬ trialRejects c then poisBucketPMF P Q buck σ t c else 0) ≤ 1 / 10 := by
    calc
      _ ≤ ∑' c : Fin b → ℕ × ℕ,
            ((if 20 * D < (Nof c : ℝ) then poisBucketPMF P Q buck σ t c else 0) +
             (if signedStat c ≤ m / 2 then poisBucketPMF P Q buck σ t c else 0)) := by
        refine hsum_acc.tsum_le_tsum (fun c => ?_) (hsum_1.add hsum_2)
        by_cases htr : trialRejects c
        · simp only [htr, not_true_eq_false, ↓reduceIte]
          exact add_nonneg (by split_ifs <;> [exact hpmf_nn c; exact le_rfl])
            (by split_ifs <;> [exact hpmf_nn c; exact le_rfl])
        · simp only [htr, not_false_eq_true, ↓reduceIte]
          rcases himpl c htr with h1 | h2
          · rw [if_pos h1]
            linarith [show 0 ≤ (if signedStat c ≤ m / 2 then poisBucketPMF P Q buck σ t c else 0) by
              split_ifs <;> [exact hpmf_nn c; exact le_rfl]]
          · rw [if_pos h2]
            linarith [show 0 ≤ (if 20 * D < (Nof c : ℝ) then poisBucketPMF P Q buck σ t c else 0) by
              split_ifs <;> [exact hpmf_nn c; exact le_rfl]]
      _ = (∑' c, if 20 * D < (Nof c : ℝ) then poisBucketPMF P Q buck σ t c else 0) +
          (∑' c, if signedStat c ≤ m / 2 then poisBucketPMF P Q buck σ t c else 0) := hsum_1.tsum_add hsum_2
      _ ≤ 1 / 20 + 1 / 20 := add_le_add hmarkov hcheb
      _ = 1 / 10 := by norm_num
  have htot : idealRejectProb P Q buck σ t +
      (∑' c : Fin b → ℕ × ℕ, if ¬ trialRejects c then poisBucketPMF P Q buck σ t c else 0) = 1 := by
    unfold idealRejectProb
    rw [← hsum_rej.tsum_add hsum_acc]
    have heq : (fun c : Fin b → ℕ × ℕ => (if trialRejects c then poisBucketPMF P Q buck σ t c else 0) +
        (if ¬ trialRejects c then poisBucketPMF P Q buck σ t c else 0)) = poisBucketPMF P Q buck σ t := by
      funext c; by_cases h : trialRejects c <;> simp [h]
    rw [heq, hpmf_has.tsum_eq]
  linarith

/-- Averaging over uniform `(π, σ)` in the communication-constrained regime (`1 ≤ b ≤ (k - 1) / 2`):
    for `P, Q` with `tvDist P Q ≥ ε` and `t = 2e5 * (scaleA k ε ℓ + scaleB k ε)`,
    the average idealized single-trial rejection probability is at least `3 / 80`. -/
lemma avg_idealRejectProb_H1_ge_comm {k b : ℕ} {ε ℓ t : ℝ}
    (hk : 3 ≤ k) (hb1 : 1 ≤ b) (hbk : b ≤ (k - 1) / 2)
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ < Real.log (k : ℝ) / Real.log 2)
    (hb_eq : b = 2 ^ (Nat.floor ℓ - 1))
    (ht : t = 2e5 * (scaleA k ε ℓ + scaleB k ε))
    (P Q : Dist k) (hPQ : ε ≤ tvDist P Q) :
    (3 / 80 : ℝ) ≤
      (∑ π : Equiv.Perm (Fin k), ∑ σ : Fin k → Bool,
        idealRejectProb P Q (permBucket hb1 π) σ t) /
      ((Fintype.card (Equiv.Perm (Fin k)) : ℝ) * (Fintype.card (Fin k → Bool) : ℝ)) := by
  classical
  have ht_pos : 0 < t := by
    rw [ht]; unfold scaleA scaleB
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hδ : 0 < 1 - ε := sub_pos.mpr hε1
    positivity
  have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin k)) : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]; positivity
  have hsig_pos : (0 : ℝ) < (Fintype.card (Fin k → Bool) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; positivity
  have hrej_nn : ∀ π σ, 0 ≤ idealRejectProb P Q (permBucket hb1 π) σ t := by
    intro π σ; unfold idealRejectProb
    refine tsum_nonneg fun c => ?_
    split_ifs
    · unfold poisBucketPMF
      refine Finset.prod_nonneg fun j _ => mul_nonneg
        (poisPMF_nonneg (mul_nonneg ht_pos.le (Finset.sum_nonneg fun i _ => by split_ifs <;> [exact P.nonneg i; exact Q.nonneg i])) _)
        (poisPMF_nonneg (mul_nonneg ht_pos.le (Finset.sum_nonneg fun i _ => by split_ifs <;> [exact Q.nonneg i; exact P.nonneg i])) _)
    · exact le_rfl
  -- Good permutations: `offDiagEnergy ≤ 8 * t^2 / b`
  let goodPerm : Finset (Equiv.Perm (Fin k)) :=
    Finset.univ.filter (fun π => offDiagEnergy P Q (permBucket hb1 π) t ≤ 8 * t ^ 2 / (b : ℝ))
  have hgoodPerm_frac : (1 / 2 : ℝ) ≤ (goodPerm.card : ℝ) / (Fintype.card (Equiv.Perm (Fin k)) : ℝ) := by
    have havg := avg_offDiagEnergy_le P Q hb1 (by omega : b ≤ k - 1) ht_pos
    have hbad : ((Finset.univ.filter (fun π : Equiv.Perm (Fin k) =>
        8 * t ^ 2 / (b : ℝ) < offDiagEnergy P Q (permBucket hb1 π) t)).card : ℝ) ≤
        (1 / 2 : ℝ) * (Fintype.card (Equiv.Perm (Fin k)) : ℝ) := by
      have hpos8 : 0 < 8 * t ^ 2 / (b : ℝ) := by positivity
      have hsum_bad : ((Finset.univ.filter (fun π : Equiv.Perm (Fin k) =>
          8 * t ^ 2 / (b : ℝ) < offDiagEnergy P Q (permBucket hb1 π) t)).card : ℝ) * (8 * t ^ 2 / (b : ℝ)) ≤
          ∑ π : Equiv.Perm (Fin k), offDiagEnergy P Q (permBucket hb1 π) t := by
        calc
          _ = ∑ _π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin k) =>
                8 * t ^ 2 / (b : ℝ) < offDiagEnergy P Q (permBucket hb1 π) t), (8 * t ^ 2 / (b : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin k) =>
                8 * t ^ 2 / (b : ℝ) < offDiagEnergy P Q (permBucket hb1 π) t),
                offDiagEnergy P Q (permBucket hb1 π) t :=
            Finset.sum_le_sum fun π hπ => (Finset.mem_filter.mp hπ).2.le
          _ ≤ ∑ π : Equiv.Perm (Fin k), offDiagEnergy P Q (permBucket hb1 π) t := by
            refine Finset.sum_le_univ_sum_of_nonneg fun π => Finset.sum_nonneg fun j _ => ?_
            have hSj : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => permBucket hb1 π i = j), (P i + Q i) :=
              Finset.sum_nonneg fun i _ => add_nonneg (P.nonneg i) (Q.nonneg i)
            exact div_nonneg (mul_nonneg (sq_nonneg t) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun i' _ =>
              mul_nonneg (add_nonneg (P.nonneg i) (Q.nonneg i)) (add_nonneg (P.nonneg i') (Q.nonneg i'))))
              (by linarith [mul_nonneg ht_pos.le hSj])
      have hsum_le : ∑ π : Equiv.Perm (Fin k), offDiagEnergy P Q (permBucket hb1 π) t ≤
          (4 * t ^ 2 / (b : ℝ)) * (Fintype.card (Equiv.Perm (Fin k)) : ℝ) :=
        (div_le_iff₀ hperm_pos).mp havg
      have h48 : (4 * t ^ 2 / (b : ℝ)) * (Fintype.card (Equiv.Perm (Fin k)) : ℝ) =
          ((1 / 2 : ℝ) * (Fintype.card (Equiv.Perm (Fin k)) : ℝ)) * (8 * t ^ 2 / (b : ℝ)) := by ring
      have hmul : ((Finset.univ.filter (fun π : Equiv.Perm (Fin k) =>
          8 * t ^ 2 / (b : ℝ) < offDiagEnergy P Q (permBucket hb1 π) t)).card : ℝ) * (8 * t ^ 2 / (b : ℝ)) ≤
          ((1 / 2 : ℝ) * (Fintype.card (Equiv.Perm (Fin k)) : ℝ)) * (8 * t ^ 2 / (b : ℝ)) := by
        linarith
      exact le_of_mul_le_mul_right hmul hpos8
    have hcompl : goodPerm.card + (Finset.univ.filter (fun π : Equiv.Perm (Fin k) =>
        8 * t ^ 2 / (b : ℝ) < offDiagEnergy P Q (permBucket hb1 π) t)).card =
        Fintype.card (Equiv.Perm (Fin k)) := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_lt.mpr h1 h2)]
      have hun : goodPerm ∪ Finset.univ.filter (fun π : Equiv.Perm (Fin k) =>
          8 * t ^ 2 / (b : ℝ) < offDiagEnergy P Q (permBucket hb1 π) t) = Finset.univ := by
        ext π; simp [goodPerm, le_or_gt]
      rw [hun, Finset.card_univ]
    have hcompl_r : (goodPerm.card : ℝ) + ((Finset.univ.filter (fun π : Equiv.Perm (Fin k) =>
        8 * t ^ 2 / (b : ℝ) < offDiagEnergy P Q (permBucket hb1 π) t)).card : ℝ) =
        (Fintype.card (Equiv.Perm (Fin k)) : ℝ) := by exact_mod_cast hcompl
    rw [le_div_iff₀ hperm_pos]
    linarith
  -- For every `π ∈ goodPerm`, the average over `σ` is `≥ (1/12) * (9/10) = 3/40`
  have hgood_inner : ∀ π ∈ goodPerm,
      (3 / 40 : ℝ) * (Fintype.card (Fin k → Bool) : ℝ) ≤
      ∑ σ : Fin k → Bool, idealRejectProb P Q (permBucket hb1 π) σ t := by
    intro π hπ
    have hoff : offDiagEnergy P Q (permBucket hb1 π) t ≤ 8 * t ^ 2 / (b : ℝ) :=
      (Finset.mem_filter.mp hπ).2
    have hR := signalEnergy_ge P Q hε0.le hPQ ht_pos hb1 π
    have hD := idealMeanN_bounds P Q (permBucket hb1 π) hPQ ht_pos
    have hDsum : idealMeanN P Q (permBucket hb1 π) t ≤
        signalEnergy P Q (permBucket hb1 π) t + 4 * t * (1 - ε) + 8 * t ^ 2 / (b : ℝ) := by
      linarith [hD.2.2, hoff]
    have hb_pow : (2 : ℝ) ^ (ℓ / 2) ≤ 2 * Real.sqrt (b : ℝ) := by
      have hfl1 : 1 ≤ Nat.floor ℓ := Nat.le_floor (by exact_mod_cast hℓ1)
      have hlt_fl : ℓ < ((Nat.floor ℓ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one ℓ
      have h4b : (2 : ℝ) ^ ℓ ≤ 4 * (b : ℝ) := by
        have h1 : (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (((Nat.floor ℓ : ℕ) + 1 : ℕ) : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast; linarith
        rw [Real.rpow_natCast] at h1
        have h2 : ((2 : ℝ) ^ (Nat.floor ℓ + 1)) = 4 * (b : ℝ) := by
          rw [hb_eq]; push_cast
          have heq : Nat.floor ℓ + 1 = (Nat.floor ℓ - 1) + 2 := by omega
          rw [heq, pow_add]; ring
        linarith
      have hsqrt := Real.sqrt_le_sqrt h4b
      have hlhs : Real.sqrt ((2 : ℝ) ^ ℓ) = (2 : ℝ) ^ (ℓ / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
      have hrhs : Real.sqrt (4 * (b : ℝ)) = 2 * Real.sqrt (b : ℝ) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      linarith
    have hsnr := snr_comm hk hb1 (by omega : 2 * b ≤ k - 1) hε0 hε1 hb_pow ht hR hD.1 hD.2.1 hDsum
    let goodSig : Finset (Fin k → Bool) :=
      Finset.univ.filter (fun σ => (1 / 4 : ℝ) * signalEnergy P Q (permBucket hb1 π) t ≤
        idealMeanZ P Q (permBucket hb1 π) σ t)
    have hsig_frac := rademacher_good_frac_ge P Q (permBucket hb1 π) ht_pos
    have hsig_card : (1 / 12 : ℝ) * (Fintype.card (Fin k → Bool) : ℝ) ≤ (goodSig.card : ℝ) :=
      (le_div_iff₀ hsig_pos).mp hsig_frac
    calc
      (3 / 40 : ℝ) * (Fintype.card (Fin k → Bool) : ℝ)
        = (9 / 10 : ℝ) * ((1 / 12 : ℝ) * (Fintype.card (Fin k → Bool) : ℝ)) := by ring
      _ ≤ (9 / 10 : ℝ) * (goodSig.card : ℝ) := by nlinarith
      _ = ∑ _σ ∈ goodSig, (9 / 10 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ σ ∈ goodSig, idealRejectProb P Q (permBucket hb1 π) σ t := by
          refine Finset.sum_le_sum fun σ hσ => ?_
          have hm_ge : (1 / 4 : ℝ) * signalEnergy P Q (permBucket hb1 π) t ≤
              idealMeanZ P Q (permBucket hb1 π) σ t := (Finset.mem_filter.mp hσ).2
          have hm : 2e4 ≤ idealMeanZ P Q (permBucket hb1 π) σ t := by linarith [hsnr.1]
          have hsnr' : 1e6 * (1 + idealMeanN P Q (permBucket hb1 π) t) ≤
              (idealMeanZ P Q (permBucket hb1 π) σ t) ^ 2 := by
            have hR_nn : 0 ≤ signalEnergy P Q (permBucket hb1 π) t := by linarith [hsnr.1]
            have hsq : ((1 / 4 : ℝ) * signalEnergy P Q (permBucket hb1 π) t) ^ 2 ≤
                (idealMeanZ P Q (permBucket hb1 π) σ t) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hm_ge 2
            nlinarith [hsnr.2]
          exact idealRejectProb_H1_good_ge P Q (permBucket hb1 π) σ ht_pos hm hsnr'
      _ ≤ ∑ σ : Fin k → Bool, idealRejectProb P Q (permBucket hb1 π) σ t :=
          Finset.sum_le_univ_sum_of_nonneg fun σ => hrej_nn π σ
  rw [le_div_iff₀ (mul_pos hperm_pos hsig_pos)]
  calc
    (3 / 80 : ℝ) * ((Fintype.card (Equiv.Perm (Fin k)) : ℝ) * (Fintype.card (Fin k → Bool) : ℝ))
      = ((1 / 2 : ℝ) * (Fintype.card (Equiv.Perm (Fin k)) : ℝ)) *
          ((3 / 40 : ℝ) * (Fintype.card (Fin k → Bool) : ℝ)) := by ring
    _ ≤ (goodPerm.card : ℝ) * ((3 / 40 : ℝ) * (Fintype.card (Fin k → Bool) : ℝ)) := by
        apply mul_le_mul_of_nonneg_right ((le_div_iff₀ hperm_pos).mp hgoodPerm_frac) (by positivity)
    _ = ∑ _π ∈ goodPerm, ((3 / 40 : ℝ) * (Fintype.card (Fin k → Bool) : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ π ∈ goodPerm, ∑ σ : Fin k → Bool, idealRejectProb P Q (permBucket hb1 π) σ t :=
        Finset.sum_le_sum fun π hπ => hgood_inner π hπ
    _ ≤ ∑ π : Equiv.Perm (Fin k), ∑ σ : Fin k → Bool, idealRejectProb P Q (permBucket hb1 π) σ t :=
        Finset.sum_le_univ_sum_of_nonneg fun π => Finset.sum_nonneg fun σ _ => hrej_nn π σ

/-- Averaging over uniform `(π, σ)` in the centralized regime (`b = k`, `k ≥ 2`):
    for `P, Q` with `tvDist P Q ≥ ε` and `t = 2e5 * (√k / ε² + scaleB k ε)`,
    the average idealized single-trial rejection probability is at least `3 / 40` (hence `≥ 3 / 80`). -/
lemma avg_idealRejectProb_H1_ge_central {k : ℕ} {ε t : ℝ}
    (hk : 2 ≤ k) (hε0 : 0 < ε) (hε1 : ε < 1)
    (ht : t = 2e5 * (Real.sqrt (k : ℝ) / ε ^ 2 + scaleB k ε))
    (P Q : Dist k) (hPQ : ε ≤ tvDist P Q) :
    (3 / 80 : ℝ) ≤
      (∑ π : Equiv.Perm (Fin k), ∑ σ : Fin k → Bool,
        idealRejectProb P Q (permBucket (by omega : 1 ≤ k) π) σ t) /
      ((Fintype.card (Equiv.Perm (Fin k)) : ℝ) * (Fintype.card (Fin k → Bool) : ℝ)) := by
  classical
  have hk1 : 1 ≤ k := by omega
  have ht_pos : 0 < t := by
    rw [ht]; unfold scaleB
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hδ : 0 < 1 - ε := sub_pos.mpr hε1
    positivity
  have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin k)) : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]; positivity
  have hsig_pos : (0 : ℝ) < (Fintype.card (Fin k → Bool) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; positivity
  have hrej_nn : ∀ π σ, 0 ≤ idealRejectProb P Q (permBucket hk1 π) σ t := by
    intro π σ; unfold idealRejectProb
    refine tsum_nonneg fun c => ?_
    split_ifs
    · unfold poisBucketPMF
      refine Finset.prod_nonneg fun j _ => mul_nonneg
        (poisPMF_nonneg (mul_nonneg ht_pos.le (Finset.sum_nonneg fun i _ => by split_ifs <;> [exact P.nonneg i; exact Q.nonneg i])) _)
        (poisPMF_nonneg (mul_nonneg ht_pos.le (Finset.sum_nonneg fun i _ => by split_ifs <;> [exact Q.nonneg i; exact P.nonneg i])) _)
    · exact le_rfl
  have hgood_inner : ∀ π : Equiv.Perm (Fin k),
      (3 / 40 : ℝ) * (Fintype.card (Fin k → Bool) : ℝ) ≤
      ∑ σ : Fin k → Bool, idealRejectProb P Q (permBucket hk1 π) σ t := by
    intro π
    have hR0 := signalEnergy_ge P Q hε0.le hPQ ht_pos hk1 π
    have hceil : ceilDiv k k = 1 := by unfold ceilDiv; exact Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hceil, Nat.cast_one, mul_one] at hR0
    have hD := idealMeanN_bounds P Q (permBucket hk1 π) hPQ ht_pos
    have hoff0 := offDiagEnergy_eq_zero_of_eq P Q hk1 π t
    have hDsum : idealMeanN P Q (permBucket hk1 π) t ≤
        signalEnergy P Q (permBucket hk1 π) t + 4 * t * (1 - ε) := by
      linarith [hD.2.2, hoff0]
    have hsnr := snr_central hk hε0 hε1 ht hR0 hD.1 hD.2.1 hDsum
    let goodSig : Finset (Fin k → Bool) :=
      Finset.univ.filter (fun σ => (1 / 4 : ℝ) * signalEnergy P Q (permBucket hk1 π) t ≤
        idealMeanZ P Q (permBucket hk1 π) σ t)
    have hsig_frac := rademacher_good_frac_ge P Q (permBucket hk1 π) ht_pos
    have hsig_card : (1 / 12 : ℝ) * (Fintype.card (Fin k → Bool) : ℝ) ≤ (goodSig.card : ℝ) :=
      (le_div_iff₀ hsig_pos).mp hsig_frac
    calc
      (3 / 40 : ℝ) * (Fintype.card (Fin k → Bool) : ℝ)
        = (9 / 10 : ℝ) * ((1 / 12 : ℝ) * (Fintype.card (Fin k → Bool) : ℝ)) := by ring
      _ ≤ (9 / 10 : ℝ) * (goodSig.card : ℝ) := by nlinarith
      _ = ∑ _σ ∈ goodSig, (9 / 10 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ σ ∈ goodSig, idealRejectProb P Q (permBucket hk1 π) σ t := by
          refine Finset.sum_le_sum fun σ hσ => ?_
          have hm_ge : (1 / 4 : ℝ) * signalEnergy P Q (permBucket hk1 π) t ≤
              idealMeanZ P Q (permBucket hk1 π) σ t := (Finset.mem_filter.mp hσ).2
          have hm : 2e4 ≤ idealMeanZ P Q (permBucket hk1 π) σ t := by linarith [hsnr.1]
          have hsnr' : 1e6 * (1 + idealMeanN P Q (permBucket hk1 π) t) ≤
              (idealMeanZ P Q (permBucket hk1 π) σ t) ^ 2 := by
            have hR_nn : 0 ≤ signalEnergy P Q (permBucket hk1 π) t := by linarith [hsnr.1]
            have hsq : ((1 / 4 : ℝ) * signalEnergy P Q (permBucket hk1 π) t) ^ 2 ≤
                (idealMeanZ P Q (permBucket hk1 π) σ t) ^ 2 :=
              pow_le_pow_left₀ (by positivity) hm_ge 2
            nlinarith [hsnr.2]
          exact idealRejectProb_H1_good_ge P Q (permBucket hk1 π) σ ht_pos hm hsnr'
      _ ≤ ∑ σ : Fin k → Bool, idealRejectProb P Q (permBucket hk1 π) σ t :=
          Finset.sum_le_univ_sum_of_nonneg fun σ => hrej_nn π σ
  rw [le_div_iff₀ (mul_pos hperm_pos hsig_pos)]
  calc
    (3 / 80 : ℝ) * ((Fintype.card (Equiv.Perm (Fin k)) : ℝ) * (Fintype.card (Fin k → Bool) : ℝ))
      ≤ (Fintype.card (Equiv.Perm (Fin k)) : ℝ) * ((3 / 40 : ℝ) * (Fintype.card (Fin k → Bool) : ℝ)) := by
        nlinarith [mul_pos hperm_pos hsig_pos]
    _ = ∑ _π : Equiv.Perm (Fin k), ((3 / 40 : ℝ) * (Fintype.card (Fin k → Bool) : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ π : Equiv.Perm (Fin k), ∑ σ : Fin k → Bool, idealRejectProb P Q (permBucket hk1 π) σ t :=
        Finset.sum_le_sum fun π _ => hgood_inner π

/-! ### Truncated Poissonization, 100-trial NI protocol, and Theorem 2 -/

/-- Upper tail of `Poi(t)` beyond `2 * t` is at most `1 / t` by Chebyshev's inequality. -/
lemma pois_upper_tail_chebyshev {t : ℝ} (ht : 0 < t) {m : ℕ} (hm : 2 * t ≤ (m : ℝ)) :
    (∑' r : ℕ, if m < r then poisPMF t r else 0) ≤ 1 / t := by
  have hsum_tail : Summable (fun r : ℕ => if m < r then poisPMF t r else 0) :=
    Summable.of_nonneg_of_le
      (fun r => by split_ifs <;> [exact poisPMF_nonneg ht.le r; exact le_rfl])
      (fun r => by split_ifs <;> [exact le_rfl; exact poisPMF_nonneg ht.le r])
      (summable_poisPMF t)
  have hvar_has : HasSum (fun r : ℕ => poisPMF t r * ((r : ℝ) - t) ^ 2) t := by
    have h0 := (hasSum_poisPMF t).mul_right (t ^ 2)
    have h1 := (hasSum_poisPMF_mul_nat t).mul_left (-(2 * t))
    have h2 := hasSum_poisPMF_mul_sq t
    have hsum := (h2.add h1).add h0
    have hval : (t ^ 2 + t) + -(2 * t) * t + 1 * t ^ 2 = t := by ring
    rw [hval] at hsum
    refine hsum.congr_fun fun r => by ring
  calc
    (∑' r : ℕ, if m < r then poisPMF t r else 0)
      ≤ ∑' r : ℕ, (poisPMF t r * ((r : ℝ) - t) ^ 2) / t ^ 2 := by
        refine hsum_tail.tsum_le_tsum (fun r => ?_) (hvar_has.summable.div_const (t ^ 2))
        split_ifs with hlt
        · rw [le_div_iff₀ (sq_pos_of_pos ht)]
          have hr : (m : ℝ) < (r : ℝ) := by exact_mod_cast hlt
          have hsq : t ^ 2 ≤ ((r : ℝ) - t) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_left hsq (poisPMF_nonneg ht.le r)
        · exact div_nonneg (mul_nonneg (poisPMF_nonneg ht.le r) (sq_nonneg _)) (sq_nonneg t)
    _ = t / t ^ 2 := by rw [tsum_div_const, hvar_has.tsum_eq]
    _ = 1 / t := by field_simp [ht.ne']

/-- Multinomial count of `Fin s → Y` with histogram `h : Y → ℕ` (summing to `s`):
    `∑ x : Fin m → Fin k, (if hist(f ∘ x|_s) = h then prodProb P x else 0) = s! * ∏ y, p_y^(h y) / (h y)!`. -/
private lemma sum_prodProb_eq_multinomial {k m s : ℕ} (hs : s ≤ m) {Y : Type} [Fintype Y] [DecidableEq Y]
    (P : Dist k) (f : Fin k → Y) (h : Y → ℕ) :
    let p : Y → ℝ := fun y => ∑ i ∈ Finset.univ.filter (fun i : Fin k => f i = y), P i
    (∑ x : Fin m → Fin k,
      if (fun y : Y => (Finset.univ.filter (fun a : Fin s => f (x ⟨a.1, lt_of_lt_of_le a.2 hs⟩) = y)).card) = h
      then prodProb P x else 0) =
    if ∑ y : Y, h y = s then (s.factorial : ℝ) * ∏ y : Y, p y ^ (h y) / ((h y).factorial : ℝ) else 0 := by
  classical
  intro p
  -- First marginalize out the unused coordinates `s ≤ a < m`
  have hmarg : (∑ x : Fin m → Fin k,
      if (fun y : Y => (Finset.univ.filter (fun a : Fin s => f (x ⟨a.1, lt_of_lt_of_le a.2 hs⟩) = y)).card) = h
      then prodProb P x else 0) =
      ∑ x : Fin s → Fin k,
        if (fun y : Y => (Finset.univ.filter (fun a : Fin s => f (x a) = y)).card) = h
        then prodProb P x else 0 := by
    let e : (Fin m → Fin k) ≃ (Fin s → Fin k) × ({ a : Fin m // s ≤ a.1 } → Fin k) :=
      { toFun := fun x => (fun a => x ⟨a.1, lt_of_lt_of_le a.2 hs⟩, fun a => x a.1)
        invFun := fun q a => if ha : a.1 < s then q.1 ⟨a.1, ha⟩ else q.2 ⟨a, Nat.le_of_not_lt ha⟩
        left_inv := fun x => by funext a; dsimp only; split_ifs <;> rfl
        right_inv := fun q => by
          rcases q with ⟨x1, x2⟩; ext a
          · simp [a.2]
          · simp [Nat.not_lt_of_le a.2] }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x1 _ => ?_
    have hcond : ∀ x2 : { a : Fin m // s ≤ a.1 } → Fin k,
        (fun y : Y => (Finset.univ.filter (fun a : Fin s => f (e.symm (x1, x2) ⟨a.1, lt_of_lt_of_le a.2 hs⟩) = y)).card) =
        (fun y : Y => (Finset.univ.filter (fun a : Fin s => f (x1 a) = y)).card) := by
      intro x2; funext y; congr 1; ext a; simp [e, a.2]
    have hprod : ∀ x2 : { a : Fin m // s ≤ a.1 } → Fin k,
        prodProb P (e.symm (x1, x2)) = prodProb P x1 * ∏ a : { a : Fin m // s ≤ a.1 }, P (x2 a) := by
      intro x2; unfold prodProb
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin m)) (fun a => a.1 < s)]
      congr 1
      · refine Finset.prod_bij (fun a ha => ⟨a.1, (Finset.mem_filter.mp ha).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a1 _ a2 _ heq; exact Fin.ext (by simpa [Fin.ext_iff] using heq)
        · intro a _; exact ⟨⟨a.1, lt_of_lt_of_le a.2 hs⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, rfl⟩
        · intro a ha; simp [e, (Finset.mem_filter.mp ha).2]
      · refine Finset.prod_bij (fun a ha => ⟨a, Nat.le_of_not_lt (Finset.mem_filter.mp ha).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a1 _ a2 _ heq; exact congrArg Subtype.val heq
        · intro a _; exact ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.not_lt_of_le a.2⟩, rfl⟩
        · intro a ha; simp [e, (Finset.mem_filter.mp ha).2]
    simp_rw [hcond, hprod]
    by_cases heq : (fun y : Y => (Finset.univ.filter (fun a : Fin s => f (x1 a) = y)).card) = h
    · simp only [heq, ↓reduceIte, ← Finset.mul_sum]
      have h1 : ∑ x2 : { a : Fin m // s ≤ a.1 } → Fin k, ∏ a : { a : Fin m // s ≤ a.1 }, P (x2 a) = 1 := by
        rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ => P.sum_eq_one
      rw [h1, mul_one]
    · simp [heq]
  rw [hmarg]
  -- Now prove the `Fin s → Fin k` multinomial identity by induction on `s` (generalizing `h`)
  clear hmarg hs m
  induction s generalizing h with
  | zero =>
    have h0 : (fun y : Y => (Finset.univ.filter (fun a : Fin 0 => f (Fin.elim0 a) = y)).card) = fun _ => 0 := by
      funext y; simp
    rw [Fintype.sum_unique]
    have hfun : (fun y : Y => (Finset.univ.filter (fun a : Fin 0 => f ((default : Fin 0 → Fin k) a) = y)).card) =
        fun _ => 0 := by funext y; simp
    rw [hfun]
    by_cases hh0 : ∑ y : Y, h y = 0
    · rw [if_pos hh0]
      have hall0 : h = fun _ => 0 := by
        funext y; exact (Finset.sum_eq_zero_iff.mp hh0) y (Finset.mem_univ y)
      subst hall0; simp [prodProb]
    · rw [if_neg hh0]
      have hne : (fun _ : Y => 0) ≠ h := by
        intro heq; apply hh0; rw [← heq]; simp
      rw [if_neg hne]
  | succ s ih =>
    -- Split `x : Fin (s + 1) → Fin k` into `(x_init : Fin s → Fin k, x_last : Fin k)`
    let eS : (Fin (s + 1) → Fin k) ≃ (Fin s → Fin k) × Fin k :=
      { toFun := fun x => (fun a => x a.castSucc, x (Fin.last s))
        invFun := fun q a => if ha : a.1 < s then q.1 ⟨a.1, ha⟩ else q.2
        left_inv := fun x => by
          funext a; dsimp only; split_ifs with ha
          · rfl
          · have : a = Fin.last s := Fin.ext (by simp [Fin.last]; omega); rw [this]
        right_inv := fun q => by rcases q with ⟨x1, x2⟩; ext a; simp [a.2]; simp [Fin.last] }
    rw [← Equiv.sum_comp eS.symm, Fintype.sum_prod_type]
    by_cases hsum_eq : ∑ y : Y, h y = s + 1
    · rw [if_pos hsum_eq]
      -- For each `y0 : Y` with `h y0 ≥ 1`, let `h' y0 = Function.update h y0 (h y0 - 1)`.
      -- Sum over `x_last` grouped by `y0 = f x_last`!
      rw [Finset.sum_comm]
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _)]
      have hterm : ∀ y0 : Y,
          (∑ x2 ∈ Finset.univ.filter (fun i : Fin k => f i = y0),
            ∑ x1 : Fin s → Fin k,
              if (fun y : Y => (Finset.univ.filter (fun a : Fin (s + 1) => f (eS.symm (x1, x2) a) = y)).card) = h
              then prodProb P (eS.symm (x1, x2)) else 0) =
          p y0 * (if 1 ≤ h y0 then
            (s.factorial : ℝ) * ∏ y : Y, p y ^ (Function.update h y0 (h y0 - 1) y) /
              ((Function.update h y0 (h y0 - 1) y).factorial : ℝ) else 0) := by
        intro y0
        have hinner : ∀ x2 ∈ Finset.univ.filter (fun i : Fin k => f i = y0),
            (∑ x1 : Fin s → Fin k,
              if (fun y : Y => (Finset.univ.filter (fun a : Fin (s + 1) => f (eS.symm (x1, x2) a) = y)).card) = h
              then prodProb P (eS.symm (x1, x2)) else 0) =
            P x2 * (if 1 ≤ h y0 then
              (s.factorial : ℝ) * ∏ y : Y, p y ^ (Function.update h y0 (h y0 - 1) y) /
                ((Function.update h y0 (h y0 - 1) y).factorial : ℝ) else 0) := by
          intro x2 hx2
          have hfx2 : f x2 = y0 := (Finset.mem_filter.mp hx2).2
          have hprod : ∀ x1 : Fin s → Fin k, prodProb P (eS.symm (x1, x2)) = P x2 * prodProb P x1 := by
            intro x1; unfold prodProb
            rw [Fin.prod_univ_castSucc, mul_comm]
            congr 1
            · simp [eS, Fin.last]
            · refine Finset.prod_congr rfl fun a _ => by simp [eS, a.2]
          have hhist_eq : ∀ x1 : Fin s → Fin k, ∀ y : Y,
              (Finset.univ.filter (fun a : Fin (s + 1) => f (eS.symm (x1, x2) a) = y)).card =
              (Finset.univ.filter (fun a : Fin s => f (x1 a) = y)).card + (if y = y0 then 1 else 0) := by
            intro x1 y
            have hsplit : Finset.univ.filter (fun a : Fin (s + 1) => f (eS.symm (x1, x2) a) = y) =
                (Finset.univ.filter (fun a : Fin s => f (x1 a) = y)).image Fin.castSucc ∪
                (if y = y0 then {Fin.last s} else ∅) := by
              ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
              by_cases ha : a = Fin.last s
              · subst ha
                simp only [eS, Equiv.coe_fn_symm_mk, Fin.val_last, lt_irrefl, ↓reduceDIte, hfx2]
                constructor
                · intro heq; right; rw [heq.symm, if_pos rfl]; exact Finset.mem_singleton_self _
                · rintro (⟨b, _, hb⟩ | hr)
                  · exact absurd hb (Fin.castSucc_ne_last b)
                  · split_ifs at hr with hy
                    · exact hy.symm
                    · simp at hr
              · have hlt : a.1 < s := by have := a.2; have : a.1 ≠ s := fun h' => ha (Fin.ext h'); omega
                simp only [eS, Equiv.coe_fn_symm_mk, hlt, ↓reduceDIte]
                constructor
                · intro heq; left; exact ⟨⟨a.1, hlt⟩, heq, Fin.ext rfl⟩
                · rintro (⟨b, hb, rfl⟩ | hr)
                  · exact hb
                  · split_ifs at hr with hy
                    · exact absurd (Finset.mem_singleton.mp hr) ha
                    · simp at hr
            rw [hsplit, Finset.card_union_of_disjoint]
            · rw [Finset.card_image_of_injective _ (Fin.castSucc_injective s)]
              split_ifs <;> simp
            · rw [Finset.disjoint_left]
              intro a ha1 ha2
              rcases Finset.mem_image.mp ha1 with ⟨b, _, rfl⟩
              split_ifs at ha2
              · exact Fin.castSucc_ne_last b (Finset.mem_singleton.mp ha2)
              · simp at ha2
          by_cases h1 : 1 ≤ h y0
          · rw [if_pos h1]
            have hiff : ∀ x1 : Fin s → Fin k,
                ((fun y : Y => (Finset.univ.filter (fun a : Fin (s + 1) => f (eS.symm (x1, x2) a) = y)).card) = h) ↔
                ((fun y : Y => (Finset.univ.filter (fun a : Fin s => f (x1 a) = y)).card) =
                  Function.update h y0 (h y0 - 1)) := by
              intro x1; simp only [funext_iff, hhist_eq x1]
              constructor
              · intro hall y
                have hy := hall y
                by_cases hy0 : y = y0
                · subst hy0; simp at hy ⊢; omega
                · simp [hy0] at hy ⊢; exact hy
              · intro hall y
                have hy := hall y
                by_cases hy0 : y = y0
                · subst hy0; simp at hy ⊢; omega
                · simp [hy0] at hy ⊢; exact hy
            have hrew : (∑ x1 : Fin s → Fin k,
                if (fun y : Y => (Finset.univ.filter (fun a : Fin (s + 1) => f (eS.symm (x1, x2) a) = y)).card) = h
                then prodProb P (eS.symm (x1, x2)) else 0) =
                P x2 * ∑ x1 : Fin s → Fin k,
                  if (fun y : Y => (Finset.univ.filter (fun a : Fin s => f (x1 a) = y)).card) =
                    Function.update h y0 (h y0 - 1)
                  then prodProb P x1 else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun x1 _ => ?_
              rw [hprod x1]
              by_cases hc : (fun y : Y => (Finset.univ.filter (fun a : Fin s => f (x1 a) = y)).card) =
                  Function.update h y0 (h y0 - 1)
              · rw [if_pos ((hiff x1).mpr hc), if_pos hc]
              · rw [if_neg (fun h' => hc ((hiff x1).mp h')), if_neg hc, mul_zero]
            rw [hrew, ih (Function.update h y0 (h y0 - 1))]
            have hsum_upd : ∑ y : Y, Function.update h y0 (h y0 - 1) y = s := by
              have hsub := Finset.sum_update_of_mem (Finset.mem_univ y0) h (h y0 - 1)
              rw [Finset.sdiff_singleton_eq_erase] at hsub
              have hadd := Finset.add_sum_erase Finset.univ h (Finset.mem_univ y0)
              omega
            rw [if_pos hsum_upd]
          · rw [if_neg h1, mul_zero]
            refine Finset.sum_eq_zero fun x1 _ => ?_
            have hne : (fun y : Y => (Finset.univ.filter (fun a : Fin (s + 1) => f (eS.symm (x1, x2) a) = y)).card) ≠ h := by
              intro heq
              have hy0 := congrFun heq y0
              rw [hhist_eq x1 y0, if_pos rfl] at hy0
              omega
            rw [if_neg hne]
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
      rw [Finset.sum_congr rfl (fun y0 _ => hterm y0)]
      -- Now simplify `∑ y0, p y0 * (if 1 ≤ h y0 then s! * ∏ ... else 0) = (s + 1)! * ∏ p_y^(h y) / (h y)!`!
      have hterm_eq : ∀ y0 : Y,
          p y0 * (if 1 ≤ h y0 then
            (s.factorial : ℝ) * ∏ y : Y, p y ^ (Function.update h y0 (h y0 - 1) y) /
              ((Function.update h y0 (h y0 - 1) y).factorial : ℝ) else 0) =
          (h y0 : ℝ) * ((s.factorial : ℝ) * ∏ y : Y, p y ^ (h y) / ((h y).factorial : ℝ)) := by
        intro y0
        by_cases h1 : 1 ≤ h y0
        · rw [if_pos h1]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ y0)]
          have hprod_eq : ∏ y ∈ Finset.univ.erase y0,
              p y ^ (Function.update h y0 (h y0 - 1) y) / ((Function.update h y0 (h y0 - 1) y).factorial : ℝ) =
              ∏ y ∈ Finset.univ.erase y0, p y ^ (h y) / ((h y).factorial : ℝ) :=
            Finset.prod_congr rfl fun y hy => by simp [(Finset.mem_erase.mp hy).1]
          rw [hprod_eq, Function.update_self]
          have hpow : p y0 * p y0 ^ (h y0 - 1) = p y0 ^ (h y0) := by
            rw [← pow_succ', Nat.sub_add_cancel h1]
          have hfac : ((h y0).factorial : ℝ) = (h y0 : ℝ) * (((h y0 - 1).factorial : ℝ)) := by
            have := Nat.mul_factorial_pred (by omega : h y0 ≠ 0)
            have hcast := congrArg (fun n : ℕ => (n : ℝ)) this
            push_cast at hcast; exact hcast.symm
          have hfac_ne : (((h y0 - 1).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          have hhy0_ne : (h y0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ y0)]
          rw [hfac]
          calc
            p y0 * ((s.factorial : ℝ) * (p y0 ^ (h y0 - 1) / ((h y0 - 1).factorial : ℝ) *
                ∏ y ∈ Finset.univ.erase y0, p y ^ (h y) / ((h y).factorial : ℝ)))
              = (s.factorial : ℝ) * ((p y0 * p y0 ^ (h y0 - 1)) / ((h y0 - 1).factorial : ℝ) *
                ∏ y ∈ Finset.univ.erase y0, p y ^ (h y) / ((h y).factorial : ℝ)) := by ring
            _ = (s.factorial : ℝ) * (p y0 ^ (h y0) / ((h y0 - 1).factorial : ℝ) *
                ∏ y ∈ Finset.univ.erase y0, p y ^ (h y) / ((h y).factorial : ℝ)) := by rw [hpow]
            _ = (h y0 : ℝ) * ((s.factorial : ℝ) * (p y0 ^ (h y0) / ((h y0 : ℝ) * ((h y0 - 1).factorial : ℝ)) *
                ∏ y ∈ Finset.univ.erase y0, p y ^ (h y) / ((h y).factorial : ℝ))) := by
                field_simp [hfac_ne, hhy0_ne]
        · have h0 : h y0 = 0 := by omega
          simp [h1, h0]
      rw [Finset.sum_congr rfl (fun y0 _ => hterm_eq y0), ← Finset.sum_mul]
      have hsum_cast : ∑ y0 : Y, (h y0 : ℝ) = ((s + 1 : ℕ) : ℝ) := by
        rw [← Nat.cast_sum, hsum_eq]
      rw [hsum_cast, ← mul_assoc]
      congr 1
      rw [Nat.factorial_succ]; push_cast; ring
    · rw [if_neg hsum_eq]
      refine Finset.sum_eq_zero fun x1 _ => Finset.sum_eq_zero fun x2 _ => ?_
      have hne : (fun y : Y => (Finset.univ.filter (fun a : Fin (s + 1) => f (eS.symm (x1, x2) a) = y)).card) ≠ h := by
        intro heq
        apply hsum_eq
        rw [← heq]
        have htot := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin (s + 1))))
          (t := (Finset.univ : Finset Y)) (f := fun a => f (eS.symm (x1, x2) a)) (fun _ _ => Finset.mem_univ _)
        rw [Finset.card_univ, Fintype.card_fin] at htot
        exact htot.symm
      rw [if_neg hne]

/-- Exact Poissonization coupling for a single truncated trial with `m` samples from `P` and `m` from `Q`:
    `idealRejectProb - 2 / t ≤ singleTrialRejectProb ≤ idealRejectProb`. -/
private noncomputable def truncPoisWeight (t : ℝ) (m : ℕ) (r : Fin (m + 2)) : ℝ :=
  if r.1 ≤ m then poisPMF t r.1 else 1 - ∑ s ∈ Finset.range (m + 1), poisPMF t s

private lemma truncPoisWeight_nonneg {t : ℝ} (ht : 0 ≤ t) (m : ℕ) (r : Fin (m + 2)) :
    0 ≤ truncPoisWeight t m r := by
  unfold truncPoisWeight
  split_ifs with hle
  · exact poisPMF_nonneg ht r.1
  · have hle1 : ∑ s ∈ Finset.range (m + 1), poisPMF t s ≤ 1 := by
      rw [← (hasSum_poisPMF t).tsum_eq]
      exact (hasSum_poisPMF t).summable.sum_le_tsum (Finset.range (m + 1)) (fun s _ => poisPMF_nonneg ht s)
    linarith

private lemma sum_truncPoisWeight (t : ℝ) (m : ℕ) :
    ∑ r : Fin (m + 2), truncPoisWeight t m r = 1 := by
  rw [Fin.sum_univ_castSucc]
  unfold truncPoisWeight
  have h1 : ∑ r : Fin (m + 1), (if (r.castSucc : Fin (m + 2)).1 ≤ m then poisPMF t (r.castSucc : Fin (m + 2)).1
      else 1 - ∑ s ∈ Finset.range (m + 1), poisPMF t s) = ∑ s ∈ Finset.range (m + 1), poisPMF t s := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hlt : (r.castSucc : Fin (m + 2)).1 ≤ m := Nat.le_of_lt_succ r.2
    rw [if_pos hlt]; rfl
  have h2 : ¬ (Fin.last (m + 1) : Fin (m + 2)).1 ≤ m := by simp [Fin.last]
  rw [h1, if_neg h2]; ring

open scoped Classical in
/-- Deterministic single-trial NI protocol for fixed `(buck, σ, nP, nQ)` with `m` samples per side. -/
private noncomputable def detSignedTrial {k b m : ℕ} (buck : Fin k → Fin b) (σ : Fin k → Bool)
    (nP nQ : Fin (m + 2)) : DetNIProtocol k m (Fin b × Bool) where
  encP _ x := (buck x, σ x)
  encQ _ y := (buck y, !(σ y))
  decide mP mQ :=
    if hP : nP.1 ≤ m then
      if hQ : nQ.1 ≤ m then
        let c : Fin b → ℕ × ℕ := fun j =>
          ((Finset.univ.filter (fun a : Fin nP.1 => mP ⟨a.1, lt_of_lt_of_le a.2 hP⟩ = (j, true))).card +
           (Finset.univ.filter (fun a : Fin nQ.1 => mQ ⟨a.1, lt_of_lt_of_le a.2 hQ⟩ = (j, true))).card,
           (Finset.univ.filter (fun a : Fin nP.1 => mP ⟨a.1, lt_of_lt_of_le a.2 hP⟩ = (j, false))).card +
           (Finset.univ.filter (fun a : Fin nQ.1 => mQ ⟨a.1, lt_of_lt_of_le a.2 hQ⟩ = (j, false))).card)
        !(decide (trialRejects c))
      else true
    else true

set_option maxHeartbeats 1000000 in
/-- Single-trial rejection probability (averaged over `(nP, nQ) ~ truncPoisWeight t m`) satisfies
    `idealRejectProb - 2 / t ≤ rej ≤ idealRejectProb` whenever `2 * t ≤ m`. -/
private lemma singleTrial_rejectProb_bounds {k b m : ℕ} (P Q : Dist k) (buck : Fin k → Fin b)
    (σ : Fin k → Bool) {t : ℝ} (ht : 0 < t) (hm : 2 * t ≤ (m : ℝ)) :
    let rej := ∑ nP : Fin (m + 2), ∑ nQ : Fin (m + 2),
      truncPoisWeight t m nP * truncPoisWeight t m nQ *
        (1 - (detSignedTrial buck σ nP nQ).acceptProb P Q)
    idealRejectProb P Q buck σ t - 2 / t ≤ rej ∧ rej ≤ idealRejectProb P Q buck σ t := by
  classical
  intro rej
  let fP : Fin k → Fin b × Bool := fun i => (buck i, σ i)
  let fQ : Fin k → Fin b × Bool := fun i => (buck i, !(σ i))
  let pY : Fin b × Bool → ℝ := fun y => ∑ i ∈ Finset.univ.filter (fun i : Fin k => fP i = y), P i
  let qY : Fin b × Bool → ℝ := fun y => ∑ i ∈ Finset.univ.filter (fun i : Fin k => fQ i = y), Q i
  have hpY_nn : ∀ y, 0 ≤ pY y := fun y => Finset.sum_nonneg fun i _ => P.nonneg i
  have hqY_nn : ∀ y, 0 ≤ qY y := fun y => Finset.sum_nonneg fun i _ => Q.nonneg i
  have hpY_sum : ∑ y : Fin b × Bool, pY y = 1 := by
    simp only [pY]; rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]; exact P.sum_eq_one
  have hqY_sum : ∑ y : Fin b × Bool, qY y = 1 := by
    simp only [qY]; rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]; exact Q.sum_eq_one
  -- Helper: `combine hP hQ : Fin b → ℕ × ℕ`
  let combine : (Fin b × Bool → ℕ) → (Fin b × Bool → ℕ) → (Fin b → ℕ × ℕ) :=
    fun hP hQ j => (hP (j, true) + hQ (j, true), hP (j, false) + hQ (j, false))
  -- Product Poisson PMF on `(hP, hQ) : (Fin b × Bool → ℕ) × (Fin b × Bool → ℕ)`
  let poisPQ : (Fin b × Bool → ℕ) × (Fin b × Bool → ℕ) → ℝ := fun q =>
    (∏ y : Fin b × Bool, poisPMF (t * pY y) (q.1 y)) *
    (∏ y : Fin b × Bool, poisPMF (t * qY y) (q.2 y))
  have hpoisPQ_nn : ∀ q, 0 ≤ poisPQ q := fun q =>
    mul_nonneg (Finset.prod_nonneg fun y _ => poisPMF_nonneg (mul_nonneg ht.le (hpY_nn y)) _)
               (Finset.prod_nonneg fun y _ => poisPMF_nonneg (mul_nonneg ht.le (hqY_nn y)) _)
  -- Total sum of `poisPQ` is `1`
  have hpoisP_has : HasSum (fun hP : Fin b × Bool → ℕ => ∏ y : Fin b × Bool, poisPMF (t * pY y) (hP y)) 1 := by
    let eY : Fin (Fintype.card (Fin b × Bool)) ≃ Fin b × Bool := (Fintype.equivFin (Fin b × Bool)).symm
    let eFun : (Fin (Fintype.card (Fin b × Bool)) → ℕ) ≃ (Fin b × Bool → ℕ) :=
      Equiv.arrowCongr eY (Equiv.refl ℕ)
    rw [← eFun.hasSum_iff]
    have h1 := hasSum_fin_prod_pmf (fun r => poisPMF (t * pY (eY r)))
      (fun r => poisPMF_nonneg (mul_nonneg ht.le (hpY_nn (eY r))))
      (fun r => hasSum_poisPMF (t * pY (eY r)))
    refine h1.congr_fun fun a => ?_
    simp only [Function.comp_apply, eFun, Equiv.arrowCongr_apply, Equiv.refl_apply]
    rw [← Equiv.prod_comp eY]; refine Finset.prod_congr rfl fun r _ => by simp
  have hpoisQ_has : HasSum (fun hQ : Fin b × Bool → ℕ => ∏ y : Fin b × Bool, poisPMF (t * qY y) (hQ y)) 1 := by
    let eY : Fin (Fintype.card (Fin b × Bool)) ≃ Fin b × Bool := (Fintype.equivFin (Fin b × Bool)).symm
    let eFun : (Fin (Fintype.card (Fin b × Bool)) → ℕ) ≃ (Fin b × Bool → ℕ) :=
      Equiv.arrowCongr eY (Equiv.refl ℕ)
    rw [← eFun.hasSum_iff]
    have h1 := hasSum_fin_prod_pmf (fun r => poisPMF (t * qY (eY r)))
      (fun r => poisPMF_nonneg (mul_nonneg ht.le (hqY_nn (eY r))))
      (fun r => hasSum_poisPMF (t * qY (eY r)))
    refine h1.congr_fun fun a => ?_
    simp only [Function.comp_apply, eFun, Equiv.arrowCongr_apply, Equiv.refl_apply]
    rw [← Equiv.prod_comp eY]; refine Finset.prod_congr rfl fun r _ => by simp
  have hpoisPQ_has : HasSum poisPQ 1 := by
    have h := hasSum_prod_mul hpoisP_has hpoisQ_has
      (fun hP => Finset.prod_nonneg fun y _ => poisPMF_nonneg (mul_nonneg ht.le (hpY_nn y)) _)
      (fun hQ => Finset.prod_nonneg fun y _ => poisPMF_nonneg (mul_nonneg ht.le (hqY_nn y)) _)
    rw [mul_one] at h; exact h
  -- Step 1: Express `rej` as `∑' q, if (∑ y, q.1 y ≤ m ∧ ∑ y, q.2 y ≤ m ∧ trialRejects (combine q.1 q.2)) then poisPQ q else 0`
  have hrej_eq : rej = ∑' q : (Fin b × Bool → ℕ) × (Fin b × Bool → ℕ),
      if (∑ y : Fin b × Bool, q.1 y) ≤ m ∧ (∑ y : Fin b × Bool, q.2 y) ≤ m ∧ trialRejects (combine q.1 q.2)
      then poisPQ q else 0 := by
    -- Express `1 - (detSignedTrial ...).acceptProb P Q`
    have hdet_rej : ∀ nP nQ : Fin (m + 2),
        1 - (detSignedTrial buck σ nP nQ).acceptProb P Q =
        if hP : nP.1 ≤ m then
          if hQ : nQ.1 ≤ m then
            ∑ x : Fin m → Fin k, ∑ y : Fin m → Fin k,
              if trialRejects (combine
                  (fun z => (Finset.univ.filter (fun a : Fin nP.1 => fP (x ⟨a.1, lt_of_lt_of_le a.2 hP⟩) = z)).card)
                  (fun z => (Finset.univ.filter (fun a : Fin nQ.1 => fQ (y ⟨a.1, lt_of_lt_of_le a.2 hQ⟩) = z)).card))
              then prodProb P x * prodProb Q y else 0
          else 0
        else 0 := by
      intro nP nQ
      have hsum1 : ∑ x : Fin m → Fin k, ∑ y : Fin m → Fin k, prodProb P x * prodProb Q y = 1 := by
        rw [← Finset.sum_mul_sum, sum_prodProb P, sum_prodProb Q, mul_one]
      unfold DetNIProtocol.acceptProb detSignedTrial
      dsimp only
      by_cases hP : nP.1 ≤ m
      · by_cases hQ : nQ.1 ≤ m
        · simp only [hP, hQ, ↓reduceDIte]
          rw [← hsum1, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hceq : (fun j : Fin b =>
              ((Finset.univ.filter (fun a : Fin nP.1 => (buck (x ⟨a.1, lt_of_lt_of_le a.2 hP⟩), σ (x ⟨a.1, lt_of_lt_of_le a.2 hP⟩)) = (j, true))).card +
               (Finset.univ.filter (fun a : Fin nQ.1 => (buck (y ⟨a.1, lt_of_lt_of_le a.2 hQ⟩), !σ (y ⟨a.1, lt_of_lt_of_le a.2 hQ⟩)) = (j, true))).card,
               (Finset.univ.filter (fun a : Fin nP.1 => (buck (x ⟨a.1, lt_of_lt_of_le a.2 hP⟩), σ (x ⟨a.1, lt_of_lt_of_le a.2 hP⟩)) = (j, false))).card +
               (Finset.univ.filter (fun a : Fin nQ.1 => (buck (y ⟨a.1, lt_of_lt_of_le a.2 hQ⟩), !σ (y ⟨a.1, lt_of_lt_of_le a.2 hQ⟩)) = (j, false))).card)) =
              combine
                (fun z => (Finset.univ.filter (fun a : Fin nP.1 => fP (x ⟨a.1, lt_of_lt_of_le a.2 hP⟩) = z)).card)
                (fun z => (Finset.univ.filter (fun a : Fin nQ.1 => fQ (y ⟨a.1, lt_of_lt_of_le a.2 hQ⟩) = z)).card) := rfl
          rw [hceq]
          by_cases hr : trialRejects (combine
              (fun z => (Finset.univ.filter (fun a : Fin nP.1 => fP (x ⟨a.1, lt_of_lt_of_le a.2 hP⟩) = z)).card)
              (fun z => (Finset.univ.filter (fun a : Fin nQ.1 => fQ (y ⟨a.1, lt_of_lt_of_le a.2 hQ⟩) = z)).card))
          · simp [hr]
          · simp [hr, hsum1]
        · simp only [hP, hQ, ↓reduceDIte, ↓reduceIte, mul_one, hsum1, sub_self]
      · simp only [hP, ↓reduceDIte, ↓reduceIte, mul_one, hsum1, sub_self]
    -- Finite box of all `(hP, hQ)` with `∑ hP ≤ m` and `∑ hQ ≤ m`
    let box : Finset ((Fin b × Bool → ℕ) × (Fin b × Bool → ℕ)) :=
      (Fintype.piFinset fun _ : Fin b × Bool => Finset.range (m + 1)) ×ˢ
      (Fintype.piFinset fun _ : Fin b × Bool => Finset.range (m + 1))
    have hmem_box : ∀ q : (Fin b × Bool → ℕ) × (Fin b × Bool → ℕ),
        (∑ y : Fin b × Bool, q.1 y) ≤ m ∧ (∑ y : Fin b × Bool, q.2 y) ≤ m → q ∈ box := by
      intro q ⟨h1, h2⟩
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · refine Fintype.mem_piFinset.mpr fun y => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
        exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)) h1
      · refine Fintype.mem_piFinset.mpr fun y => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
        exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)) h2
    rw [tsum_eq_sum (s := box) (fun q hq => if_neg fun hcond => hq (hmem_box q ⟨hcond.1, hcond.2.1⟩))]
    -- Group `rej` by `(nP, nQ) ≤ m` and then by `(hP, hQ) ∈ box`
    have hrej_fin : rej = ∑ sP : Fin (m + 1), ∑ sQ : Fin (m + 1),
        poisPMF t sP.1 * poisPMF t sQ.1 *
          ∑ x : Fin m → Fin k, ∑ y : Fin m → Fin k,
            if trialRejects (combine
                (fun z => (Finset.univ.filter (fun a : Fin sP.1 => fP (x ⟨a.1, lt_of_lt_of_le a.2 (Nat.le_of_lt_succ sP.2)⟩) = z)).card)
                (fun z => (Finset.univ.filter (fun a : Fin sQ.1 => fQ (y ⟨a.1, lt_of_lt_of_le a.2 (Nat.le_of_lt_succ sQ.2)⟩) = z)).card))
            then prodProb P x * prodProb Q y else 0 := by
      dsimp only [rej]
      rw [Fin.sum_univ_castSucc]
      have hlastP : ∑ nQ : Fin (m + 2), truncPoisWeight t m (Fin.last (m + 1)) * truncPoisWeight t m nQ *
          (1 - (detSignedTrial buck σ (Fin.last (m + 1)) nQ).acceptProb P Q) = 0 := by
        refine Finset.sum_eq_zero fun nQ _ => ?_
        rw [hdet_rej, dif_neg (by simp [Fin.last]), mul_zero]
      rw [hlastP, add_zero]
      refine Finset.sum_congr rfl fun sP _ => ?_
      rw [Fin.sum_univ_castSucc]
      have hlastQ : truncPoisWeight t m sP.castSucc * truncPoisWeight t m (Fin.last (m + 1)) *
          (1 - (detSignedTrial buck σ sP.castSucc (Fin.last (m + 1))).acceptProb P Q) = 0 := by
        have hP : (sP.castSucc : Fin (m + 2)).1 ≤ m := by rw [Fin.val_castSucc]; exact Nat.le_of_lt_succ sP.2
        rw [hdet_rej, dif_pos hP, dif_neg (by simp [Fin.last]), mul_zero]
      rw [hlastQ, add_zero]
      refine Finset.sum_congr rfl fun sQ _ => ?_
      have hP_val : (sP.castSucc : Fin (m + 2)).1 = sP.1 := Fin.val_castSucc sP
      have hQ_val : (sQ.castSucc : Fin (m + 2)).1 = sQ.1 := Fin.val_castSucc sQ
      have hP : (sP.castSucc : Fin (m + 2)).1 ≤ m := by rw [hP_val]; exact Nat.le_of_lt_succ sP.2
      have hQ : (sQ.castSucc : Fin (m + 2)).1 ≤ m := by rw [hQ_val]; exact Nat.le_of_lt_succ sQ.2
      rw [hdet_rej, dif_pos hP, dif_pos hQ]
      simp only [truncPoisWeight, Fin.val_castSucc, Nat.le_of_lt_succ sP.2, Nat.le_of_lt_succ sQ.2, ↓reduceIte]
    rw [hrej_fin]
    -- For each `(sP, sQ)`, decompose the `(x, y)` sum by histograms `(hP, hQ) ∈ box`
    have hfiber_xy : ∀ (sP sQ : Fin (m + 1)),
        poisPMF t sP.1 * poisPMF t sQ.1 *
          (∑ x : Fin m → Fin k, ∑ y : Fin m → Fin k,
            if trialRejects (combine
                (fun z => (Finset.univ.filter (fun a : Fin sP.1 => fP (x ⟨a.1, lt_of_lt_of_le a.2 (Nat.le_of_lt_succ sP.2)⟩) = z)).card)
                (fun z => (Finset.univ.filter (fun a : Fin sQ.1 => fQ (y ⟨a.1, lt_of_lt_of_le a.2 (Nat.le_of_lt_succ sQ.2)⟩) = z)).card))
            then prodProb P x * prodProb Q y else 0) =
        ∑ q ∈ box,
          if (∑ y : Fin b × Bool, q.1 y) = sP.1 ∧ (∑ y : Fin b × Bool, q.2 y) = sQ.1 ∧ trialRejects (combine q.1 q.2)
          then poisPQ q else 0 := by
      intro sP sQ
      let hPof : (Fin m → Fin k) → (Fin b × Bool → ℕ) := fun x z =>
        (Finset.univ.filter (fun a : Fin sP.1 => fP (x ⟨a.1, lt_of_lt_of_le a.2 (Nat.le_of_lt_succ sP.2)⟩) = z)).card
      let hQof : (Fin m → Fin k) → (Fin b × Bool → ℕ) := fun y z =>
        (Finset.univ.filter (fun a : Fin sQ.1 => fQ (y ⟨a.1, lt_of_lt_of_le a.2 (Nat.le_of_lt_succ sQ.2)⟩) = z)).card
      have hP_sum : ∀ x, ∑ z : Fin b × Bool, hPof x z = sP.1 := fun x => by
        have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin sP.1)))
          (t := (Finset.univ : Finset (Fin b × Bool))) (f := fun a => fP (x ⟨a.1, lt_of_lt_of_le a.2 (Nat.le_of_lt_succ sP.2)⟩))
          (fun _ _ => Finset.mem_univ _)
        rw [Finset.card_univ, Fintype.card_fin] at h; exact h.symm
      have hQ_sum : ∀ y, ∑ z : Fin b × Bool, hQof y z = sQ.1 := fun y => by
        have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin sQ.1)))
          (t := (Finset.univ : Finset (Fin b × Bool))) (f := fun a => fQ (y ⟨a.1, lt_of_lt_of_le a.2 (Nat.le_of_lt_succ sQ.2)⟩))
          (fun _ _ => Finset.mem_univ _)
        rw [Finset.card_univ, Fintype.card_fin] at h; exact h.symm
      rw [← Fintype.sum_prod_type']
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := box)
        (g := fun xy : (Fin m → Fin k) × (Fin m → Fin k) => (hPof xy.1, hQof xy.2))
        (fun xy _ => hmem_box (hPof xy.1, hQof xy.2) ⟨by rw [hP_sum]; exact Nat.le_of_lt_succ sP.2, by rw [hQ_sum]; exact Nat.le_of_lt_succ sQ.2⟩)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hfib_eq : (∑ xy ∈ Finset.univ.filter (fun xy : (Fin m → Fin k) × (Fin m → Fin k) => (hPof xy.1, hQof xy.2) = q),
          if trialRejects (combine (hPof xy.1) (hQof xy.2)) then prodProb P xy.1 * prodProb Q xy.2 else 0) =
          (if trialRejects (combine q.1 q.2) then
            (∑ x : Fin m → Fin k, if hPof x = q.1 then prodProb P x else 0) *
            (∑ y : Fin m → Fin k, if hQof y = q.2 then prodProb Q y else 0) else 0) := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        by_cases htr : trialRejects (combine q.1 q.2)
        · rw [if_pos htr, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases h1 : hPof x = q.1 <;> by_cases h2 : hQof y = q.2 <;> simp [Prod.ext_iff, h1, h2, htr]
        · rw [if_neg htr]
          refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
          by_cases h1 : hPof x = q.1 <;> by_cases h2 : hQof y = q.2 <;> simp [Prod.ext_iff, h1, h2, htr]
      rw [hfib_eq]
      rw [sum_prodProb_eq_multinomial (Nat.le_of_lt_succ sP.2) P fP q.1,
          sum_prodProb_eq_multinomial (Nat.le_of_lt_succ sQ.2) Q fQ q.2]
      by_cases hc : (∑ y : Fin b × Bool, q.1 y) = sP.1 ∧ (∑ y : Fin b × Bool, q.2 y) = sQ.1 ∧ trialRejects (combine q.1 q.2)
      · rcases hc with ⟨hc1, hc2, htr⟩
        simp only [hc1, hc2, htr, and_self, ↓reduceIte]
        -- Use `poisPMF t s * (s! * ∏ p_y^(h y) / (h y)!) = ∏ poisPMF (t * p_y) (h y)`!
        have hpois_mult : ∀ (s : ℕ) (p : Fin b × Bool → ℝ) (h : Fin b × Bool → ℕ),
            (∑ y, p y = 1) → (∑ y, h y = s) →
            poisPMF t s * ((s.factorial : ℝ) * ∏ y : Fin b × Bool, p y ^ (h y) / ((h y).factorial : ℝ)) =
            ∏ y : Fin b × Bool, poisPMF (t * p y) (h y) := by
          intro s p h hp1 hhs
          unfold poisPMF
          have hsf : (s.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
          have hexp : Real.exp (-t) = ∏ y : Fin b × Bool, Real.exp (-(t * p y)) := by
            rw [← Real.exp_sum]
            congr 1; simp_rw [← neg_mul, ← Finset.mul_sum, hp1, mul_one]
          have htpow : t ^ s = ∏ y : Fin b × Bool, t ^ (h y) := by
            rw [← hhs, Finset.prod_pow_eq_pow_sum]
          calc
            Real.exp (-t) * t ^ s / (s.factorial : ℝ) * ((s.factorial : ℝ) * ∏ y, p y ^ (h y) / ((h y).factorial : ℝ))
              = Real.exp (-t) * t ^ s * ∏ y, p y ^ (h y) / ((h y).factorial : ℝ) := by field_simp [hsf]
            _ = (∏ y, Real.exp (-(t * p y))) * (∏ y, t ^ (h y)) * ∏ y, p y ^ (h y) / ((h y).factorial : ℝ) := by
                rw [hexp, htpow]
            _ = ∏ y, (Real.exp (-(t * p y)) * t ^ (h y) * (p y ^ (h y) / ((h y).factorial : ℝ))) := by
                rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
            _ = ∏ y, Real.exp (-(t * p y)) * (t * p y) ^ (h y) / ((h y).factorial : ℝ) := by
                refine Finset.prod_congr rfl fun y _ => by rw [mul_pow]; ring
        calc
          poisPMF t sP.1 * poisPMF t sQ.1 *
              ((sP.1.factorial : ℝ) * (∏ y, pY y ^ q.1 y / ((q.1 y).factorial : ℝ)) *
               ((sQ.1.factorial : ℝ) * ∏ y, qY y ^ q.2 y / ((q.2 y).factorial : ℝ)))
            = (poisPMF t sP.1 * ((sP.1.factorial : ℝ) * ∏ y, pY y ^ q.1 y / ((q.1 y).factorial : ℝ))) *
              (poisPMF t sQ.1 * ((sQ.1.factorial : ℝ) * ∏ y, qY y ^ q.2 y / ((q.2 y).factorial : ℝ))) := by ring
          _ = poisPQ q := by rw [hpois_mult sP.1 pY q.1 hpY_sum hc1, hpois_mult sQ.1 qY q.2 hqY_sum hc2]
      · rw [if_neg hc]
        by_cases h1 : (∑ y : Fin b × Bool, q.1 y) = sP.1 <;>
        by_cases h2 : (∑ y : Fin b × Bool, q.2 y) = sQ.1 <;>
        by_cases h3 : trialRejects (combine q.1 q.2) <;> simp_all
    simp_rw [hfiber_xy]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (m + 1)))) (t := box)]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hcond : (∑ y : Fin b × Bool, q.1 y) ≤ m ∧ (∑ y : Fin b × Bool, q.2 y) ≤ m ∧ trialRejects (combine q.1 q.2)
    · rcases hcond with ⟨h1, h2, htr⟩
      rw [if_pos ⟨h1, h2, htr⟩]
      rw [Finset.sum_eq_single (⟨∑ y, q.1 y, Nat.lt_succ_of_le h1⟩ : Fin (m + 1))]
      · rw [Finset.sum_eq_single (⟨∑ y, q.2 y, Nat.lt_succ_of_le h2⟩ : Fin (m + 1))]
        · simp [htr]
        · intro sQ _ hne; refine if_neg fun hc => hne (Fin.ext hc.2.1.symm)
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro sP _ hne; refine Finset.sum_eq_zero fun sQ _ => if_neg fun hc => hne (Fin.ext hc.1.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero fun sP _ => Finset.sum_eq_zero fun sQ _ => if_neg fun hc => hcond ?_
      exact ⟨by rw [hc.1]; exact Nat.le_of_lt_succ sP.2, by rw [hc.2.1]; exact Nat.le_of_lt_succ sQ.2, hc.2.2⟩
  -- Step 2: Show `∑' q, if trialRejects (combine q.1 q.2) then poisPQ q else 0 = idealRejectProb P Q buck σ t`!
  have hideal_eq : (∑' q : (Fin b × Bool → ℕ) × (Fin b × Bool → ℕ),
      if trialRejects (combine q.1 q.2) then poisPQ q else 0) = idealRejectProb P Q buck σ t := by
    -- Fiber over `c = combine q.1 q.2 : Fin b → ℕ × ℕ`
    let eFib : ((Fin b × Bool → ℕ) × (Fin b × Bool → ℕ)) ≃
        Σ c : Fin b → ℕ × ℕ, { q : (Fin b × Bool → ℕ) × (Fin b × Bool → ℕ) // combine q.1 q.2 = c } :=
      { toFun := fun q => ⟨combine q.1 q.2, ⟨q, rfl⟩⟩
        invFun := fun s => s.2.1
        left_inv := fun _ => rfl
        right_inv := fun ⟨c, ⟨q, h⟩⟩ => by subst h; rfl }
    have hsum_tr : Summable (fun q : (Fin b × Bool → ℕ) × (Fin b × Bool → ℕ) =>
        if trialRejects (combine q.1 q.2) then poisPQ q else 0) :=
      Summable.of_nonneg_of_le
        (fun q => by split_ifs <;> [exact hpoisPQ_nn q; exact le_rfl])
        (fun q => by split_ifs <;> [exact le_rfl; exact hpoisPQ_nn q])
        hpoisPQ_has.summable
    let fTr : (Fin b × Bool → ℕ) × (Fin b × Bool → ℕ) → ℝ :=
      fun q => if trialRejects (combine q.1 q.2) then poisPQ q else 0
    change (∑' q, fTr q) = idealRejectProb P Q buck σ t
    rw [← eFib.symm.tsum_eq]
    change (∑' s : Σ c : Fin b → ℕ × ℕ, { q : (Fin b × Bool → ℕ) × (Fin b × Bool → ℕ) // combine q.1 q.2 = c },
      (fTr ∘ eFib.symm) s) = idealRejectProb P Q buck σ t
    rw [(eFib.symm.summable_iff.mpr hsum_tr).tsum_sigma'
      (fun c => hsum_tr.comp_injective Subtype.val_injective)]
    unfold idealRejectProb
    refine tsum_congr fun c => ?_
    change (∑' s : { q : (Fin b × Bool → ℕ) × (Fin b × Bool → ℕ) // combine q.1 q.2 = c }, fTr s.1) = _
    by_cases htr : trialRejects c
    · rw [if_pos htr]
      -- On the fiber `combine q.1 q.2 = c`, `q.1 (j, true) + q.2 (j, true) = (c j).1` and `false -> (c j).2`
      let boxC : Finset ((Fin b × Bool → ℕ) × (Fin b × Bool → ℕ)) :=
        (Fintype.piFinset fun y : Fin b × Bool => Finset.range ((if y.2 then (c y.1).1 else (c y.1).2) + 1)) ×ˢ
        (Fintype.piFinset fun y : Fin b × Bool => Finset.range ((if y.2 then (c y.1).1 else (c y.1).2) + 1))
      have hfib_sum : (∑' s : { q : (Fin b × Bool → ℕ) × (Fin b × Bool → ℕ) // combine q.1 q.2 = c }, fTr s.1) =
          ∑ q ∈ boxC, if combine q.1 q.2 = c then poisPQ q else 0 := by
        have h1 : (∑' s : { q // combine q.1 q.2 = c }, fTr s.1) =
            ∑' q, if combine q.1 q.2 = c then poisPQ q else 0 := by
          exact (tsum_subtype ({ q : (Fin b × Bool → ℕ) × (Fin b × Bool → ℕ) | combine q.1 q.2 = c }) fTr).trans
            (tsum_congr fun q => by by_cases hq : combine q.1 q.2 = c <;> simp [fTr, Set.indicator, hq, htr])
        rw [h1, tsum_eq_sum (s := boxC)]
        intro q hq
        refine if_neg fun hc => hq ?_
        refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun ⟨j, b0⟩ => ?_, Fintype.mem_piFinset.mpr fun ⟨j, b0⟩ => ?_⟩
        · have hy := congrFun hc j
          have hy1 := congrArg Prod.fst hy; have hy2 := congrArg Prod.snd hy
          dsimp only [combine] at hy1 hy2
          cases b0 <;> exact Finset.mem_range.mpr (by simp only [↓reduceIte, Bool.false_eq_true]; omega)
        · have hy := congrFun hc j
          have hy1 := congrArg Prod.fst hy; have hy2 := congrArg Prod.snd hy
          dsimp only [combine] at hy1 hy2
          cases b0 <;> exact Finset.mem_range.mpr (by simp only [↓reduceIte, Bool.false_eq_true]; omega)
      rw [hfib_sum]
      -- Biject `{q ∈ boxC | combine q.1 q.2 = c}` with `hP ∈ Fintype.piFinset (fun y => range (c_y + 1))`
      let S_hP : Finset (Fin b × Bool → ℕ) :=
        Fintype.piFinset fun y : Fin b × Bool => Finset.range ((if y.2 then (c y.1).1 else (c y.1).2) + 1)
      have hbij : (∑ q ∈ boxC, if combine q.1 q.2 = c then poisPQ q else 0) =
          ∑ hP ∈ S_hP, ∏ y : Fin b × Bool,
            poisPMF (t * pY y) (hP y) * poisPMF (t * qY y) ((if y.2 then (c y.1).1 else (c y.1).2) - hP y) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun q _ => q.1) ?_ ?_ ?_ ?_
        · intro q hq; exact (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
        · intro q1 hq1 q2 hq2 heq
          have hc1 := (Finset.mem_filter.mp hq1).2
          have hc2 := (Finset.mem_filter.mp hq2).2
          ext y
          · exact congrFun heq y
          · rcases y with ⟨j, b0⟩
            have h1 := congrFun hc1 j; have h2 := congrFun hc2 j
            have h1a := congrArg Prod.fst h1; have h1b := congrArg Prod.snd h1
            have h2a := congrArg Prod.fst h2; have h2b := congrArg Prod.snd h2
            dsimp only [combine] at h1a h1b h2a h2b
            have hp := congrFun heq (j, b0)
            cases b0 <;> omega
        · intro hP hhP
          let hQ : Fin b × Bool → ℕ := fun y => (if y.2 then (c y.1).1 else (c y.1).2) - hP y
          refine ⟨(hP, hQ), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hhP, ?_⟩, ?_⟩, rfl⟩
          · refine Fintype.mem_piFinset.mpr fun y => Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _))
          · funext j; simp only [combine, hQ, ↓reduceIte, Bool.false_eq_true]
            have hlt1 : hP (j, true) ≤ (c j).1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hhP (j, true)))
            have hlt2 : hP (j, false) ≤ (c j).2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hhP (j, false)))
            ext <;> simp [Nat.add_sub_of_le hlt1, Nat.add_sub_of_le hlt2]
        · intro q hq
          have hc := (Finset.mem_filter.mp hq).2
          unfold poisPQ; rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun ⟨j, b0⟩ _ => ?_
          congr 1
          have hy := congrFun hc j
          have hy1 := congrArg Prod.fst hy; have hy2 := congrArg Prod.snd hy
          dsimp only [combine] at hy1 hy2
          cases b0 <;> (congr 1; simp only [↓reduceIte, Bool.false_eq_true]; omega)
      have hpi_prod : (∑ hP ∈ S_hP, ∏ y : Fin b × Bool,
            poisPMF (t * pY y) (hP y) * poisPMF (t * qY y) ((if y.2 then (c y.1).1 else (c y.1).2) - hP y)) =
          ∏ y : Fin b × Bool, ∑ a ∈ Finset.range ((if y.2 then (c y.1).1 else (c y.1).2) + 1),
            poisPMF (t * pY y) a * poisPMF (t * qY y) ((if y.2 then (c y.1).1 else (c y.1).2) - a) := by
        let T : Fin b × Bool → Finset ℕ := fun y => Finset.range ((if y.2 then (c y.1).1 else (c y.1).2) + 1)
        let F : (y : Fin b × Bool) → ℕ → ℝ := fun y a =>
          poisPMF (t * pY y) a * poisPMF (t * qY y) ((if y.2 then (c y.1).1 else (c y.1).2) - a)
        have h1 : (∑ hP ∈ S_hP, ∏ y : Fin b × Bool, F y (hP y)) =
            ∑ a : (y : Fin b × Bool) → T y, ∏ y : Fin b × Bool, F y (a y).1 := by
          refine Finset.sum_bij (fun hP hhP y => ⟨hP y, Fintype.mem_piFinset.mp hhP y⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a1 _ a2 _ heq; funext y; exact congrArg Subtype.val (congrFun heq y)
          · intro a _; exact ⟨fun y => (a y).1, Fintype.mem_piFinset.mpr fun y => (a y).2, by funext y; exact Subtype.ext rfl⟩
          · intro _ _; rfl
        have h2 := (Fintype.prod_sum (fun y (a : T y) => F y a.1)).symm
        rw [h1, h2]
        exact Finset.prod_congr rfl fun y _ => Finset.sum_coe_sort (T y) (F y)
      rw [hbij, hpi_prod]
      -- Each factor `y = (j, bool)` sums by Poisson convolution to `poisPMF (t * (pY y + qY y)) c_y`!
      have hconv : ∀ y : Fin b × Bool,
          ∑ a ∈ Finset.range ((if y.2 then (c y.1).1 else (c y.1).2) + 1),
            poisPMF (t * pY y) a * poisPMF (t * qY y) ((if y.2 then (c y.1).1 else (c y.1).2) - a) =
          poisPMF (t * pY y + t * qY y) (if y.2 then (c y.1).1 else (c y.1).2) := by
        intro y
        have h1 := single_bucket_pois_to_binom (mul_nonneg ht.le (hpY_nn y)) (mul_nonneg ht.le (hqY_nn y))
          (if y.2 then (c y.1).1 else (c y.1).2) (fun _ _ => (1 : ℝ))
        simp only [mul_one] at h1
        rw [h1, sum_signProdProb, mul_one]
      rw [Finset.prod_congr rfl (fun y _ => hconv y), Fintype.prod_prod_type]
      unfold poisBucketPMF
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [Fintype.prod_bool, ↓reduceIte, Bool.false_eq_true]
      congr 1
      · congr 1
        simp only [pY, qY, fP, fQ, ← mul_add]
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun i : Fin k => buck i = j)) (fun i => σ i = true)]
        congr 1
        · refine Finset.sum_congr ?_ (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
          ext i; simp [Prod.mk.injEq]
        · refine Finset.sum_congr ?_ (fun i hi => by
            have hf : σ i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
            simp [hf])
          ext i; cases h : σ i <;> simp [h]
      · congr 1
        simp only [pY, qY, fP, fQ, ← mul_add]
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun i : Fin k => buck i = j)) (fun i => σ i = false)]
        congr 1
        · refine Finset.sum_congr ?_ (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
          ext i; cases h : σ i <;> simp [h]
        · refine Finset.sum_congr ?_ (fun i hi => by
            have ht' : σ i = true := by cases h : σ i <;> simp_all
            simp [ht'])
          ext i; cases h : σ i <;> simp [h]
    · rw [if_neg htr]
      have h0 : (fun s : { q : (Fin b × Bool → ℕ) × (Fin b × Bool → ℕ) // combine q.1 q.2 = c } => fTr s.1) =
          fun _ => 0 := funext fun s => by simp [fTr, s.2, htr]
      rw [h0, tsum_zero]
  -- Step 3: Conclude `idealRejectProb - 2 / t ≤ rej ≤ idealRejectProb`!
  have hsum_rej : Summable (fun q : (Fin b × Bool → ℕ) × (Fin b × Bool → ℕ) =>
      if (∑ y, q.1 y) ≤ m ∧ (∑ y, q.2 y) ≤ m ∧ trialRejects (combine q.1 q.2) then poisPQ q else 0) :=
    Summable.of_nonneg_of_le (fun q => by split_ifs <;> [exact hpoisPQ_nn q; exact le_rfl])
      (fun q => by split_ifs <;> [exact le_rfl; exact hpoisPQ_nn q]) hpoisPQ_has.summable
  have hsum_id : Summable (fun q : (Fin b × Bool → ℕ) × (Fin b × Bool → ℕ) =>
      if trialRejects (combine q.1 q.2) then poisPQ q else 0) :=
    Summable.of_nonneg_of_le (fun q => by split_ifs <;> [exact hpoisPQ_nn q; exact le_rfl])
      (fun q => by split_ifs <;> [exact le_rfl; exact hpoisPQ_nn q]) hpoisPQ_has.summable
  have hsum_ovP : Summable (fun q : (Fin b × Bool → ℕ) × (Fin b × Bool → ℕ) =>
      if m < ∑ y, q.1 y then poisPQ q else 0) :=
    Summable.of_nonneg_of_le (fun q => by split_ifs <;> [exact hpoisPQ_nn q; exact le_rfl])
      (fun q => by split_ifs <;> [exact le_rfl; exact hpoisPQ_nn q]) hpoisPQ_has.summable
  have hsum_ovQ : Summable (fun q : (Fin b × Bool → ℕ) × (Fin b × Bool → ℕ) =>
      if m < ∑ y, q.2 y then poisPQ q else 0) :=
    Summable.of_nonneg_of_le (fun q => by split_ifs <;> [exact hpoisPQ_nn q; exact le_rfl])
      (fun q => by split_ifs <;> [exact le_rfl; exact hpoisPQ_nn q]) hpoisPQ_has.summable
  -- Evaluate `Pr[∑ q.1 > m] = Pr[Poi(t) > m] ≤ 1 / t` (and same for `q.2`)
  have hov_le : ∀ (p : Fin b × Bool → ℝ), (∀ y, 0 ≤ p y) → (∑ y, p y = 1) →
      (∑' h : Fin b × Bool → ℕ, if m < ∑ y, h y then ∏ y, poisPMF (t * p y) (h y) else 0) ≤ 1 / t := by
    intro p hp_nn hp1
    -- Complement of `∑ h ≤ m`: `1 - ∑_{r ≤ m} poisPMF t r = ∑'_{r > m} poisPMF t r ≤ 1 / t`!
    -- Even simpler: `∑_{h : ∑ h ≤ m} ∏ poisPMF (t p_y) (h y) = ∑_{r ≤ m} poisPMF t r`!
    -- Wait: we can prove `∑_{h : ∑ h = r} ∏ poisPMF (t p_y) (h y) = poisPMF t r` directly by induction on `card` or `single_bucket_pois_to_binom`!
    have hsum_le_m : (∑' h : Fin b × Bool → ℕ, if ∑ y, h y ≤ m then ∏ y, poisPMF (t * p y) (h y) else 0) =
        ∑ r ∈ Finset.range (m + 1), poisPMF t r := by
      -- For any `r`, `∑_{h : ∑ h = r} ∏ poisPMF (t p_y) (h y) = poisPMF t r` by `Finset.sum_pow` (multinomial theorem)!
      have hr_eq : ∀ r : ℕ,
          (∑ h ∈ (Fintype.piFinset fun _ : Fin b × Bool => Finset.range (r + 1)).filter (fun h => ∑ y, h y = r),
            ∏ y : Fin b × Bool, poisPMF (t * p y) (h y)) = poisPMF t r := by
        intro r
        -- By `sum_prodProb_eq_multinomial` on `k' = Fintype.card (Fin b × Bool)` with `f = id`? Even simpler:
        -- `Real.exp (-t) * (∑ y, t * p y)^r / r!` via `Finset.sum_pow_eq_sum_piAntidiag`?
        -- Or directly by induction on `n` for `Fin n → ℝ` using `single_bucket_pois_to_binom`!
        have hgen : ∀ {d : ℕ} (lam : Fin d → ℝ), (∀ i, 0 ≤ lam i) → ∀ r : ℕ,
            (∑ h ∈ (Fintype.piFinset fun _ : Fin d => Finset.range (r + 1)).filter (fun h => ∑ i, h i = r),
              ∏ i : Fin d, poisPMF (lam i) (h i)) = poisPMF (∑ i : Fin d, lam i) r := by
          intro d
          induction d with
          | zero =>
            intro lam _ r
            cases r with
            | zero => simp [poisPMF]
            | succ r => simp [poisPMF, Nat.succ_ne_zero]
          | succ d ih =>
            intro lam hlam r
            -- Split by `a = h (Fin.last d) ∈ Finset.range (r + 1)`
            rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (r + 1))
              (g := fun h : Fin (d + 1) → ℕ => h (Fin.last d))
              (fun h hh => (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hh).1) (Fin.last d))]
            have hstep : ∀ a ∈ Finset.range (r + 1),
                (∑ h ∈ ((Fintype.piFinset fun _ : Fin (d + 1) => Finset.range (r + 1)).filter (fun h => ∑ i, h i = r)).filter
                    (fun h => h (Fin.last d) = a),
                  ∏ i : Fin (d + 1), poisPMF (lam i) (h i)) =
                poisPMF (lam (Fin.last d)) a * poisPMF (∑ i : Fin d, lam i.castSucc) (r - a) := by
              intro a ha
              have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
              rw [← ih (fun i => lam i.castSucc) (fun i => hlam i.castSucc) (r - a), Finset.mul_sum]
              refine Finset.sum_bij (fun h _ => fun i : Fin d => h i.castSucc) ?_ ?_ ?_ ?_
              · intro h hh
                have h1 := (Finset.mem_filter.mp hh).1
                have ha_eq : h (Fin.last d) = a := (Finset.mem_filter.mp hh).2
                have hsum_r : ∑ i : Fin (d + 1), h i = r := (Finset.mem_filter.mp h1).2
                rw [Fin.sum_univ_castSucc, ha_eq] at hsum_r
                refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_,
                  Nat.eq_sub_of_add_eq hsum_r⟩
                have hle : h i.castSucc ≤ ∑ j : Fin d, h j.castSucc :=
                  Finset.single_le_sum (f := fun j : Fin d => h j.castSucc) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
                omega
              · intro h1 hh1 h2 hh2 heq
                funext i
                by_cases hi : i = Fin.last d
                · subst hi; rw [(Finset.mem_filter.mp hh1).2, (Finset.mem_filter.mp hh2).2]
                · have hlt : i.1 < d := by have := i.2; have : i.1 ≠ d := fun h' => hi (Fin.ext h'); omega
                  exact congrFun heq ⟨i.1, hlt⟩
              · intro h' hh'
                let h : Fin (d + 1) → ℕ := fun i => if hi : i.1 < d then h' ⟨i.1, hi⟩ else a
                have hsum_h' : ∑ i : Fin d, h' i = r - a := (Finset.mem_filter.mp hh').2
                refine ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, ?_⟩, ?_⟩, ?_⟩
                · simp only [h]; split_ifs with hi
                  · have hlt := Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hh').1 ⟨i.1, hi⟩)
                    exact Finset.mem_range.mpr (by omega)
                  · exact ha
                · rw [Fin.sum_univ_castSucc]
                  have h1 : ∑ i : Fin d, h i.castSucc = ∑ i : Fin d, h' i :=
                    Finset.sum_congr rfl fun i _ => by simp [h, i.2]
                  rw [h1, hsum_h']; simp [h, Fin.last, Nat.sub_add_cancel har]
                · simp [h, Fin.last]
                · funext i; simp [h, i.2]
              · intro h hh
                rw [Fin.prod_univ_castSucc, mul_comm, (Finset.mem_filter.mp hh).2]
            rw [Finset.sum_congr rfl hstep, Fin.sum_univ_castSucc, add_comm (∑ i : Fin d, lam i.castSucc)]
            have hconv := single_bucket_pois_to_binom (hlam (Fin.last d))
              (Finset.sum_nonneg (s := (Finset.univ : Finset (Fin d))) fun i _ => hlam i.castSucc) r (fun _ _ => (1 : ℝ))
            simp only [mul_one] at hconv
            rw [hconv, sum_signProdProb, mul_one]
        let eY : Fin (Fintype.card (Fin b × Bool)) ≃ Fin b × Bool := (Fintype.equivFin (Fin b × Bool)).symm
        have h1 := hgen (fun i => t * p (eY i)) (fun i => mul_nonneg ht.le (hp_nn (eY i))) r
        have hsum_t : ∑ i : Fin (Fintype.card (Fin b × Bool)), t * p (eY i) = t := by
          rw [← Finset.mul_sum, Equiv.sum_comp eY p, hp1, mul_one]
        rw [hsum_t] at h1
        rw [← h1]
        refine Finset.sum_bij (fun h _ => fun i => h (eY i)) ?_ ?_ ?_ ?_
        · intro h hh
          refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
            Fintype.mem_piFinset.mp (Finset.mem_filter.mp hh).1 (eY i), ?_⟩
          rw [Equiv.sum_comp eY h]; exact (Finset.mem_filter.mp hh).2
        · intro h1 _ h2 _ heq; funext y; simpa using congrFun heq (eY.symm y)
        · intro h' hh'
          refine ⟨fun y => h' (eY.symm y), Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun y =>
            Fintype.mem_piFinset.mp (Finset.mem_filter.mp hh').1 (eY.symm y), ?_⟩, by funext i; simp⟩
          rw [Equiv.sum_comp eY.symm h']; exact (Finset.mem_filter.mp hh').2
        · intro h _; rw [Equiv.prod_comp eY (fun y => poisPMF (t * p y) (h y))]
      let boxM : Finset (Fin b × Bool → ℕ) :=
        Fintype.piFinset fun _ : Fin b × Bool => Finset.range (m + 1)
      rw [tsum_eq_sum (s := boxM)]
      · rw [← Finset.sum_filter]
        rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (m + 1)) (g := fun h : Fin b × Bool → ℕ => ∑ y, h y)
          (fun h hh => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hh).2))]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        rw [← hr_eq r]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext h; simp only [Finset.mem_filter, boxM, Fintype.mem_piFinset, Finset.mem_range]
        constructor
        · rintro ⟨⟨_, _⟩, hsum⟩
          refine ⟨fun y => ?_, hsum⟩
          have hle := Finset.single_le_sum (f := h) (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
          omega
        · rintro ⟨hall, hsum⟩
          exact ⟨⟨fun y => by have := hall y; omega, by omega⟩, hsum⟩
      · intro h hh
        refine if_neg fun hle => hh (Fintype.mem_piFinset.mpr fun y => Finset.mem_range.mpr ?_)
        have h1 := Finset.single_le_sum (f := h) (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)
        omega
    -- Now `Pr[∑ h > m] = 1 - ∑_{r ≤ m} poisPMF t r = ∑'_{r > m} poisPMF t r ≤ 1 / t`!
    have hpmf_h : HasSum (fun h : Fin b × Bool → ℕ => ∏ y : Fin b × Bool, poisPMF (t * p y) (h y)) 1 := by
      let eY : Fin (Fintype.card (Fin b × Bool)) ≃ Fin b × Bool := (Fintype.equivFin (Fin b × Bool)).symm
      let eFun : (Fin (Fintype.card (Fin b × Bool)) → ℕ) ≃ (Fin b × Bool → ℕ) := Equiv.arrowCongr eY (Equiv.refl ℕ)
      rw [← eFun.hasSum_iff]
      have h1 := hasSum_fin_prod_pmf (fun r => poisPMF (t * p (eY r)))
        (fun r => poisPMF_nonneg (mul_nonneg ht.le (hp_nn (eY r))))
        (fun r => hasSum_poisPMF (t * p (eY r)))
      refine h1.congr_fun fun a => ?_
      simp only [Function.comp_apply, eFun, Equiv.arrowCongr_apply, Equiv.refl_apply]
      rw [← Equiv.prod_comp eY]; refine Finset.prod_congr rfl fun r _ => by simp
    have hs1 : Summable (fun h : Fin b × Bool → ℕ => if ∑ y, h y ≤ m then ∏ y, poisPMF (t * p y) (h y) else 0) :=
      Summable.of_nonneg_of_le (fun h => by split_ifs <;> [exact Finset.prod_nonneg fun y _ => poisPMF_nonneg (mul_nonneg ht.le (hp_nn y)) _; exact le_rfl])
        (fun h => by split_ifs <;> [exact le_rfl; exact Finset.prod_nonneg fun y _ => poisPMF_nonneg (mul_nonneg ht.le (hp_nn y)) _]) hpmf_h.summable
    have hs2 : Summable (fun h : Fin b × Bool → ℕ => if m < ∑ y, h y then ∏ y, poisPMF (t * p y) (h y) else 0) :=
      Summable.of_nonneg_of_le (fun h => by split_ifs <;> [exact Finset.prod_nonneg fun y _ => poisPMF_nonneg (mul_nonneg ht.le (hp_nn y)) _; exact le_rfl])
        (fun h => by split_ifs <;> [exact le_rfl; exact Finset.prod_nonneg fun y _ => poisPMF_nonneg (mul_nonneg ht.le (hp_nn y)) _]) hpmf_h.summable
    have hadd1 : (∑' h : Fin b × Bool → ℕ, if ∑ y, h y ≤ m then ∏ y, poisPMF (t * p y) (h y) else 0) +
        (∑' h : Fin b × Bool → ℕ, if m < ∑ y, h y then ∏ y, poisPMF (t * p y) (h y) else 0) = 1 := by
      rw [← hs1.tsum_add hs2]
      have heq : (fun h : Fin b × Bool → ℕ =>
          (if ∑ y, h y ≤ m then ∏ y, poisPMF (t * p y) (h y) else 0) +
          (if m < ∑ y, h y then ∏ y, poisPMF (t * p y) (h y) else 0)) =
          fun h => ∏ y, poisPMF (t * p y) (h y) := by
        funext h; by_cases hle : ∑ y, h y ≤ m
        · rw [if_pos hle, if_neg (by omega), add_zero]
        · rw [if_neg hle, if_pos (by omega), zero_add]
      rw [heq, hpmf_h.tsum_eq]
    have hadd2 : (∑ r ∈ Finset.range (m + 1), poisPMF t r) + (∑' r : ℕ, if m < r then poisPMF t r else 0) = 1 := by
      have hsr : Summable (fun r : ℕ => if r ≤ m then poisPMF t r else 0) :=
        Summable.of_nonneg_of_le (fun r => by split_ifs <;> [exact poisPMF_nonneg ht.le r; exact le_rfl])
          (fun r => by split_ifs <;> [exact le_rfl; exact poisPMF_nonneg ht.le r]) (summable_poisPMF t)
      have hst : Summable (fun r : ℕ => if m < r then poisPMF t r else 0) :=
        Summable.of_nonneg_of_le (fun r => by split_ifs <;> [exact poisPMF_nonneg ht.le r; exact le_rfl])
          (fun r => by split_ifs <;> [exact le_rfl; exact poisPMF_nonneg ht.le r]) (summable_poisPMF t)
      have hfin : (∑ r ∈ Finset.range (m + 1), poisPMF t r) = ∑' r : ℕ, if r ≤ m then poisPMF t r else 0 := by
        rw [tsum_eq_sum (s := Finset.range (m + 1)) (fun r hr => if_neg (by simp [Finset.mem_range] at hr; omega))]
        refine Finset.sum_congr rfl fun r hr => (if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).symm
      rw [hfin, ← hsr.tsum_add hst]
      have heq : (fun r : ℕ => (if r ≤ m then poisPMF t r else 0) + (if m < r then poisPMF t r else 0)) = poisPMF t := by
        funext r; by_cases hle : r ≤ m
        · rw [if_pos hle, if_neg (by omega), add_zero]
        · rw [if_neg hle, if_pos (by omega), zero_add]
      rw [heq, (hasSum_poisPMF t).tsum_eq]
    have htail := pois_upper_tail_chebyshev ht hm
    linarith
  have hovP_le : (∑' q : (Fin b × Bool → ℕ) × (Fin b × Bool → ℕ), if m < ∑ y, q.1 y then poisPQ q else 0) ≤ 1 / t := by
    have hfact : (∑' q : (Fin b × Bool → ℕ) × (Fin b × Bool → ℕ), if m < ∑ y, q.1 y then poisPQ q else 0) =
        (∑' hP : Fin b × Bool → ℕ, if m < ∑ y, hP y then ∏ y, poisPMF (t * pY y) (hP y) else 0) * 1 := by
      have hsP : Summable (fun hP : Fin b × Bool → ℕ => if m < ∑ y, hP y then ∏ y, poisPMF (t * pY y) (hP y) else 0) :=
        Summable.of_nonneg_of_le (fun h => by split_ifs <;> [exact Finset.prod_nonneg fun y _ => poisPMF_nonneg (mul_nonneg ht.le (hpY_nn y)) _; exact le_rfl])
          (fun h => by split_ifs <;> [exact le_rfl; exact Finset.prod_nonneg fun y _ => poisPMF_nonneg (mul_nonneg ht.le (hpY_nn y)) _]) hpoisP_has.summable
      have hprod := hasSum_prod_mul hsP.hasSum hpoisQ_has
        (fun h => by split_ifs <;> [exact Finset.prod_nonneg fun y _ => poisPMF_nonneg (mul_nonneg ht.le (hpY_nn y)) _; exact le_rfl])
        (fun h => Finset.prod_nonneg fun y _ => poisPMF_nonneg (mul_nonneg ht.le (hqY_nn y)) _)
      exact (hprod.congr_fun fun q => by unfold poisPQ; split_ifs <;> ring).tsum_eq
    rw [hfact, mul_one]
    exact hov_le pY hpY_nn hpY_sum
  have hovQ_le : (∑' q : (Fin b × Bool → ℕ) × (Fin b × Bool → ℕ), if m < ∑ y, q.2 y then poisPQ q else 0) ≤ 1 / t := by
    have hfact : (∑' q : (Fin b × Bool → ℕ) × (Fin b × Bool → ℕ), if m < ∑ y, q.2 y then poisPQ q else 0) =
        1 * (∑' hQ : Fin b × Bool → ℕ, if m < ∑ y, hQ y then ∏ y, poisPMF (t * qY y) (hQ y) else 0) := by
      have hsQ : Summable (fun hQ : Fin b × Bool → ℕ => if m < ∑ y, hQ y then ∏ y, poisPMF (t * qY y) (hQ y) else 0) :=
        Summable.of_nonneg_of_le (fun h => by split_ifs <;> [exact Finset.prod_nonneg fun y _ => poisPMF_nonneg (mul_nonneg ht.le (hqY_nn y)) _; exact le_rfl])
          (fun h => by split_ifs <;> [exact le_rfl; exact Finset.prod_nonneg fun y _ => poisPMF_nonneg (mul_nonneg ht.le (hqY_nn y)) _]) hpoisQ_has.summable
      have hprod := hasSum_prod_mul hpoisP_has hsQ.hasSum
        (fun h => Finset.prod_nonneg fun y _ => poisPMF_nonneg (mul_nonneg ht.le (hpY_nn y)) _)
        (fun h => by split_ifs <;> [exact Finset.prod_nonneg fun y _ => poisPMF_nonneg (mul_nonneg ht.le (hqY_nn y)) _; exact le_rfl])
      exact (hprod.congr_fun fun q => by unfold poisPQ; split_ifs <;> ring).tsum_eq
    rw [hfact, one_mul]
    exact hov_le qY hqY_nn hqY_sum
  constructor
  · -- Lower bound: `ideal - rej ≤ ovP + ovQ ≤ 2 / t`
    rw [← hideal_eq, hrej_eq]
    have hdiff_le : (∑' q, if trialRejects (combine q.1 q.2) then poisPQ q else 0) -
        (∑' q, if (∑ y, q.1 y) ≤ m ∧ (∑ y, q.2 y) ≤ m ∧ trialRejects (combine q.1 q.2) then poisPQ q else 0) ≤
        (∑' q, if m < ∑ y, q.1 y then poisPQ q else 0) + (∑' q, if m < ∑ y, q.2 y then poisPQ q else 0) := by
      rw [← hsum_id.tsum_sub hsum_rej, ← hsum_ovP.tsum_add hsum_ovQ]
      refine (hsum_id.sub hsum_rej).tsum_le_tsum (fun q => ?_) (hsum_ovP.add hsum_ovQ)
      by_cases h1 : (∑ y, q.1 y) ≤ m <;> by_cases h2 : (∑ y, q.2 y) ≤ m <;>
        by_cases h3 : trialRejects (combine q.1 q.2)
      · have h1n : ¬ m < ∑ y, q.1 y := Nat.not_lt.mpr h1
        have h2n : ¬ m < ∑ y, q.2 y := Nat.not_lt.mpr h2
        simp only [h1, h2, h3, h1n, h2n, and_self, ↓reduceIte]; linarith [hpoisPQ_nn q]
      · have h1n : ¬ m < ∑ y, q.1 y := Nat.not_lt.mpr h1
        have h2n : ¬ m < ∑ y, q.2 y := Nat.not_lt.mpr h2
        simp only [h1, h2, h3, h1n, h2n, and_false, ↓reduceIte]; linarith [hpoisPQ_nn q]
      · have h1n : ¬ m < ∑ y, q.1 y := Nat.not_lt.mpr h1
        have h2' : m < ∑ y, q.2 y := Nat.lt_of_not_ge h2
        simp only [h1, h2, h3, h1n, h2', false_and, and_false, ↓reduceIte]; linarith [hpoisPQ_nn q]
      · have h1n : ¬ m < ∑ y, q.1 y := Nat.not_lt.mpr h1
        have h2' : m < ∑ y, q.2 y := Nat.lt_of_not_ge h2
        simp only [h1, h2, h3, h1n, h2', false_and, and_false, ↓reduceIte]; linarith [hpoisPQ_nn q]
      · have h1' : m < ∑ y, q.1 y := Nat.lt_of_not_ge h1
        have h2n : ¬ m < ∑ y, q.2 y := Nat.not_lt.mpr h2
        simp only [h1, h2, h3, h1', h2n, false_and, ↓reduceIte]; linarith [hpoisPQ_nn q]
      · have h1' : m < ∑ y, q.1 y := Nat.lt_of_not_ge h1
        have h2n : ¬ m < ∑ y, q.2 y := Nat.not_lt.mpr h2
        simp only [h1, h2, h3, h1', h2n, false_and, ↓reduceIte]; linarith [hpoisPQ_nn q]
      · have h1' : m < ∑ y, q.1 y := Nat.lt_of_not_ge h1
        have h2' : m < ∑ y, q.2 y := Nat.lt_of_not_ge h2
        simp only [h1, h2, h3, h1', h2', false_and, ↓reduceIte]; linarith [hpoisPQ_nn q]
      · have h1' : m < ∑ y, q.1 y := Nat.lt_of_not_ge h1
        have h2' : m < ∑ y, q.2 y := Nat.lt_of_not_ge h2
        simp only [h1, h2, h3, h1', h2', false_and, ↓reduceIte]; linarith [hpoisPQ_nn q]
    have h2t : (1 : ℝ) / t + 1 / t = 2 / t := by ring
    linarith
  · -- Upper bound: `rej ≤ ideal`
    rw [hrej_eq, ← hideal_eq]
    refine hsum_rej.tsum_le_tsum (fun q => ?_) hsum_id
    by_cases h1 : (∑ y, q.1 y) ≤ m ∧ (∑ y, q.2 y) ≤ m ∧ trialRejects (combine q.1 q.2)
    · rw [if_pos h1, if_pos h1.2.2]
    · rw [if_neg h1]; split_ifs <;> [exact hpoisPQ_nn q; exact le_rfl]

/-- **`R`-trial independent repetition of the signed-count NI protocol.** -/
private noncomputable def repRNIProtocol {k b m : ℕ} (R : ℕ) (hb : 1 ≤ b) {t : ℝ} (ht : 0 < t) :
    NIProtocol k (R * m) (Fin b × Bool) := by
  classical
  let U1 := Equiv.Perm (Fin k) × (Fin k → Bool) × Fin (m + 2) × Fin (m + 2)
  let w1 : U1 → ℝ := fun u =>
    ((Fintype.card (Equiv.Perm (Fin k)) : ℝ) * (Fintype.card (Fin k → Bool) : ℝ))⁻¹ *
      (truncPoisWeight t m u.2.2.1 * truncPoisWeight t m u.2.2.2)
  have hw1_nn : ∀ u : U1, 0 ≤ w1 u := fun u =>
    mul_nonneg (by positivity) (mul_nonneg (truncPoisWeight_nonneg ht.le m u.2.2.1) (truncPoisWeight_nonneg ht.le m u.2.2.2))
  have hw1_sum : ∑ u : U1, w1 u = 1 := by
    have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin k)) : ℝ) := by
      rw [Fintype.card_perm, Fintype.card_fin]; positivity
    have hsig_pos : (0 : ℝ) < (Fintype.card (Fin k → Bool) : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; positivity
    simp only [U1, Fintype.sum_prod_type, w1]
    simp_rw [← Finset.mul_sum, sum_truncPoisWeight t m, mul_one]
    simp [Finset.sum_const, nsmul_eq_mul, sum_truncPoisWeight t m]
    field_simp [hperm_pos.ne', hsig_pos.ne']
  -- Product PMF on `Fin R → U1`
  let μR : PMF (Fin R → U1) :=
    ⟨fun u : Fin R → U1 => ENNReal.ofReal (∏ r : Fin R, w1 (u r)), by
      have hsum : ∑ u : Fin R → U1, ENNReal.ofReal (∏ r : Fin R, w1 (u r)) = 1 := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ => Finset.prod_nonneg fun r _ => hw1_nn (u r)),
          ← Fintype.prod_sum, Finset.prod_eq_one (fun _ _ => hw1_sum), ENNReal.ofReal_one]
      rw [← hsum]; exact hasSum_fintype _⟩
  let eIdx : Fin (R * m) ≃ Fin R × Fin m := finProdFinEquiv.symm
  exact
    { U := Fin R → U1
      μ := μR
      prot := fun u =>
        { encP := fun i x =>
            let r := (eIdx i).1
            (detSignedTrial (permBucket hb (u r).1) (u r).2.1 (u r).2.2.1 (u r).2.2.2).encP (eIdx i).2 x
          encQ := fun i y =>
            let r := (eIdx i).1
            (detSignedTrial (permBucket hb (u r).1) (u r).2.1 (u r).2.2.1 (u r).2.2.2).encQ (eIdx i).2 y
          decide := fun mP mQ =>
            decide (∀ r : Fin R,
              (detSignedTrial (permBucket hb (u r).1) (u r).2.1 (u r).2.2.1 (u r).2.2.2).decide
                (fun s => mP (eIdx.symm (r, s))) (fun s => mQ (eIdx.symm (r, s))) = true) } }

/-- Helper: product acceptance probability of `R` independent deterministic NI protocols
    combined by conjunction over `Fin R`. Keeping `R` abstract avoids `Fin 100` unfolding. -/
private lemma repR_det_acceptProb {k m R : ℕ} {Y : Type} [Fintype Y]
    (prot : Fin R → DetNIProtocol k m Y) (P Q : Dist k) :
    let eIdx : Fin (R * m) ≃ Fin R × Fin m := finProdFinEquiv.symm
    (DetNIProtocol.acceptProb
      { encP := fun i x => (prot (eIdx i).1).encP (eIdx i).2 x
        encQ := fun i y => (prot (eIdx i).1).encQ (eIdx i).2 y
        decide := fun mP mQ =>
          decide (∀ r : Fin R, (prot r).decide (fun s => mP (eIdx.symm (r, s))) (fun s => mQ (eIdx.symm (r, s))) = true) }
      P Q) =
    ∏ r : Fin R, (prot r).acceptProb P Q := by
  classical
  intro eIdx
  unfold DetNIProtocol.acceptProb
  let eXY : ((Fin (R * m) → Fin k) × (Fin (R * m) → Fin k)) ≃
      (Fin R → (Fin m → Fin k) × (Fin m → Fin k)) :=
    { toFun := fun xy r => (fun s => xy.1 (eIdx.symm (r, s)), fun s => xy.2 (eIdx.symm (r, s)))
      invFun := fun z => (fun i => (z (eIdx i).1).1 (eIdx i).2, fun i => (z (eIdx i).1).2 (eIdx i).2)
      left_inv := fun xy => by ext i <;> simp
      right_inv := fun z => by funext r; ext s <;> simp }
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eXY.symm]
  have hterm : ∀ z : Fin R → (Fin m → Fin k) × (Fin m → Fin k),
      prodProb P (eXY.symm z).1 * prodProb Q (eXY.symm z).2 *
        (if (decide (∀ r : Fin R,
            (prot r).decide
              (fun s => (prot (eIdx (eIdx.symm (r, s))).1).encP (eIdx (eIdx.symm (r, s))).2 ((eXY.symm z).1 (eIdx.symm (r, s))))
              (fun s => (prot (eIdx (eIdx.symm (r, s))).1).encQ (eIdx (eIdx.symm (r, s))).2 ((eXY.symm z).2 (eIdx.symm (r, s)))) = true) = true)
         then (1 : ℝ) else 0) =
      ∏ r : Fin R,
        prodProb P (z r).1 * prodProb Q (z r).2 *
          (if (prot r).decide (fun s => (prot r).encP s ((z r).1 s)) (fun s => (prot r).encQ s ((z r).2 s)) = true
           then (1 : ℝ) else 0) := by
    intro z
    have hprodP : prodProb P (eXY.symm z).1 = ∏ r : Fin R, prodProb P (z r).1 := by
      unfold prodProb
      rw [← Equiv.prod_comp eIdx.symm, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun s _ => by
        simp only [eXY, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]
    have hprodQ : prodProb Q (eXY.symm z).2 = ∏ r : Fin R, prodProb Q (z r).2 := by
      unfold prodProb
      rw [← Equiv.prod_comp eIdx.symm, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun r _ => Finset.prod_congr rfl fun s _ => by
        simp only [eXY, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]
    have hdec_iff : (decide (∀ r : Fin R,
        (prot r).decide
          (fun s => (prot (eIdx (eIdx.symm (r, s))).1).encP (eIdx (eIdx.symm (r, s))).2 ((eXY.symm z).1 (eIdx.symm (r, s))))
          (fun s => (prot (eIdx (eIdx.symm (r, s))).1).encQ (eIdx (eIdx.symm (r, s))).2 ((eXY.symm z).2 (eIdx.symm (r, s)))) = true) = true) ↔
        (∀ r : Fin R, (prot r).decide (fun s => (prot r).encP s ((z r).1 s)) (fun s => (prot r).encQ s ((z r).2 s)) = true) := by
      rw [decide_eq_true_iff]
      simp only [eXY, Equiv.coe_fn_symm_mk, Equiv.apply_symm_apply]
    by_cases hall : ∀ r : Fin R, (prot r).decide (fun s => (prot r).encP s ((z r).1 s)) (fun s => (prot r).encQ s ((z r).2 s)) = true
    · rw [if_pos (hdec_iff.mpr hall), mul_one, hprodP, hprodQ, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => by rw [if_pos (hall r), mul_one]
    · rw [if_neg (fun h => hall (hdec_iff.mp h)), mul_zero]
      push Not at hall
      rcases hall with ⟨r0, hr0⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ r0) (by rw [if_neg hr0, mul_zero])).symm
  have hsum_eq : (∑ z : Fin R → (Fin m → Fin k) × (Fin m → Fin k),
      prodProb P (eXY.symm z).1 * prodProb Q (eXY.symm z).2 *
        (if (decide (∀ r : Fin R,
            (prot r).decide
              (fun s => (prot (eIdx (eIdx.symm (r, s))).1).encP (eIdx (eIdx.symm (r, s))).2 ((eXY.symm z).1 (eIdx.symm (r, s))))
              (fun s => (prot (eIdx (eIdx.symm (r, s))).1).encQ (eIdx (eIdx.symm (r, s))).2 ((eXY.symm z).2 (eIdx.symm (r, s)))) = true) = true)
         then (1 : ℝ) else 0)) =
      ∑ z : Fin R → (Fin m → Fin k) × (Fin m → Fin k),
        ∏ r : Fin R,
          prodProb P (z r).1 * prodProb Q (z r).2 *
            (if (prot r).decide (fun s => (prot r).encP s ((z r).1 s)) (fun s => (prot r).encQ s ((z r).2 s)) = true
             then (1 : ℝ) else 0) :=
    Finset.sum_congr rfl fun z _ => hterm z
  change (∑ z : Fin R → (Fin m → Fin k) × (Fin m → Fin k), _) = _
  rw [hsum_eq, ← Fintype.prod_sum (fun r (xy : (Fin m → Fin k) × (Fin m → Fin k)) =>
    prodProb P xy.1 * prodProb Q xy.2 *
      (if (prot r).decide (fun s => (prot r).encP s (xy.1 s)) (fun s => (prot r).encQ s (xy.2 s)) = true
       then (1 : ℝ) else 0))]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [Fintype.sum_prod_type]

/-- Exact acceptance probability of `repRNIProtocol` is `(1 - avgTrialRej)^R`. -/
private lemma repRNIProtocol_acceptProb {k b m : ℕ} (R : ℕ) (hb : 1 ≤ b) {t : ℝ} (ht : 0 < t)
    (P Q : Dist k) :
    (repRNIProtocol (k := k) (b := b) (m := m) R hb ht).acceptProb P Q =
    (1 - (∑ π : Equiv.Perm (Fin k), ∑ σ : Fin k → Bool,
            ∑ nP : Fin (m + 2), ∑ nQ : Fin (m + 2),
              truncPoisWeight t m nP * truncPoisWeight t m nQ *
                (1 - (detSignedTrial (permBucket hb π) σ nP nQ).acceptProb P Q)) /
          ((Fintype.card (Equiv.Perm (Fin k)) : ℝ) * (Fintype.card (Fin k → Bool) : ℝ))) ^ R := by
  classical
  unfold NIProtocol.acceptProb repRNIProtocol
  dsimp only
  rw [tsum_fintype]
  let U1 := Equiv.Perm (Fin k) × (Fin k → Bool) × Fin (m + 2) × Fin (m + 2)
  let w1 : U1 → ℝ := fun u =>
    ((Fintype.card (Equiv.Perm (Fin k)) : ℝ) * (Fintype.card (Fin k → Bool) : ℝ))⁻¹ *
      (truncPoisWeight t m u.2.2.1 * truncPoisWeight t m u.2.2.2)
  have hw1_nn : ∀ u : U1, 0 ≤ w1 u := fun u =>
    mul_nonneg (by positivity) (mul_nonneg (truncPoisWeight_nonneg ht.le m u.2.2.1) (truncPoisWeight_nonneg ht.le m u.2.2.2))
  let eIdx : Fin (R * m) ≃ Fin R × Fin m := finProdFinEquiv.symm
  have hdet_prod : ∀ u : Fin R → U1,
      (DetNIProtocol.acceptProb
        { encP := fun i x =>
            let r := (eIdx i).1
            (detSignedTrial (permBucket hb (u r).1) (u r).2.1 (u r).2.2.1 (u r).2.2.2).encP (eIdx i).2 x
          encQ := fun i y =>
            let r := (eIdx i).1
            (detSignedTrial (permBucket hb (u r).1) (u r).2.1 (u r).2.2.1 (u r).2.2.2).encQ (eIdx i).2 y
          decide := fun mP mQ =>
            decide (∀ r : Fin R,
              (detSignedTrial (permBucket hb (u r).1) (u r).2.1 (u r).2.2.1 (u r).2.2.2).decide
                (fun s => mP (eIdx.symm (r, s))) (fun s => mQ (eIdx.symm (r, s))) = true) } P Q) =
      ∏ r : Fin R, (detSignedTrial (permBucket hb (u r).1) (u r).2.1 (u r).2.2.1 (u r).2.2.2).acceptProb P Q :=
    fun u => repR_det_acceptProb (fun r => detSignedTrial (permBucket hb (u r).1) (u r).2.1 (u r).2.2.1 (u r).2.2.2) P Q
  have htoReal : ∀ u : Fin R → U1,
      (ENNReal.ofReal (∏ r : Fin R, w1 (u r))).toReal = ∏ r : Fin R, w1 (u r) :=
    fun u => ENNReal.toReal_ofReal (Finset.prod_nonneg fun r _ => hw1_nn (u r))
  have hrew : (∑ u : Fin R → U1, (ENNReal.ofReal (∏ r : Fin R, w1 (u r))).toReal *
      (DetNIProtocol.acceptProb
        { encP := fun i x =>
            let r := (eIdx i).1
            (detSignedTrial (permBucket hb (u r).1) (u r).2.1 (u r).2.2.1 (u r).2.2.2).encP (eIdx i).2 x
          encQ := fun i y =>
            let r := (eIdx i).1
            (detSignedTrial (permBucket hb (u r).1) (u r).2.1 (u r).2.2.1 (u r).2.2.2).encQ (eIdx i).2 y
          decide := fun mP mQ =>
            decide (∀ r : Fin R,
              (detSignedTrial (permBucket hb (u r).1) (u r).2.1 (u r).2.2.1 (u r).2.2.2).decide
                (fun s => mP (eIdx.symm (r, s))) (fun s => mQ (eIdx.symm (r, s))) = true) } P Q)) =
      ∑ u : Fin R → U1, ∏ r : Fin R, w1 (u r) *
        (detSignedTrial (permBucket hb (u r).1) (u r).2.1 (u r).2.2.1 (u r).2.2.2).acceptProb P Q :=
    Finset.sum_congr rfl fun u _ => by rw [htoReal u, hdet_prod u, ← Finset.prod_mul_distrib]
  change (∑ u : Fin R → U1, (ENNReal.ofReal (∏ r : Fin R, w1 (u r))).toReal * _) = _
  rw [hrew]
  rw [← Fintype.prod_sum (fun (_ : Fin R) (u1 : U1) =>
    w1 u1 * (detSignedTrial (permBucket hb u1.1) u1.2.1 u1.2.2.1 u1.2.2.2).acceptProb P Q),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  -- Evaluate `∑ u1 : U1, w1 u1 * (detSignedTrial u1).acceptProb P Q = 1 - avgTrialRej`
  have h1 : ∑ u1 : U1, w1 u1 = 1 := by
    have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin k)) : ℝ) := by
      rw [Fintype.card_perm, Fintype.card_fin]; positivity
    have hsig_pos : (0 : ℝ) < (Fintype.card (Fin k → Bool) : ℝ) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; positivity
    simp only [U1, Fintype.sum_prod_type, w1]
    simp_rw [← Finset.mul_sum, sum_truncPoisWeight t m, mul_one]
    simp [Finset.sum_const, nsmul_eq_mul, sum_truncPoisWeight t m]
    field_simp [hperm_pos.ne', hsig_pos.ne']
  have hsub : 1 - ∑ u1 : U1, w1 u1 * (detSignedTrial (permBucket hb u1.1) u1.2.1 u1.2.2.1 u1.2.2.2).acceptProb P Q =
      ∑ u1 : U1, w1 u1 * (1 - (detSignedTrial (permBucket hb u1.1) u1.2.1 u1.2.2.1 u1.2.2.2).acceptProb P Q) := by
    rw [← h1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u1 _ => by rw [h1]; ring
  have hrhs : ∑ u1 : U1, w1 u1 * (1 - (detSignedTrial (permBucket hb u1.1) u1.2.1 u1.2.2.1 u1.2.2.2).acceptProb P Q) =
      (∑ π : Equiv.Perm (Fin k), ∑ σ : Fin k → Bool,
        ∑ nP : Fin (m + 2), ∑ nQ : Fin (m + 2),
          truncPoisWeight t m nP * truncPoisWeight t m nQ *
            (1 - (detSignedTrial (permBucket hb π) σ nP nQ).acceptProb P Q)) /
      ((Fintype.card (Equiv.Perm (Fin k)) : ℝ) * (Fintype.card (Fin k → Bool) : ℝ)) := by
    simp only [U1, Fintype.sum_prod_type, w1, div_eq_inv_mul, mul_assoc]
    simp_rw [← Finset.mul_sum]
  linarith

/-- Helper: validity of `rep100NIProtocol` whenever `2e5 ≤ t`, `2 * t ≤ m`, and avg ideal `H1` rejection `≥ 3/80`. -/
private lemma rep100NIProtocol_valid {k b m : ℕ} (hb : 1 ≤ b) {ε t : ℝ} (ht_big : 2e5 ≤ t) (hm : 2 * t ≤ (m : ℝ))
    (hH1 : ∀ P Q : Dist k, ε ≤ tvDist P Q →
      (3 / 80 : ℝ) ≤
        (∑ π : Equiv.Perm (Fin k), ∑ σ : Fin k → Bool,
          idealRejectProb P Q (permBucket hb π) σ t) /
        ((Fintype.card (Equiv.Perm (Fin k)) : ℝ) * (Fintype.card (Fin k → Bool) : ℝ))) :
    IsValidTester (repRNIProtocol (k := k) (b := b) (m := m) 100 hb (by linarith : 0 < t)).acceptProb ε := by
  have ht : 0 < t := by linarith
  have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin k)) : ℝ) := by
    rw [Fintype.card_perm, Fintype.card_fin]; positivity
  have hsig_pos : (0 : ℝ) < (Fintype.card (Fin k → Bool) : ℝ) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; positivity
  have hden_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin k)) : ℝ) * (Fintype.card (Fin k → Bool) : ℝ) :=
    mul_pos hperm_pos hsig_pos
  constructor
  · -- Completeness: `acceptProb P P ≥ (1 - 2e-4)^100 ≥ 2/3`
    intro P
    rw [repRNIProtocol_acceptProb 100 hb ht P P]
    set avgRej := (∑ π : Equiv.Perm (Fin k), ∑ σ : Fin k → Bool,
        ∑ nP : Fin (m + 2), ∑ nQ : Fin (m + 2),
          truncPoisWeight t m nP * truncPoisWeight t m nQ *
            (1 - (detSignedTrial (permBucket hb π) σ nP nQ).acceptProb P P)) /
      ((Fintype.card (Equiv.Perm (Fin k)) : ℝ) * (Fintype.card (Fin k → Bool) : ℝ))
    have havg_le : avgRej ≤ 2e-4 := by
      rw [div_le_iff₀ hden_pos]
      calc
        _ ≤ ∑ _π : Equiv.Perm (Fin k), ∑ _σ : Fin k → Bool, (2e-4 : ℝ) := by
          refine Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun σ _ => ?_
          have h1 := (singleTrial_rejectProb_bounds P P (permBucket hb π) σ ht hm).2
          have h2 := idealRejectProb_H0_le P (permBucket hb π) σ ht
          linarith
        _ = 2e-4 * ((Fintype.card (Equiv.Perm (Fin k)) : ℝ) * (Fintype.card (Fin k → Bool) : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hnum : (2 / 3 : ℝ) ≤ (1 - 2e-4 : ℝ) ^ 100 := by norm_num
    have hpow : (1 - 2e-4 : ℝ) ^ 100 ≤ (1 - avgRej) ^ 100 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 100
    linarith
  · -- Soundness: `acceptProb P Q ≤ (1 - 37/1000)^100 ≤ 1/3`
    intro P Q hPQ
    rw [repRNIProtocol_acceptProb 100 hb ht P Q]
    set avgRej := (∑ π : Equiv.Perm (Fin k), ∑ σ : Fin k → Bool,
        ∑ nP : Fin (m + 2), ∑ nQ : Fin (m + 2),
          truncPoisWeight t m nP * truncPoisWeight t m nQ *
            (1 - (detSignedTrial (permBucket hb π) σ nP nQ).acceptProb P Q)) /
      ((Fintype.card (Equiv.Perm (Fin k)) : ℝ) * (Fintype.card (Fin k → Bool) : ℝ))
    have havg_le1 : avgRej ≤ 1 := by
      rw [div_le_one hden_pos]
      calc
        _ ≤ ∑ _π : Equiv.Perm (Fin k), ∑ _σ : Fin k → Bool, (1 : ℝ) := by
          refine Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun σ _ => ?_
          calc
            _ ≤ ∑ nP : Fin (m + 2), ∑ nQ : Fin (m + 2), truncPoisWeight t m nP * truncPoisWeight t m nQ * 1 := by
              refine Finset.sum_le_sum fun nP _ => Finset.sum_le_sum fun nQ _ => ?_
              apply mul_le_mul_of_nonneg_left _ (mul_nonneg (truncPoisWeight_nonneg ht.le m nP) (truncPoisWeight_nonneg ht.le m nQ))
              linarith [(detSignedTrial (permBucket hb π) σ nP nQ).acceptProb_nonneg P Q]
            _ = 1 := by
              simp_rw [mul_one, ← Finset.mul_sum, sum_truncPoisWeight t m, mul_one]
              exact sum_truncPoisWeight t m
        _ = (Fintype.card (Equiv.Perm (Fin k)) : ℝ) * (Fintype.card (Fin k → Bool) : ℝ) := by simp
    have havg_ge : (37 / 1000 : ℝ) ≤ avgRej := by
      have h2t : 2 / t ≤ 1 / 100000 := by
        rw [div_le_div_iff₀ ht (by norm_num)]; linarith
      have hid := hH1 P Q hPQ
      have hsub : (∑ π : Equiv.Perm (Fin k), ∑ σ : Fin k → Bool,
          (idealRejectProb P Q (permBucket hb π) σ t - 2 / t)) /
          ((Fintype.card (Equiv.Perm (Fin k)) : ℝ) * (Fintype.card (Fin k → Bool) : ℝ)) ≤ avgRej := by
        apply div_le_div_of_nonneg_right _ hden_pos.le
        exact Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun σ _ =>
          (singleTrial_rejectProb_bounds P Q (permBucket hb π) σ ht hm).1
      have hsimp : (∑ π : Equiv.Perm (Fin k), ∑ σ : Fin k → Bool,
          (idealRejectProb P Q (permBucket hb π) σ t - 2 / t)) /
          ((Fintype.card (Equiv.Perm (Fin k)) : ℝ) * (Fintype.card (Fin k → Bool) : ℝ)) =
          (∑ π : Equiv.Perm (Fin k), ∑ σ : Fin k → Bool, idealRejectProb P Q (permBucket hb π) σ t) /
            ((Fintype.card (Equiv.Perm (Fin k)) : ℝ) * (Fintype.card (Fin k → Bool) : ℝ)) - 2 / t := by
        simp_rw [Finset.sum_sub_distrib, sub_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        congr 1; field_simp [hperm_pos.ne', hsig_pos.ne']
      linarith
    have hnum : (1 - 37 / 1000 : ℝ) ^ 100 ≤ 1 / 3 := by norm_num
    have hpow : (1 - avgRej) ^ 100 ≤ (1 - 37 / 1000 : ℝ) ^ 100 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 100
    linarith

/-- **Theorem 2 (Non-Interactive Signed-Count Achievability — `ℓ`-bit case)**:
    For all `k ≥ 3`, `ε ∈ (0, 1)`, and `ℓ ∈ [1, log₂ k)`, there exists a valid fixed-length
    `ℓ`-bit NI closeness tester with `n ≤ C₀ · max(A(k, ε, ℓ), B(k, ε))`, where `C₀ = 8.04 × 10⁷`. -/
theorem theorem_ni_ub_comm {k : ℕ} (hk : 3 ≤ k) {ε ℓ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ < Real.log (k : ℝ) / Real.log 2) :
    ∃ n : ℕ, (n : ℝ) ≤ C0 * max (scaleA k ε ℓ) (scaleB k ε) ∧ ValidNI k ε (fixedBudget ℓ) n := by
  let b : ℕ := 2 ^ (Nat.floor ℓ - 1)
  have hb1 : 1 ≤ b := Nat.one_le_pow _ _ (by norm_num)
  have hfl1 : 1 ≤ Nat.floor ℓ := Nat.le_floor (by exact_mod_cast hℓ1)
  have h2b_eq : 2 * b = fixedBudget ℓ := by
    unfold fixedBudget
    have : 2 * 2 ^ (Nat.floor ℓ - 1) = 2 ^ (Nat.floor ℓ - 1 + 1) := by rw [pow_succ']
    rw [this, Nat.sub_add_cancel hfl1]
  have hbk : b ≤ (k - 1) / 2 := by
    have h2fl : ((2 ^ Nat.floor ℓ : ℕ) : ℝ) < (k : ℝ) := by
      have hfl_le : (Nat.floor ℓ : ℝ) ≤ ℓ := Nat.floor_le (by linarith)
      have hlt : (Nat.floor ℓ : ℝ) < Real.log (k : ℝ) / Real.log 2 := lt_of_le_of_lt hfl_le hℓk
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hmul : (Nat.floor ℓ : ℝ) * Real.log 2 < Real.log (k : ℝ) := (lt_div_iff₀ hlog2).mp hlt
      have hexp := Real.exp_lt_exp.mpr hmul
      rw [Real.exp_log (by positivity : (0 : ℝ) < (k : ℝ))] at hexp
      have hpow : Real.exp ((Nat.floor ℓ : ℝ) * Real.log 2) = ((2 ^ Nat.floor ℓ : ℕ) : ℝ) := by
        rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]; push_cast; rfl
      linarith
    have h2b_lt : 2 * b < k := by
      have : ((2 * b : ℕ) : ℝ) < (k : ℝ) := by rw [h2b_eq]; exact h2fl
      exact_mod_cast this
    omega
  let t : ℝ := 2e5 * (scaleA k ε ℓ + scaleB k ε)
  have hA_ge1 : (1 : ℝ) ≤ scaleA k ε ℓ := by
    unfold scaleA
    have h2ℓ_lt_k : (2 : ℝ) ^ ℓ < (k : ℝ) := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hmul : ℓ * Real.log 2 < Real.log (k : ℝ) := (lt_div_iff₀ hlog2).mp hℓk
      have hexp := Real.exp_lt_exp.mpr hmul
      rw [Real.exp_log (by positivity : (0 : ℝ) < (k : ℝ)), mul_comm,
        ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at hexp
      exact hexp
    have hsq : Real.sqrt ((2 : ℝ) ^ ℓ) ≤ (k : ℝ) := by
      have h1 : Real.sqrt ((2 : ℝ) ^ ℓ) ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt h2ℓ_lt_k.le
      have h2 : Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (k : ℝ)), Real.sqrt_nonneg (k : ℝ)]
      linarith
    have hpow_half : (2 : ℝ) ^ (ℓ / 2) = Real.sqrt ((2 : ℝ) ^ ℓ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    rw [one_le_div (by positivity), hpow_half]
    nlinarith [Real.sqrt_nonneg ((2 : ℝ) ^ ℓ)]
  have hB_nn : 0 ≤ scaleB k ε := by
    unfold scaleB
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) (Real.rpow_nonneg (by linarith) _))
      (Real.rpow_nonneg hε0.le _)
  have ht_big : 2e5 ≤ t := by dsimp only [t]; linarith
  let m : ℕ := Nat.ceil (2 * t)
  have hm_ge : 2 * t ≤ (m : ℝ) := Nat.le_ceil (2 * t)
  have hm_lt : (m : ℝ) < 2 * t + 1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨100 * m, ?_, ?_⟩
  · -- `100 * m ≤ 8.04e7 * max A B`
    have hAB : scaleA k ε ℓ + scaleB k ε ≤ 2 * max (scaleA k ε ℓ) (scaleB k ε) := by
      linarith [le_max_left (scaleA k ε ℓ) (scaleB k ε), le_max_right (scaleA k ε ℓ) (scaleB k ε)]
    have hmax1 : (1 : ℝ) ≤ max (scaleA k ε ℓ) (scaleB k ε) := le_trans hA_ge1 (le_max_left _ _)
    push_cast; unfold C0; dsimp only [t] at hm_lt
    nlinarith
  · refine ⟨Fin b × Bool, inferInstance, ?_, repRNIProtocol (k := k) (b := b) (m := m) 100 hb1 (by linarith : 0 < t), ?_⟩
    · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm, h2b_eq]
    · exact rep100NIProtocol_valid hb1 ht_big hm_ge fun P Q hPQ =>
        avg_idealRejectProb_H1_ge_comm hk hb1 hbk hε0 hε1 hℓ1 hℓk rfl rfl P Q hPQ

/-- **Theorem 2 (Centralized Signed-Count Achievability)**:
    For all `k ≥ 2` and `ε ∈ (0, 1)`, there exists a valid centralized closeness tester with
    `n ≤ C₀ · max(√k / ε², B(k, ε))`, where `C₀ = 8.04 × 10⁷`. -/
theorem theorem_ni_ub_central {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ n : ℕ, (n : ℝ) ≤ C0 * max (Real.sqrt (k : ℝ) / ε ^ 2) (scaleB k ε) ∧ ValidCentral k ε n := by
  have hk1 : 1 ≤ k := by omega
  let t : ℝ := 2e5 * (Real.sqrt (k : ℝ) / ε ^ 2 + scaleB k ε)
  have hsk_ge1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) / ε ^ 2 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hk1)
    have hε2 : ε ^ 2 ≤ 1 := by nlinarith
    rw [one_le_div (by positivity)]; linarith
  have hB_nn : 0 ≤ scaleB k ε := by
    unfold scaleB
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _) (Real.rpow_nonneg (by linarith) _))
      (Real.rpow_nonneg hε0.le _)
  have ht_big : 2e5 ≤ t := by dsimp only [t]; linarith
  let m : ℕ := Nat.ceil (2 * t)
  have hm_ge : 2 * t ≤ (m : ℝ) := Nat.le_ceil (2 * t)
  have hm_lt : (m : ℝ) < 2 * t + 1 := Nat.ceil_lt_add_one (by linarith)
  refine ⟨100 * m, ?_, ?_⟩
  · have hAB : Real.sqrt (k : ℝ) / ε ^ 2 + scaleB k ε ≤ 2 * max (Real.sqrt (k : ℝ) / ε ^ 2) (scaleB k ε) := by
      linarith [le_max_left (Real.sqrt (k : ℝ) / ε ^ 2) (scaleB k ε),
                le_max_right (Real.sqrt (k : ℝ) / ε ^ 2) (scaleB k ε)]
    have hmax1 : (1 : ℝ) ≤ max (Real.sqrt (k : ℝ) / ε ^ 2) (scaleB k ε) := le_trans hsk_ge1 (le_max_left _ _)
    push_cast; unfold C0; dsimp only [t] at hm_lt
    nlinarith
  · -- Embed the `b = k` NI protocol into `CentralProtocol` via `SIProtocol.toCentral (NIProtocol.toSI ...)`
    have hvalNI : IsValidTester (repRNIProtocol (k := k) (b := k) (m := m) 100 hk1 (by linarith : 0 < t)).acceptProb ε :=
      rep100NIProtocol_valid hk1 ht_big hm_ge fun P Q hPQ =>
        avg_idealRejectProb_H1_ge_central hk hε0 hε1 rfl P Q hPQ
    refine ⟨(repRNIProtocol (k := k) (b := k) (m := m) 100 hk1 (by linarith : 0 < t)).toSI.toCentral, ?_⟩
    have hacc : ∀ P Q,
        (repRNIProtocol (k := k) (b := k) (m := m) 100 hk1 (by linarith : 0 < t)).toSI.toCentral.acceptProb P Q =
        (repRNIProtocol (k := k) (b := k) (m := m) 100 hk1 (by linarith : 0 < t)).acceptProb P Q := fun P Q => by
      rw [SIProtocol.toCentral_acceptProb, NIProtocol.toSI_acceptProb]
    exact ⟨fun P => by rw [hacc]; exact hvalNI.1 P, fun P Q hPQ => by rw [hacc]; exact hvalNI.2 P Q hPQ⟩

end InfoTheory.PaperProofs.CommConstrainedClosenessTesting
