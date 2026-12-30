import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.Tail
import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.InfoBounds
import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.Letters
import InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacitySupport.GraphCap

/-!
# Graph entropy bounds on `A(G, P)`

`H(P) - H(G, P) ≤ A(G, P) ≤ H(Gᶜ, P)`.  The lower bound uses products of independent sets of `G`,
which are independent in every strong power; the upper bound uses products of cliques, each of
which meets an independent set of the power at most once.
-/

open scoped BigOperators Topology
open Classical Filter InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity

variable {X : Type*} [Fintype X]

/-- Feasible couplings of Körner's graph entropy. -/
def IsGraphCoupling (G : SimpleGraph X) (P : ProbDist X) (Q : ProbDist (X × Finset X)) : Prop :=
  Q.fst = P ∧ ∀ v S, Q.pmf (v, S) > 0 → v ∈ S ∧ IsIndepSet G S

/-- The singleton coupling. -/
noncomputable def singleCoupling (P : ProbDist X) : ProbDist (X × Finset X) where
  pmf := fun p => if p.2 = {p.1} then P.pmf p.1 else 0
  nonneg := fun p => by split_ifs; exacts [P.nonneg _, le_rfl]
  sum_one := by rw [Fintype.sum_prod_type]; simp [P.sum_one]

lemma singleCoupling_ok (G : SimpleGraph X) (P : ProbDist X) :
    IsGraphCoupling G P (singleCoupling P) := by
  refine ⟨probDist_ext fun x => ?_, fun v S h => ?_⟩
  · change ∑ S : Finset X, (if S = {x} then P.pmf x else 0) = _
    simp
  · change (if S = {v} then P.pmf v else 0) > 0 at h
    split_ifs at h with hS
    · subst hS; exact ⟨by simp, by intro u hu w hw; simp_all⟩
    · exact absurd h (lt_irrefl _)

section entropy
variable [DecidableEq X]

lemma korner_eq (G : SimpleGraph X) (P : ProbDist X) :
    kornerGraphEntropy G P = sInf { r : ℝ | ∃ Q, IsGraphCoupling G P Q ∧ r = mutualInfo Q } := by
  unfold kornerGraphEntropy IsGraphCoupling
  congr 1; ext r
  simp only [Set.mem_setOf_eq, and_assoc]

lemma korner_le {G : SimpleGraph X} {P : ProbDist X} {Q} (h : IsGraphCoupling G P Q) :
    kornerGraphEntropy G P ≤ mutualInfo Q := by
  rw [korner_eq]
  exact csInf_le ⟨0, by rintro _ ⟨Q, _, rfl⟩; exact mutualInfo_nonneg _⟩ ⟨Q, h, rfl⟩

lemma le_korner {G : SimpleGraph X} {P : ProbDist X} {t : ℝ}
    (h : ∀ Q, IsGraphCoupling G P Q → t ≤ mutualInfo Q) : t ≤ kornerGraphEntropy G P := by
  rw [korner_eq]
  refine le_csInf ⟨_, _, singleCoupling_ok G P, rfl⟩ ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact h Q hQ

end entropy

/-! ### Upper bound -/

/-- Product cliques meet an independent set at most once. -/
lemma clique_cover {G : SimpleGraph X} {R : Finset X → ℝ} (hR0 : ∀ S, 0 ≤ R S)
    (hR1 : ∑ S, R S = 1) (hcl : ∀ S, R S ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) {k : ℕ}
    {C : Finset (Fin k → X)} (hC : IsIndepSet (strongPower G k) C) :
    ∑ x ∈ C, ∏ j, (∑ S, if x j ∈ S then R S else 0) ≤ 1 := by
  have h1 : ∀ x : Fin k → X, ∏ j, (∑ S, if x j ∈ S then R S else 0) =
      ∑ σ : Fin k → Finset X, if ∀ j, x j ∈ σ j then ∏ j, R (σ j) else 0 := by
    intro x
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : ∀ j, x j ∈ σ j
    · rw [if_pos h]; exact Finset.prod_congr rfl fun j _ => if_pos (h j)
    · rw [if_neg h]
      push Not at h
      obtain ⟨j, hj⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  rw [Finset.sum_congr rfl fun x _ => h1 x, Finset.sum_comm]
  calc _ ≤ ∑ σ : Fin k → Finset X, ∏ j, R (σ j) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hP0 : 0 ≤ ∏ j, R (σ j) := Finset.prod_nonneg fun j _ => hR0 _
        by_cases hz : ∏ j, R (σ j) = 0
        · simp [hz]
        · have hne : ∀ j, R (σ j) ≠ 0 := fun j h => hz (Finset.prod_eq_zero (Finset.mem_univ j) h)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hcard : (C.filter fun x => ∀ j, x j ∈ σ j).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro x hx y hy
            by_contra hxy
            rw [Finset.mem_filter] at hx hy
            refine hC x hx.1 y hy.1 ⟨hxy, fun i => ?_⟩
            by_cases hi : x i = y i
            · exact Or.inl hi
            · exact Or.inr (hcl _ (hne i) _ (hx.2 i) _ (hy.2 i) hi)
          exact mul_le_of_le_one_left hP0 (by exact_mod_cast hcard)
    _ = 1 := by rw [← Fintype.prod_sum fun (_ : Fin k) S => R S]; simp [hR1]

lemma cover_info_le (Q : ProbDist (X × Finset X)) (hmem : ∀ v S, Q.pmf (v, S) > 0 → v ∈ S) :
    -∑ v, Q.fst.pmf v * Real.log (∑ S, if v ∈ S then Q.snd.pmf S else 0) ≤
      mutualInfo Q * Real.log 2 := by
  set P := Q.fst
  set R := Q.snd
  set c : X → ℝ := fun v => ∑ S, if v ∈ S then R.pmf S else 0 with hc
  have hc0 : ∀ v, 0 ≤ c v := fun v => Finset.sum_nonneg fun S _ => by
    split_ifs; exacts [R.nonneg S, le_rfl]
  have hRle : ∀ v S, v ∈ S → R.pmf S ≤ c v := fun v S h => by
    have := Finset.single_le_sum (f := fun S => if v ∈ S then R.pmf S else 0)
      (fun S _ => by split_ifs; exacts [R.nonneg S, le_rfl]) (Finset.mem_univ S)
    simpa [h] using this
  have hterm : ∀ v S, -(Q.pmf (v, S) * Real.log (c v)) -
      (if Q.pmf (v, S) ≤ 0 then 0 else
        Q.pmf (v, S) * Real.log (Q.pmf (v, S) / (P.pmf v * R.pmf S))) ≤
      (if v ∈ S then R.pmf S else 0) * (P.pmf v / c v) - Q.pmf (v, S) := by
    intro v S
    by_cases hz : Q.pmf (v, S) ≤ 0
    · have h0 : Q.pmf (v, S) = 0 := le_antisymm hz (Q.nonneg _)
      rw [h0]
      have : 0 ≤ (if v ∈ S then R.pmf S else 0) * (P.pmf v / c v) :=
        mul_nonneg (by split_ifs; exacts [R.nonneg S, le_rfl]) (div_nonneg (P.nonneg v) (hc0 v))
      simpa using this
    · have hq : 0 < Q.pmf (v, S) := not_le.mp hz
      have hPv : 0 < P.pmf v := hq.trans_le (Finset.single_le_sum
        (f := fun S => Q.pmf (v, S)) (fun S _ => Q.nonneg _) (Finset.mem_univ S))
      have hRS : 0 < R.pmf S := hq.trans_le (Finset.single_le_sum
        (f := fun v => Q.pmf (v, S)) (fun v _ => Q.nonneg _) (Finset.mem_univ v))
      have hvS := hmem v S hq
      have hcv : 0 < c v := hRS.trans_le (hRle v S hvS)
      rw [if_neg hz, if_pos hvS]
      have h1 := Real.log_le_sub_one_of_pos (div_pos (mul_pos hPv hRS) (mul_pos hq hcv))
      rw [Real.log_div (mul_pos hPv hRS).ne' (mul_pos hq hcv).ne', Real.log_mul hq.ne' hcv.ne'] at h1
      rw [Real.log_div hq.ne' (mul_pos hPv hRS).ne']
      have h2 := mul_le_mul_of_nonneg_left h1 hq.le
      have h3 : Q.pmf (v, S) * (P.pmf v * R.pmf S / (Q.pmf (v, S) * c v) - 1) =
          R.pmf S * (P.pmf v / c v) - Q.pmf (v, S) := by field_simp
      rw [h3] at h2
      linarith
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
    Finset.sum_le_sum fun S (_ : S ∈ Finset.univ) => hterm v S
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul] at hsum
  rw [Known.mutualInfo_mul_log_two, Fintype.sum_prod_type]
  have h1 : ∑ v, c v * (P.pmf v / c v) ≤ 1 := by
    rw [← P.sum_one]
    refine Finset.sum_le_sum fun v _ => ?_
    rcases (hc0 v).eq_or_lt with h | h
    · rw [← h]; simpa using P.nonneg v
    · rw [mul_div_cancel₀ _ h.ne']
  have h2 : ∑ v, ∑ S, Q.pmf (v, S) = 1 := by rw [← Fintype.sum_prod_type]; exact Q.sum_one
  rw [h2] at hsum
  have h3 : ∀ v, ∑ S, Q.pmf (v, S) = P.pmf v := fun _ => rfl
  simp only [h3] at hsum
  have h4 : ∑ v, (∑ S, if v ∈ S then R.pmf S else 0) * (P.pmf v / c v) =
      ∑ v, c v * (P.pmf v / c v) := rfl
  rw [h4] at hsum
  change -∑ v, P.pmf v * Real.log (c v) ≤ ∑ v, ∑ S, if Q.pmf (v, S) ≤ 0 then 0 else
    Q.pmf (v, S) * Real.log (Q.pmf (v, S) / (P.pmf v * R.pmf S))
  linarith

/-- `A(G, P) ≤ H(Gᶜ, P)`, coupling form. -/
theorem typeCapacity_le_coupling (G : SimpleGraph X) (P : ProbDist X)
    {Q : ProbDist (X × Finset X)} (hQ : IsGraphCoupling Gᶜ P Q) :
    typeCapacity G P ≤ mutualInfo Q := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  haveI : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := P.sum_one
    simp at this
  obtain ⟨hfst, hQ2⟩ := hQ
  set n₀ : ℝ := (Fintype.card X : ℝ) with hn₀
  have hn1 : 1 ≤ n₀ := by rw [hn₀]; exact_mod_cast Fintype.card_pos
  set R := Q.snd with hR
  set c : X → ℝ := fun v => ∑ S, if v ∈ S then R.pmf S else 0 with hc
  have hinfo := cover_info_le Q fun v S h => (hQ2 v S h).1
  rw [hfst] at hinfo
  have hcpos : ∀ v, P.pmf v ≠ 0 → 0 < c v := by
    intro v hv
    rw [← hfst] at hv
    obtain ⟨S, _, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
    have hq : 0 < Q.pmf (v, S) := lt_of_le_of_ne (Q.nonneg _) (Ne.symm hS)
    have hRS : 0 < R.pmf S := hq.trans_le (Finset.single_le_sum
      (f := fun v => Q.pmf (v, S)) (fun v _ => Q.nonneg _) (Finset.mem_univ v))
    refine hRS.trans_le ?_
    have := Finset.single_le_sum (f := fun S => if v ∈ S then R.pmf S else 0)
      (fun S _ => by split_ifs; exacts [R.nonneg S, le_rfl]) (Finset.mem_univ S)
    simpa [(hQ2 v S hq).1] using this
  have hcl : ∀ S, R.pmf S ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v := by
    intro S hS u hu v hv huv
    obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
    have h := (hQ2 w S (lt_of_le_of_ne (Q.nonneg _) (Ne.symm hw))).2 u hu v hv
    by_contra hG
    exact h ((SimpleGraph.compl_adj _ _ _).mpr ⟨huv, hG⟩)
  refine le_of_mul_le_mul_right ?_ hl
  refine le_of_forall_pos_le_add fun γ hγ => ?_
  set θ := 1 - Real.exp (-(γ / 2)) with hθ
  have hθ0 : 0 < θ := by
    rw [hθ]; linarith [Real.exp_lt_one_iff.mpr (by linarith : -(γ / 2) < 0)]
  have hθ1 : 1 - θ = Real.exp (-(γ / 2)) := by rw [hθ]; ring
  have hθ1' : 0 < 1 - θ := by rw [hθ1]; exact Real.exp_pos _
  let R' : Finset X → ℝ := fun S => (1 - θ) * R.pmf S + θ / n₀ * ∑ v, if S = {v} then 1 else 0
  have hsing : ∀ S : Finset X, 0 ≤ ∑ v, (if S = {v} then (1 : ℝ) else 0) := fun S =>
    Finset.sum_nonneg fun v _ => by split_ifs <;> norm_num
  have hR'0 : ∀ S, 0 ≤ R' S := fun S => add_nonneg (mul_nonneg hθ1'.le (R.nonneg S))
    (mul_nonneg (by positivity) (hsing S))
  have hR'1 : ∑ S, R' S = 1 := by
    simp only [R', Finset.sum_add_distrib, ← Finset.mul_sum, R.sum_one]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    rw [← hn₀, div_mul_cancel₀ _ (by positivity)]; ring
  have hR'cl : ∀ S, R' S ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v := by
    intro S hS u hu v hv huv
    by_cases hRS : R.pmf S = 0
    · exfalso
      apply hS
      have : ∀ w, S ≠ {w} := by
        rintro w rfl
        rw [Finset.mem_singleton] at hu hv
        exact huv (hu.trans hv.symm)
      simp [R', hRS, this]
    · exact hcl S hRS u hu v hv huv
  set c' : X → ℝ := fun v => ∑ S, if v ∈ S then R' S else 0 with hc'
  have hc'1 : ∀ v, (1 - θ) * c v ≤ c' v := by
    intro v
    simp only [hc, hc', Finset.mul_sum]
    refine Finset.sum_le_sum fun S _ => ?_
    split_ifs
    · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (hsing S))
    · simp
  have hc'2 : ∀ v, θ / n₀ ≤ c' v := by
    intro v
    have h1 := Finset.single_le_sum (f := fun S => if v ∈ S then R' S else 0)
      (fun S _ => by split_ifs; exacts [hR'0 S, le_rfl])
      (Finset.mem_univ ({v} : Finset X))
    simp only [Finset.mem_singleton, if_true] at h1
    refine le_trans ?_ h1
    have h2 : (1 : ℝ) ≤ ∑ w, (if ({v} : Finset X) = {w} then (1 : ℝ) else 0) := by
      have := Finset.single_le_sum (f := fun w => if ({v} : Finset X) = {w} then (1 : ℝ) else 0)
        (fun w _ => by split_ifs <;> norm_num) (Finset.mem_univ v)
      simpa using this
    simp only [R']
    have h3 : θ / n₀ * 1 ≤ θ / n₀ * ∑ w, (if ({v} : Finset X) = {w} then (1 : ℝ) else 0) := by
      gcongr
    linarith [mul_nonneg hθ1'.le (R.nonneg {v})]
  have hc'3 : ∀ v, c' v ≤ 1 := by
    intro v
    rw [← hR'1]
    exact Finset.sum_le_sum fun S _ => by split_ifs; exacts [le_rfl, hR'0 S]
  have hc'0 : ∀ v, 0 < c' v := fun v => lt_of_lt_of_le (by positivity) (hc'2 v)
  set Λ := -Real.log (θ / n₀) with hΛ
  have hΛb : ∀ v, |Real.log (c' v)| ≤ Λ := by
    intro v
    rw [abs_of_nonpos (Real.log_nonpos (hc'0 v).le (hc'3 v)), hΛ]
    exact neg_le_neg (Real.log_le_log (by positivity) (hc'2 v))
  have hΛ0 : 0 ≤ Λ := (abs_nonneg _).trans (hΛb (Classical.arbitrary X))
  set s := ∑ v, P.pmf v * Real.log (c' v) with hs
  -- the packing bound on every type ball
  have hball : ∀ δ > 0, typeCapacity G P * Real.log 2 ≤ -s + δ * Λ := by
    intro δ hδ
    have hnn : 0 ≤ -s + δ * Λ := by
      have : s ≤ 0 := Finset.sum_nonpos fun v _ => mul_nonpos_of_nonneg_of_nonpos (P.nonneg v)
        (Real.log_nonpos (hc'0 v).le (hc'3 v))
      have := mul_nonneg hδ.le hΛ0
      linarith
    have hlim : limsup (ballRate G P δ) atTop ≤ (-s + δ * Λ) / Real.log 2 := by
      refine limsup_le_of_le (ballRate_cobdd G P δ) ?_
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      obtain ⟨C, hC1, hC2, hC3⟩ := exists_ballIndep G P δ k
      rcases Nat.eq_zero_or_pos (ballIndep G P δ k) with h0 | h0
      · unfold ballRate
        rw [h0]
        simpa [log2] using div_nonneg hnn hl.le
      have hcov := clique_cover hR'0 hR'1 hR'cl hC1
      have hlow : ∀ x ∈ C, Real.exp (k * (s - δ * Λ)) ≤
          ∏ j, (∑ S, if x j ∈ S then R' S else 0) := by
        intro x hx
        change _ ≤ ∏ j, c' (x j)
        have h1 : ∏ j, c' (x j) = Real.exp (∑ j, Real.log (c' (x j))) := by
          rw [Real.exp_sum]
          exact Finset.prod_congr rfl fun j _ => (Real.exp_log (hc'0 _)).symm
        rw [h1, sum_letters_eq hk x fun v => Real.log (c' v)]
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hk'.le)
        have h2 : |∑ v, (empiricalType hk x).pmf v * Real.log (c' v) - s| ≤ δ * Λ := by
          rw [hs, ← Finset.sum_sub_distrib]
          calc _ ≤ ∑ v, |(empiricalType hk x).pmf v * Real.log (c' v) -
                P.pmf v * Real.log (c' v)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ v, |(empiricalType hk x).pmf v - P.pmf v| * Λ := by
                refine Finset.sum_le_sum fun v _ => ?_
                rw [← sub_mul, abs_mul]
                exact mul_le_mul_of_nonneg_left (hΛb v) (abs_nonneg _)
            _ ≤ _ := by
                rw [← Finset.sum_mul]
                exact mul_le_mul_of_nonneg_right (hC2 x hx) hΛ0
        linarith [(abs_le.mp h2).1]
      have h3 := (Finset.sum_le_sum hlow).trans hcov
      rw [Finset.sum_const, nsmul_eq_mul, hC3] at h3
      have h4 : (ballIndep G P δ k : ℝ) ≤ Real.exp (k * (-s + δ * Λ)) := by
        have : Real.exp (k * (-s + δ * Λ)) = (Real.exp (k * (s - δ * Λ)))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [this, ← one_div, le_div_iff₀ (Real.exp_pos _)]; exact h3
      have h5 := Real.log_le_log (by exact_mod_cast h0) h4
      rw [Real.log_exp] at h5
      unfold ballRate log2
      rw [div_le_iff₀ hk', div_le_iff₀ hl, div_mul_eq_mul_div, div_mul_cancel₀ _ hl.ne']
      linarith
    have h := (typeCapacity_le_limsup G P hδ).trans hlim
    rwa [le_div_iff₀ hl] at h
  have hA : typeCapacity G P * Real.log 2 ≤ -s := by
    refine le_of_forall_pos_le_add fun γ' hγ' => ?_
    have h := hball (γ' / (Λ + 1)) (by positivity)
    have : γ' / (Λ + 1) * Λ ≤ γ' := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  -- undo the smoothing
  have hsm : -s ≤ -∑ v, P.pmf v * Real.log (c v) + γ / 2 := by
    have h1 : ∑ v, P.pmf v * Real.log (c v) - γ / 2 ≤ s := by
      calc ∑ v, P.pmf v * Real.log (c v) - γ / 2 =
            ∑ v, P.pmf v * (Real.log (c v) - γ / 2) := by
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, P.sum_one, one_mul]
        _ ≤ s := by
            refine Finset.sum_le_sum fun v _ => ?_
            by_cases hv : P.pmf v = 0
            · simp [hv]
            · refine mul_le_mul_of_nonneg_left ?_ (P.nonneg v)
              have h2 := Real.log_le_log (mul_pos hθ1' (hcpos v hv)) (hc'1 v)
              rw [Real.log_mul hθ1'.ne' (hcpos v hv).ne', hθ1, Real.log_exp] at h2
              linarith
    linarith
  linarith

/-! ### Lower bound -/

/-- `H(P) - I(X; S) ≤ A(G, P)` for every coupling of `P` with independent sets of `G`. -/
theorem coupling_le_typeCapacity (G : SimpleGraph X) (P : ProbDist X)
    {Q : ProbDist (X × Finset X)} (hQ : IsGraphCoupling G P Q) :
    shannonEntropy P - mutualInfo Q ≤ typeCapacity G P := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hNe : Nonempty { δ : ℝ // 0 < δ } := ⟨⟨1, one_pos⟩⟩
  obtain ⟨hfst, hQ2⟩ := hQ
  set R := Q.snd with hR
  let K : Finset X → X → ℝ := fun S v => Q.pmf (v, S) / R.pmf S
  have hRQ : ∀ S, ∑ v, Q.pmf (v, S) = R.pmf S := fun _ => rfl
  have hQR : ∀ v S, Q.pmf (v, S) ≤ R.pmf S := fun v S =>
    Finset.single_le_sum (f := fun v => Q.pmf (v, S)) (fun v _ => Q.nonneg _) (Finset.mem_univ v)
  have hRK : ∀ S v, R.pmf S * K S v = Q.pmf (v, S) := by
    intro S v
    rcases (R.nonneg S).eq_or_lt with h | h
    · have : Q.pmf (v, S) = 0 := le_antisymm (h ▸ hQR v S) (Q.nonneg _)
      rw [← h, this, zero_mul]
    · simp only [K]; field_simp
  have hK0 : ∀ S v, 0 ≤ K S v := fun S v => div_nonneg (Q.nonneg _) (R.nonneg S)
  have hK1 : ∀ S, R.pmf S ≠ 0 → ∑ v, K S v = 1 := fun S hS => by
    simp only [K, ← Finset.sum_div, hRQ]; exact div_self hS
  let h : Finset X → ℝ := fun S => ∑ v, Real.negMulLog (K S v)
  -- conditional entropy
  have hcond : (shannonEntropy P - mutualInfo Q) * Real.log 2 = ∑ S, R.pmf S * h S := by
    have h1 : shannonEntropy P - mutualInfo Q = shannonEntropy Q - shannonEntropy R := by
      unfold mutualInfo; rw [hfst]; ring
    rw [h1, Known.shannonEntropy_eq_sum_negMulLog, Known.shannonEntropy_eq_sum_negMulLog,
      ← sub_div, div_mul_cancel₀ _ hl.ne', Fintype.sum_prod_type_right, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    have h2 : ∀ v, Real.negMulLog (Q.pmf (v, S)) =
        K S v * Real.negMulLog (R.pmf S) + R.pmf S * Real.negMulLog (K S v) := fun v => by
      rw [← hRK S v, Real.negMulLog_mul]
    rw [Finset.sum_congr rfl fun v _ => h2 v, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
    by_cases hS : R.pmf S = 0
    · simp [hS]
    · rw [hK1 S hS]; ring
  refine le_ciInf fun δ => ?_
  change _ ≤ limsup (ballRate G P δ) atTop
  refine le_of_forall_pos_le_add fun γ hγ => ?_
  -- constants
  set c₀ : ℝ := 1 + ∑ S, ∑ v, |Real.log (K S v)| with hc₀
  have hsl : 0 ≤ ∑ S, ∑ v, |Real.log (K S v)| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hc₀1 : 1 ≤ c₀ := by linarith
  have hlogK : ∀ S v, |Real.log (K S v)| ≤ c₀ := fun S v => by
    have h1 := Finset.single_le_sum (fun v _ => abs_nonneg (Real.log (K S v))) (Finset.mem_univ v)
    have h2 := Finset.single_le_sum (f := fun S => ∑ v, |Real.log (K S v)|)
      (fun S _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ S)
    linarith
  set H₀ : ℝ := 1 + ∑ S, |h S| with hH₀
  have hH₀1 : 1 ≤ H₀ := by linarith [Finset.sum_nonneg fun S (_ : S ∈ Finset.univ) => abs_nonneg (h S)]
  set L : ℝ := (Fintype.card X : ℝ) with hL
  set T₀ : ℝ := (Fintype.card (Finset X) : ℝ) with hT₀
  have hL0 : 0 ≤ L := Nat.cast_nonneg _
  have hT0 : 0 ≤ T₀ := Nat.cast_nonneg _
  have hδ : 0 < (δ : ℝ) := δ.2
  set τ := min 1 (min ((δ : ℝ) / (2 * (L + 1))) (γ * Real.log 2 / 4)) with hτ
  have hτ0 : 0 < τ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hτ1 : τ ≤ 1 := min_le_left _ _
  have hτδ : 2 * (L + 1) * τ ≤ δ := by
    have : τ ≤ (δ : ℝ) / (2 * (L + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hτγ : τ ≤ γ * Real.log 2 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  set η := τ / ((T₀ + 1) * H₀) with hη
  have hη0 : 0 < η := by positivity
  have hηT : T₀ * η ≤ τ := by
    rw [hη, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg hT0 hτ0.le]
  have hηH : η * H₀ ≤ τ := by
    rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hT0 (mul_nonneg hτ0.le (by linarith : 0 ≤ H₀))]
  obtain ⟨N, hN⟩ := exists_empiricalType_approx R hη0
  have hfreq : ∀ᶠ n in atTop, shannonEntropy P - mutualInfo Q - γ ≤ ballRate G P δ n := by
    have e1 := eventually_poly_le_exp (2 * (2 * L + 1)) 0 (κ := τ ^ 2 / (16 * c₀ ^ 2)) (by positivity)
    have e2 := eventually_poly_le_exp 2 0 hτ0
    filter_upwards [e1, e2, eventually_ge_atTop N, eventually_gt_atTop 0] with n g1 g2 hNn hn
    rw [pow_zero, mul_one] at g1 g2
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    obtain ⟨Rn, hRn, hac, hclose⟩ := hN n hn hNn
    simp only [typesSet, Finset.mem_image, Finset.mem_univ, true_and] at hRn
    obtain ⟨σ, hσ⟩ := hRn
    have hσpos : ∀ j, R.pmf (σ j) ≠ 0 := by
      intro j hz
      have h1 := hac _ hz
      rw [← hσ] at h1
      change (typeCount σ (σ j) : ℝ) / (n : ℝ) = 0 at h1
      have h2 : 0 < typeCount σ (σ j) := by
        rw [typeCount_eq_filter]; exact Finset.card_pos.mpr ⟨j, by simp⟩
      have : (0 : ℝ) < (typeCount σ (σ j) : ℝ) / (n : ℝ) := by positivity
      linarith
    have hp1 : ∀ j, ∑ v, K (σ j) v = 1 := fun j => hK1 _ (hσpos j)
    have hKle : ∀ j v, K (σ j) v ≤ 1 := fun j v => by
      rw [← hp1 j]; exact Finset.single_le_sum (fun v _ => hK0 _ v) (Finset.mem_univ v)
    have hn2 : ∀ g : Finset X → ℝ, ∑ j, g (σ j) = n * ∑ S, Rn.pmf S * g S := fun g => by
      rw [sum_letters_eq hn σ g, hσ]
    set b := Real.exp (-(τ ^ 2 * n / (16 * c₀ ^ 2))) with hb
    have hbsmall : (2 * L + 1) * b ≤ 1 / 2 := by
      have : τ ^ 2 / (16 * c₀ ^ 2) * n = τ ^ 2 * n / (16 * c₀ ^ 2) := by ring
      rw [this] at g1
      rw [hb, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith
    -- three kinds of atypical words
    set p : (Fin n → X) → ℝ := fun x => ∏ j, K (σ j) (x j) with hp
    have hp0 : ∀ x, 0 ≤ p x := fun x => Finset.prod_nonneg fun j _ => hK0 _ _
    have hpsum : ∑ x, p x = 1 := by
      simp only [hp]; rw [← Fintype.prod_sum fun j v => K (σ j) v]; simp [hp1]
    set hav := ∑ S, Rn.pmf S * h S with hhav
    let B₁ : (Fin n → X) → Prop := fun x =>
      ∑ j, -Real.log (K (σ j) (x j)) ≤ n * hav - τ * n
    let m : X → ℝ := fun v => ∑ S, Rn.pmf S * K S v
    let B₂ : X → (Fin n → X) → Prop := fun v x =>
      ∑ j, (if x j = v then (1 : ℝ) else 0) ≤ n * m v - τ * n
    let B₃ : X → (Fin n → X) → Prop := fun v x =>
      ∑ j, -(if x j = v then (1 : ℝ) else 0) ≤ -(n * m v) - τ * n
    have t1 : ∑ x, (if B₁ x then p x else 0) ≤ b := by
      have := prod_tail (fun j v => K (σ j) v) (fun j v => -Real.log (K (σ j) v))
        (fun j v => hK0 _ _) hp1 (by linarith : 0 < c₀)
        (fun j v => by rw [abs_neg]; exact hlogK _ _) hτ0 (by linarith) (A := n * hav) (by
          rw [hhav, ← hn2]
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun v _ => ?_
          rw [Real.negMulLog]; linarith)
      rwa [Fintype.card_fin] at this
    have t2 : ∀ v, ∑ x, (if B₂ v x then p x else 0) ≤ b := by
      intro v
      have := prod_tail (fun j u => K (σ j) u) (fun _ u => if u = v then (1 : ℝ) else 0)
        (fun j u => hK0 _ _) hp1 (by linarith : 0 < c₀)
        (fun j u => by split_ifs <;> simp <;> linarith) hτ0 (by linarith) (A := n * m v) (by
          simp only [m]; rw [← hn2 fun S => K S v]; simp)
      rwa [Fintype.card_fin] at this
    have t3 : ∀ v, ∑ x, (if B₃ v x then p x else 0) ≤ b := by
      intro v
      have := prod_tail (fun j u => K (σ j) u) (fun _ u => -(if u = v then (1 : ℝ) else 0))
        (fun j u => hK0 _ _) hp1 (by linarith : 0 < c₀)
        (fun j u => by split_ifs <;> simp <;> linarith) hτ0 (by linarith) (A := -(n * m v)) (by
          simp only [m]; rw [← hn2 fun S => K S v]; simp)
      rwa [Fintype.card_fin] at this
    let E : Finset (Fin n → X) := Finset.univ.filter fun x =>
      0 < p x ∧ ¬ B₁ x ∧ ∀ v, ¬ B₂ v x ∧ ¬ B₃ v x
    have hEmass : 1 / 2 ≤ ∑ x ∈ E, p x := by
      have hpt : ∀ x, p x ≤ (if x ∈ E then p x else 0) + (if B₁ x then p x else 0) +
          ∑ v, ((if B₂ v x then p x else 0) + (if B₃ v x then p x else 0)) := by
        intro x
        have z1 : 0 ≤ if B₁ x then p x else 0 := by split_ifs; exacts [hp0 x, le_rfl]
        have z2 : ∀ v ∈ Finset.univ, 0 ≤ (if B₂ v x then p x else 0) + (if B₃ v x then p x else 0) :=
          fun v _ => add_nonneg (by split_ifs; exacts [hp0 x, le_rfl])
            (by split_ifs; exacts [hp0 x, le_rfl])
        have z3 := Finset.sum_nonneg z2
        have z4 : 0 ≤ if x ∈ E then p x else 0 := by split_ifs; exacts [hp0 x, le_rfl]
        by_cases hxE : x ∈ E
        · rw [if_pos hxE]; linarith
        by_cases h1 : B₁ x
        · rw [if_pos h1]; linarith
        rcases (hp0 x).eq_or_lt with h0 | h0
        · exact h0.symm.le.trans (add_nonneg (add_nonneg z4 z1) z3)
        have : ∃ v, B₂ v x ∨ B₃ v x := by
          by_contra hcon
          push Not at hcon
          exact hxE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h1, hcon⟩)
        obtain ⟨v, hv⟩ := this
        have h2 := Finset.single_le_sum z2 (Finset.mem_univ v)
        have h3 : p x ≤ (if B₂ v x then p x else 0) + (if B₃ v x then p x else 0) := by
          rcases hv with hv | hv
          · rw [if_pos hv]
            exact le_add_of_nonneg_right (by split_ifs; exacts [hp0 x, le_rfl])
          · rw [if_pos hv]
            exact le_add_of_nonneg_left (by split_ifs; exacts [hp0 x, le_rfl])
        linarith
      have hs := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hpt x
      rw [hpsum, Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
      have h4 : ∑ x, ∑ v, ((if B₂ v x then p x else 0) + (if B₃ v x then p x else 0)) ≤
          2 * L * b := by
        rw [Finset.sum_comm]
        calc _ ≤ ∑ _v : X, (b + b) := Finset.sum_le_sum fun v _ => by
              rw [Finset.sum_add_distrib]; exact add_le_add (t2 v) (t3 v)
          _ = _ := by simp [hL]; ring
      have h5 : ∑ x, (if x ∈ E then p x else 0) = ∑ x ∈ E, p x := by simp
      rw [h5] at hs
      linarith
    have hEcard : 1 / 2 * Real.exp (n * hav - τ * n) ≤ E.card := by
      have h1 : ∑ x ∈ E, p x ≤ ∑ _x ∈ E, Real.exp (-(n * hav - τ * n)) := by
        refine Finset.sum_le_sum fun x hx => ?_
        obtain ⟨-, hpx, hB, -⟩ := Finset.mem_filter.mp hx
        have h2 : p x = Real.exp (∑ j, Real.log (K (σ j) (x j))) := by
          rw [Real.exp_sum]
          refine Finset.prod_congr rfl fun j _ => (Real.exp_log ?_).symm
          exact lt_of_le_of_ne (hK0 _ _) fun hz =>
            hpx.ne' (Finset.prod_eq_zero (Finset.mem_univ j) hz.symm)
        rw [h2]
        refine Real.exp_le_exp.mpr ?_
        have h3 : n * hav - τ * n < ∑ j, -Real.log (K (σ j) (x j)) := not_le.mp hB
        rw [Finset.sum_neg_distrib] at h3
        linarith
      rw [Finset.sum_const, nsmul_eq_mul, Real.exp_neg, ← div_eq_mul_inv] at h1
      have h2 := hEmass.trans h1
      rwa [le_div_iff₀ (Real.exp_pos _)] at h2
    -- the typical words form an independent set in the type ball
    have hmemS : ∀ x ∈ E, ∀ j, x j ∈ σ j ∧ IsIndepSet G (σ j) := by
      intro x hx j
      obtain ⟨-, hpx, -⟩ := Finset.mem_filter.mp hx
      have hne : K (σ j) (x j) ≠ 0 := fun hz =>
        hpx.ne' (Finset.prod_eq_zero (Finset.mem_univ j) hz)
      refine hQ2 _ _ (lt_of_le_of_ne (Q.nonneg _) fun hz => hne ?_)
      simp only [K]; rw [← hz, zero_div]
    have hEind : IsIndepSet (strongPower G n) E := by
      intro x hx y hy hadj
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hadj.1
      exact (hadj.2 j).elim hj
        ((hmemS x hx j).2 _ (hmemS x hx j).1 _ (hmemS y hy j).1)
    have hEball : ∀ x ∈ E, x ∈ typeBall P δ n := by
      intro x hx
      obtain ⟨-, -, -, hB⟩ := Finset.mem_filter.mp hx
      have hcnt : ∀ v, (typeCount x v : ℝ) = ∑ j, (if x j = v then (1 : ℝ) else 0) := by
        intro v; rw [typeCount_eq_filter, Finset.card_filter]; push_cast; rfl
      have hm : ∀ v, |m v - P.pmf v| ≤ τ := by
        intro v
        have h1 : P.pmf v = ∑ S, R.pmf S * K S v := by
          rw [← hfst]; exact Finset.sum_congr rfl fun S _ => (hRK S v).symm
        rw [h1]
        simp only [m]
        rw [← Finset.sum_sub_distrib]
        calc _ ≤ ∑ S, |Rn.pmf S * K S v - R.pmf S * K S v| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _S : Finset X, η := by
              refine Finset.sum_le_sum fun S _ => ?_
              rw [← sub_mul, abs_mul, abs_of_nonneg (hK0 S v)]
              have hK1' : K S v ≤ 1 := div_le_one_of_le₀ (hQR v S) (R.nonneg S)
              calc _ ≤ η * 1 := mul_le_mul (hclose S).le hK1' (hK0 S v) hη0.le
                _ = η := mul_one _
          _ ≤ τ := by simpa [hT₀] using hηT
      have hone : ∀ v, |(typeCount x v : ℝ) / n - P.pmf v| ≤ 2 * τ := by
        intro v
        obtain ⟨b2, b3⟩ := hB v
        have b2' : n * m v - τ * n < ∑ j, (if x j = v then (1 : ℝ) else 0) := not_le.mp b2
        have b3' : -(n * m v) - τ * n < ∑ j, -(if x j = v then (1 : ℝ) else 0) := not_le.mp b3
        rw [Finset.sum_neg_distrib, ← hcnt] at b3'
        rw [← hcnt] at b2'
        have h1 : |(typeCount x v : ℝ) / n - m v| ≤ τ := by
          rw [abs_le]
          constructor
          · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ hn']; linarith
          · rw [sub_le_iff_le_add, div_le_iff₀ hn']; linarith
        calc _ = |((typeCount x v : ℝ) / n - m v) + (m v - P.pmf v)| := by congr 1; ring
          _ ≤ _ := (abs_add_le _ _).trans (by linarith [hm v])
      change ∑ v, |(typeCount x v : ℝ) / n - P.pmf v| ≤ δ
      calc _ ≤ ∑ _v : X, 2 * τ := Finset.sum_le_sum fun v _ => hone v
        _ = L * (2 * τ) := by simp [hL]
        _ ≤ _ := by nlinarith
    have hfin := card_le_ballIndep hEind hEball
    have h6 : Real.exp (n * hav - 2 * τ * n) ≤ (ballIndep G P δ n : ℝ) := by
      refine le_trans ?_ (hEcard.trans (by exact_mod_cast hfin))
      have : Real.exp (n * hav - τ * n) = Real.exp (τ * n) * Real.exp (n * hav - 2 * τ * n) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]
      have := mul_le_mul_of_nonneg_right g2 (Real.exp_nonneg (n * hav - 2 * τ * n))
      linarith
    have h7 := Real.log_le_log (Real.exp_pos _) h6
    rw [Real.log_exp] at h7
    have h8 : ∑ S, R.pmf S * h S - τ ≤ hav := by
      have h9 : ∑ S, R.pmf S * h S - hav ≤ η * H₀ := by
        rw [hhav, ← Finset.sum_sub_distrib]
        calc _ ≤ ∑ S, η * |h S| := by
              refine Finset.sum_le_sum fun S _ => ?_
              rw [← sub_mul]
              refine (le_abs_self _).trans ?_
              rw [abs_mul, abs_sub_comm]
              exact mul_le_mul_of_nonneg_right (hclose S).le (abs_nonneg _)
          _ ≤ _ := by rw [← Finset.mul_sum]; gcongr; linarith
      linarith
    unfold ballRate log2
    rw [le_div_iff₀ hn', le_div_iff₀ hl]
    have h10 : (shannonEntropy P - mutualInfo Q - γ) * Real.log 2 ≤ hav - 2 * τ := by
      rw [sub_mul, hcond]; linarith
    calc (shannonEntropy P - mutualInfo Q - γ) * n * Real.log 2 =
          n * ((shannonEntropy P - mutualInfo Q - γ) * Real.log 2) := by ring
      _ ≤ n * (hav - 2 * τ) := by gcongr
      _ ≤ _ := by linarith
  have := le_limsup_of_frequently_le hfreq.frequently (ballRate_bdd G P δ)
  linarith

section final
variable [DecidableEq X]

/-- `H(P) - H(G, P) ≤ A(G, P) ≤ H(Gᶜ, P)`. -/
theorem typeCapacity_sandwich (G : SimpleGraph X) (P : ProbDist X) :
    shannonEntropy P - kornerGraphEntropy G P ≤ typeCapacity G P ∧
      typeCapacity G P ≤ kornerGraphEntropy Gᶜ P := by
  constructor
  · have : shannonEntropy P - typeCapacity G P ≤ kornerGraphEntropy G P :=
      le_korner fun Q hQ => by linarith [coupling_le_typeCapacity G P hQ]
    linarith
  · exact le_korner fun Q hQ => typeCapacity_le_coupling G P hQ

end final

end InfoTheory.PaperProofs.AvcMaximalErrorShannonCapacity
