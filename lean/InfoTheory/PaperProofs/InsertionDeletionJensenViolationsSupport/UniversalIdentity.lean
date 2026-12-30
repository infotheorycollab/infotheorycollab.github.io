import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SubadditivityAndBracket

/-!
# Lemma 1(2) & Keep-Probability Bound: Universal Edit-Entropy Identity

Proves the second part of Lemma 1 (`lem:basic-identities`) in `main.tex`, plus the edit-type
genie bound `C_IDS(p_d, p_i) ≤ 1 - p_d - p_i`:
* `idsMI_le_universal`: `I_P(X^n; Y) ≤ H(L) + n * (1 - H_3(p_d, 1 - a, p_i) - a) + H_P(E^n | X^n, Y)`.
* `idsMI_uniform_eq_universal`: exact equality at `P = ProbDist.uniform`.
* `idsMI_le_keepProb` and `idsCapacity_le_keepProb`: `C_IDS(p_d, p_i) ≤ 1 - p_d - p_i`.
-/

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.InsertionDeletionJensenViolations

open InfoTheory InfoTheory.Bridge InfoTheory.Problems.InsertionDeletionChannel

/-- Ternary entropy `H_3(p_d, 1 - p_d - p_i, p_i)`. -/
noncomputable def ternaryEntropy (pd pi : ℝ) : ℝ :=
  negPLogP pd + negPLogP (1 - pd - pi) + negPLogP pi

/-- Conditional edit entropy `H_P(E^n | X^n, Y)`. -/
noncomputable def condEditEntropy (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) (P : ProbDist (Fin n → Bool)) : ℝ :=
  condEntropy ((idsJointDist pd pi hpd hpi hp n P).map
    (fun t => (t.2.1, (t.1, idsOut t.1 t.2.1 t.2.2))))

/-- Expected output length `E[L] = n * (1 + pi - pd)`. -/
lemma expected_length (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1) (n : ℕ) :
    ∑ k : Fin (2 * n + 1), (lengthDist pd pi hpd hpi hp n).pmf k * (k.1 : ℝ) =
      (n : ℝ) * (1 + pi - pd) := by
  simp only [lengthDist, ProbDist.map]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have h1 : ∀ e : Fin n → Edit,
      (∑ k : Fin (2 * n + 1),
        (if (⟨∑ i : Fin n, editLen (e i), by
            have h : ∑ i : Fin n, editLen (e i) ≤ ∑ _i : Fin n, 2 :=
              Finset.sum_le_sum (fun i _ => by cases e i <;> decide)
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
            omega⟩ : Fin (2 * n + 1)) = k
          then (editDist pd pi hpd hpi hp n).pmf e else 0) * (k.1 : ℝ)) =
      (editDist pd pi hpd hpi hp n).pmf e * (∑ i : Fin n, (editLen (e i) : ℝ)) := by
    intro e
    let k0 : Fin (2 * n + 1) := ⟨∑ i : Fin n, editLen (e i), by
      have h : ∑ i : Fin n, editLen (e i) ≤ ∑ _i : Fin n, 2 :=
        Finset.sum_le_sum (fun i _ => by cases e i <;> decide)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
      omega⟩
    rw [Finset.sum_eq_single k0]
    · simp [k0, Nat.cast_sum]
    · intro k _ hk; simp [Ne.symm hk, k0]
    · intro h; exact absurd (Finset.mem_univ _) h
  trans (∑ e : Fin n → Edit, (editDist pd pi hpd hpi hp n).pmf e * (∑ i : Fin n, (editLen (e i) : ℝ)))
  · exact Finset.sum_congr rfl (fun e _ => by convert h1 e)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcoord : ∀ i : Fin n,
      (∑ e : Fin n → Edit, (editDist pd pi hpd hpi hp n).pmf e * (editLen (e i) : ℝ)) =
      1 + pi - pd := by
    intro i
    have h := iidDist_sum_coord (editDist1 pd pi hpd hpi hp) (fun a : Edit => (editLen a : ℝ)) i
    rw [show editDist pd pi hpd hpi hp n = iidDist (editDist1 pd pi hpd hpi hp) n from rfl, h]
    have : (Finset.univ : Finset Edit) = {Edit.D, Edit.K, Edit.I} := rfl
    rw [this]
    simp [editDist1, editProb1, editLen]
    ring
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Output entropy upper bound `H_P(Y) ≤ H(L) + n * (1 + pi - pd)` via KL divergence. -/
lemma shannonEntropy_idsY_le (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) (P : ProbDist (Fin n → Bool)) :
    shannonEntropy (idsXYDist pd pi hpd hpi hp n P).snd ≤
      lengthEntropy pd pi hpd hpi hp n + (n : ℝ) * (1 + pi - pd) := by
  set PY := (idsXYDist pd pi hpd hpi hp n P).snd
  set PL := lengthDist pd pi hpd hpi hp n
  have hPL : PY.map Sigma.fst = PL := idsXYDist_snd_map_fst pd pi hpd hpi hp n P
  let QY : ProbDist (OutType n) :=
    { pmf := fun y => PL.pmf y.1 * ((1 : ℝ) / 2) ^ y.1.1
      nonneg := fun y => mul_nonneg (PL.nonneg y.1) (by positivity)
      sum_one := by
        rw [Fintype.sum_sigma]
        have : ∀ k : Fin (2 * n + 1),
            (∑ _v : Fin k.1 → Bool, PL.pmf k * ((1 : ℝ) / 2) ^ k.1) = PL.pmf k := by
          intro k
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
          have h2 : (((2 : ℕ) ^ k.1 : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ k.1 = 1 := by
            push_cast; rw [← mul_pow]; norm_num
          rw [mul_left_comm, h2, mul_one]
        simp_rw [this]
        exact PL.sum_one }
  have hac : AbsCont PY QY := by
    intro y hQ0
    have hpow : (0 : ℝ) < ((1 : ℝ) / 2) ^ y.1.1 := by positivity
    have hPL0 : PL.pmf y.1 = 0 := (mul_eq_zero.mp hQ0).resolve_right (ne_of_gt hpow)
    have hsum : (∑ y' : OutType n, if y'.1 = y.1 then PY.pmf y' else 0) = 0 := by
      have := congrArg (fun D : ProbDist (Fin (2 * n + 1)) => D.pmf y.1) hPL
      simp only [ProbDist.map, hPL0] at this
      convert this
    have hle : PY.pmf y ≤ ∑ y' : OutType n, if y'.1 = y.1 then PY.pmf y' else 0 := by
      have hterm := Finset.single_le_sum (f := fun y' : OutType n => if y'.1 = y.1 then PY.pmf y' else 0)
        (fun y' _ => by split_ifs <;> [exact PY.nonneg y'; exact le_rfl]) (Finset.mem_univ y)
      simpa using hterm
    linarith [PY.nonneg y]
  have hkl := klDivergence_nonneg PY QY hac
  have hfiber : ∀ k : Fin (2 * n + 1), (∑ v : Fin k.1 → Bool, PY.pmf ⟨k, v⟩) = PL.pmf k := by
    intro k
    have := congrArg (fun D : ProbDist (Fin (2 * n + 1)) => D.pmf k) hPL
    simp only [ProbDist.map] at this
    rw [← this, Fintype.sum_sigma]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [hk']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hkl_eq : klDivergence PY QY =
      lengthEntropy pd pi hpd hpi hp n + (n : ℝ) * (1 + pi - pd) - shannonEntropy PY := by
    unfold klDivergence shannonEntropy lengthEntropy
    have hterm : ∀ y : OutType n,
        (if PY.pmf y ≤ 0 then (0 : ℝ) else PY.pmf y * log2 (PY.pmf y / QY.pmf y)) =
        -negPLogP (PY.pmf y) + PY.pmf y * (-log2 (PL.pmf y.1)) + PY.pmf y * (y.1.1 : ℝ) := by
      intro y
      by_cases hy : PY.pmf y = 0
      · simp [hy, negPLogP_zero]
      · have hy_pos : 0 < PY.pmf y := lt_of_le_of_ne (PY.nonneg y) (Ne.symm hy)
        have hQy_pos : 0 < QY.pmf y := by
          by_contra hle
          exact hy (hac y (le_antisymm (not_lt.mp hle) (QY.nonneg y)))
        have hPL_pos : 0 < PL.pmf y.1 := by
          by_contra hle
          have h0 : PL.pmf y.1 = 0 := le_antisymm (not_lt.mp hle) (PL.nonneg y.1)
          have : QY.pmf y = 0 := by simp [QY, h0]
          linarith
        have hpow_pos : (0 : ℝ) < ((1 : ℝ) / 2) ^ y.1.1 := by positivity
        have hlog_pow : log2 (((1 : ℝ) / 2) ^ y.1.1) = -(y.1.1 : ℝ) := by
          have : ((1 : ℝ) / 2) ^ y.1.1 = ((2 : ℝ) ^ y.1.1)⁻¹ := by rw [one_div, inv_pow]
          rw [this, log2, Real.log_inv, neg_div, ← log2, log2_two_pow]
        simp only [not_le.mpr hy_pos, ite_false, negPLogP, log2_div_pos hy_pos hQy_pos]
        have hlogQ : log2 (QY.pmf y) = log2 (PL.pmf y.1) + -(y.1.1 : ℝ) := by
          change log2 (PL.pmf y.1 * ((1 : ℝ) / 2) ^ y.1.1) = _
          rw [log2_mul_pos hPL_pos hpow_pos, hlog_pow]
        rw [hlogQ]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hL1 : (∑ y : OutType n, PY.pmf y * -log2 (PL.pmf y.1)) =
        ∑ k : Fin (2 * n + 1), negPLogP (PL.pmf k) := by
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      change (∑ v : Fin k.1 → Bool, PY.pmf ⟨k, v⟩ * -log2 (PL.pmf k)) = _
      rw [← Finset.sum_mul, hfiber k]
      by_cases hk : PL.pmf k = 0
      · simp [hk, negPLogP_zero]
      · have hk_pos : 0 < PL.pmf k := lt_of_le_of_ne (PL.nonneg k) (Ne.symm hk)
        simp only [negPLogP, not_le.mpr hk_pos, ite_false]; ring
    have hL2 : (∑ y : OutType n, PY.pmf y * (y.1.1 : ℝ)) = (n : ℝ) * (1 + pi - pd) := by
      rw [← expected_length pd pi hpd hpi hp n, Fintype.sum_sigma]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      change (∑ v : Fin k.1 → Bool, PY.pmf ⟨k, v⟩ * (k.1 : ℝ)) = _
      rw [← Finset.sum_mul, hfiber k]
    rw [hL1, hL2]
    change -(∑ y : OutType n, negPLogP (PY.pmf y)) + (∑ k : Fin (2 * n + 1), negPLogP (PL.pmf k)) +
        (n : ℝ) * (1 + pi - pd) =
      (∑ k : Fin (2 * n + 1), negPLogP (PL.pmf k)) + (n : ℝ) * (1 + pi - pd) -
        (∑ y : OutType n, negPLogP (PY.pmf y))
    ring
  linarith

/-- Under uniform input `U_n`, `P_Y(y) = Pr(L = |y|) * 2^{-|y|}`. -/
lemma idsXYDist_uniform_snd_pmf (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) (y : OutType n) :
    (idsXYDist pd pi hpd hpi hp n ProbDist.uniform).snd.pmf y =
      (lengthDist pd pi hpd hpi hp n).pmf y.1 * ((1 : ℝ) / 2) ^ y.1.1 := by
  have hfixed : ∀ (m : ℕ) (e : Fin m → Edit) (l : List Bool),
      (∑ x : Fin m → Bool, ((1 : ℝ) / 2) ^ m *
        ∑ r : Fin m → Bool × Bool, ((1 : ℝ) / 4) ^ m *
          (if idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r) = l then 1 else 0)) =
      if l.length = ∑ i : Fin m, editLen (e i) then ((1 : ℝ) / 2) ^ l.length else 0 := by
    intro m
    induction m with
    | zero =>
        intro e l
        simp only [List.ofFn_zero, Finset.univ_unique, Finset.sum_singleton, pow_zero, one_mul,
          idsOutList, Finset.sum_empty]
        cases l <;> simp
    | succ m ih =>
        intro e l
        let xEquiv : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) := Fin.consEquiv (fun _ => Bool)
        let rEquiv : (Bool × Bool) × (Fin m → Bool × Bool) ≃ (Fin (m + 1) → Bool × Bool) :=
          Fin.consEquiv (fun _ => Bool × Bool)
        rw [← xEquiv.sum_comp, Fintype.sum_prod_type]
        let e0 := e 0
        let es : Fin m → Edit := fun i => e i.succ
        have heList : List.ofFn e = e0 :: List.ofFn es := List.ofFn_succ
        have hsum_len : (∑ i : Fin (m + 1), editLen (e i)) = editLen e0 + ∑ i : Fin m, editLen (es i) :=
          Fin.sum_univ_succ _
        rw [hsum_len]
        have hstep : ∀ (x0 : Bool) (xs : Fin m → Bool),
            ((1 : ℝ) / 2) ^ (m + 1) *
              (∑ r : Fin (m + 1) → Bool × Bool, ((1 : ℝ) / 4) ^ (m + 1) *
                (if idsOutList (List.ofFn (xEquiv (x0, xs))) (List.ofFn e) (List.ofFn r) = l then 1 else 0)) =
            ((1 : ℝ) / 2) * (((1 : ℝ) / 2) ^ m *
              ∑ r0 : Bool × Bool, ((1 : ℝ) / 4) *
                ∑ rs : Fin m → Bool × Bool, ((1 : ℝ) / 4) ^ m *
                  (if editOut x0 e0 r0 ++ idsOutList (List.ofFn xs) (List.ofFn es) (List.ofFn rs) = l then 1 else 0)) := by
          intro x0 xs
          rw [← rEquiv.sum_comp, Fintype.sum_prod_type, pow_succ', mul_assoc]
          congr 2
          refine Finset.sum_congr rfl (fun r0 _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun rs _ => ?_)
          have hxL : List.ofFn (xEquiv (x0, xs)) = x0 :: List.ofFn xs := by rw [List.ofFn_succ]; rfl
          have hrL : List.ofFn (rEquiv (r0, rs)) = r0 :: List.ofFn rs := by rw [List.ofFn_succ]; rfl
          rw [hxL, heList, hrL, idsOutList, pow_succ', mul_assoc]
        simp_rw [hstep]
        cases he0 : e0 with
        | D =>
            have hDlen : editLen Edit.D = 0 := rfl
            rw [hDlen, zero_add]
            have hnil : ∀ (x0 : Bool) (xs : Fin m → Bool) (r0 : Bool × Bool) (rs : Fin m → Bool × Bool),
                (if editOut x0 Edit.D r0 ++ idsOutList (List.ofFn xs) (List.ofFn es) (List.ofFn rs) = l
                  then (1 : ℝ) else 0) =
                if idsOutList (List.ofFn xs) (List.ofFn es) (List.ofFn rs) = l then 1 else 0 := by
              intro _ _ _ _; rfl
            have hconstR : ∀ (c : ℝ), (∑ _r0 : Bool × Bool, ((1 : ℝ) / 4) * c) = c := by
              intro c; rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]; push_cast; ring
            have hconstX : ∀ (c : ℝ), (∑ _x0 : Bool, ((1 : ℝ) / 2) * c) = c := by
              intro c; rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]; push_cast; ring
            simp_rw [hnil, hconstR]
            trans (∑ _x0 : Bool, ((1 : ℝ) / 2) * ∑ xs : Fin m → Bool, ((1 : ℝ) / 2) ^ m *
              ∑ rs : Fin m → Bool × Bool, ((1 : ℝ) / 4) ^ m *
                (if idsOutList (List.ofFn xs) (List.ofFn es) (List.ofFn rs) = l then 1 else 0))
            · exact Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
            rw [hconstX]
            exact ih es l
        | K =>
            have hKlen : editLen Edit.K = 1 := rfl
            rw [hKlen]
            have hconstR : ∀ (c : ℝ), (∑ _r0 : Bool × Bool, ((1 : ℝ) / 4) * c) = c := by
              intro c; rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]; push_cast; ring
            cases l with
            | nil =>
                have hnil : ∀ (x0 : Bool) (xs : Fin m → Bool) (r0 : Bool × Bool) (rs : Fin m → Bool × Bool),
                    (if editOut x0 Edit.K r0 ++ idsOutList (List.ofFn xs) (List.ofFn es) (List.ofFn rs) = []
                      then (1 : ℝ) else 0) = 0 := by
                  intro _ _ _ _; simp [editOut]
                simp_rw [hnil]; simp; omega
            | cons b ys =>
                have hcons0 : ∀ (x0 : Bool) (xs : Fin m → Bool) (r0 : Bool × Bool) (rs : Fin m → Bool × Bool),
                    (if editOut x0 Edit.K r0 ++ idsOutList (List.ofFn xs) (List.ofFn es) (List.ofFn rs) = b :: ys
                      then (1 : ℝ) else 0) =
                    if x0 = b ∧ idsOutList (List.ofFn xs) (List.ofFn es) (List.ofFn rs) = ys then 1 else 0 := by
                  intro _ _ _ _; simp [editOut]
                simp_rw [hcons0, hconstR]
                have hcons : ∀ (x0 : Bool),
                    (∑ xs : Fin m → Bool, ((1 : ℝ) / 2) * (((1 : ℝ) / 2) ^ m *
                      ∑ rs : Fin m → Bool × Bool, ((1 : ℝ) / 4) ^ m *
                        (if x0 = b ∧ idsOutList (List.ofFn xs) (List.ofFn es) (List.ofFn rs) = ys then 1 else 0))) =
                    if x0 = b then ((1 : ℝ) / 2) *
                      (∑ xs : Fin m → Bool, ((1 : ℝ) / 2) ^ m *
                        ∑ rs : Fin m → Bool × Bool, ((1 : ℝ) / 4) ^ m *
                          (if idsOutList (List.ofFn xs) (List.ofFn es) (List.ofFn rs) = ys then 1 else 0))
                    else 0 := by
                  intro x0
                  by_cases hxb : x0 = b
                  · subst hxb; simp only [true_and, ite_true, ← Finset.mul_sum]
                  · simp [hxb]
                simp_rw [hcons]
                rw [Finset.sum_eq_single b]
                · simp only [ite_true, ih es ys, List.length_cons, pow_succ']
                  by_cases hlen : ys.length = ∑ i : Fin m, editLen (es i)
                  · have hlen' : ys.length + 1 = 1 + ∑ i : Fin m, editLen (es i) := by omega
                    rw [if_pos hlen, if_pos hlen']
                  · have hlen' : ys.length + 1 ≠ 1 + ∑ i : Fin m, editLen (es i) := by omega
                    rw [if_neg hlen, if_neg hlen']; ring
                · intro x0 _ hx0; simp [hx0]
                · intro h; exact absurd (Finset.mem_univ _) h
        | I =>
            have hIlen : editLen Edit.I = 2 := rfl
            rw [hIlen]
            cases l with
            | nil =>
                have hnil : ∀ (x0 : Bool) (xs : Fin m → Bool) (r0 : Bool × Bool) (rs : Fin m → Bool × Bool),
                    (if editOut x0 Edit.I r0 ++ idsOutList (List.ofFn xs) (List.ofFn es) (List.ofFn rs) = []
                      then (1 : ℝ) else 0) = 0 := by
                  intro _ _ _ _; simp [editOut]
                simp_rw [hnil]; simp; omega
            | cons b₁ l' =>
                cases l' with
                | nil =>
                    have hnil : ∀ (x0 : Bool) (xs : Fin m → Bool) (r0 : Bool × Bool) (rs : Fin m → Bool × Bool),
                        (if editOut x0 Edit.I r0 ++ idsOutList (List.ofFn xs) (List.ofFn es) (List.ofFn rs) = [b₁]
                          then (1 : ℝ) else 0) = 0 := by
                      intro _ _ _ _; simp [editOut]
                    simp_rw [hnil]; simp; omega
                | cons b₂ ys =>
                    have hconstX : ∀ (c : ℝ), (∑ _x0 : Bool, ((1 : ℝ) / 2) * c) = c := by
                      intro c; rw [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]; push_cast; ring
                    have hpairR : ∀ (c : ℝ),
                        (∑ r0 : Bool × Bool, ((1 : ℝ) / 4) * (if r0.1 = b₁ ∧ r0.2 = b₂ then c else 0)) =
                          ((1 : ℝ) / 4) * c := by
                      intro c
                      rw [Finset.sum_eq_single (b₁, b₂)]
                      · simp
                      · intro ⟨a, b⟩ _ hab
                        have : ¬(a = b₁ ∧ b = b₂) := fun ⟨h1, h2⟩ => hab (Prod.ext h1 h2)
                        simp [this]
                      · intro h; exact absurd (Finset.mem_univ _) h
                    have hinner : ∀ (x0 : Bool) (xs : Fin m → Bool) (r0 : Bool × Bool),
                        (∑ rs : Fin m → Bool × Bool, ((1 : ℝ) / 4) ^ m *
                          (if editOut x0 Edit.I r0 ++ idsOutList (List.ofFn xs) (List.ofFn es) (List.ofFn rs) = b₁ :: b₂ :: ys
                            then 1 else 0)) =
                        if r0.1 = b₁ ∧ r0.2 = b₂ then
                          ∑ rs : Fin m → Bool × Bool, ((1 : ℝ) / 4) ^ m *
                            (if idsOutList (List.ofFn xs) (List.ofFn es) (List.ofFn rs) = ys then 1 else 0)
                        else 0 := by
                      intro x0 xs r0; by_cases h1 : r0.1 = b₁ <;> by_cases h2 : r0.2 = b₂ <;> simp [editOut, h1, h2]
                    simp_rw [hinner, hpairR]
                    trans (∑ _x0 : Bool, ((1 : ℝ) / 2) * ∑ xs : Fin m → Bool, ((1 : ℝ) / 2) ^ m *
                        (((1 : ℝ) / 4) * ∑ rs : Fin m → Bool × Bool, ((1 : ℝ) / 4) ^ m *
                          (if idsOutList (List.ofFn xs) (List.ofFn es) (List.ofFn rs) = ys then 1 else 0)))
                    · exact Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)
                    rw [hconstX]
                    have hpull : (∑ xs : Fin m → Bool, ((1 : ℝ) / 2) ^ m *
                        (((1 : ℝ) / 4) * ∑ rs : Fin m → Bool × Bool, ((1 : ℝ) / 4) ^ m *
                          (if idsOutList (List.ofFn xs) (List.ofFn es) (List.ofFn rs) = ys then 1 else 0))) =
                        ((1 : ℝ) / 4) * ∑ xs : Fin m → Bool, ((1 : ℝ) / 2) ^ m *
                          ∑ rs : Fin m → Bool × Bool, ((1 : ℝ) / 4) ^ m *
                            (if idsOutList (List.ofFn xs) (List.ofFn es) (List.ofFn rs) = ys then 1 else 0) := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun xs _ => by ring)
                    rw [hpull, ih es ys]
                    simp only [List.length_cons]
                    by_cases hlen : ys.length = ∑ i : Fin m, editLen (es i)
                    · have hlen' : ys.length + 1 + 1 = 2 + ∑ i : Fin m, editLen (es i) := by omega
                      rw [if_pos hlen, if_pos hlen']
                      simp only [pow_succ']
                      ring
                    · have hlen' : ys.length + 1 + 1 ≠ 2 + ∑ i : Fin m, editLen (es i) := by omega
                      rw [if_neg hlen, if_neg hlen']; ring
  rw [idsXYDist_snd_pmf]
  simp_rw [idsProb_eq_sum_edit_repl]
  have hunif : ∀ x : Fin n → Bool, (ProbDist.uniform : ProbDist (Fin n → Bool)).pmf x = ((1 : ℝ) / 2) ^ n := by
    intro x
    simp only [ProbDist.uniform, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast; rw [one_div, one_div, inv_pow]
  simp_rw [hunif, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hswap : ∀ e : Fin n → Edit,
      (∑ x : Fin n → Bool, ((1 : ℝ) / 2) ^ n * ((∏ i, editProb1 pd pi (e i)) *
        ∑ r : Fin n → Bool × Bool, ((1 : ℝ) / 4) ^ n *
          (if idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r) = List.ofFn y.2 then 1 else 0))) =
      (∏ i, editProb1 pd pi (e i)) *
        (if y.1.1 = ∑ i : Fin n, editLen (e i) then ((1 : ℝ) / 2) ^ y.1.1 else 0) := by
    intro e
    have hpull : (∑ x : Fin n → Bool, ((1 : ℝ) / 2) ^ n * ((∏ i, editProb1 pd pi (e i)) *
        ∑ r : Fin n → Bool × Bool, ((1 : ℝ) / 4) ^ n *
          (if idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r) = List.ofFn y.2 then 1 else 0))) =
        (∏ i, editProb1 pd pi (e i)) *
          ∑ x : Fin n → Bool, ((1 : ℝ) / 2) ^ n *
            ∑ r : Fin n → Bool × Bool, ((1 : ℝ) / 4) ^ n *
              (if idsOutList (List.ofFn x) (List.ofFn e) (List.ofFn r) = List.ofFn y.2 then 1 else 0) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => by ring)
    rw [hpull, hfixed n e (List.ofFn y.2)]
    simp only [List.length_ofFn]
  trans (∑ e : Fin n → Edit, (∏ i, editProb1 pd pi (e i)) *
        (if y.1.1 = ∑ i : Fin n, editLen (e i) then ((1 : ℝ) / 2) ^ y.1.1 else 0))
  · exact Finset.sum_congr rfl (fun e _ => by convert hswap e; rw [Finset.mul_sum, Finset.mul_sum])
  simp only [lengthDist, ProbDist.map, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  have he : (editDist pd pi hpd hpi hp n).pmf e = ∏ i, editProb1 pd pi (e i) := rfl
  rw [he]
  by_cases hlen : ∑ i : Fin n, editLen (e i) = y.1.1
  · have hlen' : y.1.1 = ∑ i : Fin n, editLen (e i) := hlen.symm
    have heq : (⟨∑ i : Fin n, editLen (e i), by
        have h : ∑ i : Fin n, editLen (e i) ≤ ∑ _i : Fin n, 2 :=
          Finset.sum_le_sum (fun i _ => by cases e i <;> decide)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
        omega⟩ : Fin (2 * n + 1)) = y.1 := Fin.ext hlen
    rw [if_pos hlen', if_pos heq]
  · have hne1 : y.1.1 ≠ ∑ i : Fin n, editLen (e i) := Ne.symm hlen
    have hne2 : (⟨∑ i : Fin n, editLen (e i), by
        have h : ∑ i : Fin n, editLen (e i) ≤ ∑ _i : Fin n, 2 :=
          Finset.sum_le_sum (fun i _ => by cases e i <;> decide)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
        omega⟩ : Fin (2 * n + 1)) ≠ y.1 := fun h => hlen (congrArg Fin.val h)
    rw [if_neg hne1, if_neg hne2]; ring

/-- Under uniform input `U_n`, `H_{U_n}(Y) = H(L) + n * (1 + pi - pd)`. -/
lemma shannonEntropy_idsY_uniform (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) :
    shannonEntropy (idsXYDist pd pi hpd hpi hp n ProbDist.uniform).snd =
      lengthEntropy pd pi hpd hpi hp n + (n : ℝ) * (1 + pi - pd) := by
  unfold shannonEntropy lengthEntropy
  rw [Fintype.sum_sigma]
  have hrow : ∀ k : Fin (2 * n + 1),
      (∑ v : Fin k.1 → Bool, negPLogP ((idsXYDist pd pi hpd hpi hp n ProbDist.uniform).snd.pmf ⟨k, v⟩)) =
      negPLogP ((lengthDist pd pi hpd hpi hp n).pmf k) +
        (lengthDist pd pi hpd hpi hp n).pmf k * (k.1 : ℝ) := by
    intro k
    simp_rw [idsXYDist_uniform_snd_pmf]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
    set p := (lengthDist pd pi hpd hpi hp n).pmf k
    by_cases hp0 : p = 0
    · simp [hp0, negPLogP_zero]
    · have hp_pos : 0 < p := lt_of_le_of_ne ((lengthDist pd pi hpd hpi hp n).nonneg k) (Ne.symm hp0)
      have hpow_pos : (0 : ℝ) < ((1 : ℝ) / 2) ^ k.1 := by positivity
      have hmul_pos : 0 < p * ((1 : ℝ) / 2) ^ k.1 := mul_pos hp_pos hpow_pos
      have hlog_pow : log2 (((1 : ℝ) / 2) ^ k.1) = -(k.1 : ℝ) := by
        have : ((1 : ℝ) / 2) ^ k.1 = ((2 : ℝ) ^ k.1)⁻¹ := by rw [one_div, inv_pow]
        rw [this, log2, Real.log_inv, neg_div, ← log2, log2_two_pow]
      simp only [negPLogP, not_le.mpr hmul_pos, not_le.mpr hp_pos, ite_false,
        log2_mul_pos hp_pos hpow_pos, hlog_pow]
      have h2 : (((2 : ℕ) ^ k.1 : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ k.1 = 1 := by
        push_cast; rw [← mul_pow]; norm_num
      have hcalc : (((2 : ℕ) ^ k.1 : ℕ) : ℝ) * (-(p * ((1 : ℝ) / 2) ^ k.1) * (log2 p + -(k.1 : ℝ))) =
          -((((2 : ℕ) ^ k.1 : ℕ) : ℝ) * ((1 : ℝ) / 2) ^ k.1) * p * (log2 p + -(k.1 : ℝ)) := by ring
      rw [hcalc, h2]; ring
  simp_rw [hrow, Finset.sum_add_distrib]
  rw [expected_length pd pi hpd hpi hp n]
  rfl

/-- Masked replacement pairs: `some (r i)` at `I`-positions, `none` otherwise. -/
def maskR {n : ℕ} (e : Fin n → Edit) (r : Fin n → Bool × Bool) : Fin n → Option (Bool × Bool) :=
  fun i => if e i = Edit.I then some (r i) else none

/-- Deterministic left-to-right parser recovering masked replacement pairs from `(E, Y)`. -/
def parseMaskList : List Edit → List Bool → List (Option (Bool × Bool))
  | [], _ => []
  | Edit.D :: es, ys => none :: parseMaskList es ys
  | Edit.K :: es, ys => none :: parseMaskList es ys.tail
  | Edit.I :: es, b₁ :: b₂ :: ys => some (b₁, b₂) :: parseMaskList es ys
  | Edit.I :: es, _ => none :: parseMaskList es []

lemma parseMaskList_idsOutList :
    ∀ (xs : List Bool) (es : List Edit) (rs : List (Bool × Bool)),
      xs.length = es.length → xs.length = rs.length →
      parseMaskList es (idsOutList xs es rs) =
        List.zipWith (fun e r => if e = Edit.I then some r else none) es rs
  | [], [], [], _, _ => rfl
  | [], _ :: _, _, h1, _ => by simp at h1
  | [], _, _ :: _, _, h2 => by simp at h2
  | _ :: _, [], _, h1, _ => by simp at h1
  | _ :: _, _, [], _, h2 => by simp at h2
  | x :: xs, e :: es, r :: rs, h1, h2 => by
      cases e with
      | D =>
          simp only [idsOutList, editOut, List.nil_append, parseMaskList,
            List.zipWith_cons_cons, reduceCtorEq, ite_false]
          congr 1
          exact parseMaskList_idsOutList xs es rs (by simpa using h1) (by simpa using h2)
      | K =>
          simp only [idsOutList, editOut, List.cons_append, List.nil_append,
            parseMaskList, List.tail_cons, List.zipWith_cons_cons, reduceCtorEq, ite_false]
          congr 1
          exact parseMaskList_idsOutList xs es rs (by simpa using h1) (by simpa using h2)
      | I =>
          simp only [idsOutList, editOut, List.cons_append, List.nil_append,
            parseMaskList, List.zipWith_cons_cons, ite_true]
          congr 1
          exact parseMaskList_idsOutList xs es rs (by simpa using h1) (by simpa using h2)

/-- Conditional output entropy identity:
    `H_P(Y | X^n) = n * H_3(p_d, 1 - a, p_i) + 2 * n * p_i - H_P(E^n | X^n, Y)`. -/
lemma condEntropy_idsY_eq (pd pi : ℝ) (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) (P : ProbDist (Fin n → Bool)) :
    condEntropy ((idsXYDist pd pi hpd hpi hp n P).map Prod.swap) =
      (n : ℝ) * ternaryEntropy pd pi + 2 * (n : ℝ) * pi -
        condEditEntropy pd pi hpd hpi hp n P := by
  set J := idsJointDist pd pi hpd hpi hp n P
  set QXY := idsXYDist pd pi hpd hpi hp n P
  set QEXY := J.map (fun t => (t.2.1, (t.1, idsOut t.1 t.2.1 t.2.2)))
  set QEM := J.map (fun t => (t.1, (t.2.1, maskR t.2.1 t.2.2)))
  have hH_eq : shannonEntropy QEXY = shannonEntropy QEM := by
    let g : (Fin n → Bool) × (Fin n → Edit) × (Fin n → Option (Bool × Bool)) →
        (Fin n → Edit) × (Fin n → Bool) × OutType n :=
      fun ⟨x, e, m⟩ => (e, (x, idsOut x e (fun i => (m i).getD (false, false))))
    have hcomp : QEXY = QEM.map g := by
      rw [map_comp_eq]
      have hfun : (g ∘ fun t : (Fin n → Bool) × (Fin n → Edit) × (Fin n → Bool × Bool) =>
          (t.1, (t.2.1, maskR t.2.1 t.2.2))) =
          fun t => (t.2.1, (t.1, idsOut t.1 t.2.1 t.2.2)) := by
        funext ⟨x, e, r⟩
        simp only [Function.comp_apply, g]
        congr 2
        apply outType_ext
        rw [idsOut_toList, idsOut_toList]
        have hdep : ∀ (xs : List Bool) (es : List Edit) (rs₁ rs₂ : List (Bool × Bool))
            (h1 : xs.length = es.length) (h2 : xs.length = rs₁.length) (h3 : xs.length = rs₂.length),
            (∀ (i : ℕ) (hi : i < es.length), es[i] = Edit.I →
              rs₁[i]'(by omega) = rs₂[i]'(by omega)) →
            idsOutList xs es rs₁ = idsOutList xs es rs₂ := by
          intro xs
          induction xs with
          | nil => intro es rs₁ rs₂ _ _ _ _; simp [idsOutList]
          | cons x xs ih =>
              intro es rs₁ rs₂ h1 h2 h3 hagree
              cases es with
              | nil => simp at h1
              | cons e es =>
                  cases rs₁ with
                  | nil => simp at h2
                  | cons r₁ rs₁ =>
                      cases rs₂ with
                      | nil => simp at h3
                      | cons r₂ rs₂ =>
                          simp only [idsOutList]
                          congr 1
                          · cases e with
                            | D => rfl
                            | K => rfl
                            | I =>
                                have := hagree 0 (by simp) rfl
                                simp at this; rw [this]
                          · exact ih es rs₁ rs₂ (by simpa using h1) (by simpa using h2) (by simpa using h3)
                              (fun i hi hI => hagree (i + 1) (by simpa using hi) hI)
        apply hdep _ _ _ _ (by simp) (by simp) (by simp)
        intro i hi hI
        simp only [List.length_ofFn] at hi
        simp only [List.getElem_ofFn] at hI ⊢
        simp [maskR, hI]
      rw [hfun]
    let hinv : (Fin n → Edit) × (Fin n → Bool) × OutType n →
        (Fin n → Bool) × (Fin n → Edit) × (Fin n → Option (Bool × Bool)) :=
      fun ⟨e, x, y⟩ =>
        let l := parseMaskList (List.ofFn e) (List.ofFn y.2)
        (x, (e, fun i => l.getD i.1 none))
    have hcomp2 : QEM = QEXY.map hinv := by
      rw [map_comp_eq]
      have hfun : (hinv ∘ fun t : (Fin n → Bool) × (Fin n → Edit) × (Fin n → Bool × Bool) =>
          (t.2.1, (t.1, idsOut t.1 t.2.1 t.2.2))) =
          fun t => (t.1, (t.2.1, maskR t.2.1 t.2.2)) := by
        funext ⟨x, e, r⟩
        simp only [Function.comp_apply, hinv, idsOut_toList]
        rw [parseMaskList_idsOutList _ _ _ (by simp) (by simp)]
        congr 2
        funext i
        have hi : i.1 < (List.zipWith (fun e r => if e = Edit.I then some r else none)
            (List.ofFn e) (List.ofFn r)).length := by simp
        simp [List.getD, List.getElem?_eq_getElem hi, maskR]
      rw [hfun]
    exact le_antisymm (by rw [hcomp]; exact shannonEntropy_map_le g QEM)
      (by rw [hcomp2]; exact shannonEntropy_map_le hinv QEXY)
  have hQEM : QEM = P.prod (((editDist pd pi hpd hpi hp n).prod (replDist n)).map
      (fun er => (er.1, maskR er.1 er.2))) := by
    have h := probDist_prod_map P ((editDist pd pi hpd hpi hp n).prod (replDist n))
      id (fun er => (er.1, maskR er.1 er.2))
    rw [probDist_map_id] at h
    exact h
  have hEM_ent : shannonEntropy (((editDist pd pi hpd hpi hp n).prod (replDist n)).map
      (fun er => (er.1, maskR er.1 er.2))) = (n : ℝ) * ternaryEntropy pd pi + 2 * (n : ℝ) * pi := by
    let singleEM : ProbDist (Edit × Option (Bool × Bool)) :=
      ((editDist1 pd pi hpd hpi hp).prod (ProbDist.uniform : ProbDist (Bool × Bool))).map
        (fun er => (er.1, if er.1 = Edit.I then some er.2 else none))
    let eCoord : (Fin n → Edit × Option (Bool × Bool)) ≃
        (Fin n → Edit) × (Fin n → Option (Bool × Bool)) :=
      Equiv.arrowProdEquivProdArrow _ _ _
    have hprod_eq : ((editDist pd pi hpd hpi hp n).prod (replDist n)).map
        (fun er => (er.1, maskR er.1 er.2)) = (iidDist singleEM n).map eCoord := by
      apply probDist_ext; intro ⟨e, m⟩
      simp only [ProbDist.map, ProbDist.prod, iidDist]
      have hRHS : (∑ f : Fin n → Edit × Option (Bool × Bool),
          if eCoord f = (e, m) then ∏ i : Fin n, singleEM.pmf (f i) else 0) =
          ∏ i : Fin n, singleEM.pmf (e i, m i) := by
        rw [Finset.sum_eq_single (fun i => (e i, m i))]
        · simp [eCoord]
        · intro f _ hf
          have hne : eCoord f ≠ (e, m) := by
            intro h; apply hf; funext i
            exact Prod.ext (congrArg (fun p => p.1 i) h) (congrArg (fun p => p.2 i) h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      trans (∏ i : Fin n, singleEM.pmf (e i, m i))
      swap
      · symm; convert hRHS
      have hsingle : ∀ (ei : Edit) (mi : Option (Bool × Bool)),
          singleEM.pmf (ei, mi) =
            editProb1 pd pi ei * ∑ ri : Bool × Bool, ((1 : ℝ) / 4) *
              (if (if ei = Edit.I then some ri else none) = mi then 1 else 0) := by
        intro ei mi
        simp only [singleEM, ProbDist.map, ProbDist.prod, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single ei]
        · simp only [Prod.mk.injEq, true_and, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b₁ _ => Finset.sum_congr rfl (fun b₂ _ => ?_))
          have hu : (ProbDist.uniform : ProbDist (Bool × Bool)).pmf (b₁, b₂) = (1 : ℝ) / 4 := by
            norm_num [ProbDist.uniform, Fintype.card_prod, Fintype.card_bool]
          rw [hu]; change (if _ then editProb1 pd pi ei * (1 / 4) else 0) = _
          split_ifs <;> ring
        · intro a _ ha; simp [ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hsingle]
      rw [Finset.prod_mul_distrib, Fintype.prod_sum]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single e]
      · simp only [Prod.mk.injEq, true_and, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        have hepmf : (editDist pd pi hpd hpi hp n).pmf e = ∏ i, editProb1 pd pi (e i) := rfl
        rw [hepmf, replDist_pmf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        have hcond : (maskR e r = m) ↔ ∀ i : Fin n, (if e i = Edit.I then some (r i) else none) = m i :=
          funext_iff
        by_cases hm : maskR e r = m
        · have hall := hcond.mp hm
          simp only [hm, ite_true, hall, Finset.prod_const_one, mul_one]
        · have hex : ∃ i : Fin n, (if e i = Edit.I then some (r i) else none) ≠ m i := by
            by_contra hall; push_neg at hall; exact hm (hcond.mpr hall)
          obtain ⟨i₀, hi₀⟩ := hex
          have hprod0 : (∏ i : Fin n, if (if e i = Edit.I then some (r i) else none) = m i then (1 : ℝ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
          simp [hm, hprod0]
      · intro e' _ he'; simp [he']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hprod_eq, shannonEntropy_map_equiv eCoord]
    have hiid : ∀ (k : ℕ), shannonEntropy (iidDist singleEM k) = (k : ℝ) * shannonEntropy singleEM := by
      intro k
      induction k with
      | zero => unfold shannonEntropy iidDist; simp [negPLogP, log2]
      | succ k ih =>
          let eCons : (Edit × Option (Bool × Bool)) × (Fin k → Edit × Option (Bool × Bool)) ≃
              (Fin (k + 1) → Edit × Option (Bool × Bool)) :=
            Fin.consEquiv (fun _ => Edit × Option (Bool × Bool))
          have hstep : iidDist singleEM (k + 1) = (singleEM.prod (iidDist singleEM k)).map eCons := by
            apply probDist_ext; intro f
            simp only [ProbDist.map, ProbDist.prod, iidDist]
            rw [Finset.sum_eq_single (eCons.symm f)]
            · simp only [Equiv.apply_symm_apply, ite_true]
              rw [Fin.prod_univ_succ]; rfl
            · intro p _ hp
              have hne : eCons p ≠ f := fun h => hp (by rw [← h, Equiv.symm_apply_apply])
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hstep, shannonEntropy_map_equiv eCons, shannonEntropy_prod, ih]
          push_cast; ring
    rw [hiid n]
    have hsingle_ent : shannonEntropy singleEM = ternaryEntropy pd pi + 2 * pi := by
      unfold shannonEntropy
      rw [Fintype.sum_prod_type]
      have hEditSum : ∀ (f : Edit → ℝ), (∑ e : Edit, f e) = f Edit.D + f Edit.K + f Edit.I := by
        intro f; have : (Finset.univ : Finset Edit) = {Edit.D, Edit.K, Edit.I} := rfl; rw [this]; simp [add_assoc]
      rw [hEditSum]
      have hpmf : ∀ (e : Edit) (m : Option (Bool × Bool)),
          singleEM.pmf (e, m) =
            match e, m with
            | Edit.D, none => pd
            | Edit.K, none => 1 - pd - pi
            | Edit.I, some _ => pi / 4
            | _, _ => 0 := by
        intro e m
        simp only [singleEM, ProbDist.map, ProbDist.prod, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single e]
        · simp only [Prod.mk.injEq, true_and]
          have hterm : ∀ b : Bool × Bool,
              (if (if e = Edit.I then some b else none) = m then
                (editDist1 pd pi hpd hpi hp).pmf e * (ProbDist.uniform : ProbDist (Bool × Bool)).pmf b
              else 0) =
              if (if e = Edit.I then some b else none) = m then editProb1 pd pi e * ((1 : ℝ) / 4) else 0 := by
            intro b
            have hu : (ProbDist.uniform : ProbDist (Bool × Bool)).pmf b = (1 : ℝ) / 4 := by
              simp [ProbDist.uniform, Fintype.card_prod]
            rw [hu]; rfl
          simp_rw [hterm]
          cases e with
          | D =>
              cases m with
              | none => simp [editProb1, Finset.sum_const, Fintype.card_prod, nsmul_eq_mul]; ring
              | some r => simp [editProb1]
          | K =>
              cases m with
              | none => simp [editProb1, Finset.sum_const, Fintype.card_prod, nsmul_eq_mul]; ring
              | some r => simp [editProb1]
          | I =>
              cases m with
              | none => simp [editProb1]
              | some r =>
                  rcases r with ⟨r₁, r₂⟩
                  simp only [ite_true, Option.some.injEq, Prod.mk.injEq]
                  rw [Finset.sum_eq_single r₁]
                  · simp only [true_and]
                    rw [Finset.sum_eq_single r₂]
                    · simp [editProb1]; ring
                    · intro b _ hb; simp [hb]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · intro a _ ha; simp [ha]
                  · intro h; exact absurd (Finset.mem_univ _) h
        · intro a _ ha; simp [ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hD : (∑ m : Option (Bool × Bool), negPLogP (singleEM.pmf (Edit.D, m))) = negPLogP pd := by
        rw [Fintype.sum_option]; simp [hpmf, negPLogP_zero]
      have hK : (∑ m : Option (Bool × Bool), negPLogP (singleEM.pmf (Edit.K, m))) = negPLogP (1 - pd - pi) := by
        rw [Fintype.sum_option]; simp [hpmf, negPLogP_zero]
      have hI : (∑ m : Option (Bool × Bool), negPLogP (singleEM.pmf (Edit.I, m))) = negPLogP pi + 2 * pi := by
        rw [Fintype.sum_option]
        simp only [hpmf, negPLogP_zero, zero_add, Finset.sum_const, Finset.card_univ,
          Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
        by_cases hpi0 : pi = 0
        · simp [hpi0, negPLogP_zero]
        · have hpi_pos : 0 < pi := lt_of_le_of_ne hpi (Ne.symm hpi0)
          have h4_pos : (0 : ℝ) < 4 := by norm_num
          have hdiv_pos : 0 < pi / 4 := div_pos hpi_pos h4_pos
          have hlog4 : log2 4 = 2 := by
            have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
            rw [this, log2_two_pow]; norm_num
          simp only [negPLogP, not_le.mpr hdiv_pos, not_le.mpr hpi_pos, ite_false,
            log2_div_pos hpi_pos h4_pos, hlog4]
          push_cast; ring
      rw [hD, hK, hI]; unfold ternaryEntropy; ring
    rw [hsingle_ent]; ring
  have hQEXY_snd : QEXY.snd = QXY := by rw [probDist_map_pair_snd]; rfl
  unfold condEntropy condEditEntropy
  rw [shannonEntropy_swap, snd_map_swap, idsXYDist_fst]
  change shannonEntropy QXY - shannonEntropy P =
    (n : ℝ) * ternaryEntropy pd pi + 2 * (n : ℝ) * pi -
      (shannonEntropy QEXY - shannonEntropy QEXY.snd)
  rw [hQEXY_snd, hH_eq, hQEM, shannonEntropy_prod, hEM_ent]
  ring

/-- **Lemma 1(2) (Universal edit-entropy bound):**
    `I_P(X^n; Y) ≤ H(L) + n * (1 - H_3(p_d, 1 - a, p_i) - a) + H_P(E^n | X^n, Y)`. -/
theorem idsMI_le_universal {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) (P : ProbDist (Fin n → Bool)) :
    idsMI pd pi n P ≤
      lengthEntropy pd pi hpd hpi hp n +
        (n : ℝ) * (1 - ternaryEntropy pd pi - (pd + pi)) +
        condEditEntropy pd pi hpd hpi hp n P := by
  rw [idsMI_eq_mutualInfo pd pi hpd hpi hp n P]
  set Q := idsXYDist pd pi hpd hpi hp n P
  have hMI : mutualInfo Q = shannonEntropy Q.snd - condEntropy (Q.map Prod.swap) := by
    rw [← mutualInfo_swap Q]; unfold mutualInfo condEntropy
    rw [fst_map_swap, shannonEntropy_swap]; ring
  rw [hMI, condEntropy_idsY_eq pd pi hpd hpi hp n P]
  linarith [shannonEntropy_idsY_le pd pi hpd hpi hp n P]

/-- **Lemma 1(2) (Equality at uniform input `U_n`):**
    `I_{U_n}(X^n; Y) = H(L) + n * (1 - H_3(p_d, 1 - a, p_i) - a) + H_{U_n}(E^n | X^n, Y)`. -/
theorem idsMI_uniform_eq_universal {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) :
    idsMI pd pi n ProbDist.uniform =
      lengthEntropy pd pi hpd hpi hp n +
        (n : ℝ) * (1 - ternaryEntropy pd pi - (pd + pi)) +
        condEditEntropy pd pi hpd hpi hp n ProbDist.uniform := by
  rw [idsMI_eq_mutualInfo pd pi hpd hpi hp n ProbDist.uniform]
  set Q := idsXYDist pd pi hpd hpi hp n ProbDist.uniform
  have hMI : mutualInfo Q = shannonEntropy Q.snd - condEntropy (Q.map Prod.swap) := by
    rw [← mutualInfo_swap Q]; unfold mutualInfo condEntropy
    rw [fst_map_swap, shannonEntropy_swap]; ring
  rw [hMI, condEntropy_idsY_eq pd pi hpd hpi hp n ProbDist.uniform,
    shannonEntropy_idsY_uniform pd pi hpd hpi hp n]
  ring

/-! ### Edit-type genie bound `C_IDS(p_d, p_i) ≤ 1 - p_d - p_i` -/

theorem idsMI_le_keepProb {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1)
    (n : ℕ) (P : ProbDist (Fin n → Bool)) :
    idsMI pd pi n P ≤ (n : ℝ) * (1 - pd - pi) := by
  set J := idsJointDist pd pi hpd hpi hp n P
  let kept (x : Fin n → Bool) (e : Fin n → Edit) : Fin n → Option Bool :=
    fun i => if e i = Edit.K then some (x i) else none
  let Qfull := J.map (fun t => (t.1, ((t.2.1, t.2.2), kept t.1 t.2.1)))
  let recon : ((Fin n → Edit) × (Fin n → Bool × Bool)) × (Fin n → Option Bool) → OutType n :=
    fun ⟨⟨e, r⟩, k⟩ => idsOut (fun i => (k i).getD false) e r
  have hXY : idsXYDist pd pi hpd hpi hp n P = Qfull.map (Prod.map id recon) := by
    rw [map_comp_eq]
    have hfun : (Prod.map id recon ∘ fun t : (Fin n → Bool) × (Fin n → Edit) × (Fin n → Bool × Bool) =>
        (t.1, ((t.2.1, t.2.2), kept t.1 t.2.1))) =
        fun t => (t.1, idsOut t.1 t.2.1 t.2.2) := by
      funext ⟨x, e, r⟩
      simp only [Function.comp_apply, Prod.map, id_eq, recon]
      congr 1
      apply outType_ext
      rw [idsOut_toList, idsOut_toList]
      have hdep : ∀ (xs₁ xs₂ : List Bool) (es : List Edit) (rs : List (Bool × Bool))
          (h1 : xs₁.length = es.length) (h2 : xs₂.length = es.length) (h3 : rs.length = es.length),
          (∀ (i : ℕ) (hi : i < es.length), es[i] = Edit.K →
            xs₁[i]'(by omega) = xs₂[i]'(by omega)) →
          idsOutList xs₁ es rs = idsOutList xs₂ es rs := by
        intro xs₁
        induction xs₁ with
        | nil =>
            intro xs₂ es rs h1 h2 _ _
            cases es <;> cases xs₂ <;> simp at h1 h2 ⊢
        | cons x₁ xs₁ ih =>
            intro xs₂ es rs h1 h2 h3 hagree
            cases es with
            | nil => simp at h1
            | cons e es =>
                cases xs₂ with
                | nil => simp at h2
                | cons x₂ xs₂ =>
                    cases rs with
                    | nil => simp at h3
                    | cons r rs =>
                        simp only [idsOutList]
                        congr 1
                        · cases e with
                          | D => rfl
                          | K =>
                              have := hagree 0 (by simp) rfl
                              simp at this; rw [this]
                          | I => rfl
                        · exact ih xs₂ es rs (by simpa using h1) (by simpa using h2) (by simpa using h3)
                            (fun i hi hK => hagree (i + 1) (by simpa using hi) hK)
      apply hdep _ _ _ _ (by simp) (by simp) (by simp)
      intro i hi hK
      simp only [List.length_ofFn] at hi
      simp only [List.getElem_ofFn] at hK ⊢
      simp [kept, hK]
    rw [hfun]; rfl
  rw [idsMI_eq_mutualInfo pd pi hpd hpi hp n P, hXY]
  have hdp := mutualInfo_map_right_le Qfull recon
  have hQfull_ent : shannonEntropy Qfull = shannonEntropy P + shannonEntropy ((editDist pd pi hpd hpi hp n).prod (replDist n)) := by
    have h1 : shannonEntropy Qfull ≤ shannonEntropy J := shannonEntropy_map_le _ J
    have h2 : shannonEntropy J ≤ shannonEntropy Qfull := by
      have : J = Qfull.map (fun t => (t.1, (t.2.1.1, t.2.1.2))) := by
        rw [map_comp_eq]; exact (probDist_map_id J).symm
      rw [this]; exact shannonEntropy_map_le _ Qfull
    rw [le_antisymm h1 h2]; exact shannonEntropy_prod P _
  have hQfull_fst : Qfull.fst = P := by
    rw [probDist_map_pair_fst]
    change (P.prod ((editDist pd pi hpd hpi hp n).prod (replDist n))).map Prod.fst = P
    rw [← probDist_fst_eq_map]
    apply probDist_ext; intro x
    simp only [ProbDist.fst]
    change (∑ b : (Fin n → Edit) × (Fin n → Bool × Bool),
      P.pmf x * ((editDist pd pi hpd hpi hp n).prod (replDist n)).pmf b) = P.pmf x
    rw [← Finset.mul_sum, ProbDist.sum_one, mul_one]
  let QEK : ProbDist ((Fin n → Edit) × (Fin n → Option Bool)) :=
    (P.prod (editDist pd pi hpd hpi hp n)).map (fun xe => (xe.2, kept xe.1 xe.2))
  have hQfull_snd : shannonEntropy Qfull.snd = shannonEntropy (replDist n) + shannonEntropy QEK := by
    rw [probDist_map_pair_snd]
    let ePerm : ((Fin n → Edit) × (Fin n → Option Bool)) × (Fin n → Bool × Bool) ≃
        ((Fin n → Edit) × (Fin n → Bool × Bool)) × (Fin n → Option Bool) :=
      { toFun := fun ⟨⟨e, k⟩, r⟩ => ((e, r), k)
        invFun := fun ⟨⟨e, r⟩, k⟩ => ((e, k), r)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    have hprod : J.map (fun t => ((t.2.1, t.2.2), kept t.1 t.2.1)) = (QEK.prod (replDist n)).map ePerm := by
      apply probDist_ext; intro ⟨⟨e, r⟩, k⟩
      simp only [ProbDist.map, ProbDist.prod, J, idsJointDist, QEK]
      have hRHS : (∑ p : ((Fin n → Edit) × (Fin n → Option Bool)) × (Fin n → Bool × Bool),
          if ePerm p = ((e, r), k) then
            (∑ xe : (Fin n → Bool) × (Fin n → Edit),
              if (xe.2, kept xe.1 xe.2) = p.1 then P.pmf xe.1 * (editDist pd pi hpd hpi hp n).pmf xe.2 else 0) *
            (replDist n).pmf p.2
          else 0) =
          (∑ xe : (Fin n → Bool) × (Fin n → Edit),
            if (xe.2, kept xe.1 xe.2) = (e, k) then P.pmf xe.1 * (editDist pd pi hpd hpi hp n).pmf xe.2 else 0) *
          (replDist n).pmf r := by
        rw [Finset.sum_eq_single ((e, k), r)]
        · simp [ePerm]
        · intro p _ hp
          have hne : ePerm p ≠ ((e, r), k) := by
            rcases p with ⟨⟨e', k'⟩, r'⟩
            intro h; apply hp
            simp only [ePerm, Equiv.coe_fn_mk, Prod.mk.injEq] at h
            rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      trans ((∑ xe : (Fin n → Bool) × (Fin n → Edit),
            if (xe.2, kept xe.1 xe.2) = (e, k) then P.pmf xe.1 * (editDist pd pi hpd hpi hp n).pmf xe.2 else 0) *
          (replDist n).pmf r)
      swap
      · symm; convert hRHS
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun e' _ => ?_))
      rw [Finset.sum_eq_single r]
      · simp only [Prod.mk.injEq, and_true]
        by_cases h2 : e' = e ∧ kept x e' = k
        · rcases h2 with ⟨rfl, h2⟩; simp [h2]; ring
        · simp [h2]
      · intro r' _ hr'; simp [hr']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hprod, shannonEntropy_map_equiv ePerm, shannonEntropy_prod, add_comm]
  have hMI_Qfull : mutualInfo Qfull = shannonEntropy QEK - shannonEntropy (editDist pd pi hpd hpi hp n) := by
    unfold mutualInfo
    rw [hQfull_fst, hQfull_snd, hQfull_ent, shannonEntropy_prod]
    ring
  set PE := editDist pd pi hpd hpi hp n
  let QEK_ref : ProbDist ((Fin n → Edit) × (Fin n → Option Bool)) :=
    { pmf := fun ⟨e, k⟩ =>
        if ∀ i : Fin n, (k i).isSome ↔ e i = Edit.K then
          PE.pmf e * ((1 : ℝ) / 2) ^ (Finset.univ.filter (fun i : Fin n => e i = Edit.K)).card
        else 0
      nonneg := fun ⟨e, k⟩ => by
        dsimp only
        by_cases h : ∀ i : Fin n, (k i).isSome ↔ e i = Edit.K
        · rw [if_pos h]; exact mul_nonneg (PE.nonneg e) (by positivity)
        · rw [if_neg h]
      sum_one := by
        rw [Fintype.sum_prod_type]
        have hrow : ∀ e : Fin n → Edit,
            (∑ k : Fin n → Option Bool,
              if ∀ i : Fin n, (k i).isSome ↔ e i = Edit.K then
                PE.pmf e * ((1 : ℝ) / 2) ^ (Finset.univ.filter (fun i : Fin n => e i = Edit.K)).card
              else 0) = PE.pmf e := by
          intro e
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have hcard : (Finset.univ.filter (fun k : Fin n → Option Bool =>
              ∀ i : Fin n, (k i).isSome ↔ e i = Edit.K)).card =
              2 ^ (Finset.univ.filter (fun i : Fin n => e i = Edit.K)).card := by
            let fiber (i : Fin n) := { o : Option Bool // o.isSome ↔ e i = Edit.K }
            have hEquiv : { k : Fin n → Option Bool // ∀ i : Fin n, (k i).isSome ↔ e i = Edit.K } ≃
                ∀ i : Fin n, fiber i :=
              { toFun := fun ⟨k, hk⟩ i => ⟨k i, hk i⟩
                invFun := fun f => ⟨fun i => (f i).1, fun i => (f i).2⟩
                left_inv := fun ⟨_, _⟩ => rfl
                right_inv := fun _ => rfl }
            rw [← Fintype.card_subtype, Fintype.card_congr hEquiv, Fintype.card_pi]
            have hfib : ∀ i : Fin n, Fintype.card (fiber i) = if e i = Edit.K then 2 else 1 := by
              intro i
              by_cases hK : e i = Edit.K
              · simp only [hK, ite_true]
                have : fiber i ≃ Bool :=
                  { toFun := fun ⟨o, ho⟩ => o.get (ho.mpr hK)
                    invFun := fun b => ⟨some b, by simp [hK]⟩
                    left_inv := fun ⟨o, ho⟩ => by cases o <;> simp [hK] at ho ⊢
                    right_inv := fun _ => rfl }
                rw [Fintype.card_congr this, Fintype.card_bool]
              · simp only [hK, ite_false]
                have : fiber i ≃ Unit :=
                  { toFun := fun _ => ()
                    invFun := fun _ => ⟨none, by simp [hK]⟩
                    left_inv := fun ⟨o, ho⟩ => by cases o <;> simp [hK] at ho ⊢
                    right_inv := fun _ => rfl }
                rw [Fintype.card_congr this, Fintype.card_unit]
            simp [hfib, Finset.prod_ite]
          rw [hcard]
          have h2 : (((2 : ℕ) ^ (Finset.univ.filter (fun i : Fin n => e i = Edit.K)).card : ℕ) : ℝ) *
              ((1 : ℝ) / 2) ^ (Finset.univ.filter (fun i : Fin n => e i = Edit.K)).card = 1 := by
            push_cast; rw [← mul_pow]; norm_num
          rw [mul_left_comm, h2, mul_one]
        simp_rw [hrow]; exact PE.sum_one }
  have hac : AbsCont QEK QEK_ref := by
    intro ⟨e, k⟩ h0
    by_cases hmatch : ∀ i : Fin n, (k i).isSome ↔ e i = Edit.K
    · change (if ∀ i : Fin n, (k i).isSome ↔ e i = Edit.K then
          PE.pmf e * ((1 : ℝ) / 2) ^ (Finset.univ.filter (fun i : Fin n => e i = Edit.K)).card
        else 0) = 0 at h0
      rw [if_pos hmatch] at h0
      have hpow : (0 : ℝ) < ((1 : ℝ) / 2) ^ (Finset.univ.filter (fun i : Fin n => e i = Edit.K)).card := by
        positivity
      have hPE0 : PE.pmf e = 0 := (mul_eq_zero.mp h0).resolve_right (ne_of_gt hpow)
      simp only [QEK, ProbDist.map, ProbDist.prod, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero (fun x _ => Finset.sum_eq_zero (fun e' _ => ?_))
      by_cases he' : e' = e
      · subst he'; simp [show (editDist pd pi hpd hpi hp n).pmf e' = 0 from hPE0]
      · simp [he']
    · simp only [QEK, ProbDist.map, ProbDist.prod, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero (fun x _ => Finset.sum_eq_zero (fun e' _ => ?_))
      have hne : (e', kept x e') ≠ (e, k) := by
        intro heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        apply hmatch; intro i; simp [kept]
      simp [hne]
  have hkl := klDivergence_nonneg QEK QEK_ref hac
  have hQEK_fst : QEK.fst = PE := by
    rw [probDist_map_pair_fst]
    change (P.prod PE).map Prod.snd = PE
    rw [← probDist_snd_eq_map]
    apply probDist_ext; intro e
    simp [ProbDist.snd, ProbDist.prod, ← Finset.sum_mul, P.sum_one]
  have hkl_eq : klDivergence QEK QEK_ref =
      shannonEntropy PE + (n : ℝ) * (1 - pd - pi) - shannonEntropy QEK := by
    unfold klDivergence shannonEntropy
    have hterm : ∀ ek : (Fin n → Edit) × (Fin n → Option Bool),
        (if QEK.pmf ek ≤ 0 then (0 : ℝ) else QEK.pmf ek * log2 (QEK.pmf ek / QEK_ref.pmf ek)) =
        -negPLogP (QEK.pmf ek) + QEK.pmf ek * (-log2 (PE.pmf ek.1)) +
          QEK.pmf ek * ((Finset.univ.filter (fun i : Fin n => ek.1 i = Edit.K)).card : ℝ) := by
      intro ⟨e, k⟩
      by_cases hq : QEK.pmf (e, k) = 0
      · simp [hq, negPLogP_zero]
      · have hq_pos : 0 < QEK.pmf (e, k) := lt_of_le_of_ne (QEK.nonneg _) (Ne.symm hq)
        have href_pos : 0 < QEK_ref.pmf (e, k) := by
          by_contra hle; exact hq (hac _ (le_antisymm (not_lt.mp hle) (QEK_ref.nonneg _)))
        have hmatch : ∀ i : Fin n, (k i).isSome ↔ e i = Edit.K := by
          by_contra hnm
          have h0 : QEK_ref.pmf (e, k) = 0 := if_neg hnm
          linarith
        have hPE_pos : 0 < PE.pmf e := by
          by_contra hle
          have h0 : PE.pmf e = 0 := le_antisymm (not_lt.mp hle) (PE.nonneg e)
          have : QEK_ref.pmf (e, k) = 0 := by simp [QEK_ref, hmatch, h0]
          linarith
        set c := (Finset.univ.filter (fun i : Fin n => e i = Edit.K)).card
        have hpow_pos : (0 : ℝ) < ((1 : ℝ) / 2) ^ c := by positivity
        have hlog_pow : log2 (((1 : ℝ) / 2) ^ c) = -(c : ℝ) := by
          have : ((1 : ℝ) / 2) ^ c = ((2 : ℝ) ^ c)⁻¹ := by rw [one_div, inv_pow]
          rw [this, log2, Real.log_inv, neg_div, ← log2, log2_two_pow]
        simp only [not_le.mpr hq_pos, ite_false, negPLogP, log2_div_pos hq_pos href_pos]
        have hlogR : log2 (QEK_ref.pmf (e, k)) = log2 (PE.pmf e) + -(c : ℝ) := by
          have : QEK_ref.pmf (e, k) = PE.pmf e * ((1 : ℝ) / 2) ^ c := by simp [QEK_ref, hmatch, c]
          rw [this, log2_mul_pos hPE_pos hpow_pos, hlog_pow]
        rw [hlogR]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hE1 : (∑ ek : (Fin n → Edit) × (Fin n → Option Bool), QEK.pmf ek * -log2 (PE.pmf ek.1)) =
        ∑ e : Fin n → Edit, negPLogP (PE.pmf e) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun e _ => ?_)
      change (∑ k : Fin n → Option Bool, QEK.pmf (e, k) * -log2 (PE.pmf e)) = _
      rw [← Finset.sum_mul]
      have hse : (∑ k : Fin n → Option Bool, QEK.pmf (e, k)) = PE.pmf e :=
        congrArg (fun D : ProbDist (Fin n → Edit) => D.pmf e) hQEK_fst
      rw [hse]
      by_cases he : PE.pmf e = 0
      · simp [he, negPLogP_zero]
      · have he_pos : 0 < PE.pmf e := lt_of_le_of_ne (PE.nonneg e) (Ne.symm he)
        simp only [negPLogP, not_le.mpr he_pos, ite_false]; ring
    have hE2 : (∑ ek : (Fin n → Edit) × (Fin n → Option Bool),
        QEK.pmf ek * ((Finset.univ.filter (fun i : Fin n => ek.1 i = Edit.K)).card : ℝ)) =
        (n : ℝ) * (1 - pd - pi) := by
      rw [Fintype.sum_prod_type]
      have hrow : ∀ e : Fin n → Edit,
          (∑ k : Fin n → Option Bool,
            QEK.pmf (e, k) * ((Finset.univ.filter (fun i : Fin n => e i = Edit.K)).card : ℝ)) =
          PE.pmf e * ∑ i : Fin n, (if e i = Edit.K then (1 : ℝ) else 0) := by
        intro e
        rw [← Finset.sum_mul]
        have hse : (∑ k : Fin n → Option Bool, QEK.pmf (e, k)) = PE.pmf e :=
          congrArg (fun D : ProbDist (Fin n → Edit) => D.pmf e) hQEK_fst
        rw [hse]; congr 1; simp
      simp_rw [hrow, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hcoord : ∀ i : Fin n,
          (∑ e : Fin n → Edit, PE.pmf e * (if e i = Edit.K then (1 : ℝ) else 0)) = 1 - pd - pi := by
        intro i
        have h := iidDist_sum_coord (editDist1 pd pi hpd hpi hp)
          (fun a : Edit => if a = Edit.K then (1 : ℝ) else 0) i
        rw [show PE = iidDist (editDist1 pd pi hpd hpi hp) n from rfl, h]
        have : (Finset.univ : Finset Edit) = {Edit.D, Edit.K, Edit.I} := rfl
        rw [this]; simp [editDist1, editProb1]
      simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hE1, hE2]; ring
  linarith

/-- **Edit-type genie bound:** `C_IDS(p_d, p_i) ≤ 1 - p_d - p_i`. -/
theorem idsCapacity_le_keepProb {pd pi : ℝ} (hpd : 0 ≤ pd) (hpi : 0 ≤ pi) (hp : pd + pi ≤ 1) :
    idsCapacity pd pi ≤ 1 - pd - pi := by
  have h1 := mul_idsCapacity_le_idsMaxMI hpd hpi hp 1
  simp only [Nat.cast_one, one_mul] at h1
  have h2 : idsMaxMI pd pi 1 ≤ 1 - pd - pi := by
    apply csSup_le
    · exact ⟨_, ⟨ProbDist.uniform, rfl⟩⟩
    · rintro m ⟨P, rfl⟩
      simpa using idsMI_le_keepProb hpd hpi hp 1 P
  linarith

end InfoTheory.PaperProofs.InsertionDeletionJensenViolations
