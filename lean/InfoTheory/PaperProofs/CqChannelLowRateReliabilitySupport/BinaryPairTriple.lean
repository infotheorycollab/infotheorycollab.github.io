import InfoTheory.PaperProofs.CqChannelLowRateReliabilitySupport.BinaryBounds

/-!
# Binary pair lower bound (eq. (bin-pair)) and triple upper bound (eq. (bin-triple))
-/

open scoped BigOperators Matrix ComplexOrder MatrixOrder

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.CqChannelLowRateReliability

/-- Hamming distance of binary words. -/
def hamD {n : ℕ} (w w' : Fin n → Bool) : ℕ := (Finset.univ.filter fun t => w t ≠ w' t).card

/-- Hamming weight. -/
def hwt {n : ℕ} (w : Fin n → Bool) : ℕ := (Finset.univ.filter fun t => w t = true).card

lemma hamD_comm {n : ℕ} (w w' : Fin n → Bool) : hamD w w' = hamD w' w := by
  unfold hamD; congr 1; ext t; simp [eq_comm]

lemma hamD_le {n : ℕ} (w w' : Fin n → Bool) : hamD w w' ≤ n :=
  (Finset.card_filter_le _ _).trans (by simp)

variable {d : ℕ} (W : CQChannel Bool d) {n : ℕ}

lemma affinity_bool (x y : Bool) : affinity W x y = if x ≠ y then zB W else 1 := by
  unfold zB
  cases x <;> cases y <;> simp [affinity_self, affinity_symm W true false]

lemma affProd_eq_pow (w w' : Fin n → Bool) : affProd W w w' = zB W ^ hamD w w' := by
  unfold affProd hamD
  simp only [affinity_bool]
  rw [← Finset.prod_filter, Finset.prod_const]

/-! ## Pair lower bound -/

/-- **Pair lower bound** (eq. (bin-pair)): for equal-weight words,
`z^{d_H} ≤ (n+1)^{d²} ∑_λ λ Tr(P_{wλ} P_{w'λ})`. -/
theorem pair_lower (w w' : Fin n → Bool) (hw : hwt w = hwt w') :
    affProd W w w' ≤ ((n : ℝ) + 1) ^ (d * d) *
      ∑ ω ∈ evals W n, ω * (eqProj W w ω * eqProj W w' ω).trace.re := by
  rw [pairSum_eq]
  set φ : Fin n → Fin d × Fin d → ℝ := fun t p =>
    √(eLam W (w t) p.1) * √(eLam W (w' t) p.2) * ‖ov W (w t) (w' t) p.1 p.2‖ ^ 2 with hφdef
  set ℓ : Fin n → Fin d × Fin d → ℝ := fun t p =>
    Real.log (eLam W (w t) p.1) - Real.log (eLam W (w' t) p.2) with hℓdef
  set I := Finset.univ.filter fun t => w t = false ∧ w' t = true
  set J := Finset.univ.filter fun t => w t = true ∧ w' t = false
  set ψ : Fin d × Fin d → ℝ := fun p =>
    √(eLam W false p.1) * √(eLam W true p.2) * ‖ov W false true p.1 p.2‖ ^ 2
  set L : Fin d × Fin d → ℝ := fun p => Real.log (eLam W false p.1) - Real.log (eLam W true p.2)
  have hIJ : Disjoint I J := by
    rw [Finset.disjoint_filter]; intro t _ h1 h2; rw [h1.1] at h2; exact absurd h2.1 (by simp)
  have hcard : I.card = J.card := by
    have e : hwt w + I.card = hwt w' + J.card := by
      unfold hwt
      simp only [I, J, Finset.card_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      cases w t <;> cases w' t <;> simp
    omega
  have hφ : ∀ t p, 0 ≤ φ t p := fun t p =>
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (sq_nonneg _)
  have hA : ∀ t, t ∉ I → t ∉ J → ∀ p, φ t p ≠ 0 → ℓ t p = 0 := by
    intro t hI hJ p hp
    have hwt : w t = w' t := by
      simp only [I, J, Finset.mem_filter, Finset.mem_univ, true_and] at hI hJ
      revert hI hJ; cases w t <;> cases w' t <;> simp
    have hp' : p.1 = p.2 := by
      by_contra hne
      apply hp
      simp only [φ, hwt, ov_self, Matrix.one_apply_ne hne, norm_zero]; ring
    simp only [ℓ, hwt, hp', sub_self]
  have hI : ∀ t ∈ I, ∀ p, φ t p = ψ p ∧ ℓ t p = L p := by
    intro t ht p
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    refine ⟨?_, ?_⟩ <;> simp only [φ, ψ, ℓ, L, ht.1, ht.2]
  have hJ : ∀ t ∈ J, ∀ p, φ t p = ψ (Equiv.prodComm _ _ p) ∧
      ℓ t p = -L (Equiv.prodComm _ _ p) := by
    intro t ht p
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at ht
    simp only [φ, ψ, ℓ, L, ht.1, ht.2, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    refine ⟨?_, by ring⟩
    rw [norm_ov_swap W false true p.2 p.1]; ring
  have hcol := collision I J hIJ hcard φ ℓ hφ hA ψ L (Equiv.prodComm _ _) hI hJ
  -- left-hand side
  have hlhs : ∏ t, ∑ p, φ t p = affProd W w w' := by
    unfold affProd
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [affinity_eq, Fintype.sum_prod_type]
  -- reindexing the right-hand side
  set F : (Fin n → Fin d × Fin d) → ℝ :=
    fun c => if ∑ t, ℓ t (c t) = 0 then ∏ t, φ t (c t) else 0
  have hreidx : ∑ c, F c = ∑ a : Fin n → Fin d, ∑ b : Fin n → Fin d, F (fun t => (a t, b t)) := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ (fun c => rfl)
  have hterm : ∀ a b : Fin n → Fin d, F (fun t => (a t, b t)) ≤
      if pLam W w a = pLam W w' b then pLam W w a * ‖pOv W w w' a b‖ ^ 2 else 0 := by
    intro a b
    have hR : 0 ≤ if pLam W w a = pLam W w' b then pLam W w a * ‖pOv W w w' a b‖ ^ 2 else 0 := by
      split_ifs
      · exact mul_nonneg (pLam_nonneg W _ _) (sq_nonneg _)
      · exact le_rfl
    have hprod : ∏ t, φ t (a t, b t) =
        √(pLam W w a) * √(pLam W w' b) * ‖pOv W w w' a b‖ ^ 2 := by
      simp only [φ, Finset.prod_mul_distrib, pLam, pOv_apply, norm_prod, Finset.prod_pow]
      rw [Real.sqrt_prod _ (fun t _ => eLam_nonneg W _ _),
        Real.sqrt_prod _ (fun t _ => eLam_nonneg W _ _)]
    simp only [F]
    by_cases h0 : ∏ t, φ t (a t, b t) = 0
    · rw [h0, ite_self]; exact hR
    · have hpos : ∀ t, eLam W (w t) (a t) ≠ 0 ∧ eLam W (w' t) (b t) ≠ 0 := by
        intro t
        have := Finset.prod_ne_zero_iff.mp h0 t (Finset.mem_univ t)
        simp only [φ] at this
        constructor
        · intro h; apply this; rw [h, Real.sqrt_zero]; ring
        · intro h; apply this; rw [h, Real.sqrt_zero]; ring
      have hsum : ∑ t, ℓ t (a t, b t) = Real.log (pLam W w a) - Real.log (pLam W w' b) := by
        simp only [ℓ, pLam]
        rw [Real.log_prod (fun t _ => (hpos t).1), Real.log_prod (fun t _ => (hpos t).2),
          Finset.sum_sub_distrib]
      have hpa : 0 < pLam W w a := lt_of_le_of_ne (pLam_nonneg W _ _)
        (Ne.symm (Finset.prod_ne_zero_iff.mpr fun t _ => (hpos t).1))
      have hpb : 0 < pLam W w' b := lt_of_le_of_ne (pLam_nonneg W _ _)
        (Ne.symm (Finset.prod_ne_zero_iff.mpr fun t _ => (hpos t).2))
      rw [hsum]
      by_cases he : Real.log (pLam W w a) - Real.log (pLam W w' b) = 0
      · have heq : pLam W w a = pLam W w' b :=
          Real.log_injOn_pos (Set.mem_Ioi.mpr hpa) (Set.mem_Ioi.mpr hpb) (by linarith)
        rw [if_pos he, if_pos heq, hprod, ← heq, Real.mul_self_sqrt hpa.le]
      · rw [if_neg he]; exact hR
  have hIn : (I.card : ℝ) + 1 ≤ (n : ℝ) + 1 := by
    have : I.card ≤ n := (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast Nat.add_le_add_right this 1
  have hsumR : 0 ≤ ∑ a : Fin n → Fin d, ∑ b : Fin n → Fin d,
      (if pLam W w a = pLam W w' b then pLam W w a * ‖pOv W w w' a b‖ ^ 2 else 0) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => by
      split_ifs
      · exact mul_nonneg (pLam_nonneg W _ _) (sq_nonneg _)
      · exact le_rfl
  rw [← hlhs]
  refine hcol.trans ?_
  rw [Fintype.card_prod, Fintype.card_fin]
  calc ((I.card : ℝ) + 1) ^ (d * d) * ∑ c, F c
      ≤ ((I.card : ℝ) + 1) ^ (d * d) * ∑ a : Fin n → Fin d, ∑ b : Fin n → Fin d,
        (if pLam W w a = pLam W w' b then pLam W w a * ‖pOv W w w' a b‖ ^ 2 else 0) := by
        rw [hreidx]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hIn _) hsumR

/-! ## Triple upper bound -/

/-- Per-coordinate triple overlap `⟨e_{x a}|e_{y b}⟩⟨e_{y b}|e_{v c}⟩⟨e_{v c}|e_{x a}⟩`. -/
noncomputable def tau (x y v : Bool) (a b c : Fin d) : ℂ := ov W x y a b * ov W y v b c * ov W v x c a

lemma mul_star_self (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have hz := Complex.mul_conj z
  rw [Complex.normSq_eq_norm_sq] at hz
  exact hz

lemma tau_xxv (x v : Bool) (a b c : Fin d) :
    tau W x x v a b c = if a = b then ((‖ov W x v a c‖ ^ 2 : ℝ) : ℂ) else 0 := by
  unfold tau
  rw [ov_self, ov_swap W x v, Matrix.conjTranspose_apply]
  split_ifs with h
  · subst h; rw [Matrix.one_apply_eq, one_mul, mul_star_self]
  · rw [Matrix.one_apply_ne h]; ring

lemma tau_xyy (x y : Bool) (a b c : Fin d) :
    tau W x y y a b c = if b = c then ((‖ov W x y a b‖ ^ 2 : ℝ) : ℂ) else 0 := by
  unfold tau
  rw [ov_self, ov_swap W x y, Matrix.conjTranspose_apply]
  split_ifs with h
  · subst h; rw [Matrix.one_apply_eq, mul_one, mul_star_self]
  · rw [Matrix.one_apply_ne h]; ring

lemma tau_xyx (x y : Bool) (a b c : Fin d) :
    tau W x y x a b c = if c = a then ((‖ov W x y a b‖ ^ 2 : ℝ) : ℂ) else 0 := by
  unfold tau
  rw [ov_self, ov_swap W x y, Matrix.conjTranspose_apply]
  split_ifs with h
  · subst h; rw [Matrix.one_apply_eq, mul_one, mul_star_self]
  · rw [Matrix.one_apply_ne h]; ring

lemma ite_real_nonneg {P : Prop} [Decidable P] {r : ℝ} (hr : 0 ≤ r) :
    (if P then (r : ℂ) else 0) = ((if P then r else 0 : ℝ) : ℂ) ∧ 0 ≤ (if P then r else 0 : ℝ) := by
  split_ifs <;> simp [hr]

/-- Binary pigeonhole: every per-coordinate triple overlap is real and nonnegative. -/
lemma tau_real (x y v : Bool) (a b c : Fin d) :
    tau W x y v a b c = ((tau W x y v a b c).re : ℂ) ∧ 0 ≤ (tau W x y v a b c).re := by
  have key : ∃ r : ℝ, 0 ≤ r ∧ tau W x y v a b c = (r : ℂ) := by
    rcases (by cases x <;> cases y <;> cases v <;> decide :
        x = y ∨ y = v ∨ v = x) with h | h | h
    · subst h; rw [tau_xxv]
      exact ⟨_, (ite_real_nonneg (sq_nonneg _)).2, (ite_real_nonneg (sq_nonneg _)).1⟩
    · subst h; rw [tau_xyy]
      exact ⟨_, (ite_real_nonneg (sq_nonneg _)).2, (ite_real_nonneg (sq_nonneg _)).1⟩
    · subst h; rw [tau_xyx]
      exact ⟨_, (ite_real_nonneg (sq_nonneg _)).2, (ite_real_nonneg (sq_nonneg _)).1⟩
  obtain ⟨r, hr, he⟩ := key
  rw [he, Complex.ofReal_re]; exact ⟨rfl, hr⟩

/-- Single-coordinate triple moment `θ(x,y,v)`. -/
noncomputable def theta (u : ℝ) (x y v : Bool) : ℝ :=
  ∑ r, ∑ s, ∑ q, pw (eLam W x r) (1 - 2 * u) * pw (eLam W y s) u * pw (eLam W v q) u *
    (tau W x y v r s q).re

lemma theta_nonneg (u : ℝ) (x y v : Bool) : 0 ≤ theta W u x y v :=
  Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun q _ =>
    mul_nonneg (mul_nonneg (mul_nonneg (pw_nonneg (eLam_nonneg W _ _) _)
      (pw_nonneg (eLam_nonneg W _ _) _)) (pw_nonneg (eLam_nonneg W _ _) _))
      (tau_real W x y v r s q).2

lemma theta_xxv (u : ℝ) (x v : Bool) : theta W u x x v = momC W x v (1 - u) u := by
  unfold theta momC
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single r]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [tau_xxv, if_pos rfl, Complex.ofReal_re,
      pw_mul_pw (eLam_nonneg W x r), show 1 - 2 * u + u = 1 - u by ring]
  · intro s _ hs
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [tau_xxv, if_neg (Ne.symm hs)]; simp
  · simp

lemma theta_xyy (u : ℝ) (x y : Bool) : theta W u x y y = momC W x y (1 - 2 * u) (2 * u) := by
  unfold theta momC
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single s]
  · rw [tau_xyy, if_pos rfl, Complex.ofReal_re, mul_assoc (pw _ (1 - 2 * u)),
      pw_mul_pw (eLam_nonneg W y s), show u + u = 2 * u by ring]
  · intro q _ hq
    rw [tau_xyy, if_neg (Ne.symm hq)]; simp
  · simp

lemma theta_xyx (u : ℝ) (x y : Bool) : theta W u x y x = momC W x y (1 - u) u := by
  unfold theta momC
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single r]
  · rw [tau_xyx, if_pos rfl, Complex.ofReal_re]
    have := pw_mul_pw (eLam_nonneg W x r) (1 - 2 * u) u
    rw [show 1 - 2 * u + u = 1 - u by ring] at this
    rw [← this]; ring
  · intro q _ hq
    rw [tau_xyx, if_neg hq]; simp
  · simp

/-- Bound on `θ` by the coordinate type. -/
noncomputable def gB (u : ℝ) (x y v : Bool) : ℝ :=
  if y = v ∧ x ≠ y then Mu W u else if y ≠ v then Nu W u else 1

lemma theta_le (u : ℝ) (x y v : Bool) : theta W u x y v ≤ gB W u x y v := by
  unfold gB
  cases x <;> cases y <;> cases v <;>
    simp only [ne_eq, Bool.false_eq_true, not_false_eq_true, and_true, and_false, not_true_eq_false,
      if_true, if_false, reduceCtorEq] <;>
    first
    | (rw [theta_xxv, momC_self W _ _ _ (by ring)])
    | (rw [theta_xyy, ← Bool.not_false, ← mom_eq]; exact le_max_left _ _)
    | (rw [theta_xyy, ← Bool.not_true, ← mom_eq]; exact le_max_right _ _)
    | (rw [theta_xyx, ← Bool.not_false, ← mom_eq]; exact le_max_left _ _)
    | (rw [theta_xyx, ← Bool.not_true, ← mom_eq]; exact le_max_right _ _)
    | (rw [theta_xxv, ← Bool.not_false, ← mom_eq]; exact le_max_left _ _)
    | (rw [theta_xxv, ← Bool.not_true, ← mom_eq]; exact le_max_right _ _)

/-- Number of coordinates where the first word is the singleton. -/
def nSing {n : ℕ} (w w' w'' : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun t => w' t = w'' t ∧ w t ≠ w' t).card

lemma nSing_count {n : ℕ} (w w' w'' : Fin n → Bool) :
    2 * nSing w w' w'' + hamD w' w'' = hamD w w' + hamD w w'' := by
  unfold nSing hamD
  simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  cases w t <;> cases w' t <;> cases w'' t <;> simp

/-- **Triple upper bound** (eq. (bin-triple)). -/
theorem triple_upper (u : ℝ) (w w' w'' : Fin n → Bool) :
    ∑ ω ∈ evals W n, ω * ‖(eqProj W w ω * eqProj W w' ω * eqProj W w'' ω).trace‖ ≤
      Mu W u ^ nSing w w' w'' * Nu W u ^ hamD w' w'' := by
  -- the trace is a nonnegative real number
  set ρt : (Fin n → Fin d) → (Fin n → Fin d) → (Fin n → Fin d) → ℝ :=
    fun a b c => ∏ t, (tau W (w t) (w' t) (w'' t) (a t) (b t) (c t)).re
  have hρ : ∀ a b c, 0 ≤ ρt a b c := fun a b c =>
    Finset.prod_nonneg fun t _ => (tau_real W _ _ _ _ _ _).2
  have hprodOv : ∀ a b c, pOv W w w' a b * pOv W w' w'' b c * pOv W w'' w c a = (ρt a b c : ℂ) := by
    intro a b c
    simp only [pOv_apply, ← Finset.prod_mul_distrib, ρt, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun t _ => ?_
    exact (tau_real W _ _ _ _ _ _).1
  have htr : ∀ ω, ‖(eqProj W w ω * eqProj W w' ω * eqProj W w'' ω).trace‖ =
      ∑ a, ∑ b, ∑ c, eqInd W w ω a * eqInd W w' ω b * eqInd W w'' ω c * ρt a b c := by
    intro ω
    rw [trace_eqProj_triple]
    simp only [hprodOv, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    rw [Complex.norm_of_nonneg]
    exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (by unfold eqInd; split_ifs <;> norm_num)
        (by unfold eqInd; split_ifs <;> norm_num)) (by unfold eqInd; split_ifs <;> norm_num))
        (hρ a b c)
  simp only [htr, Finset.mul_sum]
  -- collapse the eigenvalue sum and drop the equality constraint
  have hcoll : ∀ a b c, ∑ ω ∈ evals W n, ω * (eqInd W w ω a * eqInd W w' ω b * eqInd W w'' ω c *
      ρt a b c) ≤ pw (pLam W w a) (1 - 2 * u) * pw (pLam W w' b) u * pw (pLam W w'' c) u *
        ρt a b c := by
    intro a b c
    have : ∀ ω, ω * (eqInd W w ω a * eqInd W w' ω b * eqInd W w'' ω c * ρt a b c) =
        if pLam W w a = ω then
          (if pLam W w' b = pLam W w a ∧ pLam W w'' c = pLam W w a then
            pLam W w a * ρt a b c else 0) else 0 := by
      intro ω
      unfold eqInd
      by_cases h1 : pLam W w a = ω
      · subst h1
        by_cases h2 : pLam W w' b = pLam W w a ∧ pLam W w'' c = pLam W w a
        · rw [if_pos rfl, if_pos h2, if_pos rfl, if_pos h2.1, if_pos h2.2]; ring
        · rw [if_pos rfl, if_neg h2, if_pos rfl]
          by_cases h3 : pLam W w' b = pLam W w a
          · rw [if_pos h3, if_neg (fun h4 => h2 ⟨h3, h4⟩)]; ring
          · rw [if_neg h3]; ring
      · rw [if_neg h1, if_neg h1]; ring
    rw [Finset.sum_congr rfl (fun ω _ => this ω), Finset.sum_ite_eq,
      if_pos (pLam_mem_evals W w a)]
    split_ifs with h
    · rw [h.1, h.2, pw_three (pLam_nonneg W w a)]
    · exact mul_nonneg (mul_nonneg (mul_nonneg (pw_nonneg (pLam_nonneg W _ _) _)
        (pw_nonneg (pLam_nonneg W _ _) _)) (pw_nonneg (pLam_nonneg W _ _) _)) (hρ a b c)
  rw [Finset.sum_comm]
  calc ∑ a, ∑ ω ∈ evals W n, ∑ b, ∑ c,
        ω * (eqInd W w ω a * eqInd W w' ω b * eqInd W w'' ω c * ρt a b c)
      = ∑ a, ∑ b, ∑ c, ∑ ω ∈ evals W n,
        ω * (eqInd W w ω a * eqInd W w' ω b * eqInd W w'' ω c * ρt a b c) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
    _ ≤ ∑ a, ∑ b, ∑ c, pw (pLam W w a) (1 - 2 * u) * pw (pLam W w' b) u *
        pw (pLam W w'' c) u * ρt a b c :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
          hcoll a b c
    _ = ∏ t, theta W u (w t) (w' t) (w'' t) := by
        unfold theta
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Fintype.prod_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [pLam, ρt]
        rw [pw_prod _ _ (fun t _ => eLam_nonneg W _ _), pw_prod _ _ (fun t _ => eLam_nonneg W _ _),
          pw_prod _ _ (fun t _ => eLam_nonneg W _ _), ← Finset.prod_mul_distrib,
          ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    _ ≤ ∏ t, gB W u (w t) (w' t) (w'' t) :=
        Finset.prod_le_prod₀ (fun t _ => theta_nonneg W _ _ _ _) (fun t _ => theta_le W _ _ _ _)
    _ = Mu W u ^ nSing w w' w'' * Nu W u ^ hamD w' w'' := by
        unfold nSing hamD
        rw [← Finset.prod_const, ← Finset.prod_const, Finset.prod_filter, Finset.prod_filter,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun t _ => ?_
        unfold gB
        cases w t <;> cases w' t <;> cases w'' t <;> simp

end InfoTheory.PaperProofs.CqChannelLowRateReliability
