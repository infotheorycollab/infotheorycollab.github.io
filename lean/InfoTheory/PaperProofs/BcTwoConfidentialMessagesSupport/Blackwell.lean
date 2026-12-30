import InfoTheory.PaperProofs.BcTwoConfidentialMessagesSupport.Attain

/-! The erased Blackwell channel next to its reversal: exact sum capacity and strict looseness of
every published single-letter outer bound. -/

set_option linter.unusedSectionVars false

noncomputable section
namespace InfoTheory.PaperProofs.BcTwoConfidentialMessages
open InfoTheory InfoTheory.Bridge
open scoped Pointwise

variable {X Y Z V V₁ V₂ : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype V] [Fintype V₁]
  [Fintype V₂]

/-! ### Elementary inequalities for `-x log₂ x` -/

lemma e_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    negPLogP (x + y) ≤ negPLogP x + negPLogP y := by
  have := ent_sum_le (Y := Unit) (fun b : Bool => fun _ => if b then x else y)
    (fun b _ => by dsimp only; split_ifs <;> assumption)
  simpa [ent] using this

lemma e_add_ge {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    negPLogP x + negPLogP y ≤ negPLogP (x + y) + (x + y) := by
  have hs : 0 ≤ x + y := add_nonneg hx hy
  rcases hs.eq_or_lt with h | h
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    simp [hx0, hy0, negPLogP]
  · set u := x / (x + y) with hu
    have u0 : 0 ≤ u := div_nonneg hx hs
    have u1 : u ≤ 1 := (div_le_one h).mpr (by linarith)
    have ex : x = (x + y) * u := (mul_div_cancel₀ _ h.ne').symm
    have ey : y = (x + y) * (1 - u) := by linear_combination -ex
    have k := InfoTheory.Known.binaryEntropy_le_one u0 u1
    unfold binaryEntropy at k
    have a := negPLogP_mul hs u0
    have b := negPLogP_mul hs (by linarith : 0 ≤ 1 - u)
    rw [← ex] at a; rw [← ey] at b
    rw [a, b]
    nlinarith

/-- Equality case of `mi_nonneg`: a product table. -/
lemma mi_eq_zero {t : V₁ → V₂ → ℝ} (ht : ∀ a b, 0 ≤ t a b) (h : mi t = 0) (a : V₁) (b : V₂) :
    t a b * ∑ a, ∑ b, t a b = (∑ b, t a b) * ∑ a, t a b := by
  set c := ∑ a, ∑ b, t a b with hc
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ht a b
  rcases hc0.eq_or_lt with h0 | hp
  · have hz : ∑ b, t a b = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ => ht a b).mp
        (hc.symm.trans h0.symm) a (Finset.mem_univ a)
    rw [← h0, hz]; simp
  · let P : ProbDist (V₁ × V₂) :=
      { pmf := fun p => c⁻¹ * t p.1 p.2
        nonneg := fun p => mul_nonneg (inv_nonneg.mpr hc0) (ht _ _)
        sum_one := by
          rw [← Finset.mul_sum, Fintype.sum_prod_type, ← hc]; exact inv_mul_cancel₀ hp.ne' }
    have k : mi (fun a b => P.pmf (a, b)) = c⁻¹ * mi t := mi_smul (inv_nonneg.mpr hc0) ht
    have hs : ∑ a, ∑ b, P.pmf (a, b) = 1 := by rw [← Fintype.sum_prod_type']; exact P.sum_one
    have k' : mutualInfo P = 0 := by
      have : mi (fun a b => P.pmf (a, b)) = mutualInfo P := by
        unfold mi mutualInfo shannonEntropy
        rw [hs, Fintype.sum_prod_type]
        simp [negPLogP, log2, ProbDist.fst, ProbDist.snd]
      rw [← this, k, h, mul_zero]
    have q := congrArg (fun Q => Q.pmf (a, b)) ((mutualInfo_eq_zero_iff_indep P).mp k')
    simp only [ProbDist.prod, ProbDist.fst, ProbDist.snd, P, ← Finset.mul_sum] at q
    field_simp at q
    linarith

/-! ### Outer value of a table with first auxiliary `S` -/

/-- `Σ_v g(n_v) - Σ_s g(n restricted to f = s)`, the outer-bound value of `(S, V)`. -/
def outVal {Y₁ Y₂ S : Type} [Fintype Y₁] [Fintype Y₂] [Fintype S] (W : BroadcastChannel X Y₁ Y₂)
    (f : X → S) (n : V → X → ℝ) : ℝ :=
  ∑ v, gam (marg1 W) (marg2 W) (n v) - ∑ s, gam (marg1 W) (marg2 W) (fib f s (∑ v, n v))

section
variable {Y₁ Y₂ S : Type} [Fintype Y₁] [Fintype Y₂] [Fintype S] {W : BroadcastChannel X Y₁ Y₂}
  {f : X → S} {g : Y₁ → S}

lemma outVal_eq (n : V → X → ℝ) : outVal W f n =
    D2 (gam (marg1 W) (marg2 W)) (fibTab f n) - D1 (gam (marg1 W) (marg2 W)) (fibTab f n) := by
  unfold outVal D2 D1 fibTab; simp only [fib_sum, fib_sum_comm]

/-- The outer value exceeds the inner value by exactly `I(S;V|Y₂)`. -/
lemma capVal_add_pen (h : FiberLessNoisy W f g) (n : V → X → ℝ) :
    outVal W f n = capVal W f n + pen (marg2 W) (fibTab f n) := by
  have h1 := rate1_eq (marg1 W) (marg2 W) (fibTab f n)
  have h2 : rate2 (marg1 W) (marg2 W) (fibTab f n) = relax2 (marg1 W) (marg2 W) (fibTab f n) := by
    unfold rate2; rw [pen_fibTab h, sub_zero]
  unfold capVal
  rw [h1, h2, outVal_eq]; unfold relax2; ring

/-- The outer value is attained in the outer region of `W` next to its reversal. -/
lemma outVal_mem {n : V → X → ℝ} (hn : ∀ v, 0 ≤ n v) (h1 : ∑ v, mass (n v) = 1)
    (h0 : 0 ≤ outVal W f n) : (outVal W f n, outVal W f n) ∈ lmsyOuter (prodBC W (swapBC W)) := by
  rw [lmsyOuter_eq, marg1_prod, marg2_prod, marg1_swap, marg2_swap]
  rw [outVal_eq] at h0 ⊢
  exact outer_reversal (fibTab_nonneg f hn) (by rw [tmass_fibTab, h1]) h0

/-- **Sum capacity of a fiber-less-noisy channel next to its reversal.** -/
theorem reversal_sum (hL : LMSYInnerBound) [Nonempty X] (h : FiberLessNoisy W f g) {C : ℝ}
    (hC : IsGreatest (sumRates (InnerH (marg1 W) (marg2 W))) C) :
    IsGreatest (sumRates (secrecyCapacity (prodBC W (swapBC W)))) (2 * C) := by
  have hc : IsGreatest (sumRates (secrecyCapacity W)) C := by
    rw [(fiber_capacity hL h).2, lmsyInner_eq]; exact sumRates_closure hC
  rw [(fiber_additive hL h (swapBC W)).1, capacity_swap hL, two_mul]
  refine sumRates_add hc ?_
  rw [sumRates_swap]; exact hc

end

/-! ### The channel -/

/-- `S`, read by receiver 1; inputs `0, 1, 2` stand for `(S,T) = 00, 01, 10`. -/
def bS (x : Fin 3) : Bool := decide (x = 2)
/-- `T`, sent to receiver 2 through an erasure channel. -/
def bT (x : Fin 3) : Bool := decide (x = 1)

/-- The erased Blackwell channel: `Y₁ = S`, and `Y₂ = T` with probability `p`, else an erasure. -/
def blackwell (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : BroadcastChannel (Fin 3) Bool (Option Bool) where
  trans := fun x y => (if y.1 = bS x then 1 else 0) *
    (match y.2 with | none => 1 - p | some t => if t = bT x then p else 0)
  nonneg := fun x y => by
    refine mul_nonneg (by split_ifs <;> norm_num) ?_
    rcases y with ⟨_, _ | t⟩ <;> dsimp only
    · linarith
    · split_ifs <;> linarith
  sum_one := fun x => by
    fin_cases x <;> simp [Fintype.sum_prod_type, Fintype.sum_option, bS, bT]

variable {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1)

lemma bw_marg1 (x : Fin 3) (y : Bool) :
    (marg1 (blackwell p h0 h1)).trans x y = if bS x = y then 1 else 0 := by
  simp only [marg1, blackwell]
  fin_cases x <;> cases y <;> simp [Fintype.sum_option, bS, bT]

lemma bw_marg2 (x : Fin 3) : (marg2 (blackwell p h0 h1)).trans x none = 1 - p ∧
    (marg2 (blackwell p h0 h1)).trans x (some false) = (if bT x then 0 else p) ∧
    (marg2 (blackwell p h0 h1)).trans x (some true) = (if bT x then p else 0) := by
  simp only [marg2, blackwell]
  fin_cases x <;> simp [bS, bT]

lemma bw_fiber : FiberLessNoisy (blackwell p h0 h1) bS id :=
  semidet_fiber _ bS (bw_marg1 h0 h1)

lemma bw_out2 (v : Fin 3 → ℝ) :
    out (marg2 (blackwell p h0 h1)) v none = (1 - p) * (v 0 + v 1 + v 2) ∧
    out (marg2 (blackwell p h0 h1)) v (some false) = p * (v 0 + v 2) ∧
    out (marg2 (blackwell p h0 h1)) v (some true) = p * v 1 := by
  have b := bw_marg2 h0 h1
  simp only [out, Fin.sum_univ_three, (b _).1, (b _).2.1, (b _).2.2]
  refine ⟨by ring, ?_, ?_⟩ <;> simp [bT] <;> ring

/-- `H(Y₁) - H(Y₂)` of the erased Blackwell channel. -/
lemma bw_gam {v : Fin 3 → ℝ} (hv : 0 ≤ v) : gam (marg1 (blackwell p h0 h1))
    (marg2 (blackwell p h0 h1)) v = negPLogP (v 0 + v 1) + negPLogP (v 2)
      - (1 - p) * negPLogP (v 0 + v 1 + v 2) - p * negPLogP (v 0 + v 2) - p * negPLogP (v 1)
      - (v 0 + v 1 + v 2) * (negPLogP p + negPLogP (1 - p)) := by
  have o1 : ent (out (marg1 (blackwell p h0 h1)) v) = negPLogP (v 0 + v 1) + negPLogP (v 2) := by
    simp only [ent, out, bw_marg1, Fintype.sum_bool, Fin.sum_univ_three]
    simp [bS, add_comm]
  obtain ⟨a, b, c⟩ := bw_out2 h0 h1 v
  have v0 := hv 0; have v1 := hv 1; have v2 := hv 2
  simp only [Pi.zero_apply] at v0 v1 v2
  unfold gam
  rw [o1]
  simp only [ent, Fintype.sum_option, Fintype.sum_bool]
  rw [a, b, c, negPLogP_mul (by linarith) (by linarith),
    negPLogP_mul h0 (add_nonneg v0 v2), negPLogP_mul h0 v1]
  ring

lemma bw_fib (v : Fin 3 → ℝ) : (fib bS true v 0 = 0 ∧ fib bS true v 1 = 0 ∧ fib bS true v 2 = v 2) ∧
    (fib bS false v 0 = v 0 ∧ fib bS false v 1 = v 1 ∧ fib bS false v 2 = 0) := by
  simp [fib, bS]

/-- `Σ_s g` over the two fibers. -/
lemma bw_fibers {v : Fin 3 → ℝ} (hv : 0 ≤ v) :
    ∑ s, gam (marg1 (blackwell p h0 h1)) (marg2 (blackwell p h0 h1)) (fib bS s v) =
      negPLogP (v 2) + negPLogP (v 0 + v 1) - (1 - p) * (negPLogP (v 2) + negPLogP (v 0 + v 1))
      - p * (negPLogP (v 2) + negPLogP (v 0) + negPLogP (v 1))
      - (v 0 + v 1 + v 2) * (negPLogP p + negPLogP (1 - p)) := by
  obtain ⟨⟨a, b, c⟩, d, e, f⟩ := bw_fib v
  have z : negPLogP 0 = 0 := by simp [negPLogP]
  rw [Fintype.sum_bool, bw_gam h0 h1 (fib_nonneg _ _ hv), bw_gam h0 h1 (fib_nonneg _ _ hv),
    a, b, c, d, e, f]
  simp only [zero_add, add_zero, z]; ring

/-- The witness: `S` fair, `V` Bernoulli(1/4) independent, `T = (1 - S) V`. -/
def bwWit : Bool → Fin 3 → ℝ
  | true => ![0, 1 / 8, 1 / 8]
  | false => ![3 / 8, 0, 3 / 8]

lemma bwWit_nonneg (v : Bool) : 0 ≤ bwWit v := by
  intro x; cases v <;> fin_cases x <;> simp [bwWit] <;> norm_num

lemma bwWit_mass : ∑ v, mass (bwWit v) = 1 := by
  simp only [Fintype.sum_bool, mass, Fin.sum_univ_three, bwWit]
  simp; norm_num

lemma e_values : negPLogP (1 / 8) = 3 / 8 ∧ negPLogP (1 / 4) = 1 / 2 ∧ negPLogP (1 / 2) = 1 / 2 ∧
    negPLogP (3 / 4) = 3 / 4 * (2 - log2 3) ∧ negPLogP (3 / 8) = 3 / 8 * (3 - log2 3) := by
  have l2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have l4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have l8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [negPLogP_eq_mul (by norm_num)] <;> unfold log2 <;>
    rw [Real.log_div (by norm_num) (by norm_num)] <;>
    simp only [l4, l8, Real.log_one] <;> field_simp <;> ring

lemma bw_outVal_wit : outVal (blackwell p h0 h1) bS bwWit = 1 + 3 * p / 8 * (2 - log2 3) := by
  obtain ⟨e8, e4, e2, e34, e38⟩ := e_values
  have z : negPLogP 0 = 0 := by simp [negPLogP]
  have s : ∑ v, bwWit v = ![3 / 8, 1 / 8, 1 / 2] := by
    funext x
    rw [Fintype.sum_bool]
    fin_cases x <;> simp [bwWit]
    norm_num
  have sn : (0 : Fin 3 → ℝ) ≤ ![3 / 8, 1 / 8, 1 / 2] := by
    intro x; fin_cases x <;> simp <;> norm_num
  unfold outVal
  rw [s, bw_fibers h0 h1 sn, Fintype.sum_bool, bw_gam h0 h1 (bwWit_nonneg _),
    bw_gam h0 h1 (bwWit_nonneg _)]
  simp only [bwWit, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num
  norm_num at e8 e4 e2 e34 e38
  rw [z, e8, e4, e2, e34, e38]; ring

lemma log2_three_lt : log2 3 < 2 := by
  unfold log2
  rw [div_lt_iff₀ (Real.log_pos (by norm_num)), ← Real.log_rpow (by norm_num)]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Without the penalty the value is at most one bit: if `I(S;V|Y₂) = 0` then the outer value is
at most `1`. -/
lemma bw_tight_case (hp0 : 0 < p) (hp1 : p < 1) {n : V → Fin 3 → ℝ} (hn : ∀ v, 0 ≤ n v)
    (hm : ∑ v, mass (n v) = 1)
    (hz : pen (marg2 (blackwell p hp0.le hp1.le)) (fibTab bS n) = 0) :
    outVal (blackwell p hp0.le hp1.le) bS n ≤ 1 := by
  classical
  have h0 := hp0.le; have h1 := hp1.le
  set N : Fin 3 → ℝ := ∑ v, n v with hN
  have hN0 : 0 ≤ N := sum_nonneg_fun _ hn
  have Nx : ∀ x, N x = ∑ v, n v x := fun x => by rw [hN, Finset.sum_apply]
  have N1 : N 0 + N 1 + N 2 = 1 := by
    have : mass N = 1 := by rw [hN, mass_sum]; exact hm
    simpa [mass, Fin.sum_univ_three] using this
  have a0 := hN0 0; have a1 := hN0 1; have a2 := hN0 2
  simp only [Pi.zero_apply] at a0 a1 a2
  rw [pen_eq_mi] at hz
  have ho : ∀ y a b, 0 ≤ out (marg2 (blackwell p h0 h1)) (fibTab bS n a b) y := fun y a b =>
    out_nonneg _ (fibTab_nonneg bS hn a b) y
  have hz' := fun y => (Finset.sum_eq_zero_iff_of_nonneg fun y _ => mi_nonneg _ (ho y)).mp hz y
    (Finset.mem_univ y)
  have o := fun w => bw_out2 h0 h1 w
  have ft := fun v => (bw_fib (n v)).1
  have ff := fun v => (bw_fib (n v)).2
  -- independence of `S` and `V`
  have i1 : ∀ v, n v 2 = N 2 * (n v 0 + n v 1 + n v 2) := by
    intro v
    have := mi_eq_zero (ho none) (hz' none) true v
    simp only [(o _).1, fibTab, Fintype.sum_bool, (ft _).1, (ft _).2.1, (ft _).2.2, (ff _).1,
      (ff _).2.1, (ff _).2.2, ← Finset.mul_sum, Finset.sum_add_distrib, ← Nx,
      Finset.sum_const_zero] at this
    have q : (1 - p) * (1 - p) ≠ 0 := (mul_pos (by linarith) (by linarith)).ne'
    refine mul_left_cancel₀ q ?_
    have N1' : N 2 + (N 0 + N 1) = 1 := by linarith
    linear_combination this - (1 - p) * (1 - p) * n v 2 * N1'
  -- conditional independence given `T = 0`
  have i2 : ∀ v, n v 2 * (N 0 + N 2) = N 2 * (n v 0 + n v 2) := by
    intro v
    have := mi_eq_zero (ho (some false)) (hz' (some false)) true v
    simp only [(o _).2.1, fibTab, Fintype.sum_bool, (ft _).1, (ft _).2.1, (ft _).2.2, (ff _).1,
      (ff _).2.1, (ff _).2.2, ← Finset.mul_sum, Finset.sum_add_distrib, ← Nx,
      Finset.sum_const_zero] at this
    have q : p * p ≠ 0 := (mul_pos hp0 hp0).ne'
    refine mul_left_cancel₀ q ?_
    linear_combination this
  unfold outVal
  rw [← hN, bw_fibers h0 h1 hN0]
  have s1 := e_add_ge (add_nonneg a0 a1) a2
  have s2 := e_add_ge a0 a2
  rw [N1] at s1
  have e1 : negPLogP 1 = 0 := by simp [negPLogP, log2]
  rcases a2.eq_or_lt with hg | hg
  · -- `S` is constant
    have g0 : ∀ v, n v 2 = 0 := fun v => by rw [i1 v, ← hg, zero_mul]
    have z : negPLogP 0 = 0 := by simp [negPLogP]
    have b : ∀ v, gam (marg1 (blackwell p h0 h1)) (marg2 (blackwell p h0 h1)) (n v) ≤
        -(n v 0 + n v 1) * (negPLogP p + negPLogP (1 - p)) := by
      intro v
      have := e_add_le (hn v 0) (hn v 1)
      rw [bw_gam h0 h1 (hn v), g0]
      simp only [add_zero, z]
      nlinarith
    have hs : ∑ v, -(n v 0 + n v 1) * (negPLogP p + negPLogP (1 - p)) =
        -(negPLogP p + negPLogP (1 - p)) := by
      rw [← Finset.sum_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Nx, ← Nx]
      have : N 0 + N 1 = 1 := by linarith
      rw [this]; ring
    have t := (Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => b v).trans_eq hs
    have N1' : N 0 + N 1 = 1 := by linarith
    have s3 := e_add_ge a0 a1
    rw [N1', e1] at s3
    rw [← hg]
    simp only [z, add_zero, zero_add, N1', e1]
    nlinarith
  · -- the input is independent of `V`
    have w : ∀ v, n v = (n v 0 + n v 1 + n v 2) • N := by
      intro v
      have k0 : n v 0 = (n v 0 + n v 1 + n v 2) * N 0 := by
        have := i2 v
        have h' := i1 v
        refine mul_left_cancel₀ hg.ne' ?_
        linear_combination (-1 : ℝ) * this + (N 0 + N 2) * h' - N 2 * h'
      have k2 : n v 2 = (n v 0 + n v 1 + n v 2) * N 2 := by rw [mul_comm]; exact i1 v
      have k1 : n v 1 = (n v 0 + n v 1 + n v 2) * N 1 := by
        linear_combination (-1 : ℝ) * k0 - k2 - (n v 0 + n v 1 + n v 2) * N1
      funext x
      fin_cases x
      · exact k0
      · exact k1
      · exact k2
    have t : ∑ v, gam (marg1 (blackwell p h0 h1)) (marg2 (blackwell p h0 h1)) (n v) =
        gam (marg1 (blackwell p h0 h1)) (marg2 (blackwell p h0 h1)) N := by
      have : ∀ v, gam (marg1 (blackwell p h0 h1)) (marg2 (blackwell p h0 h1)) (n v) =
          (n v 0 + n v 1 + n v 2) * gam (marg1 (blackwell p h0 h1)) (marg2 (blackwell p h0 h1)) N := by
        intro v
        have pos : 0 ≤ n v 0 + n v 1 + n v 2 := add_nonneg (add_nonneg (hn v 0) (hn v 1)) (hn v 2)
        conv_lhs => rw [w v]
        exact gam_smul _ _ pos hN0
      simp only [this, ← Finset.sum_mul, Finset.sum_add_distrib, ← Nx, N1, one_mul]
    rw [t, bw_gam h0 h1 hN0, N1, e1]
    nlinarith

/-- **Strict looseness.** For every `p ∈ (0,1)` the erased Blackwell channel next to its reversal
has sum secrecy capacity `2C`, where `C` is the attained maximum of
`H(S|Y₂,V) + I(V;Y₂) - I(V;Y₁)`; the inner bound is tight; and the single-letter outer bound
contains `(β, β)` with `β > C` and `β ≥ 1 + (3p/8)(2 - log₂ 3)`. -/
theorem blackwell_gap (hL : LMSYInnerBound) (hp0 : 0 < p) (hp1 : p < 1) :
    let W := blackwell p hp0.le hp1.le
    ∃ C β : ℝ, IsGreatest (sumRates (lmsyInner W)) C ∧
      IsGreatest (sumRates (secrecyCapacity (prodBC W (swapBC W)))) (2 * C) ∧
      secrecyCapacity (prodBC W (swapBC W)) = closure (lmsyInner (prodBC W (swapBC W))) ∧
      (β, β) ∈ lmsyOuter (prodBC W (swapBC W)) ∧ 1 + 3 * p / 8 * (2 - log2 3) ≤ β ∧ C < β := by
  intro W
  have hf : FiberLessNoisy W bS id := bw_fiber hp0.le hp1.le
  obtain ⟨n, hn, h1, _, hC⟩ := fiber_sum hf
  have hw : outVal W bS bwWit = 1 + 3 * p / 8 * (2 - log2 3) := bw_outVal_wit hp0.le hp1.le
  have hlog := log2_three_lt
  have hpos : 0 < 3 * p / 8 * (2 - log2 3) := by
    have : 0 < 2 - log2 3 := by linarith
    positivity
  have hpen := pen_nonneg (marg2 W) (fibTab_nonneg bS hn)
  have hsum := capVal_add_pen hf n
  have hbig : 0 ≤ outVal W bS bwWit := by rw [hw]; linarith
  have hmemw := outVal_mem (W := W) (f := bS) bwWit_nonneg bwWit_mass hbig
  have hcap : secrecyCapacity (prodBC W (swapBC W)) = closure (lmsyInner (prodBC W (swapBC W))) := by
    obtain ⟨a1, a2⟩ := fiber_additive hL hf (swapBC W)
    rw [a1, a2, (fiber_capacity hL hf).2, capacity_swap hL, (fiber_capacity hL hf).2, lmsyInner_eq,
      lmsyInner_eq, marg1_swap, marg2_swap, InnerH.swap_eq, closure_swapSet]
    rfl
  have hC' : IsGreatest (sumRates (lmsyInner W)) (capVal W bS n) := by rw [lmsyInner_eq]; exact hC
  have hrev := reversal_sum hL hf hC
  by_cases hle : outVal W bS n ≤ outVal W bS bwWit
  · refine ⟨capVal W bS n, outVal W bS bwWit, hC', hrev, hcap, hmemw, hw.ge, ?_⟩
    rcases hpen.eq_or_lt with hz | hz
    · have := bw_tight_case hp0 hp1 hn h1 hz.symm
      change outVal W bS n ≤ 1 at this
      rw [hw]; linarith
    · linarith
  · push_neg at hle
    refine ⟨capVal W bS n, outVal W bS n, hC', hrev, hcap,
      outVal_mem hn h1 (hbig.trans hle.le), by rw [← hw]; exact hle.le, ?_⟩
    rcases hpen.eq_or_lt with hz | hz
    · have := bw_tight_case hp0 hp1 hn h1 hz.symm
      change outVal W bS n ≤ 1 at this
      rw [hw] at hle; linarith
    · linarith

end InfoTheory.PaperProofs.BcTwoConfidentialMessages
