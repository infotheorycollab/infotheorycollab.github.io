import InfoTheory.PaperProofs.SparseParityBlackboardThresholdsSupport.SublinearAsymp

/-! Theorem 5 (Multi-Example Batch Interactive and Simultaneous Blackboard Lower Bounds)
and Corollary 3 (Persistence of `n^{Ω(k)}` Hardness Under Logarithmic Batches). -/

open Finset Real Filter Topology InfoTheory
open scoped BigOperators

namespace InfoTheory.PaperProofs.SparseParityBlackboardThresholds

noncomputable section

/-- A batch of `r` independent examples held by a single party. -/
abbrev Batch (n r : ℕ) := Fin r → Example n

def batchNullMass (n r : ℕ) (D : Batch n r) : ℝ := ∏ t : Fin r, nullMass n (D t)

def batchLpnMass {n r : ℕ} (S : Finset (Fin n)) (η : ℝ) (D : Batch n r) : ℝ :=
  ∏ t : Fin r, lpnMass S η (D t)

theorem batchNullMass_nonneg (n r : ℕ) (D : Batch n r) : 0 ≤ batchNullMass n r D :=
  prod_nonneg fun _ _ => nullMass_nonneg n _

theorem batchNullMass_total (n r : ℕ) : ∑ D : Batch n r, batchNullMass n r D = 1 := by
  unfold batchNullMass
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]
  simp [nullMass_total]

theorem batchLpnMass_nonneg {n r : ℕ} (S : Finset (Fin n)) {η : ℝ} (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (D : Batch n r) : 0 ≤ batchLpnMass S η D :=
  prod_nonneg fun _ _ => lpnMass_nonneg S hη _

theorem batchLpnMass_total {n r : ℕ} (S : Finset (Fin n)) (η : ℝ) :
    ∑ D : Batch n r, batchLpnMass S η D = 1 := by
  unfold batchLpnMass
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]
  simp [lpnMass_total]

theorem batchLpnMass_eq_density {n r : ℕ} (S : Finset (Fin n)) (η : ℝ) (D : Batch n r) :
    batchLpnMass S η D = batchNullMass n r D * batchDensity S (1 - 2 * η) D :=
  batchMass_eq_density S η D

/-! ### Part 1: Energy comparison for `r`-example batches (Minkowski + product-example bijection) -/

/-- Coordinatewise XOR of two examples (so `h_S(xorExample z₁ z₂) = h_S(z₁) * h_S(z₂)`). -/
private def xorExample {n : ℕ} (z₁ z₂ : Example n) : Example n :=
  (fun i => xor (z₁.1 i) (z₂.1 i), xor z₁.2 z₂.2)

private theorem labeledWalsh_xorExample {n : ℕ} (S : Finset (Fin n)) (z₁ z₂ : Example n) :
    labeledWalsh S (xorExample z₁ z₂) = labeledWalsh S z₁ * labeledWalsh S z₂ := by
  have hxor : ∀ a b : Bool, sign (xor a b) = sign a * sign b := by
    intro a b; cases a <;> cases b <;> norm_num [sign]
  unfold labeledWalsh walsh xorExample
  simp_rw [hxor, Finset.prod_mul_distrib]
  ring

private local instance : Std.Commutative xor := ⟨Bool.xor_comm⟩
private local instance : Std.Associative xor := ⟨Bool.xor_assoc⟩

/-- Product example `(X^{(T)}, Y^{(T)})` over a subset `T ⊆ Fin r`. -/
private def prodExample {n r : ℕ} (T : Finset (Fin r)) (D : Batch n r) : Example n :=
  (fun i => T.fold xor false (fun t => (D t).1 i),
   T.fold xor false (fun t => (D t).2))

private theorem labeledWalsh_prodExample {n r : ℕ} (S : Finset (Fin n))
    (T : Finset (Fin r)) (D : Batch n r) :
    labeledWalsh S (prodExample T D) = ∏ t ∈ T, labeledWalsh S (D t) := by
  classical
  have hxor : ∀ a b : Bool, sign (xor a b) = sign a * sign b := by
    intro a b; cases a <;> cases b <;> norm_num [sign]
  induction T using Finset.induction_on with
  | empty => simp [prodExample, labeledWalsh, walsh, sign, Finset.fold_empty]
  | @insert a s ha ih =>
    have hstep : prodExample (insert a s) D = xorExample (D a) (prodExample s D) := by
      unfold prodExample xorExample
      ext i
      · exact Finset.fold_insert ha
      · exact Finset.fold_insert ha
    rw [hstep, labeledWalsh_xorExample, ih, Finset.prod_insert ha]

/-- For any nonempty `T ⊆ Fin r`, the total level-`k` conditional energy of
`∏_{t ∈ T} h_S(D_t)` given a `b`-bit encoder `M : Batch n r → Fin (2^b)` is at most `F n k b`. -/
theorem batch_subset_energy_le {n k b r : ℕ} {T : Finset (Fin r)} (hT : T.Nonempty)
    (M : Batch n r → Fin (2 ^ b)) :
    (∑ S ∈ secrets n k,
      messageEnergy (batchNullMass n r) (fun D => ∏ t ∈ T, labeledWalsh S (D t)) M) ≤
      F n k b := by
  classical
  obtain ⟨t0, ht0⟩ := hT
  let Rest := {t : Fin r // t ≠ t0} → Example n
  -- Bijection Batch n r ≃ Example n × Rest via D ↦ (prodExample T D, D_{-t0})
  let prodRest (Drest : Rest) : Example n :=
    (fun i => (T.erase t0).attach.fold xor false (fun t => (Drest ⟨t.1, Finset.ne_of_mem_erase t.2⟩).1 i),
     (T.erase t0).attach.fold xor false (fun t => (Drest ⟨t.1, Finset.ne_of_mem_erase t.2⟩).2))
  have hprod_split (D : Batch n r) :
      prodExample T D = xorExample (D t0) (prodRest (fun t => D t.1)) := by
    unfold prodExample xorExample prodRest
    refine Prod.ext (funext fun i => ?_) ?_
    · dsimp only
      conv_lhs => rw [← Finset.insert_erase ht0, Finset.fold_insert (Finset.notMem_erase t0 T)]
      congr 1
      have h1 : (T.erase t0).attach.fold xor false ((fun t => (D t).1 i) ∘ Subtype.val) =
          (T.erase t0).fold xor false (fun t => (D t).1 i) := by
        rw [← Finset.fold_image (fun _ _ _ _ h => Subtype.ext h)]
        simp
      exact h1.symm
    · dsimp only
      conv_lhs => rw [← Finset.insert_erase ht0, Finset.fold_insert (Finset.notMem_erase t0 T)]
      congr 1
      have h1 : (T.erase t0).attach.fold xor false ((fun t => (D t).2) ∘ Subtype.val) =
          (T.erase t0).fold xor false (fun t => (D t).2) := by
        rw [← Finset.fold_image (fun _ _ _ _ h => Subtype.ext h)]
        simp
      exact h1.symm
  have hxx : ∀ a b : Bool, xor (xor a b) b = a := by decide
  let e : Batch n r ≃ Example n × Rest :=
    { toFun := fun D => (prodExample T D, fun t => D t.1)
      invFun := fun p t => if h : t = t0 then xorExample p.1 (prodRest p.2) else p.2 ⟨t, h⟩
      left_inv := fun D => by
        funext t
        by_cases h : t = t0
        · subst h; simp only [↓reduceDIte, hprod_split]
          unfold xorExample
          exact Prod.ext (funext fun i => hxx _ _) (hxx _ _)
        · simp [h]
      right_inv := fun p => by
        refine Prod.ext ?_ (funext fun t => by simp [t.2])
        have hrest : (fun t : {t : Fin r // t ≠ t0} =>
            if h : t.1 = t0 then xorExample p.1 (prodRest p.2) else p.2 ⟨t.1, h⟩) = p.2 := by
          funext t; simp [t.2]
        dsimp only
        rw [hprod_split]; simp only [↓reduceDIte, hrest]
        unfold xorExample
        exact Prod.ext (funext fun i => hxx _ _) (hxx _ _) }
  let pRest : ProbDist Rest :=
    { pmf := fun u => ∏ t : {t : Fin r // t ≠ t0}, nullMass n (u t)
      nonneg := fun u => prod_nonneg fun _ _ => nullMass_nonneg n _
      sum_one := by
        rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]
        simp [nullMass_total] }
  have hmass_eq (D : Batch n r) : batchNullMass n r D = nullMass n (e D).1 * pRest.pmf (e D).2 := by
    unfold batchNullMass pRest nullMass
    dsimp only [e]
    rw [← Finset.mul_prod_erase univ _ (mem_univ t0)]
    congr 1
    refine Finset.prod_bij (fun t ht => ⟨t, Finset.ne_of_mem_erase ht⟩)
      (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun t _ => ⟨t.1, Finset.mem_erase.mpr ⟨t.2, mem_univ _⟩, Subtype.ext rfl⟩) (fun _ _ => rfl)
  -- Transport messageEnergy across the bijection e and apply randomized_fourierEnergy_le_F!
  let M' : Example n × Rest → Fin (2 ^ b) := fun p => M (e.symm p)
  have henergy_eq (S : Finset (Fin n)) :
      messageEnergy (batchNullMass n r) (fun D => ∏ t ∈ T, labeledWalsh S (D t)) M =
      messageEnergy (fun p : Example n × Rest => nullMass n p.1 * pRest.pmf p.2)
        (fun p => labeledWalsh S p.1) M' := by
    unfold messageEnergy messageMean messageMoment messageMass
    apply sum_congr rfl; intro a _
    have hm1 : ∑ D ∈ univ.filter (fun D => M D = a), batchNullMass n r D =
        ∑ p ∈ univ.filter (fun p => M' p = a), nullMass n p.1 * pRest.pmf p.2 := by
      simp_rw [sum_filter]
      exact Fintype.sum_equiv e _ _ (fun D => by simp [M', hmass_eq])
    have hm2 : ∑ D ∈ univ.filter (fun D => M D = a),
          batchNullMass n r D * (∏ t ∈ T, labeledWalsh S (D t)) =
        ∑ p ∈ univ.filter (fun p => M' p = a),
          (nullMass n p.1 * pRest.pmf p.2) * labeledWalsh S p.1 := by
      simp_rw [sum_filter]
      refine Fintype.sum_equiv e _ _ (fun D => ?_)
      simp only [M', Equiv.symm_apply_apply, hmass_eq, ← labeledWalsh_prodExample S T D]; rfl
    rw [hm1, hm2]
  simp_rw [henergy_eq]
  exact randomized_fourierEnergy_le_F pRest M'

/-- Discrete Minkowski inequality in `L²`: for any finite family of vectors `v : ι → κ → ℝ`
with nonnegative weights `w : κ → ℝ`,
`√(∑ x, w x * (∑ i ∈ s, v i x)²) ≤ ∑ i ∈ s, √(∑ x, w x * v i x²)`. -/
private theorem l2_minkowski {ι κ : Type*} [Fintype κ] (s : Finset ι) (w : κ → ℝ)
    (hw : ∀ x, 0 ≤ w x) (v : ι → κ → ℝ) :
    Real.sqrt (∑ x : κ, w x * (∑ i ∈ s, v i x) ^ 2) ≤
      ∑ i ∈ s, Real.sqrt (∑ x : κ, w x * v i x ^ 2) := by
  classical
  -- Prove for two vectors first via Cauchy-Schwarz, then induct on s
  have htwo (f g : κ → ℝ) :
      Real.sqrt (∑ x : κ, w x * (f x + g x) ^ 2) ≤
        Real.sqrt (∑ x : κ, w x * f x ^ 2) + Real.sqrt (∑ x : κ, w x * g x ^ 2) := by
    have hnn1 : 0 ≤ ∑ x : κ, w x * f x ^ 2 := sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
    have hnn2 : 0 ≤ ∑ x : κ, w x * g x ^ 2 := sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)
    rw [Real.sqrt_le_iff]
    refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
    rw [add_sq, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset κ)
      (fun x => Real.sqrt (w x) * f x) (fun x => Real.sqrt (w x) * g x)
    have h1 : ∑ x : κ, (Real.sqrt (w x) * f x) * (Real.sqrt (w x) * g x) =
        ∑ x : κ, w x * (f x * g x) := by
      apply sum_congr rfl; intro x _
      calc (Real.sqrt (w x) * f x) * (Real.sqrt (w x) * g x)
          = (Real.sqrt (w x) * Real.sqrt (w x)) * (f x * g x) := by ring
        _ = w x * (f x * g x) := by rw [Real.mul_self_sqrt (hw x)]
    have h2 : ∑ x : κ, (Real.sqrt (w x) * f x) ^ 2 = ∑ x : κ, w x * f x ^ 2 := by
      apply sum_congr rfl; intro x _; rw [mul_pow, Real.sq_sqrt (hw x)]
    have h3 : ∑ x : κ, (Real.sqrt (w x) * g x) ^ 2 = ∑ x : κ, w x * g x ^ 2 := by
      apply sum_congr rfl; intro x _; rw [mul_pow, Real.sq_sqrt (hw x)]
    rw [h1, h2, h3] at hcs
    have hcross : ∑ x : κ, w x * (f x * g x) ≤
        Real.sqrt (∑ x : κ, w x * f x ^ 2) * Real.sqrt (∑ x : κ, w x * g x ^ 2) := by
      rw [← Real.sqrt_mul hnn1]
      exact Real.le_sqrt_of_sq_le hcs
    have hexp : ∑ x : κ, w x * (f x + g x) ^ 2 =
        (∑ x : κ, w x * f x ^ 2) + 2 * (∑ x : κ, w x * (f x * g x)) + ∑ x : κ, w x * g x ^ 2 := by
      have hpt (x : κ) : w x * (f x + g x) ^ 2 = w x * f x ^ 2 + 2 * (w x * (f x * g x)) + w x * g x ^ 2 := by ring
      simp_rw [hpt, sum_add_distrib, ← mul_sum]
    linarith
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (htwo (v a) (fun x => ∑ i ∈ t, v i x)).trans (add_le_add le_rfl ih)

/-- Batch energy comparison (eq. (15) in Theorem 5):
For any deterministic `b`-bit batch encoder `M : Batch n r → Fin (2^b)` and `η ∈ [0, 1/2)`,
`∑_{S ∈ secrets n k} E_{Q^r}[(W_S(M) - 1)²] ≤ ((1 + ρ)^r - 1)² * F_b(n, k)`. -/
theorem batch_energy_le {n k b r : ℕ} {η : ℝ} (hη : η ∈ Set.Ico (0 : ℝ) (1 / 2))
    (M : Batch n r → Fin (2 ^ b)) :
    let ρ := 1 - 2 * η
    (∑ S ∈ secrets n k,
      ∑ a : Fin (2 ^ b),
        messageMass (batchNullMass n r) M a *
          (messageMean (batchNullMass n r) (batchDensity S ρ) M a - 1) ^ 2) ≤
      ((1 + ρ) ^ r - 1) ^ 2 * F n k b := by
  classical
  intro ρ
  have hρ : 0 < ρ := by dsimp [ρ]; linarith [hη.2]
  have hF_nn : 0 ≤ F n k b := by
    obtain ⟨M0, hM0⟩ := F_attained n k b
    rw [← hM0]; exact fourierEnergy_nonneg k M0
  let nonemptySubsets : Finset (Finset (Fin r)) := (univ : Finset (Fin r)).powerset.erase ∅
  -- Express W_S(a) - 1 = ∑_{T ∈ nonemptySubsets} ρ^|T| * ξ_{S, T}(a) on positive-mass fibers
  have hW_expand (S : Finset (Fin n)) (a : Fin (2 ^ b))
      (ha : 0 < messageMass (batchNullMass n r) M a) :
      messageMean (batchNullMass n r) (batchDensity S ρ) M a - 1 =
        ∑ T ∈ nonemptySubsets,
          ρ ^ T.card * messageMean (batchNullMass n r) (fun D => ∏ t ∈ T, labeledWalsh S (D t)) M a := by
    unfold messageMean messageMoment
    rw [← div_self ha.ne', ← sub_div]
    have hnum : messageMass (fun D => batchNullMass n r D * batchDensity S ρ D) M a -
        messageMass (batchNullMass n r) M a =
        ∑ T ∈ nonemptySubsets,
          ρ ^ T.card * messageMass (fun D => batchNullMass n r D * ∏ t ∈ T, labeledWalsh S (D t)) M a := by
      unfold messageMass
      simp_rw [batchDensity_expand, mul_add, mul_one, sum_add_distrib, add_sub_cancel_left,
        mul_sum]
      rw [sum_comm]
      apply sum_congr rfl; intro T _
      apply sum_congr rfl; intro D _; ring
    rw [hnum, sum_div]
    apply sum_congr rfl; intro T _; ring
  -- Apply l2_minkowski over κ = ↥(secrets n k) × Fin (2^b)
  let κ := ↥(secrets n k) × Fin (2 ^ b)
  let wt (x : κ) : ℝ := messageMass (batchNullMass n r) M x.2
  let vec (T : Finset (Fin r)) (x : κ) : ℝ :=
    ρ ^ T.card * messageMean (batchNullMass n r) (fun D => ∏ t ∈ T, labeledWalsh x.1.1 (D t)) M x.2
  have hwt_nn : ∀ x : κ, 0 ≤ wt x := fun x => messageMass_nonneg (batchNullMass_nonneg n r) M x.2
  have hmink := l2_minkowski nonemptySubsets wt hwt_nn vec
  have hLHS_eq :
      (∑ S ∈ secrets n k, ∑ a : Fin (2 ^ b),
        messageMass (batchNullMass n r) M a *
          (messageMean (batchNullMass n r) (batchDensity S ρ) M a - 1) ^ 2) =
      ∑ x : κ, wt x * (∑ T ∈ nonemptySubsets, vec T x) ^ 2 := by
    conv_rhs => rw [Fintype.sum_prod_type]
    rw [Finset.sum_coe_sort (secrets n k) (fun S => ∑ a : Fin (2 ^ b),
      messageMass (batchNullMass n r) M a *
        (∑ T ∈ nonemptySubsets, ρ ^ T.card *
          messageMean (batchNullMass n r) (fun D => ∏ t ∈ T, labeledWalsh S (D t)) M a) ^ 2)]
    apply sum_congr rfl; intro S _
    apply sum_congr rfl; intro a _
    rcases (messageMass_nonneg (batchNullMass_nonneg n r) M a).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, zero_mul]
    · rw [hW_expand S a hpos]
  have hterm_le (T : Finset (Fin r)) (hT : T ∈ nonemptySubsets) :
      Real.sqrt (∑ x : κ, wt x * vec T x ^ 2) ≤ ρ ^ T.card * Real.sqrt (F n k b) := by
    have hTne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr (ne_of_mem_erase hT)
    have hsum_eq : ∑ x : κ, wt x * vec T x ^ 2 =
        (ρ ^ T.card) ^ 2 * ∑ S ∈ secrets n k,
          messageEnergy (batchNullMass n r) (fun D => ∏ t ∈ T, labeledWalsh S (D t)) M := by
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_coe_sort (secrets n k) (fun S => ∑ a : Fin (2 ^ b),
        messageMass (batchNullMass n r) M a *
          (ρ ^ T.card * messageMean (batchNullMass n r) (fun D => ∏ t ∈ T, labeledWalsh S (D t)) M a) ^ 2)]
      rw [mul_sum]
      apply sum_congr rfl; intro S _
      unfold messageEnergy; rw [mul_sum]
      apply sum_congr rfl; intro a _; ring
    rw [hsum_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hρ.le _)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (batch_subset_energy_le hTne M)) (pow_nonneg hρ.le _)
  have hsum_rho : ∑ T ∈ nonemptySubsets, ρ ^ T.card = (1 + ρ) ^ r - 1 := by
    have h1 : ∑ T ∈ (univ : Finset (Fin r)).powerset, ρ ^ T.card = (1 + ρ) ^ r := by
      have h := Finset.prod_add (fun _ : Fin r => ρ) (fun _ : Fin r => (1 : ℝ)) univ
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_pow, mul_one,
        add_comm ρ 1] at h
      exact h.symm
    have h2 := Finset.sum_erase_add (univ : Finset (Fin r)).powerset (fun T => ρ ^ T.card)
      (by simp : (∅ : Finset (Fin r)) ∈ (univ : Finset (Fin r)).powerset)
    simp only [card_empty, pow_zero] at h2
    dsimp [nonemptySubsets]; linarith
  have hsqrt_le : Real.sqrt (∑ x : κ, wt x * (∑ T ∈ nonemptySubsets, vec T x) ^ 2) ≤
      ((1 + ρ) ^ r - 1) * Real.sqrt (F n k b) := by
    calc
      _ ≤ ∑ T ∈ nonemptySubsets, Real.sqrt (∑ x : κ, wt x * vec T x ^ 2) := hmink
      _ ≤ ∑ T ∈ nonemptySubsets, ρ ^ T.card * Real.sqrt (F n k b) := sum_le_sum fun T hT => hterm_le T hT
      _ = ((1 + ρ) ^ r - 1) * Real.sqrt (F n k b) := by rw [← sum_mul, hsum_rho]
  have hRHS_nn : 0 ≤ ((1 + ρ) ^ r - 1) * Real.sqrt (F n k b) := by
    have h1 : (1 : ℝ) ≤ (1 + ρ) ^ r := one_le_pow₀ (by linarith)
    exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  rw [hLHS_eq]
  have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hsqrt_le
  rw [Real.mul_self_sqrt (sum_nonneg fun x _ => mul_nonneg (hwt_nn x) (sq_nonneg _)),
    ← sq, mul_pow, Real.sq_sqrt hF_nn] at hsq
  exact hsq

/-! ### Part 2: Batch interactive and simultaneous lower bounds (Theorem 5) -/

/-- Exact interactive batch penalty `C_int(r, η)` from Theorem 5(1). -/
def C_int (r : ℕ) (η : ℝ) : ℝ :=
  ((r : ℝ) * log (1 / (2 * η)) - (1 - (2 * η) ^ r)) / (1 - (2 * η) ^ r) ^ 2 *
    ((1 + (1 - 2 * η)) ^ r - 1) ^ 2

theorem C_int_one {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    C_int 1 η = reversePenalty (1 - 2 * η) := by
  unfold C_int reversePenalty
  have h2η : 0 < 2 * η := by linarith [hη.1]
  have h1m : 1 - 2 * η ≠ 0 := by linarith [hη.2]
  simp only [Nat.cast_one, one_mul, pow_one, one_div, Real.log_inv]
  have h1 : 1 + (1 - 2 * η) - 1 = 1 - 2 * η := by ring
  have h2 : 1 - (1 - 2 * η) = 2 * η := by ring
  rw [h1, h2]
  field_simp [h1m]

theorem C_int_pos {r : ℕ} {η : ℝ} (hr : 1 ≤ r) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < C_int r η := by
  have h2η_pos : 0 < 2 * η := by linarith [hη.1]
  have h2η_lt1 : 2 * η < 1 := by linarith [hη.2]
  have hpow_lt1 : (2 * η) ^ r < 1 := pow_lt_one₀ h2η_pos.le h2η_lt1 (by omega)
  have ha : 1 - (2 * η) ^ r ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [pow_pos h2η_pos r]⟩
  have hq := (reverseQuadratic ha le_rfl).2
  have hnum_eq : (r : ℝ) * log (1 / (2 * η)) - (1 - (2 * η) ^ r) =
      -log (1 - (1 - (2 * η) ^ r)) - (1 - (2 * η) ^ r) := by
    rw [sub_sub_cancel, Real.log_pow, one_div, Real.log_inv]; ring
  have hq_pos : 0 < reverseQuotient (-(1 - (2 * η) ^ r)) := reverseQuotient_pos (by linarith [ha.2])
  have hρ_pos : 0 < 1 - 2 * η := by linarith [hη.2]
  have h1p_gt1 : 1 < (1 + (1 - 2 * η)) ^ r := one_lt_pow₀ (by linarith) (by omega)
  unfold C_int
  rw [hnum_eq, ← hq]
  exact mul_pos hq_pos (sq_pos_of_pos (by linarith))

/-- Upper bound `C_int(r, η) ≤ (ln(1/(2η)) / (1 - 2η)²) * r * (1 + ρ)^{2r}` (`O_η(r(1+ρ)^{2r})`). -/
theorem C_int_le_upper {r : ℕ} {η : ℝ} (hr : 1 ≤ r) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    C_int r η ≤ (log (1 / (2 * η)) / (1 - 2 * η) ^ 2) * (r : ℝ) * (1 + (1 - 2 * η)) ^ (2 * r) := by
  have h2η_pos : 0 < 2 * η := by linarith [hη.1]
  have h2η_lt1 : 2 * η < 1 := by linarith [hη.2]
  have hpow_le : (2 * η) ^ r ≤ 2 * η := by
    calc (2 * η) ^ r ≤ (2 * η) ^ 1 := pow_le_pow_of_le_one h2η_pos.le h2η_lt1.le hr
      _ = 2 * η := pow_one _
  have hden_ge : 1 - 2 * η ≤ 1 - (2 * η) ^ r := by linarith
  have hden_pos : 0 < 1 - 2 * η := by linarith
  have hnum_le : (r : ℝ) * log (1 / (2 * η)) - (1 - (2 * η) ^ r) ≤ (r : ℝ) * log (1 / (2 * η)) := by
    linarith [hden_pos, hden_ge]
  have hlog_pos : 0 < log (1 / (2 * η)) := Real.log_pos ((one_lt_div h2η_pos).2 h2η_lt1)
  have h1p_ge1 : 1 ≤ (1 + (1 - 2 * η)) ^ r := one_le_pow₀ (by linarith)
  have h1p_sq : ((1 + (1 - 2 * η)) ^ r - 1) ^ 2 ≤ (1 + (1 - 2 * η)) ^ (2 * r) := by
    have h1 : (1 + (1 - 2 * η)) ^ r - 1 ≤ (1 + (1 - 2 * η)) ^ r := by linarith
    calc
      ((1 + (1 - 2 * η)) ^ r - 1) ^ 2 ≤ ((1 + (1 - 2 * η)) ^ r) ^ 2 :=
        pow_le_pow_left₀ (by linarith) h1 2
      _ = (1 + (1 - 2 * η)) ^ (2 * r) := by rw [← pow_mul, mul_comm r 2]
  unfold C_int
  have hfrac : ((r : ℝ) * log (1 / (2 * η)) - (1 - (2 * η) ^ r)) / (1 - (2 * η) ^ r) ^ 2 ≤
      (r : ℝ) * log (1 / (2 * η)) / (1 - 2 * η) ^ 2 := by
    calc
      _ ≤ (r : ℝ) * log (1 / (2 * η)) / (1 - (2 * η) ^ r) ^ 2 :=
        div_le_div_of_nonneg_right hnum_le (sq_nonneg _)
      _ ≤ (r : ℝ) * log (1 / (2 * η)) / (1 - 2 * η) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hden_pos)
          (pow_le_pow_left₀ hden_pos.le hden_ge 2)
  calc
    _ ≤ ((r : ℝ) * log (1 / (2 * η)) / (1 - 2 * η) ^ 2) * (1 + (1 - 2 * η)) ^ (2 * r) :=
      mul_le_mul hfrac h1p_sq (sq_nonneg _) (by positivity)
    _ = (log (1 / (2 * η)) / (1 - 2 * η) ^ 2) * (r : ℝ) * (1 + (1 - 2 * η)) ^ (2 * r) := by ring

private theorem batchDensity_le_two_pow {n r : ℕ} (S : Finset (Fin n)) {η : ℝ}
    (hη : η ∈ Set.Ico (0 : ℝ) (1 / 2)) (D : Batch n r) :
    batchDensity S (1 - 2 * η) D ≤ (2 : ℝ) ^ r := by
  unfold batchDensity
  have : (2 : ℝ) ^ r = ∏ _t : Fin r, (2 : ℝ) := by simp
  rw [this]
  have hprod_le : ∀ (s : Finset (Fin r)) (f g : Fin r → ℝ),
      (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
    intro s f g hf hfg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (mem_insert_self a s))
        (ih (fun i hi => hf i (mem_insert_of_mem hi)) (fun i hi => hfg i (mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi => hf i (mem_insert_of_mem hi))
        ((hf a (mem_insert_self a s)).trans (hfg a (mem_insert_self a s)))
  exact hprod_le univ _ _
    (fun t _ => by have hb := (labeledWalsh_bounds S (D t)).1; nlinarith [hη.1, hη.2])
    (fun t _ => by have hb := (labeledWalsh_bounds S (D t)).2; nlinarith [hη.1, hη.2])

/-- One-message batch forward-KL bound (used in Theorem 5(2)). -/
theorem batchMessage_forward_bound {n r : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (S : Finset (Fin n)) {η : ℝ} (hη : η ∈ Set.Ico (0 : ℝ) (1 / 2)) (M : Batch n r → β) :
    finiteDivergence (messageMass (batchLpnMass S η) M) (messageMass (batchNullMass n r) M) ≤
      ∑ a : β, messageMass (batchNullMass n r) M a *
        (messageMean (batchNullMass n r) (batchDensity S (1 - 2 * η)) M a - 1) ^ 2 := by
  let q := messageMass (batchNullMass n r) M
  let W := messageMean (batchNullMass n r) (batchDensity S (1 - 2 * η)) M
  have hW_ge0 (a : β) : 0 ≤ W a := by
    unfold W messageMean messageMoment messageMass
    apply div_nonneg
    · exact sum_nonneg fun D _ => mul_nonneg (batchNullMass_nonneg n r D)
        ((pow_nonneg (by linarith [hη.1]) _).trans (batchDensity_ge S ⟨hη.1, hη.2.le⟩ D))
    · exact sum_nonneg fun D _ => batchNullMass_nonneg n r D
  have hdens (a : β) : messageMass (batchLpnMass S η) M a = q a * W a := by
    have hbd_nn : ∀ D : Batch n r, batchDensity S (1 - 2 * η) D ∈ Set.Icc (0 : ℝ) (2 ^ r) := fun D =>
      ⟨(pow_nonneg (by linarith [hη.1]) _).trans (batchDensity_ge S ⟨hη.1, hη.2.le⟩ D),
       batchDensity_le_two_pow S hη D⟩
    dsimp [q, W]
    rw [messageMass_mul_mean (batchNullMass_nonneg n r) M a hbd_nn]
    unfold messageMoment messageMass
    apply sum_congr rfl; intro D _; exact batchLpnMass_eq_density S η D
  have hcenter : ∑ a : β, q a * (W a - 1) = 0 := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib, ← hdens,
      show ∑ a, messageMass (batchLpnMass S η) M a = 1 from (messageMass_total _ _).trans (batchLpnMass_total S η),
      show ∑ a, q a = 1 from (messageMass_total _ _).trans (batchNullMass_total n r), sub_self]
  unfold finiteDivergence
  have hsub (a : β) :
      messageMass (batchLpnMass S η) M a * log (messageMass (batchLpnMass S η) M a / q a) =
        q a * (W a * log (W a)) := by
    rw [hdens]
    by_cases h0 : q a = 0
    · simp [h0]
    · rw [mul_div_cancel_left₀ _ h0, mul_assoc]
  change (∑ a : β, messageMass (batchLpnMass S η) M a * log (messageMass (batchLpnMass S η) M a / q a)) ≤ _
  simp_rw [hsub]
  calc
    ∑ a, q a * (W a * log (W a))
        = ∑ a, q a * (W a * log (W a) - (W a - 1)) := by
          have h : ∑ a, q a * (W a * log (W a) - (W a - 1)) =
              (∑ a, q a * (W a * log (W a))) - ∑ a, q a * (W a - 1) := by
            simp_rw [mul_sub, sum_sub_distrib]
          rw [h, hcenter, sub_zero]
    _ ≤ ∑ a, q a * (W a - 1) ^ 2 := by
          refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (messageMass_nonneg (batchNullMass_nonneg n r) M a)
          have h := forwardQuadratic (t := W a - 1) (by linarith [hW_ge0 a])
          simpa using h

/-- One-message batch reverse-KL bound (used in Theorem 5(1)). -/
theorem batchMessage_reverse_bound {n r : ℕ} {β : Type*} [Fintype β] [DecidableEq β]
    (hr : 1 ≤ r) (S : Finset (Fin n)) {η : ℝ} (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (M : Batch n r → β) :
    finiteDivergence (messageMass (batchNullMass n r) M) (messageMass (batchLpnMass S η) M) ≤
      (((r : ℝ) * log (1 / (2 * η)) - (1 - (2 * η) ^ r)) / (1 - (2 * η) ^ r) ^ 2) *
        ∑ a : β, messageMass (batchNullMass n r) M a *
          (messageMean (batchNullMass n r) (batchDensity S (1 - 2 * η)) M a - 1) ^ 2 := by
  let q := messageMass (batchNullMass n r) M
  let W := messageMean (batchNullMass n r) (batchDensity S (1 - 2 * η)) M
  have h2η_pos : 0 < 2 * η := by linarith [hη.1]
  have h2η_lt1 : 2 * η < 1 := by linarith [hη.2]
  have hpow_lt1 : (2 * η) ^ r < 1 := pow_lt_one₀ h2η_pos.le h2η_lt1 (by omega)
  let ar : ℝ := 1 - (2 * η) ^ r
  have har : ar ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [ar]; linarith, by dsimp [ar]; linarith [pow_pos h2η_pos r]⟩
  have hbd_bounds : ∀ D : Batch n r, batchDensity S (1 - 2 * η) D ∈ Set.Icc ((2 * η) ^ r) (2 ^ r) := fun D =>
    ⟨by simpa using batchDensity_ge S ⟨hη.1.le, hη.2.le⟩ D,
     batchDensity_le_two_pow S ⟨hη.1.le, hη.2⟩ D⟩
  have hW_ge (a : β) (ha : 0 < q a) : (2 * η) ^ r ≤ W a := by
    unfold W messageMean
    rw [le_div_iff₀ ha]
    have := (messageMoment_bounds (batchNullMass_nonneg n r) M a hbd_bounds).1
    linarith
  have hdens (a : β) : messageMass (batchLpnMass S η) M a = q a * W a := by
    dsimp [q, W]
    rw [messageMass_mul_mean (batchNullMass_nonneg n r) M a hbd_bounds]
    unfold messageMoment messageMass
    apply sum_congr rfl; intro D _; exact batchLpnMass_eq_density S η D
  have hcenter : ∑ a : β, q a * (W a - 1) = 0 := by
    simp_rw [mul_sub, mul_one, sum_sub_distrib, ← hdens,
      show ∑ a, messageMass (batchLpnMass S η) M a = 1 from (messageMass_total _ _).trans (batchLpnMass_total S η),
      show ∑ a, q a = 1 from (messageMass_total _ _).trans (batchNullMass_total n r), sub_self]
  unfold finiteDivergence
  rw [mul_sum]
  calc
    ∑ a, q a * log (q a / messageMass (batchLpnMass S η) M a)
        = ∑ a, q a * (-log (W a) + (W a - 1)) := by
          simp_rw [mul_add, sum_add_distrib, hcenter, add_zero]
          apply sum_congr rfl; intro a _
          rcases (messageMass_nonneg (batchNullMass_nonneg n r) M a).eq_or_lt with h0 | hpos
          · change 0 = q a at h0; simp [← h0]
          · have hWp : 0 < W a := (pow_pos h2η_pos r).trans_le (hW_ge a hpos)
            rw [hdens a, div_mul_eq_div_div, div_self hpos.ne', one_div, log_inv]
    _ ≤ ∑ a, (((r : ℝ) * log (1 / (2 * η)) - (1 - (2 * η) ^ r)) / (1 - (2 * η) ^ r) ^ 2) *
          (q a * (W a - 1) ^ 2) := by
          refine sum_le_sum fun a _ => ?_
          rcases (messageMass_nonneg (batchNullMass_nonneg n r) M a).eq_or_lt with h0 | hpos
          · change 0 = q a at h0; simp [← h0]
          · have hge : -ar ≤ W a - 1 := by dsimp [ar]; linarith [hW_ge a hpos]
            obtain ⟨hle, heq⟩ := reverseQuadratic har hge
            have hnum : -log (1 - ar) - ar = (r : ℝ) * log (1 / (2 * η)) - (1 - (2 * η) ^ r) := by
              dsimp [ar]; rw [sub_sub_cancel, Real.log_pow, one_div, Real.log_inv]; ring
            rw [heq, hnum] at hle
            have h1 : -log (W a) + (W a - 1) ≤
                ((r : ℝ) * log (1 / (2 * η)) - (1 - (2 * η) ^ r)) / (1 - (2 * η) ^ r) ^ 2 * (W a - 1) ^ 2 := by
              simpa [ar] using hle
            have hmul := mul_le_mul_of_nonneg_left h1 hpos.le
            linarith

set_option maxHeartbeats 800000 in
/-- Theorem 5(2) (Batch Simultaneous Blackboard Lower Bound, public-coin randomized):
Valid for all `η ∈ [0, 1/2)` and batch sizes `r ≥ 1`. -/
theorem batch_simultaneous_lower {n k b m r : ℕ} {η : ℝ} {ρR : Type*} [Fintype ρR]
    (hb : 1 ≤ b) (hcount : 2 ≤ n.choose k) (hη : η ∈ Set.Ico (0 : ℝ) (1 / 2))
    (hr : 1 ≤ r) (pR : ProbDist ρR) (M : ρR → Fin m → Batch n r → Fin (2 ^ b))
    (decode : ρR × (Fin m → Fin (2 ^ b)) → ↥(secrets n k))
    (hsucc : ∀ S : ↥(secrets n k),
      (∑ z : ρR × (Fin m → Fin (2 ^ b)),
        if decode z = S then
          pR.pmf z.1 * ∏ j, messageMass (batchLpnMass S η) (M z.1 j) (z.2 j)
        else 0) ≥ (2 / 3 : ℝ)) :
    binaryDivergence (2 / 3) (1 / (n.choose k : ℝ)) / ((1 + (1 - 2 * η)) ^ r - 1) ^ 2 *
      ((n.choose k : ℝ) / F n k b) ≤ m := by
  classical
  have hprod_tot : ∀ (f : Fin m → Fin (2 ^ b) → ℝ), (∀ j, ∑ y, f j y = 1) →
      (∑ y : Fin m → Fin (2 ^ b), ∏ j, f j (y j)) = 1 := fun f hf => by
    rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]; simp [hf]
  let Qr (s : ρR) (y : Fin m → Fin (2 ^ b)) : ℝ := ∏ j, messageMass (batchNullMass n r) (M s j) (y j)
  let Pr (S : Finset (Fin n)) (s : ρR) (y : Fin m → Fin (2 ^ b)) : ℝ :=
    ∏ j, messageMass (batchLpnMass S η) (M s j) (y j)
  have hη01 : η ∈ Set.Icc (0 : ℝ) 1 := ⟨hη.1, by linarith [hη.2]⟩
  let Q : ProbDist (ρR × (Fin m → Fin (2 ^ b))) :=
    ⟨fun z => pR.pmf z.1 * Qr z.1 z.2,
     fun z => mul_nonneg (pR.nonneg z.1)
       (prod_nonneg fun j _ => messageMass_nonneg (batchNullMass_nonneg n r) _ _),
     by
       rw [Fintype.sum_prod_type]
       dsimp only [Qr]
       simp_rw [← mul_sum, hprod_tot _ (fun j => (messageMass_total _ _).trans (batchNullMass_total n r)),
         mul_one, pR.sum_one]⟩
  let P (S : ↥(secrets n k)) : ProbDist (ρR × (Fin m → Fin (2 ^ b))) :=
    ⟨fun z => pR.pmf z.1 * Pr S.1 z.1 z.2,
     fun z => mul_nonneg (pR.nonneg z.1)
       (prod_nonneg fun j _ => messageMass_nonneg (batchLpnMass_nonneg S.1 hη01) _ _),
     by
       rw [Fintype.sum_prod_type]
       dsimp only [Pr]
       simp_rw [← mul_sum, hprod_tot _ (fun j => (messageMass_total _ _).trans (batchLpnMass_total S.1 η)),
         mul_one, pR.sum_one]⟩
  have hac (S : ↥(secrets n k)) : AbsCont (P S) Q := by
    intro z hz
    change pR.pmf z.1 * Qr z.1 z.2 = 0 at hz
    change pR.pmf z.1 * Pr S.1 z.1 z.2 = 0
    rcases mul_eq_zero.mp hz with hs | hq
    · rw [hs, zero_mul]
    · obtain ⟨j, hj, h0⟩ := Finset.prod_eq_zero_iff.mp hq
      apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero hj
      have hbd : ∀ D : Batch n r, batchDensity S.1 (1 - 2 * η) D ∈ Set.Icc (0 : ℝ) (2 ^ r) := fun D =>
        ⟨(pow_nonneg (by linarith [hη.1]) _).trans (batchDensity_ge S.1 ⟨hη.1, hη.2.le⟩ D),
         batchDensity_le_two_pow S.1 hη D⟩
      have hdens : messageMass (batchLpnMass S η) (M z.1 j) (z.2 j) =
          messageMass (batchNullMass n r) (M z.1 j) (z.2 j) *
            messageMean (batchNullMass n r) (batchDensity S (1 - 2 * η)) (M z.1 j) (z.2 j) := by
        rw [messageMass_mul_mean (batchNullMass_nonneg n r) _ _ hbd]
        unfold messageMoment messageMass
        apply sum_congr rfl; intro D _; exact batchLpnMass_eq_density S η D
      rw [hdens, h0, zero_mul]
  have hcard : Fintype.card ↥(secrets n k) = n.choose k := by simp
  have hl := uniform_decoding_forward_lower (hcard.symm ▸ hcount) P Q hac decode hsucc
  rw [hcard] at hl
  have hu : ∑ S : ↥(secrets n k), finiteDivergence (P S).pmf Q.pmf ≤
      ((1 + (1 - 2 * η)) ^ r - 1) ^ 2 * (m : ℝ) * F n k b := by
    simp_rw [show ∀ S : ↥(secrets n k), finiteDivergence (P S).pmf Q.pmf =
        ∑ s : ρR, pR.pmf s * finiteDivergence (Pr S.1 s) (Qr s) from
      fun S => finiteDivergence_publicCoin pR (Pr S.1) Qr]
    rw [sum_comm]
    calc
      ∑ s : ρR, ∑ S : ↥(secrets n k), pR.pmf s * finiteDivergence (Pr S.1 s) (Qr s)
          = ∑ s : ρR, pR.pmf s * ∑ S ∈ secrets n k, finiteDivergence (Pr S s) (Qr s) := by
            apply sum_congr rfl; intro s _
            rw [← mul_sum]; congr 1
            exact Finset.sum_coe_sort (secrets n k) (fun S => finiteDivergence (Pr S s) (Qr s))
      _ ≤ ∑ s : ρR, pR.pmf s * (((1 + (1 - 2 * η)) ^ r - 1) ^ 2 * (m : ℝ) * F n k b) := by
            refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (pR.nonneg s)
            have hD (S : Finset (Fin n)) :
                finiteDivergence (fun y : Fin m → Fin (2 ^ b) => ∏ j, messageMass (batchLpnMass S η) (M s j) (y j))
                  (Qr s) =
                ∑ j : Fin m, finiteDivergence (messageMass (batchLpnMass S η) (M s j))
                  (messageMass (batchNullMass n r) (M s j)) := by
              apply finiteDivergence_independent
              · intro j; rw [messageMass_total, batchLpnMass_total]
              · intro j y hy
                have hbd : ∀ D : Batch n r, batchDensity S (1 - 2 * η) D ∈ Set.Icc (0 : ℝ) (2 ^ r) := fun D =>
                  ⟨(pow_nonneg (by linarith [hη.1]) _).trans (batchDensity_ge S ⟨hη.1, hη.2.le⟩ D),
                   batchDensity_le_two_pow S hη D⟩
                have hdens : messageMass (batchLpnMass S η) (M s j) y =
                    messageMass (batchNullMass n r) (M s j) y *
                      messageMean (batchNullMass n r) (batchDensity S (1 - 2 * η)) (M s j) y := by
                  rw [messageMass_mul_mean (batchNullMass_nonneg n r) _ _ hbd]
                  unfold messageMoment messageMass; apply sum_congr rfl; intro D _; exact batchLpnMass_eq_density S η D
                rw [hdens, hy, zero_mul]
            dsimp only [Pr]; simp_rw [hD]; rw [sum_comm]
            calc
              _ ≤ ∑ j : Fin m, ∑ S ∈ secrets n k, ∑ a : Fin (2 ^ b),
                    messageMass (batchNullMass n r) (M s j) a *
                      (messageMean (batchNullMass n r) (batchDensity S (1 - 2 * η)) (M s j) a - 1) ^ 2 :=
                sum_le_sum fun j _ => sum_le_sum fun S _ => batchMessage_forward_bound S hη (M s j)
              _ ≤ ∑ _j : Fin m, ((1 + (1 - 2 * η)) ^ r - 1) ^ 2 * F n k b :=
                sum_le_sum fun j _ => batch_energy_le hη (M s j)
              _ = _ := by simp; ring
      _ = ((1 + (1 - 2 * η)) ^ r - 1) ^ 2 * (m : ℝ) * F n k b := by rw [← sum_mul, pR.sum_one, one_mul]
  have h := hl.trans hu
  have hk : k ≤ n := by by_contra! hlt; rw [Nat.choose_eq_zero_of_lt hlt] at hcount; omega
  have hF : 0 < F n k b := (by norm_num : (0 : ℝ) < 1).trans_le (one_le_F hk hb)
  have hden : 0 < ((1 + (1 - 2 * η)) ^ r - 1) ^ 2 := by
    have hρ : 0 < 1 - 2 * η := by linarith [hη.2]
    exact sq_pos_of_pos (sub_pos.mpr (one_lt_pow₀ (by linarith) (by omega)))
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos hden hF)]
  convert h using 1 <;> ring

set_option maxHeartbeats 1200000 in
/-- Theorem 5(1) (Batch Interactive Blackboard Lower Bound, public-coin randomized):
Valid for all `η ∈ (0, 1/2)` and batch sizes `r ≥ 1`. -/
theorem batch_interactive_lower {n k b m r : ℕ} {η : ℝ} {ρR : Type*} [Fintype ρR]
    (hb : 1 ≤ b) (hcount : 2 ≤ n.choose k) (hm : 0 < m) (hr : 1 ≤ r)
    (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (pR : ProbDist ρR)
    (trees : ρR → Blackboard (Fin m) (Batch n r))
    (hdepth : ∀ s j, (trees s).speakerDepth j ≤ b)
    (decode : ρR → List Bool → ↥(secrets n k))
    (hsucc : ∀ S : ↥(secrets n k),
      (∑ s : ρR, ∑ tr ∈ (trees s).leaves,
        if decode s tr = S then
          pR.pmf s * (trees s).traceMass (fun _ => batchLpnMass S η) tr
        else 0) ≥ (2 / 3 : ℝ)) :
    binaryDivergence (1 / (n.choose k : ℝ)) (2 / 3) / C_int r η *
      ((n.choose k : ℝ) / F n k b) ≤ m := by
  classical
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have h2η_pos : 0 < 2 * η := by linarith [hη.1]
  have hρ : 1 - 2 * η ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hη.2], by linarith [hη.1]⟩
  -- For any tree, every leaf has positive null mass and positive LPN mass
  have hnull_pos (tree : Blackboard (Fin m) (Batch n r)) {tr : List Bool} (htr : tr ∈ tree.leaves) :
      0 < tree.traceMass (fun _ => batchNullMass n r) tr := by
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp htr
    unfold Blackboard.traceMass
    have hz_pos : 0 < ∏ i : Fin m, batchNullMass n r (z i) :=
      prod_pos fun i _ => prod_pos fun t _ => by unfold nullMass; positivity
    refine hz_pos.trans_le ?_
    have hle := single_le_sum
      (f := fun w : Fin m → Batch n r => if tree.trace w = tree.trace z then ∏ i, batchNullMass n r (w i) else 0)
      (fun w _ => by split; exact prod_nonneg fun i _ => batchNullMass_nonneg n r _; exact le_rfl)
      (mem_univ z)
    simpa using hle
  have hlpn_pos (tree : Blackboard (Fin m) (Batch n r)) (S : Finset (Fin n)) {tr : List Bool}
      (htr : tr ∈ tree.leaves) : 0 < tree.traceMass (fun _ => batchLpnMass S η) tr := by
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp htr
    unfold Blackboard.traceMass
    have hz_pos : 0 < ∏ i : Fin m, batchLpnMass S η (z i) := by
      apply prod_pos; intro i _
      rw [batchLpnMass_eq_density]
      exact mul_pos (prod_pos fun t _ => by unfold nullMass; positivity)
        ((pow_pos h2η_pos r).trans_le (by simpa using batchDensity_ge S ⟨hη.1.le, hη.2.le⟩ (z i)))
    refine hz_pos.trans_le ?_
    have hle := single_le_sum
      (f := fun w : Fin m → Batch n r => if tree.trace w = tree.trace z then ∏ i, batchLpnMass S η (w i) else 0)
      (fun w _ => by
        split
        · exact prod_nonneg fun i _ => batchLpnMass_nonneg S ⟨hη.1.le, hη.2.le.trans (by norm_num)⟩ _
        · exact le_rfl)
      (mem_univ z)
    simpa using hle
  -- Single-tree reverse-KL upper bound by C_int r η * m * F n k b
  have htree_ub (tree : Blackboard (Fin m) (Batch n r)) (hd : ∀ j, tree.speakerDepth j ≤ b) :
      (∑ S ∈ secrets n k, ∑ tr ∈ tree.leaves,
        tree.traceMass (fun _ => batchNullMass n r) tr *
          log (tree.traceMass (fun _ => batchNullMass n r) tr /
               tree.traceMass (fun _ => batchLpnMass S η) tr)) ≤
      C_int r η * (m : ℝ) * F n k b := by
    let Wloc (S : Finset (Fin n)) (j : Fin m) (tr : List Bool) : ℝ :=
      tree.localMass (fun _ => batchLpnMass S η) j tr / tree.localMass (fun _ => batchNullMass n r) j tr
    -- Decompose reverse KL additively over j : Fin m
    have hdecomp (S : Finset (Fin n)) :
        (∑ tr ∈ tree.leaves,
          tree.traceMass (fun _ => batchNullMass n r) tr *
            log (tree.traceMass (fun _ => batchNullMass n r) tr /
                 tree.traceMass (fun _ => batchLpnMass S η) tr)) =
        ∑ j : Fin m, ∑ z : Fin m → Batch n r,
          (∏ i : Fin m, batchNullMass n r (z i)) * (-log (Wloc S j (tree.trace z))) := by
      have hlog_split (tr : List Bool) (htr : tr ∈ tree.leaves) :
          log (tree.traceMass (fun _ => batchNullMass n r) tr /
               tree.traceMass (fun _ => batchLpnMass S η) tr) =
          ∑ j : Fin m, -log (Wloc S j tr) := by
        have hqp := hnull_pos tree htr
        have hpp := hlpn_pos tree S htr
        rw [tree.traceMass_eq_prod] at hqp hpp ⊢
        rw [tree.traceMass_eq_prod]
        have hq_loc (j : Fin m) : 0 < tree.localMass (fun _ => batchNullMass n r) j tr := by
          have hnn : ∀ i, 0 ≤ tree.localMass (fun _ => batchNullMass n r) i tr := fun i =>
            sum_nonneg fun D _ => by split; exact batchNullMass_nonneg n r D; exact le_rfl
          by_contra! hle
          have h0 := le_antisymm hle (hnn j)
          have hprod0 : ∏ i : Fin m, tree.localMass (fun _ => batchNullMass n r) i tr = 0 :=
            Finset.prod_eq_zero (mem_univ j) h0
          linarith
        have hp_loc (j : Fin m) : 0 < tree.localMass (fun _ => batchLpnMass S η) j tr := by
          have hnn : ∀ i, 0 ≤ tree.localMass (fun _ => batchLpnMass S η) i tr := fun i =>
            sum_nonneg fun D _ => by
              split; exact batchLpnMass_nonneg S ⟨hη.1.le, hη.2.le.trans (by norm_num)⟩ D; exact le_rfl
          by_contra! hle
          have h0 := le_antisymm hle (hnn j)
          have hprod0 : ∏ i : Fin m, tree.localMass (fun _ => batchLpnMass S η) i tr = 0 :=
            Finset.prod_eq_zero (mem_univ j) h0
          linarith
        rw [← Finset.prod_div_distrib,
          Real.log_prod (fun j _ => (div_pos (hq_loc j) (hp_loc j)).ne')]
        apply sum_congr rfl; intro j _
        dsimp [Wloc]; rw [← log_inv, inv_div]
      calc
        _ = ∑ tr ∈ tree.leaves, tree.traceMass (fun _ => batchNullMass n r) tr * ∑ j : Fin m, -log (Wloc S j tr) :=
          sum_congr rfl fun tr htr => by rw [hlog_split tr htr]
        _ = ∑ j : Fin m, ∑ tr ∈ tree.leaves, tree.traceMass (fun _ => batchNullMass n r) tr * (-log (Wloc S j tr)) := by
          simp_rw [mul_sum]; rw [sum_comm]
        _ = _ := by
          apply sum_congr rfl; intro j _
          unfold Blackboard.traceMass; simp_rw [sum_mul, ite_mul, zero_mul, ← sum_filter]
          have hrew : ∑ tr ∈ tree.leaves, ∑ z ∈ univ.filter (fun z => tree.trace z = tr),
              (∏ i, batchNullMass n r (z i)) * (-log (Wloc S j tr)) =
            ∑ tr ∈ tree.leaves, ∑ z ∈ univ.filter (fun z => tree.trace z = tr),
              (∏ i, batchNullMass n r (z i)) * (-log (Wloc S j (tree.trace z))) := by
            apply sum_congr rfl; intro tr _; apply sum_congr rfl; intro z hz; rw [(mem_filter.mp hz).2]
          rw [hrew]
          exact Finset.sum_fiberwise_of_maps_to (g := tree.trace)
            (fun z _ => Finset.mem_image_of_mem tree.trace (mem_univ z)) _
    -- For each party j, slice on z_{-j} and apply batchMessage_reverse_bound + batch_energy_le
    have hparty (j : Fin m) :
        (∑ S ∈ secrets n k, ∑ z : Fin m → Batch n r,
          (∏ i : Fin m, batchNullMass n r (z i)) * (-log (Wloc S j (tree.trace z)))) ≤
        C_int r η * F n k b := by
      let splitEquiv : (Fin m → Batch n r) ≃ (({i : Fin m // i ≠ j} → Batch n r) × Batch n r) :=
        { toFun := fun z => (fun i => z i.1, z j)
          invFun := fun p i => if h : i = j then p.2 else p.1 ⟨i, h⟩
          left_inv := fun z => by funext i; by_cases h : i = j <;> simp [h]
          right_inv := fun p => Prod.ext (funext fun i => by simp [i.2]) (by simp) }
      let D0 : Batch n r := fun _ => (fun _ => false, false)
      have hslice_bound (rest : {i : Fin m // i ≠ j} → Batch n r) :
          (∑ S ∈ secrets n k, ∑ D : Batch n r,
            batchNullMass n r D * (-log (Wloc S j (tree.trace (Function.update (splitEquiv.symm (rest, D0)) j D))))) ≤
          C_int r η * F n k b := by
        let z0 := splitEquiv.symm (rest, D0)
        obtain ⟨M, dec, hMdec⟩ := tree.slice_message z0 j (hd j)
        let ftrace : Batch n r → List Bool := fun D => tree.trace (Function.update z0 j D)
        let fvals : Finset (List Bool) := univ.image ftrace
        have hcard_vals : fvals.card ≤ 2 ^ b := by
          have hsub : fvals ⊆ univ.image dec := by
            intro tr htr; obtain ⟨D, _, rfl⟩ := mem_image.mp htr
            exact mem_image.mpr ⟨M D, mem_univ _, hMdec D⟩
          calc fvals.card ≤ (univ.image dec).card := card_le_card hsub
            _ ≤ (univ : Finset (Fin (2 ^ b))).card := card_image_le
            _ = 2 ^ b := by simp
        let eVals : ↥fvals ↪ Fin (2 ^ b) :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe fvals)).toEmbedding.trans
            ⟨Fin.castLE hcard_vals, Fin.castLE_injective _⟩
        let Mcanon : Batch n r → Fin (2 ^ b) :=
          fun D => eVals ⟨ftrace D, mem_image_of_mem ftrace (mem_univ D)⟩
        have hfiber (D : Batch n r) :
            univ.filter (fun D' => Mcanon D' = Mcanon D) =
              univ.filter (fun D' => tree.compatible j D' (ftrace D)) := by
          ext D'
          simp only [mem_filter, mem_univ, true_and, Mcanon, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
          have hsf := tree.slice_fiber (Function.update z0 j D) j D'
          rw [Function.update_idem] at hsf; exact hsf
        have hW_eq (S : Finset (Fin n)) (D : Batch n r) :
            Wloc S j (ftrace D) =
              messageMass (batchLpnMass S η) Mcanon (Mcanon D) /
                messageMass (batchNullMass n r) Mcanon (Mcanon D) := by
          dsimp [Wloc, Blackboard.localMass, messageMass]
          simp_rw [← sum_filter, hfiber D]
        have hS_eq (S : Finset (Fin n)) :
            (∑ D : Batch n r, batchNullMass n r D * (-log (Wloc S j (ftrace D)))) =
            finiteDivergence (messageMass (batchNullMass n r) Mcanon)
              (messageMass (batchLpnMass S η) Mcanon) := by
          simp_rw [hW_eq S]
          rw [← Finset.sum_fiberwise_of_maps_to (g := Mcanon) (fun _ _ => mem_univ _)]
          unfold finiteDivergence
          apply sum_congr rfl; intro a _
          have hconst : ∑ D ∈ univ.filter (fun D => Mcanon D = a),
              batchNullMass n r D * (-log (messageMass (batchLpnMass S η) Mcanon (Mcanon D) /
                messageMass (batchNullMass n r) Mcanon (Mcanon D))) =
            messageMass (batchNullMass n r) Mcanon a *
              (-log (messageMass (batchLpnMass S η) Mcanon a /
                messageMass (batchNullMass n r) Mcanon a)) := by
            unfold messageMass; rw [sum_mul]
            apply sum_congr rfl; intro D hD; rw [(mem_filter.mp hD).2]
          rw [hconst, ← log_inv, inv_div]
        dsimp only [ftrace, z0] at hS_eq
        simp_rw [hS_eq]
        calc
          _ ≤ ∑ S ∈ secrets n k,
                (((r : ℝ) * log (1 / (2 * η)) - (1 - (2 * η) ^ r)) / (1 - (2 * η) ^ r) ^ 2) *
                  ∑ a : Fin (2 ^ b), messageMass (batchNullMass n r) Mcanon a *
                    (messageMean (batchNullMass n r) (batchDensity S (1 - 2 * η)) Mcanon a - 1) ^ 2 :=
            sum_le_sum fun S _ => batchMessage_reverse_bound hr S hη Mcanon
          _ = (((r : ℝ) * log (1 / (2 * η)) - (1 - (2 * η) ^ r)) / (1 - (2 * η) ^ r) ^ 2) *
                ∑ S ∈ secrets n k, ∑ a : Fin (2 ^ b), messageMass (batchNullMass n r) Mcanon a *
                  (messageMean (batchNullMass n r) (batchDensity S (1 - 2 * η)) Mcanon a - 1) ^ 2 := by
            rw [← mul_sum]
          _ ≤ (((r : ℝ) * log (1 / (2 * η)) - (1 - (2 * η) ^ r)) / (1 - (2 * η) ^ r) ^ 2) *
                (((1 + (1 - 2 * η)) ^ r - 1) ^ 2 * F n k b) := by
            have hcoeff_nn : 0 ≤ ((r : ℝ) * log (1 / (2 * η)) - (1 - (2 * η) ^ r)) / (1 - (2 * η) ^ r) ^ 2 := by
              have hc := C_int_pos hr hη
              unfold C_int at hc
              have hsq : 0 < ((1 + (1 - 2 * η)) ^ r - 1) ^ 2 :=
                sq_pos_of_pos (sub_pos.mpr (one_lt_pow₀ (by linarith [hρ.1]) (by omega)))
              nlinarith
            exact mul_le_mul_of_nonneg_left (batch_energy_le ⟨hη.1.le, hη.2⟩ Mcanon) hcoeff_nn
          _ = C_int r η * F n k b := by unfold C_int; ring
      have hrest_tot : ∑ rest : {i : Fin m // i ≠ j} → Batch n r,
          ∏ i : {i : Fin m // i ≠ j}, batchNullMass n r (rest i) = 1 := by
        rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset]; simp [batchNullMass_total]
      have hrew :
          (∑ S ∈ secrets n k, ∑ z : Fin m → Batch n r,
            (∏ i : Fin m, batchNullMass n r (z i)) * (-log (Wloc S j (tree.trace z)))) =
          ∑ rest : {i : Fin m // i ≠ j} → Batch n r,
            (∏ i : {i : Fin m // i ≠ j}, batchNullMass n r (rest i)) *
              ∑ S ∈ secrets n k, ∑ D : Batch n r,
                batchNullMass n r D *
                  (-log (Wloc S j (tree.trace (Function.update (splitEquiv.symm (rest, D0)) j D)))) := by
        have hsplit_sum (f : (Fin m → Batch n r) → ℝ) :
            ∑ z : Fin m → Batch n r, f z =
              ∑ rest : {i : Fin m // i ≠ j} → Batch n r, ∑ D : Batch n r,
                f (Function.update (splitEquiv.symm (rest, D0)) j D) := by
          rw [show (∑ rest : {i : Fin m // i ≠ j} → Batch n r, ∑ D : Batch n r,
                f (Function.update (splitEquiv.symm (rest, D0)) j D)) =
              ∑ p : ({i : Fin m // i ≠ j} → Batch n r) × Batch n r,
                f (Function.update (splitEquiv.symm (p.1, D0)) j p.2) from
              (Fintype.sum_prod_type (fun p : ({i : Fin m // i ≠ j} → Batch n r) × Batch n r =>
                f (Function.update (splitEquiv.symm (p.1, D0)) j p.2))).symm]
          refine Fintype.sum_equiv splitEquiv _ _ (fun z => ?_)
          congr 1; funext i; by_cases hi : i = j
          · subst hi; simp [splitEquiv]
          · simp [splitEquiv, hi]
        have hprod_split (rest : {i : Fin m // i ≠ j} → Batch n r) (D : Batch n r) :
            ∏ i : Fin m, batchNullMass n r (Function.update (splitEquiv.symm (rest, D0)) j D i) =
              (∏ i : {i : Fin m // i ≠ j}, batchNullMass n r (rest i)) * batchNullMass n r D := by
          rw [← Finset.mul_prod_erase univ _ (mem_univ j), Function.update_self, mul_comm]
          congr 1
          refine Finset.prod_bij (fun i hi => ⟨i, Finset.ne_of_mem_erase hi⟩)
            (fun _ _ => mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun i _ => ⟨i.1, Finset.mem_erase.mpr ⟨i.2, mem_univ _⟩, rfl⟩)
            (fun i hi => by simp [splitEquiv, Finset.ne_of_mem_erase hi])
        calc
          _ = ∑ S ∈ secrets n k, ∑ rest : {i : Fin m // i ≠ j} → Batch n r, ∑ D : Batch n r,
                (∏ i : {i : Fin m // i ≠ j}, batchNullMass n r (rest i)) *
                  (batchNullMass n r D *
                    (-log (Wloc S j (tree.trace (Function.update (splitEquiv.symm (rest, D0)) j D))))) := by
              apply sum_congr rfl; intro S _; rw [hsplit_sum]
              apply sum_congr rfl; intro rest _; apply sum_congr rfl; intro D _
              rw [hprod_split, mul_assoc]
          _ = _ := by
              rw [sum_comm]; apply sum_congr rfl; intro rest _
              rw [mul_sum]; apply sum_congr rfl; intro S _; rw [mul_sum]
      rw [hrew]
      calc
        _ ≤ ∑ rest : {i : Fin m // i ≠ j} → Batch n r,
              (∏ i : {i : Fin m // i ≠ j}, batchNullMass n r (rest i)) * (C_int r η * F n k b) :=
          sum_le_sum fun rest _ => mul_le_mul_of_nonneg_left (hslice_bound rest)
            (prod_nonneg fun i _ => batchNullMass_nonneg n r _)
        _ = C_int r η * F n k b := by rw [← sum_mul, hrest_tot, one_mul]
    simp_rw [hdecomp]; rw [sum_comm]
    calc
      _ ≤ ∑ _j : Fin m, C_int r η * F n k b := sum_le_sum fun j _ => hparty j
      _ = C_int r η * (m : ℝ) * F n k b := by simp; ring
  -- Combine with uniform_decoding_reverse_lower over public randomness s : ρR
  let α := Σ s : ρR, ↥(trees s).leaves
  have hQ_tot (s : ρR) : ∑ tr : ↥(trees s).leaves, (trees s).traceMass (fun _ => batchNullMass n r) tr.1 = 1 := by
    rw [Finset.sum_coe_sort]; exact (trees s).traceMass_sum_leaves _ (fun _ => batchNullMass_total n r)
  have hP_tot (S : ↥(secrets n k)) (s : ρR) :
      ∑ tr : ↥(trees s).leaves, (trees s).traceMass (fun _ => batchLpnMass S.1 η) tr.1 = 1 := by
    rw [Finset.sum_coe_sort]; exact (trees s).traceMass_sum_leaves _ (fun _ => batchLpnMass_total S.1 η)
  let Q : ProbDist α :=
    ⟨fun z => pR.pmf z.1 * (trees z.1).traceMass (fun _ => batchNullMass n r) z.2.1,
     fun z => mul_nonneg (pR.nonneg z.1) (hnull_pos (trees z.1) z.2.2).le,
     by rw [Fintype.sum_sigma]; simp_rw [← mul_sum, hQ_tot, mul_one, pR.sum_one]⟩
  let P (S : ↥(secrets n k)) : ProbDist α :=
    ⟨fun z => pR.pmf z.1 * (trees z.1).traceMass (fun _ => batchLpnMass S η) z.2.1,
     fun z => mul_nonneg (pR.nonneg z.1) (hlpn_pos (trees z.1) S.1 z.2.2).le,
     by rw [Fintype.sum_sigma]; simp_rw [← mul_sum, hP_tot, mul_one, pR.sum_one]⟩
  have hac (S : ↥(secrets n k)) : AbsCont Q (P S) := by
    intro z hz
    change pR.pmf z.1 * (trees z.1).traceMass (fun _ => batchLpnMass S η) z.2.1 = 0 at hz
    have hpos := hlpn_pos (trees z.1) S.1 z.2.2
    have hr0 : pR.pmf z.1 = 0 := (mul_eq_zero.mp hz).resolve_right hpos.ne'
    change pR.pmf z.1 * (trees z.1).traceMass (fun _ => batchNullMass n r) z.2.1 = 0
    rw [hr0, zero_mul]
  let dec' : α → ↥(secrets n k) := fun z => decode z.1 z.2.1
  have hsucc' (S : ↥(secrets n k)) : (∑ z : α, if dec' z = S then (P S).pmf z else 0) ≥ (2 / 3 : ℝ) := by
    rw [Fintype.sum_sigma]
    have heq : (∑ s : ρR, ∑ tr : ↥(trees s).leaves, if decode s tr.1 = S then
        pR.pmf s * (trees s).traceMass (fun _ => batchLpnMass S η) tr.1 else 0) =
      ∑ s : ρR, ∑ tr ∈ (trees s).leaves, if decode s tr = S then
        pR.pmf s * (trees s).traceMass (fun _ => batchLpnMass S η) tr else 0 :=
      sum_congr rfl fun s _ =>
        Finset.sum_coe_sort (trees s).leaves (fun tr =>
          if decode s tr = S then pR.pmf s * (trees s).traceMass (fun _ => batchLpnMass S.1 η) tr else 0)
    rw [heq]; exact hsucc S
  have hcard : Fintype.card ↥(secrets n k) = n.choose k := by simp
  have hl := uniform_decoding_reverse_lower (hcard.symm ▸ hcount) P Q hac dec' hsucc'
  rw [hcard] at hl
  have hu : ∑ S : ↥(secrets n k), finiteDivergence Q.pmf (P S).pmf ≤ C_int r η * (m : ℝ) * F n k b := by
    have hrew (S : ↥(secrets n k)) :
        finiteDivergence Q.pmf (P S).pmf =
          ∑ s : ρR, pR.pmf s * ∑ tr ∈ (trees s).leaves,
            (trees s).traceMass (fun _ => batchNullMass n r) tr *
              log ((trees s).traceMass (fun _ => batchNullMass n r) tr /
                   (trees s).traceMass (fun _ => batchLpnMass S η) tr) := by
      unfold finiteDivergence; rw [Fintype.sum_sigma]
      apply sum_congr rfl; intro s _
      rw [← Finset.sum_coe_sort (trees s).leaves, mul_sum]
      apply sum_congr rfl; intro tr _
      by_cases hs : pR.pmf s = 0
      · simp [Q, P, hs]
      · simp only [Q, P]; rw [mul_div_mul_left _ _ hs, mul_assoc]
    simp_rw [hrew]; rw [sum_comm]
    calc
      _ = ∑ s : ρR, pR.pmf s * ∑ S ∈ secrets n k, ∑ tr ∈ (trees s).leaves,
            (trees s).traceMass (fun _ => batchNullMass n r) tr *
              log ((trees s).traceMass (fun _ => batchNullMass n r) tr /
                   (trees s).traceMass (fun _ => batchLpnMass S η) tr) := by
            apply sum_congr rfl; intro s _; rw [← mul_sum]; congr 1
            exact Finset.sum_coe_sort (secrets n k) (fun S => ∑ tr ∈ (trees s).leaves,
              (trees s).traceMass (fun _ => batchNullMass n r) tr *
                log ((trees s).traceMass (fun _ => batchNullMass n r) tr /
                     (trees s).traceMass (fun _ => batchLpnMass S η) tr))
      _ ≤ ∑ s : ρR, pR.pmf s * (C_int r η * (m : ℝ) * F n k b) :=
            sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (htree_ub (trees s) (hdepth s)) (pR.nonneg s)
      _ = C_int r η * (m : ℝ) * F n k b := by rw [← sum_mul, pR.sum_one, one_mul]
  have h := hl.trans hu
  have hk : k ≤ n := by by_contra! hlt; rw [Nat.choose_eq_zero_of_lt hlt] at hcount; omega
  have hF : 0 < F n k b := (by norm_num : (0 : ℝ) < 1).trans_le (one_le_F hk hb)
  have hC : 0 < C_int r η := C_int_pos hr hη
  rw [div_mul_div_comm, div_le_iff₀ (mul_pos hC hF)]
  convert h using 1 <;> ring

/-! ### Part 3: Corollary 3 (Persistence of `n^{Ω(k)}` hardness under logarithmic batches) -/

/-- Corollary 3: Fix `β ∈ (0, 1)`, `η ∈ (0, 1/2)`, and `ε ∈ (0, 1 - β)`. If `b(n) = n^{β + o(1)}`,
`1 ≤ k(n) = n^{o(1)}`, and `1 ≤ r(n) ≤ ((1 - β - ε) / (2 ln(1 + ρ))) * k(n) ln n`, then the
Theorem 5(1) interactive batch lower bound exceeds `n^{(ε - δ) k(n)}` for every `δ > 0` and all
sufficiently large `n`. -/
theorem batch_log_hardness (hBB : BonamiBecknerHyp) {β η ε : ℝ}
    (hβ0 : 0 < β) (hβ1 : β < 1) (hη : η ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hε0 : 0 < ε) (hε1 : ε < 1 - β)
    (b k r : ℕ → ℕ)
    (hvalid : ∀ᶠ n in atTop, 1 ≤ k n ∧ k n < n ∧ 1 ≤ b n ∧ 1 ≤ r n)
    (hb_exp : Tendsto (fun n => log (b n : ℝ) / log (n : ℝ)) atTop (nhds β))
    (hk_exp : Tendsto (fun n => log (k n : ℝ) / log (n : ℝ)) atTop (nhds 0))
    (hr_ub : ∀ᶠ n in atTop,
      (r n : ℝ) ≤ (1 - β - ε) / (2 * log (1 + (1 - 2 * η))) * ((k n : ℝ) * log (n : ℝ))) :
    ∀ δ > 0, ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((ε - δ) * (k n : ℝ)) ≤
        binaryDivergence (1 / (n.choose (k n) : ℝ)) (2 / 3) / C_int (r n) η *
          ((n.choose (k n) : ℝ) / F n (k n) (b n)) := by
  intro δ hδ
  have hvalid' : ∀ᶠ n in atTop, 1 ≤ k n ∧ k n < n ∧ 1 ≤ b n := by
    filter_upwards [hvalid] with n hn; exact ⟨hn.1, hn.2.1, hn.2.2.1⟩
  have henergy := poly_bandwidth_energy_exponent hBB hβ0 hβ1 b k hvalid' hb_exp hk_exp
  have hρ_pos : 0 < 1 - 2 * η := by linarith [hη.2]
  have hlog1p_pos : 0 < log (1 + (1 - 2 * η)) := Real.log_pos (by linarith)
  have hlog2η_pos : 0 < log (1 / (2 * η)) :=
    Real.log_pos ((one_lt_div (by linarith [hη.1])).2 (by linarith [hη.2]))
  have hklogn_inf : Tendsto (fun n : ℕ => (k n : ℝ) * log (n : ℝ)) atTop atTop := by
    have hln : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono' atTop ?_ hln
    filter_upwards [hvalid, eventually_ge_atTop 2] with n hn hn2
    have h1 : (1 : ℝ) ≤ k n := by exact_mod_cast hn.1
    have hlp : 0 < log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    nlinarith
  have hconst_o : Tendsto (fun n =>
      (log (0.0588 : ℝ) - log (log (1 / (2 * η)) / (1 - 2 * η) ^ 2) -
        log ((1 - β - ε) / (2 * log (1 + (1 - 2 * η))) * ((k n : ℝ) * log (n : ℝ)))) /
      ((k n : ℝ) * log (n : ℝ))) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ =>
        (log (0.0588 : ℝ) - log (log (1 / (2 * η)) / (1 - 2 * η) ^ 2) -
          log ((1 - β - ε) / (2 * log (1 + (1 - 2 * η)))) - log x) / x) atTop (nhds 0) := by
      have ha : Tendsto (fun x : ℝ =>
          (log (0.0588 : ℝ) - log (log (1 / (2 * η)) / (1 - 2 * η) ^ 2) -
            log ((1 - β - ε) / (2 * log (1 + (1 - 2 * η))))) / x) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hb' : Tendsto (fun x : ℝ => log x / x) atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      simpa [sub_div] using ha.sub hb'
    refine (h1.comp hklogn_inf).congr' ?_
    filter_upwards [hklogn_inf.eventually (eventually_gt_atTop (0 : ℝ))] with n hx
    dsimp only [Function.comp_apply]
    rw [Real.log_mul (div_pos (by linarith) (by positivity)).ne' hx.ne']
    ring
  have hN_ge2 : ∀ᶠ n : ℕ in atTop, 2 ≤ n.choose (k n) := by
    filter_upwards [hvalid, eventually_ge_atTop 2] with n hn hn2
    rcases n with _ | m
    · omega
    · rcases hk : k (m + 1) with _ | r
      · omega
      · rw [Nat.choose_succ_succ]
        have h1 : 1 ≤ m.choose r := Nat.choose_pos (by omega)
        have h2 : 1 ≤ m.choose r.succ := Nat.choose_pos (by omega)
        omega
  filter_upwards [hvalid, hN_ge2, hr_ub, eventually_ge_atTop 2,
    henergy.eventually (lt_mem_nhds (by linarith : 1 - β - δ / 2 < 1 - β)),
    hconst_o.eventually (lt_mem_nhds (by linarith : -δ / 2 < 0))]
    with n hn hN2 hrn hn2 hE hc
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < k n := by exact_mod_cast hn.1
  have hlogn_pos : 0 < log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
  have hklogn_pos : 0 < (k n : ℝ) * log (n : ℝ) := mul_pos hk_pos hlogn_pos
  have hN2R : (2 : ℝ) ≤ n.choose (k n) := by exact_mod_cast hN2
  have hF_pos : 0 < F n (k n) (b n) := (by norm_num : (0 : ℝ) < 1).trans_le (one_le_F hn.2.1.le hn.2.2.1)
  have hd_gt : (0.0588 : ℝ) < binaryDivergence (1 / (n.choose (k n) : ℝ)) (2 / 3) :=
    reverseGuessing_two_gt.trans_le (reverseGuessing_ge_two hN2R)
  have hC_pos : 0 < C_int (r n) η := C_int_pos hn.2.2.2 hη
  have hC_ub := C_int_le_upper hn.2.2.2 hη
  -- Take logs!
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hn_pos _) (by positivity),
    Real.log_rpow hn_pos,
    Real.log_mul (div_pos ((by norm_num : (0 : ℝ) < 0.0588).trans hd_gt) hC_pos).ne'
      (div_pos (by linarith) hF_pos).ne',
    Real.log_div ((by norm_num : (0 : ℝ) < 0.0588).trans hd_gt).ne' hC_pos.ne']
  have hlog_d : log (0.0588 : ℝ) ≤ log (binaryDivergence (1 / (n.choose (k n) : ℝ)) (2 / 3)) :=
    Real.log_le_log (by norm_num) hd_gt.le
  have hlog_C : log (C_int (r n) η) ≤
      log (log (1 / (2 * η)) / (1 - 2 * η) ^ 2) +
        log ((1 - β - ε) / (2 * log (1 + (1 - 2 * η))) * ((k n : ℝ) * log (n : ℝ))) +
        (1 - β - ε) * ((k n : ℝ) * log (n : ℝ)) := by
    have h1 := Real.log_le_log hC_pos hC_ub
    have hr_pos : (0 : ℝ) < r n := by exact_mod_cast (show 0 < r n by omega)
    have h1p_pos : 0 < 1 + (1 - 2 * η) := by linarith
    have hden_pos : 0 < (1 - 2 * η) ^ 2 := sq_pos_of_pos hρ_pos
    rw [Real.log_mul (mul_pos (div_pos hlog2η_pos hden_pos) hr_pos).ne' (pow_pos h1p_pos _).ne',
      Real.log_mul (div_pos hlog2η_pos hden_pos).ne' hr_pos.ne',
      Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h1
    have hlog_r : log (r n : ℝ) ≤
        log ((1 - β - ε) / (2 * log (1 + (1 - 2 * η))) * ((k n : ℝ) * log (n : ℝ))) :=
      Real.log_le_log (by exact_mod_cast (show 0 < r n by omega)) hrn
    have h2r : 2 * (r n : ℝ) * log (1 + (1 - 2 * η)) ≤ (1 - β - ε) * ((k n : ℝ) * log (n : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hrn (by positivity : 0 ≤ 2 * log (1 + (1 - 2 * η)))
      have halg : 2 * log (1 + (1 - 2 * η)) *
          ((1 - β - ε) / (2 * log (1 + (1 - 2 * η))) * ((k n : ℝ) * log (n : ℝ))) =
          (1 - β - ε) * ((k n : ℝ) * log (n : ℝ)) := by
        field_simp [hlog1p_pos.ne']
      linarith
    linarith
  have hE' : (1 - β - δ / 2) * ((k n : ℝ) * log (n : ℝ)) <
      log ((n.choose (k n) : ℝ) / F n (k n) (b n)) := (lt_div_iff₀ hklogn_pos).mp hE
  have hc' : (-δ / 2) * ((k n : ℝ) * log (n : ℝ)) <
      log (0.0588 : ℝ) - log (log (1 / (2 * η)) / (1 - 2 * η) ^ 2) -
        log ((1 - β - ε) / (2 * log (1 + (1 - 2 * η))) * ((k n : ℝ) * log (n : ℝ))) :=
    (lt_div_iff₀ hklogn_pos).mp hc
  nlinarith [hlog_d, hlog_C, hE', hc']

end

end InfoTheory.PaperProofs.SparseParityBlackboardThresholds
