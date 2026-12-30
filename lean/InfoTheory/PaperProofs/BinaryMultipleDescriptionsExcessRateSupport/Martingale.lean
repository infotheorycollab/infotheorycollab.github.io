import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Filtration

/-!
# Conditional means along the filtration (finite martingale calculus)

For a law `Q` of `(M, W)` on `S × 𝒲` and a function `G` of `M`, `proj Q j G` is the random
variable `E[G(M) | W_j]`.  The defining property `proj_prop` and the martingale identity
`proj_mart` (`E[E[F|W_j] E[G|W_k]] = E[E[F|W_j] E[G|W_j]]` for `j ≤ k`) give all the
orthogonality relations used in Lemma 6; `EQ_cs` is Cauchy–Schwarz.
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real

section Mart

variable {S : Type} [Fintype S] {L N : ℕ}

variable (Q : S × (Fin L → Fin (N + 1)) → ℝ)

/-- `E_Q[H]`. -/
def EQ (H : S × (Fin L → Fin (N + 1)) → ℝ) : ℝ := ∑ x, Q x * H x

/-- `E[G(M) | W_j = v]`. -/
noncomputable def cmean (j : ℕ) (G : S → ℝ) (v : Fin L → Fin (N + 1)) : ℝ :=
  ∑ s, cl Q j v s * G s

/-- The random variable `E[G(M) | W_j]`. -/
noncomputable def proj (j : ℕ) (G : S → ℝ) (x : S × (Fin L → Fin (N + 1))) : ℝ :=
  cmean Q j G (lev j x.2)

lemma sum_by_cells (j : ℕ) (φ : (Fin L → Fin (N + 1)) → ℝ) (ψ : S → ℝ) :
    ∑ x : S × (Fin L → Fin (N + 1)), Q x * (φ (lev j x.2) * ψ x.1)
      = ∑ v, φ v * ∑ s, mass Q j v s * ψ s := by
  symm
  calc ∑ v, φ v * ∑ s, mass Q j v s * ψ s
      = ∑ v, ∑ s, ∑ w, (if lev j w = v then φ v * (Q (s, w) * ψ s) else 0) := by
        unfold mass
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
        split_ifs <;> ring
    _ = ∑ s, ∑ w, ∑ v, (if lev j w = v then φ v * (Q (s, w) * ψ s) else 0) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_; rw [Finset.sum_comm]
    _ = ∑ s, ∑ w, φ (lev j w) * (Q (s, w) * ψ s) := by
        refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_ite_eq]; simp
    _ = ∑ x : S × (Fin L → Fin (N + 1)), Q x * (φ (lev j x.2) * ψ x.1) := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun w _ => by ring

lemma wt_mul_cmean (hQ : ∀ x, 0 ≤ Q x) (j : ℕ) (G : S → ℝ) (v : Fin L → Fin (N + 1)) :
    wt Q j v * cmean Q j G v = ∑ s, mass Q j v s * G s := by
  unfold cmean; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [← mul_assoc, wt_mul_cl Q hQ]

/-- Defining property of the conditional mean. -/
lemma proj_prop (hQ : ∀ x, 0 ≤ Q x) (j : ℕ) (H : (Fin L → Fin (N + 1)) → ℝ) (G : S → ℝ) :
    EQ Q (fun x => H (lev j x.2) * proj Q j G x) = EQ Q (fun x => H (lev j x.2) * G x.1) := by
  unfold EQ proj
  have h1 := sum_by_cells Q j (fun v => H v * cmean Q j G v) (fun _ => 1)
  have h2 := sum_by_cells Q j H G
  simp only [mul_one] at h1
  rw [h1, h2]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mul_assoc, ← wt_mul_cmean Q hQ]
  unfold wt; ring

/-- **Martingale identity.** For `j ≤ k`, `E[F_j G_k] = E[F_j G_j]`. -/
lemma proj_mart (hQ : ∀ x, 0 ≤ Q x) (j k : ℕ) (hjk : j ≤ k) (F G : S → ℝ) :
    EQ Q (fun x => proj Q j F x * proj Q k G x)
      = EQ Q (fun x => proj Q j F x * proj Q j G x) := by
  have e : ∀ x : S × (Fin L → Fin (N + 1)),
      proj Q j F x = cmean Q j F (lev j (lev k x.2)) := by
    intro x; simp [proj, lev_lev, min_eq_left hjk]
  have h1 := proj_prop Q hQ k (fun u => cmean Q j F (lev j u)) G
  have h2 := proj_prop Q hQ j (cmean Q j F) G
  calc EQ Q (fun x => proj Q j F x * proj Q k G x)
      = EQ Q (fun x => cmean Q j F (lev j (lev k x.2)) * proj Q k G x) := by
        congr 1; funext x; rw [e x]
    _ = EQ Q (fun x => cmean Q j F (lev j (lev k x.2)) * G x.1) := h1
    _ = EQ Q (fun x => cmean Q j F (lev j x.2) * G x.1) := by
        congr 1; funext x; rw [lev_lev, min_eq_left hjk]
    _ = EQ Q (fun x => cmean Q j F (lev j x.2) * proj Q j G x) := h2.symm
    _ = EQ Q (fun x => proj Q j F x * proj Q j G x) := rfl

/-- Tower form: `E[F_j G] = E[F_j G_j]`. -/
lemma proj_tower (hQ : ∀ x, 0 ≤ Q x) (j : ℕ) (F G : S → ℝ) :
    EQ Q (fun x => proj Q j F x * G x.1) = EQ Q (fun x => proj Q j F x * proj Q j G x) :=
  (proj_prop Q hQ j (cmean Q j F) G).symm

/-- **Cauchy–Schwarz** for `E_Q`. -/
lemma EQ_cs (hQ : ∀ x, 0 ≤ Q x) (U V : S × (Fin L → Fin (N + 1)) → ℝ) :
    (EQ Q (fun x => U x * V x)) ^ 2 ≤ EQ Q (fun x => U x ^ 2) * EQ Q (fun x => V x ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => Real.sqrt (Q x) * U x)
    (fun x => Real.sqrt (Q x) * V x)
  have hs : ∀ x, Real.sqrt (Q x) ^ 2 = Q x := fun x => Real.sq_sqrt (hQ x)
  have e1 : ∀ x, Real.sqrt (Q x) * U x * (Real.sqrt (Q x) * V x) = Q x * (U x * V x) := by
    intro x
    rw [show Real.sqrt (Q x) * U x * (Real.sqrt (Q x) * V x) = Real.sqrt (Q x) ^ 2 * (U x * V x)
      by ring, hs x]
  have e2 : ∀ x, (Real.sqrt (Q x) * U x) ^ 2 = Q x * U x ^ 2 := by
    intro x; rw [mul_pow, hs x]
  have e3 : ∀ x, (Real.sqrt (Q x) * V x) ^ 2 = Q x * V x ^ 2 := by
    intro x; rw [mul_pow, hs x]
  simp only [e1, e2, e3] at h
  exact h

lemma EQ_nonneg (hQ : ∀ x, 0 ≤ Q x) (H : S × (Fin L → Fin (N + 1)) → ℝ) (hH : ∀ x, 0 ≤ H x) :
    0 ≤ EQ Q H := Finset.sum_nonneg fun x _ => mul_nonneg (hQ x) (hH x)

lemma EQ_add (H K : S × (Fin L → Fin (N + 1)) → ℝ) :
    EQ Q (fun x => H x + K x) = EQ Q H + EQ Q K := by
  unfold EQ; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by ring

lemma EQ_sub (H K : S × (Fin L → Fin (N + 1)) → ℝ) :
    EQ Q (fun x => H x - K x) = EQ Q H - EQ Q K := by
  unfold EQ; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ => by ring

lemma EQ_smul (c : ℝ) (H : S × (Fin L → Fin (N + 1)) → ℝ) :
    EQ Q (fun x => c * H x) = c * EQ Q H := by
  unfold EQ; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring

lemma EQ_congr {H K : S × (Fin L → Fin (N + 1)) → ℝ} (h : ∀ x, H x = K x) : EQ Q H = EQ Q K := by
  unfold EQ; exact Finset.sum_congr rfl fun x _ => by rw [h x]

lemma EQ_mono (hQ : ∀ x, 0 ≤ Q x) {H K : S × (Fin L → Fin (N + 1)) → ℝ} (h : ∀ x, H x ≤ K x) :
    EQ Q H ≤ EQ Q K :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hQ x)

/-- Expectations of functions of `M` only. -/
lemma EQ_fst (P : S → ℝ) (hmarg : ∀ s, ∑ w, Q (s, w) = P s) (G : S → ℝ) :
    EQ Q (fun x => G x.1) = ∑ s, P s * G s := by
  unfold EQ; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← hmarg s, Finset.sum_mul]

lemma EQ_one (P : S → ℝ) (hP : IsLaw P) (hmarg : ∀ s, ∑ w, Q (s, w) = P s) :
    EQ Q (fun _ => 1) = 1 := by
  have := EQ_fst Q P hmarg (fun _ => 1); simp only [mul_one] at this; rw [this, hP.2]

lemma cmean_add (j : ℕ) (F G : S → ℝ) (v) :
    cmean Q j (fun s => F s + G s) v = cmean Q j F v + cmean Q j G v := by
  unfold cmean; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => by ring

lemma cmean_smul (j : ℕ) (c : ℝ) (F : S → ℝ) (v) :
    cmean Q j (fun s => c * F s) v = c * cmean Q j F v := by
  unfold cmean; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring

/-- At level `0` the conditional mean is the plain mean. -/
lemma proj_zero (P : S → ℝ) (hP : IsLaw P) (hmarg : ∀ s, ∑ w, Q (s, w) = P s) (G : S → ℝ) (x) :
    proj Q 0 G x = ∑ s, P s * G s := by
  unfold proj cmean
  rw [lev_zero]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold cl; rw [wt_zero Q P hP hmarg, mass_zero Q P hmarg]; simp

/-- Conditional means of bounded functions are bounded. -/
lemma cmean_abs_le (hQ : ∀ x, 0 ≤ Q x) (j : ℕ) (G : S → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hG : ∀ s, |G s| ≤ B) (v) :
    |cmean Q j G v| ≤ B := by
  rcases eq_or_lt_of_le (wt_nonneg Q hQ j v) with h | h
  · have : cmean Q j G v = 0 := by
      unfold cmean cl; simp [← h]
    rw [this, abs_zero]; exact hB
  · have hl := cl_isLaw Q hQ j v h
    unfold cmean
    calc |∑ s, cl Q j v s * G s| ≤ ∑ s, |cl Q j v s * G s| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s, cl Q j v s * B := Finset.sum_le_sum fun s _ => by
          rw [abs_mul, abs_of_nonneg (hl.1 s)]
          exact mul_le_mul_of_nonneg_left (hG s) (hl.1 s)
      _ = B := by rw [← Finset.sum_mul, hl.2, one_mul]

end Mart

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
