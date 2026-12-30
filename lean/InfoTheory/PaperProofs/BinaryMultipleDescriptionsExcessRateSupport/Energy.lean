import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Martingale

/-!
# Lemma 6 (energies of the posterior means)

Vector conditional means along the filtration, with all inner products written as sums over the
coordinates `i` (the paper's `⟨U, V⟩` is this sum divided by `n`).

* `abel_le`, `corr_sum_le`, `cs_of_pointwise`: the scalar steps (Abel summation, summation by
  parts against the covariance bounds, weighted Cauchy–Schwarz).
* `energy_a`, `energy_b`, `energy_c`: Lemma 6 (a), (b), (c) for an abstract filtration, from the
  information bound of each level and the covariance bounds of each cell.
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real Finset

/-! ### Scalar lemmas -/

/-- Abel summation: an increasing-energy sequence dominated by an information sequence. -/
lemma abel_le (L : ℕ) (η D J : ℕ → ℝ) (hη : ∀ j < L, η (j + 1) ≤ η j)
    (hη0 : ∀ j ≤ L, 0 ≤ η j) (hDJ : ∀ j ≤ L, D j ≤ J j) (h0 : D 0 = J 0) :
    ∑ j ∈ range L, η (j + 1) * (D (j + 1) - D j)
      ≤ ∑ j ∈ range L, η (j + 1) * (J (j + 1) - J j) := by
  have key : ∀ m ≤ L, η m * (J m - D m) ≤ ∑ j ∈ range m, η (j + 1) * (J (j + 1) - J j)
      - ∑ j ∈ range m, η (j + 1) * (D (j + 1) - D j) := by
    intro m
    induction m with
    | zero => intro _; simp [h0]
    | succ m ih =>
      intro hm
      rw [sum_range_succ, sum_range_succ]
      have h1 := ih (by omega)
      have h2 : 0 ≤ (η m - η (m + 1)) * (J m - D m) :=
        mul_nonneg (by linarith [hη m (by omega)]) (by linarith [hDJ m (by omega)])
      have e1 : η (m + 1) * (J (m + 1) - J m) - η (m + 1) * (D (m + 1) - D m)
          = η (m + 1) * (J (m + 1) - D (m + 1)) - η (m + 1) * (J m - D m) := by ring
      have e2 : (η m - η (m + 1)) * (J m - D m) = η m * (J m - D m) - η (m + 1) * (J m - D m) := by
        ring
      linarith
  have h := key L le_rfl
  have : 0 ≤ η L * (J L - D L) := mul_nonneg (hη0 L le_rfl) (by linarith [hDJ L le_rfl])
  linarith

/-- Summation by parts against the covariance bounds: `E_L ≤ c T_L`. -/
lemma corr_sum_le (L : ℕ) (η C : ℕ → ℝ) (c : ℝ) (hη0 : η 0 = 1) (hpos : ∀ j ≤ L, 0 < η j)
    (hanti : ∀ j < L, η (j + 1) ≤ η j) (hC : ∀ j ≤ L, C j ≤ c * η j) (hCL : -C L ≤ c * η L) :
    ∑ j ∈ range L, (C j - C (j + 1)) / η (j + 1)
      ≤ c * (2 + ∑ j ∈ range L, (η j / η (j + 1) - 1)) := by
  have key : ∀ m ≤ L, ∑ j ∈ range m, (C j - C (j + 1)) / η (j + 1)
      ≤ c * ∑ j ∈ range m, (η j / η (j + 1) - 1) + c - C m / η m := by
    intro m
    induction m with
    | zero =>
      intro _
      have := hC 0 (Nat.zero_le _)
      rw [hη0] at this ⊢
      simp only [sum_range_zero, mul_zero, div_one]
      linarith
    | succ m ih =>
      intro hm
      rw [sum_range_succ, sum_range_succ, mul_add]
      have h1 := ih (by omega)
      have hp := hpos m (by omega)
      have hp1 := hpos (m + 1) hm
      have hCm := hC m (by omega)
      have hle := hanti m (by omega)
      have hst : C m / η (m + 1) - C m / η m ≤ c * (η m / η (m + 1) - 1) := by
        have e : c * (η m / η (m + 1) - 1) = c * η m * (1 / η (m + 1) - 1 / η m) := by
          field_simp
        have e' : C m / η (m + 1) - C m / η m = C m * (1 / η (m + 1) - 1 / η m) := by ring
        rw [e, e']
        apply mul_le_mul_of_nonneg_right hCm
        rw [sub_nonneg]; exact one_div_le_one_div_of_le hp1 hle
      have e3 : (C m - C (m + 1)) / η (m + 1) = C m / η (m + 1) - C (m + 1) / η (m + 1) := by ring
      linarith
  have h := key L le_rfl
  have hL : -C L / η L ≤ c := by
    rw [div_le_iff₀ (hpos L le_rfl)]; exact hCL
  rw [neg_div] at hL
  linarith

/-- Cauchy–Schwarz from termwise bounds `c_t² ≤ a_t b_t`. -/
lemma cs_of_pointwise {ι : Type*} (s : Finset ι) (a b c : ι → ℝ) (ha : ∀ t ∈ s, 0 ≤ a t)
    (hb : ∀ t ∈ s, 0 ≤ b t) (hc : ∀ t ∈ s, c t ^ 2 ≤ a t * b t) :
    (∑ t ∈ s, c t) ^ 2 ≤ (∑ t ∈ s, a t) * (∑ t ∈ s, b t) := by
  have h1 : |∑ t ∈ s, c t| ≤ ∑ t ∈ s, Real.sqrt (a t) * Real.sqrt (b t) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t ht => ?_)
    rw [← Real.sqrt_mul (ha t ht)]
    exact Real.abs_le_sqrt (hc t ht)
  have h2 := sum_mul_sq_le_sq_mul_sq s (fun t => Real.sqrt (a t)) (fun t => Real.sqrt (b t))
  have e1 : ∑ t ∈ s, Real.sqrt (a t) ^ 2 = ∑ t ∈ s, a t :=
    sum_congr rfl fun t ht => Real.sq_sqrt (ha t ht)
  have e2 : ∑ t ∈ s, Real.sqrt (b t) ^ 2 = ∑ t ∈ s, b t :=
    sum_congr rfl fun t ht => Real.sq_sqrt (hb t ht)
  rw [e1, e2] at h2
  calc (∑ t ∈ s, c t) ^ 2 = |∑ t ∈ s, c t| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ t ∈ s, Real.sqrt (a t) * Real.sqrt (b t)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ _ := h2

/-- Weighted Cauchy–Schwarz with reciprocal weights. -/
lemma weighted_cs {ι : Type*} (s : Finset ι) (η a b c : ι → ℝ) (hη : ∀ t ∈ s, 0 < η t)
    (ha : ∀ t ∈ s, 0 ≤ a t) (hb : ∀ t ∈ s, 0 ≤ b t) (hc : ∀ t ∈ s, c t ^ 2 ≤ a t * b t) :
    (∑ t ∈ s, c t) ^ 2 ≤ (∑ t ∈ s, η t * a t) * (∑ t ∈ s, b t / η t) := by
  apply cs_of_pointwise s _ _ c (fun t ht => mul_nonneg (hη t ht).le (ha t ht))
    (fun t ht => div_nonneg (hb t ht) (hη t ht).le)
  intro t ht
  have : η t * a t * (b t / η t) = a t * b t := by field_simp [(hη t ht).ne']
  rw [this]; exact hc t ht

/-! ### Vector conditional means -/

section Vec

variable {S : Type} [Fintype S] {L N n : ℕ}

variable (Q : S × (Fin L → Fin (N + 1)) → ℝ)

/-- `Σ_i E[(E[G_i | W_j])²]` (`n` times the paper's `‖·‖²`). -/
noncomputable def nsq (j : ℕ) (G : Fin n → S → ℝ) : ℝ :=
  ∑ i, EQ Q (fun x => proj Q j (G i) x ^ 2)

/-- `Σ_i E[E[F_i | W_j] E[G_i | W_j]]`. -/
noncomputable def ipj (j : ℕ) (F G : Fin n → S → ℝ) : ℝ :=
  ∑ i, EQ Q (fun x => proj Q j (F i) x * proj Q j (G i) x)

/-- Energy of the `(j+1)`-st increment. -/
noncomputable def dsq (j : ℕ) (G : Fin n → S → ℝ) : ℝ :=
  ∑ i, EQ Q (fun x => (proj Q (j + 1) (G i) x - proj Q j (G i) x) ^ 2)

/-- Cross term of the `(j+1)`-st increments. -/
noncomputable def dip (j : ℕ) (F G : Fin n → S → ℝ) : ℝ :=
  ∑ i, EQ Q (fun x => (proj Q (j + 1) (F i) x - proj Q j (F i) x)
    * (proj Q (j + 1) (G i) x - proj Q j (G i) x))

variable (hQ : ∀ x, 0 ≤ Q x)
include hQ

lemma dip_eq (j : ℕ) (F G : Fin n → S → ℝ) :
    dip Q j F G = ipj Q (j + 1) F G - ipj Q j F G := by
  unfold dip ipj
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h1 := proj_mart Q hQ j (j + 1) (Nat.le_succ j) (F i) (G i)
  have h2 := proj_mart Q hQ j (j + 1) (Nat.le_succ j) (G i) (F i)
  have e : ∀ x, (proj Q (j + 1) (F i) x - proj Q j (F i) x)
      * (proj Q (j + 1) (G i) x - proj Q j (G i) x)
      = proj Q (j + 1) (F i) x * proj Q (j + 1) (G i) x
        - proj Q j (F i) x * proj Q (j + 1) (G i) x
        - proj Q j (G i) x * proj Q (j + 1) (F i) x
        + proj Q j (F i) x * proj Q j (G i) x := fun x => by ring
  rw [EQ_congr Q e, EQ_add, EQ_sub, EQ_sub, h1, h2]
  have e2 : EQ Q (fun x => proj Q j (G i) x * proj Q j (F i) x)
      = EQ Q (fun x => proj Q j (F i) x * proj Q j (G i) x) := EQ_congr Q fun x => by ring
  rw [e2]; ring

lemma dsq_eq (j : ℕ) (G : Fin n → S → ℝ) : dsq Q j G = nsq Q (j + 1) G - nsq Q j G := by
  have h := dip_eq Q hQ j G G
  have e1 : dip Q j G G = dsq Q j G := by
    unfold dip dsq; exact sum_congr rfl fun i _ => EQ_congr Q fun x => by ring
  have e2 : ∀ k, ipj Q k G G = nsq Q k G := fun k => by
    unfold ipj nsq; exact sum_congr rfl fun i _ => EQ_congr Q fun x => by ring
  rw [← e1, h, e2, e2]

lemma dsq_nonneg (j : ℕ) (G : Fin n → S → ℝ) : 0 ≤ dsq Q j G :=
  sum_nonneg fun i _ => EQ_nonneg Q hQ _ fun x => sq_nonneg _

lemma dip_sq_le (j : ℕ) (F G : Fin n → S → ℝ) : dip Q j F G ^ 2 ≤ dsq Q j F * dsq Q j G := by
  unfold dip dsq
  apply cs_of_pointwise univ _ _ _ (fun i _ => EQ_nonneg Q hQ _ fun x => sq_nonneg _)
    (fun i _ => EQ_nonneg Q hQ _ fun x => sq_nonneg _)
  intro i _
  exact EQ_cs Q hQ _ _

omit hQ in
lemma proj_lin (j : ℕ) (a b : ℝ) (F G : S → ℝ) (x) :
    proj Q j (fun s => a * F s + b * G s) x = a * proj Q j F x + b * proj Q j G x := by
  unfold proj cmean
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun s _ => by ring

/-- **Lemma 6(a)** (abstract form): if each level carries `nsq_l ≤ 2 I_l` with `I_0 = 0`
and `Σ_j η_j (I_j - I_{j-1}) ≤ B`, then `Σ_j η_j ‖Δx_j‖² ≤ 2B`. -/
theorem energy_a (η : ℕ → ℝ) (hη : ∀ j < L, η (j + 1) ≤ η j) (hη0 : ∀ j ≤ L, 0 ≤ η j)
    (ξ : Fin n → S → ℝ) (I : ℕ → ℝ) (hI : ∀ l ≤ L, nsq Q l ξ ≤ 2 * I l)
    (h0 : nsq Q 0 ξ = 0) (hI0 : I 0 = 0) (B : ℝ)
    (hB : ∑ j ∈ range L, η (j + 1) * (I (j + 1) - I j) ≤ B) :
    ∑ j ∈ range L, η (j + 1) * dsq Q j ξ ≤ 2 * B := by
  have h := abel_le L η (fun l => nsq Q l ξ) (fun l => 2 * I l) hη hη0 hI (by simp [h0, hI0])
  have e : ∀ j, η (j + 1) * dsq Q j ξ = η (j + 1) * (nsq Q (j + 1) ξ - nsq Q j ξ) := fun j => by
    rw [dsq_eq Q hQ]
  rw [sum_congr rfl fun j _ => e j]
  have e2 : ∑ j ∈ range L, η (j + 1) * (2 * I (j + 1) - 2 * I j)
      = 2 * ∑ j ∈ range L, η (j + 1) * (I (j + 1) - I j) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  linarith

/-- `C_j = Σ_i (E[A_i B_i] - E[a_{j,i} b_{j,i}])`. -/
noncomputable def covC (j : ℕ) (A B : Fin n → S → ℝ) : ℝ :=
  ∑ i, (EQ Q (fun x => A i x.1 * B i x.1) - EQ Q (fun x => proj Q j (A i) x * proj Q j (B i) x))

/-- `m = (A+B)/2`, `z = (A-B)/2`. -/
noncomputable def halfSum (A B : Fin n → S → ℝ) : Fin n → S → ℝ := fun i s => (A i s + B i s) / 2
noncomputable def halfDiff (A B : Fin n → S → ℝ) : Fin n → S → ℝ := fun i s => (A i s - B i s) / 2

omit hQ in
lemma nsq_m_sub_z (j : ℕ) (A B : Fin n → S → ℝ) :
    nsq Q j (halfSum A B) - nsq Q j (halfDiff A B)
      = ∑ i, EQ Q (fun x => A i x.1 * B i x.1) - covC Q j A B := by
  unfold nsq covC
  simp only [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sub_sub_cancel, ← EQ_sub]
  refine EQ_congr Q fun x => ?_
  have e1 : proj Q j (halfSum A B i) x = (1 / 2) * proj Q j (A i) x + (1 / 2) * proj Q j (B i) x := by
    rw [← proj_lin]; unfold halfSum; congr 1; funext s; ring
  have e2 : proj Q j (halfDiff A B i) x
      = (1 / 2) * proj Q j (A i) x + (-1 / 2) * proj Q j (B i) x := by
    rw [← proj_lin]; unfold halfDiff; congr 1; funext s; ring
  rw [e1, e2]; ring

lemma dsq_m_eq (A B : Fin n → S → ℝ) (j : ℕ) :
    dsq Q j (halfSum A B) = (covC Q j A B - covC Q (j + 1) A B) + dsq Q j (halfDiff A B) := by
  have h1 := dsq_eq Q hQ j (halfSum A B)
  have h2 := dsq_eq Q hQ j (halfDiff A B)
  have h3 := nsq_m_sub_z Q j A B
  have h4 := nsq_m_sub_z Q (j + 1) A B
  linarith

lemma sum_dsq_le (G : Fin n → S → ℝ) (η : ℕ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hηδ : ∀ j < L, δ ≤ η (j + 1)) :
    ∑ j ∈ range L, dsq Q j G / η (j + 1) ≤ nsq Q L G / δ := by
  have hz : ∀ j ∈ range L, dsq Q j G / η (j + 1) ≤ dsq Q j G / δ := fun j hj =>
    div_le_div_of_nonneg_left (dsq_nonneg Q hQ j G) hδ (hηδ j (mem_range.mp hj))
  have htel : ∑ j ∈ range L, dsq Q j G = nsq Q L G - nsq Q 0 G := by
    rw [sum_congr rfl fun j _ => dsq_eq Q hQ j G]
    exact sum_range_sub (fun j => nsq Q j G) L
  have h0 : 0 ≤ nsq Q 0 G := by
    unfold nsq; exact sum_nonneg fun i _ => EQ_nonneg Q hQ _ fun x => sq_nonneg _
  have h1 := sum_le_sum hz
  rw [← sum_div, htel] at h1
  have h2 : (nsq Q L G - nsq Q 0 G) / δ ≤ nsq Q L G / δ :=
    div_le_div_of_nonneg_right (by linarith) hδ.le
  linarith

/-- **Lemma 6(b)** (abstract form). -/
theorem energy_b (A B : Fin n → S → ℝ) (η : ℕ → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hηδ : ∀ j < L, δ ≤ η (j + 1)) :
    ∑ j ∈ range L, dsq Q j (halfSum A B) / η (j + 1)
      ≤ ∑ j ∈ range L, (covC Q j A B - covC Q (j + 1) A B) / η (j + 1)
        + nsq Q L (halfDiff A B) / δ := by
  have e : ∑ j ∈ range L, dsq Q j (halfSum A B) / η (j + 1)
      = ∑ j ∈ range L, (covC Q j A B - covC Q (j + 1) A B) / η (j + 1)
        + ∑ j ∈ range L, dsq Q j (halfDiff A B) / η (j + 1) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [dsq_m_eq Q hQ A B j, add_div]
  rw [e]
  have := sum_dsq_le Q hQ (halfDiff A B) η δ hδ hηδ
  linarith

/-- **Lemma 6(c)** (abstract form): with `x_0 = 0`, the final cross term is controlled by the
weighted energies. -/
theorem energy_c (F ξ : Fin n → S → ℝ) (η : ℕ → ℝ) (hηpos : ∀ j < L, 0 < η (j + 1))
    (h0 : ipj Q 0 F ξ = 0) :
    ipj Q L F ξ ^ 2 ≤ (∑ j ∈ range L, η (j + 1) * dsq Q j ξ)
      * (∑ j ∈ range L, dsq Q j F / η (j + 1)) := by
  have htel : ipj Q L F ξ = ∑ j ∈ range L, dip Q j ξ F := by
    have : ∀ j, dip Q j ξ F = ipj Q (j + 1) F ξ - ipj Q j F ξ := fun j => by
      rw [dip_eq Q hQ]
      have e : ∀ k, ipj Q k ξ F = ipj Q k F ξ := fun k => by
        unfold ipj; exact sum_congr rfl fun i _ => EQ_congr Q fun x => by ring
      rw [e, e]
    simp_rw [this]
    rw [sum_range_sub (fun j => ipj Q j F ξ) L, h0, sub_zero]
  rw [htel]
  apply weighted_cs (range L) (fun j => η (j + 1)) (fun j => dsq Q j ξ) (fun j => dsq Q j F)
  · exact fun j hj => hηpos j (mem_range.mp hj)
  · exact fun j _ => dsq_nonneg Q hQ _ _
  · exact fun j _ => dsq_nonneg Q hQ _ _
  · exact fun j _ => dip_sq_le Q hQ j ξ F

end Vec

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
