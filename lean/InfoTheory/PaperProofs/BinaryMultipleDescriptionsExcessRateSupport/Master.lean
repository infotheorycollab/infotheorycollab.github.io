import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Energy
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Budget
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Transport
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Explicit

/-!
# Lemma 5 on the filtration cells, Lemma 6 for codes, Lemma 7 and Proposition 2

For a length-`n` code `C` and the multiscale filtration `Q` of the law of `M = (M₁, M₂)`:

* `cov_cell_le`: every cell of `W_j` has residual correlation at most `η_j` on each coordinate;
* `info_level`: `n ‖x_l‖² ≤ 2 I(M; W_l)` (nats), the input of Lemma 6(a);
* `transport_sum` (Lemma 7) and `master` (Proposition 2), in nats and with sums over coordinates.
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real Finset

/-! ### General cell facts -/

/-- With `η = 1` the cell inequality holds for every law (data processing). -/
lemma cellIneq_one (P : Bool × Bool → ℝ) (hP : IsLaw P) : CellIneq 1 P := by
  intro Q hQ0 hQ1 hac
  have hQ : IsLaw Q := ⟨hQ0, hQ1⟩
  have h1 : klN (mg1 Q) (mg1 P) ≤ klN Q P := by
    rw [mg1_eq, mg1_eq, mA_eq_push, mA_eq_push]; exact klN_push_le _ Q P hQ hP hac
  have h2 : klN (mg2 Q) (mg2 P) ≤ klN Q P := by
    rw [mg2_eq, mg2_eq, mB_eq_push, mB_eq_push]; exact klN_push_le _ Q P hQ hP hac
  linarith

/-- Covariance of a cell from the cell inequality. -/
lemma cov_of_cell {α β : Type} [Fintype α] [Fintype β] (R : α × β → ℝ) (hR : IsLaw R)
    (a : α → Bool) (b : β → Bool) (η : ℝ) (hη : 0 ≤ η)
    (hcell : CellIneq η (push (fun x => (a x.1, b x.2)) R)) :
    |∑ s, R s * (sg (a s.1) * sg (b s.2))
      - (∑ s, R s * sg (a s.1)) * (∑ s, R s * sg (b s.2))| ≤ η := by
  have hl := push_isLaw (fun x : α × β => (a x.1, b x.2)) R hR
  have h := residual_correlation_le η hη _ hl.1 hl.2 hcell
  have e1 : ∑ t, push (fun x : α × β => (a x.1, b x.2)) R t * (sg t.1 * sg t.2)
      = ∑ s, R s * (sg (a s.1) * sg (b s.2)) :=
    (sum_mul_comp (fun x : α × β => (a x.1, b x.2)) R (fun t => sg t.1 * sg t.2)).symm
  have e2 : ∑ t, push (fun x : α × β => (a x.1, b x.2)) R t * sg t.1 = ∑ s, R s * sg (a s.1) :=
    (sum_mul_comp (fun x : α × β => (a x.1, b x.2)) R (fun t => sg t.1)).symm
  have e3 : ∑ t, push (fun x : α × β => (a x.1, b x.2)) R t * sg t.2 = ∑ s, R s * sg (b s.2) :=
    (sum_mul_comp (fun x : α × β => (a x.1, b x.2)) R (fun t => sg t.2)).symm
  rw [e1, e2, e3] at h
  exact h

/-- The law of `(Y₀ᵢ, Aᵢ, Bᵢ)` in a cell, in the curried form used by `transport_cell`. -/
noncomputable def tri {S : Type} [Fintype S] (R : S → ℝ) (Y A B : S → Bool) : Bool → Bool → Bool → ℝ :=
  fun y a b => ∑ s, R s * (if Y s = y ∧ A s = a ∧ B s = b then 1 else 0)

lemma cellE_tri {S : Type} [Fintype S] (R : S → ℝ) (Y A B : S → Bool)
    (f : Bool → Bool → Bool → ℝ) :
    cellE (tri R Y A B) f = ∑ s, R s * f (Y s) (A s) (B s) := by
  have hs : ∀ s, R s * f (Y s) (A s) (B s)
      = ∑ y : Bool, ∑ a : Bool, ∑ b : Bool,
          R s * (if Y s = y ∧ A s = a ∧ B s = b then 1 else 0) * f y a b := by
    intro s
    simp only [Fintype.sum_bool]
    cases Y s <;> cases A s <;> cases B s <;> simp
  rw [sum_congr rfl fun s _ => hs s]
  unfold cellE tri
  simp only [Fintype.sum_bool, sum_mul, ← sum_add_distrib]
  all_goals exact sum_congr rfl fun s _ => by ring

/-! ### Cells of a filtration -/

section Cells

variable {S : Type} [Fintype S] {L N : ℕ} (Q : S × (Fin L → Fin (N + 1)) → ℝ)

lemma EQ_cells (j : ℕ) (φ : (Fin L → Fin (N + 1)) → ℝ) :
    EQ Q (fun x => φ (lev j x.2)) = ∑ v, wt Q j v * φ v := by
  have h := sum_by_cells Q j φ (fun _ => 1)
  simp only [mul_one] at h
  simp only [EQ]; rw [h]
  exact sum_congr rfl fun v _ => by unfold wt; ring

lemma EQ_fst_cells (hQ : ∀ x, 0 ≤ Q x) (j : ℕ) (G : S → ℝ) :
    EQ Q (fun x => G x.1) = ∑ v, wt Q j v * cmean Q j G v := by
  have h := sum_by_cells Q j (fun _ => 1) G
  simp only [one_mul] at h
  simp only [EQ]; rw [h]
  exact sum_congr rfl fun v _ => (wt_mul_cmean Q hQ j G v).symm

lemma sum_mass (P : S → ℝ) (hmarg : ∀ s, ∑ w, Q (s, w) = P s) (j : ℕ) (s : S) :
    ∑ v, mass Q j v s = P s := by
  unfold mass; rw [sum_comm]; simp [hmarg]

lemma sum_wt (P : S → ℝ) (hP : IsLaw P) (hmarg : ∀ s, ∑ w, Q (s, w) = P s) (j : ℕ) :
    ∑ v, wt Q j v = 1 := by
  unfold wt; rw [sum_comm]; simp_rw [sum_mass Q P hmarg]; exact hP.2

/-- Averaging a cellwise bound. -/
lemma sum_wt_le (hQ : ∀ x, 0 ≤ Q x) (j : ℕ) (f g : (Fin L → Fin (N + 1)) → ℝ)
    (h : ∀ v, 0 < wt Q j v → f v ≤ g v) : ∑ v, wt Q j v * f v ≤ ∑ v, wt Q j v * g v := by
  refine sum_le_sum fun v _ => ?_
  rcases eq_or_lt_of_le (wt_nonneg Q hQ j v) with h0 | h0
  · rw [← h0]; simp
  · exact mul_le_mul_of_nonneg_left (h v h0) h0.le

lemma EQ_proj_mul (hQ : ∀ x, 0 ≤ Q x) (j : ℕ) (F G : S → ℝ) :
    EQ Q (fun x => proj Q j F x * proj Q j G x) = ∑ v, wt Q j v * (cmean Q j F v * cmean Q j G v) :=
  EQ_cells Q j (fun v => cmean Q j F v * cmean Q j G v)

end Cells

/-! ### Codes -/

namespace MDCode

variable {n K1 K2 : ℕ} (C : MDCode n K1 K2)

/-- The sign vectors as functions of `M`. -/
noncomputable def ξv : Fin n → Fin K1 × Fin K2 → ℝ := fun i m => C.xi i m
def Av : Fin n → Fin K1 × Fin K2 → ℝ := fun i m => C.Asg i m
def Bv : Fin n → Fin K1 × Fin K2 → ℝ := fun i m => C.Bsg i m
def Yv : Fin n → Fin K1 × Fin K2 → ℝ := fun i m => C.Ysg i m

lemma klN_self_unif : klN (unifN n) (unifN n) = 0 := by
  unfold klN
  refine sum_eq_zero fun x _ => ?_
  rw [div_self (unifN_pos x).ne', Real.log_one, mul_zero]

lemma unif_mean (i : Fin n) : ∑ x, unifN n x * sg (x i) = 0 := by
  have h := level_one_le (unifN n) unifN_isLaw
  rw [klN_self_unif, mul_zero] at h
  have hi := single_le_sum (f := fun i : Fin n => (∑ x, unifN n x * sg (x i)) ^ 2)
    (fun i _ => sq_nonneg _) (mem_univ i)
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm (hi.trans h) (sq_nonneg _))

lemma mean_xi (i : Fin n) : ∑ m, C.PM m * C.xi i m = 0 := by
  have h := C.disint (fun x _ => sg (x i))
  unfold xi
  rw [← h]
  exact unif_mean i

variable {L : ℕ} (Q : (Fin K1 × Fin K2) × (Fin L → Fin (NP (Fin K1) (Fin K2) + 1)) → ℝ)
variable {η : ℕ → ℝ}

lemma cmean_xi_eq (j : ℕ) (v) (i : Fin n) :
    cmean Q j (C.ξv i) v = ∑ x, chan C.Tk (cl Q j v) x * sg (x i) := by
  unfold cmean ξv xi chan
  simp_rw [mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun m _ => by ring

/-- `Σ_i E[E[X_i | W_l]²] ≤ 2 I(M; W_l)` (nats). -/
theorem info_level (hQ : ∀ x, 0 ≤ Q x) (hmarg : ∀ s, ∑ w, Q (s, w) = C.PM s) (l : ℕ) :
    nsq Q l C.ξv ≤ 2 * (Hn C.PM - avg Q l Hn) := by
  have hPM := C.PM_isLaw
  have hcell : ∀ i, EQ Q (fun x => proj Q l (C.ξv i) x ^ 2)
      = ∑ v, wt Q l v * cmean Q l (C.ξv i) v ^ 2 := fun i =>
    EQ_cells Q l (fun v => cmean Q l (C.ξv i) v ^ 2)
  unfold nsq
  simp_rw [hcell]
  rw [sum_comm]
  simp_rw [← mul_sum]
  have hjg := jensen_gap (wt Q l) (cl Q l) C.PM (fun v => wt_nonneg Q hQ l v)
    (fun v s => div_nonneg (mass_nonneg Q hQ l v s) (wt_nonneg Q hQ l v))
    (fun s => by
      rw [← sum_mass Q C.PM hmarg l s]
      exact sum_congr rfl fun v _ => (wt_mul_cl Q hQ l v s).symm)
  have havg : avg Q l Hn = ∑ v, wt Q l v * Hn (cl Q l v) := rfl
  rw [havg, hjg, mul_sum]
  refine sum_le_sum fun v _ => ?_
  rcases eq_or_lt_of_le (wt_nonneg Q hQ l v) with h0 | h0
  · rw [← h0]; simp
  · have hcl := cl_isLaw Q hQ l v h0
    have hch : IsLaw (chan C.Tk (cl Q l v)) := by
      refine ⟨fun x => sum_nonneg fun m _ => mul_nonneg (hcl.1 m) (C.Tk_nonneg m x), ?_⟩
      unfold chan; rw [sum_comm]
      simp_rw [← mul_sum, fun m => (C.Tk_isLaw m).2, mul_one]; exact hcl.2
    have h1 := level_one_le (chan C.Tk (cl Q l v)) hch
    have h2 := klN_chan_le C.Tk C.Tk_nonneg (fun m => (C.Tk_isLaw m).2) (cl Q l v) C.PM hcl hPM
      (fun s hs => by
        have : mass Q l v s ≤ C.PM s := by
          rw [← sum_mass Q C.PM hmarg l s]
          exact single_le_sum (f := fun v => mass Q l v s)
            (fun v _ => mass_nonneg Q hQ l v s) (mem_univ v)
        have h0' : mass Q l v s = 0 := le_antisymm (by linarith) (mass_nonneg Q hQ l v s)
        unfold cl; rw [h0', zero_div])
    rw [C.chan_Tk] at h2
    simp_rw [cmean_xi_eq C Q l v]
    have h3 : ∑ i, (∑ x, chan C.Tk (cl Q l v) x * sg (x i)) ^ 2 ≤ 2 * klN (cl Q l v) C.PM :=
      h1.trans (by linarith)
    have := mul_le_mul_of_nonneg_left h3 h0.le
    linarith

lemma nsq_zero (hQ : ∀ x, 0 ≤ Q x) (hmarg : ∀ s, ∑ w, Q (s, w) = C.PM s) :
    nsq Q 0 C.ξv = 0 := by
  unfold nsq
  refine sum_eq_zero fun i _ => ?_
  have : ∀ x, proj Q 0 (C.ξv i) x ^ 2 = 0 := fun x => by
    rw [proj_zero Q C.PM C.PM_isLaw hmarg]
    unfold ξv; rw [C.mean_xi i]; ring
  unfold EQ; simp [this]

/-- **Lemma 6(a) for codes** (nats): `Σ_j η_j n‖Δx_j‖² ≤ 2 I(M₁;M₂)`. -/
theorem energy_a_code (hF : IsFilt L η C.PM Q) (hη : ∀ j < L, η (j + 1) ≤ η j)
    (hη0 : ∀ j ≤ L, 0 ≤ η j) :
    ∑ j ∈ range L, η (j + 1) * dsq Q j C.ξv ≤ 2 * MI C.PM := by
  apply energy_a Q hF.nonneg η hη hη0 C.ξv (fun l => Hn C.PM - avg Q l Hn)
    (fun l _ => C.info_level Q hF.nonneg hF.marg l) (C.nsq_zero Q hF.nonneg hF.marg)
    (by simp [avg_zero Q C.PM C.PM_isLaw hF.marg])
  have h := filt_telescope L η C.PM C.PM_isLaw Q hF
  have e : ∀ j, η (j + 1) * ((Hn C.PM - avg Q (j + 1) Hn) - (Hn C.PM - avg Q j Hn))
      = η (j + 1) * (avg Q j Hn - avg Q (j + 1) Hn) := fun j => by ring
  simp only [e]; exact h

/-- Residual correlation of every cell of `W_j`, `j ≤ L` (with `η_0 = 1`). -/
lemma cell_cov (hF : IsFilt L η C.PM Q) (hη : ∀ j, 0 ≤ η j) (hη0 : η 0 = 1) (j : ℕ) (hj : j ≤ L)
    (i : Fin n) (v) (hv : 0 < wt Q j v) :
    |cmean Q j (fun s => C.Av i s * C.Bv i s) v - cmean Q j (C.Av i) v * cmean Q j (C.Bv i) v|
      ≤ η j := by
  have hcl := cl_isLaw Q hF.nonneg j v hv
  have hcell : CellIneq (η j) (push (fun x => ((fun a => C.g1 a i) x.1, (fun b => C.g2 b i) x.2))
      (cl Q j v)) := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0; rw [hη0]; exact cellIneq_one _ (push_isLaw _ _ hcl)
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      exact filt_cell L η hη C.PM Q hF k (by omega) v hv (fun a => C.g1 a i) (fun b => C.g2 b i)
  exact cov_of_cell (cl Q j v) hcl (fun a => C.g1 a i) (fun b => C.g2 b i) (η j) (hη j) hcell

/-- `|C_j| ≤ n η_j`. -/
theorem covC_abs_le (hF : IsFilt L η C.PM Q) (hη : ∀ j, 0 ≤ η j) (hη0 : η 0 = 1) (j : ℕ)
    (hj : j ≤ L) : |covC Q j C.Av C.Bv| ≤ n * η j := by
  have hQ := hF.nonneg
  have hper : ∀ i, EQ Q (fun x => C.Av i x.1 * C.Bv i x.1)
      - EQ Q (fun x => proj Q j (C.Av i) x * proj Q j (C.Bv i) x)
      = ∑ v, wt Q j v * (cmean Q j (fun s => C.Av i s * C.Bv i s) v
          - cmean Q j (C.Av i) v * cmean Q j (C.Bv i) v) := by
    intro i
    rw [EQ_fst_cells Q hQ j (fun s => C.Av i s * C.Bv i s), EQ_proj_mul Q hQ, ← sum_sub_distrib]
    exact sum_congr rfl fun v _ => by ring
  unfold covC
  simp_rw [hper]
  calc |∑ i, ∑ v, wt Q j v * (cmean Q j (fun s => C.Av i s * C.Bv i s) v
          - cmean Q j (C.Av i) v * cmean Q j (C.Bv i) v)|
      ≤ ∑ i, ∑ v, |wt Q j v * (cmean Q j (fun s => C.Av i s * C.Bv i s) v
          - cmean Q j (C.Av i) v * cmean Q j (C.Bv i) v)| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin n, ∑ v, wt Q j v * η j := by
        refine sum_le_sum fun i _ => sum_le_sum fun v _ => ?_
        rw [abs_mul, abs_of_nonneg (wt_nonneg Q hQ j v)]
        rcases eq_or_lt_of_le (wt_nonneg Q hQ j v) with h0 | h0
        · rw [← h0]; simp
        · exact mul_le_mul_of_nonneg_left (C.cell_cov Q hF hη hη0 j hj i v h0) h0.le
    _ = n * η j := by
        rw [sum_congr rfl fun i _ => (sum_mul univ (wt Q j) (η j)).symm]
        simp only [sum_wt Q C.PM C.PM_isLaw hF.marg j, one_mul, sum_const, card_univ,
          Fintype.card_fin, nsmul_eq_mul]

/-- **Lemma 7 (transport)**, one coordinate (sums over the cells of `W_L`). -/
theorem transport_coord (hF : IsFilt L η C.PM Q) (hη : ∀ j, 0 ≤ η j) (hη0 : η 0 = 1)
    (i : Fin n) :
    sC - kC * EQ Q (fun x => proj Q L (halfSum C.Av C.Bv i) x * proj Q L (C.Yv i) x)
      + (1 / 2) * EQ Q (fun x => (|proj Q L (halfSum C.Av C.Bv i) x| - sC) ^ 2)
      + b0C * EQ Q (fun x => proj Q L (halfDiff C.Av C.Bv i) x ^ 2) - η L / 2
      ≤ ∑ m, C.PM m * (ind (C.g0 m.1 m.2 i) (C.g1 m.1 i) + ind (C.g0 m.1 m.2 i) (C.g2 m.2 i)) := by
  have hQ := hF.nonneg
  set φ : (Fin L → Fin (NP (Fin K1) (Fin K2) + 1)) → ℝ := fun v =>
    sC * 1 - kC * (cmean Q L (halfSum C.Av C.Bv i) v * cmean Q L (C.Yv i) v)
      + (1 / 2) * (|cmean Q L (halfSum C.Av C.Bv i) v| - sC) ^ 2
      + b0C * cmean Q L (halfDiff C.Av C.Bv i) v ^ 2 - (η L / 2) * 1 with hφ
  have hlhs : EQ Q (fun x => φ (lev L x.2)) = sC - kC * EQ Q (fun x => proj Q L (halfSum C.Av C.Bv i) x
        * proj Q L (C.Yv i) x)
      + (1 / 2) * EQ Q (fun x => (|proj Q L (halfSum C.Av C.Bv i) x| - sC) ^ 2)
      + b0C * EQ Q (fun x => proj Q L (halfDiff C.Av C.Bv i) x ^ 2) - η L / 2 := by
    simp only [hφ, EQ_add, EQ_sub, EQ_smul, EQ_one Q C.PM C.PM_isLaw hF.marg]
    simp only [proj]; ring
  rw [← hlhs, EQ_cells Q L φ]
  have hrhs : ∑ m, C.PM m * (ind (C.g0 m.1 m.2 i) (C.g1 m.1 i) + ind (C.g0 m.1 m.2 i) (C.g2 m.2 i))
      = ∑ v, wt Q L v * cmean Q L (fun m => ind (C.g0 m.1 m.2 i) (C.g1 m.1 i)
          + ind (C.g0 m.1 m.2 i) (C.g2 m.2 i)) v := by
    rw [← EQ_fst_cells Q hQ L]
    exact (EQ_fst Q C.PM hF.marg (fun m => ind (C.g0 m.1 m.2 i) (C.g1 m.1 i)
      + ind (C.g0 m.1 m.2 i) (C.g2 m.2 i))).symm
  rw [hrhs]
  apply sum_wt_le Q hQ L
  intro v hv
  have hcl := cl_isLaw Q hQ L v hv
  have h := transport_cell (tri (cl Q L v) (fun m => C.g0 m.1 m.2 i) (fun m => C.g1 m.1 i)
      (fun m => C.g2 m.2 i))
    (fun y a b => sum_nonneg fun s _ => mul_nonneg (hcl.1 s) (by split_ifs <;> norm_num))
    (by rw [cellE_tri]; simp only [mul_one]; exact hcl.2)
  simp only [cellE_tri] at h
  have hc : |∑ s, cl Q L v s * (sg (C.g1 s.1 i) * sg (C.g2 s.2 i))
      - (∑ s, cl Q L v s * sg (C.g1 s.1 i)) * (∑ s, cl Q L v s * sg (C.g2 s.2 i))| ≤ η L :=
    C.cell_cov Q hF hη hη0 L le_rfl i v hv
  have em : cmean Q L (halfSum C.Av C.Bv i) v
      = ((∑ s, cl Q L v s * sg (C.g1 s.1 i)) + (∑ s, cl Q L v s * sg (C.g2 s.2 i))) / 2 := by
    unfold cmean halfSum Av Bv Asg Bsg
    rw [← sum_add_distrib, sum_div]
    exact sum_congr rfl fun s _ => by ring
  have ez : cmean Q L (halfDiff C.Av C.Bv i) v
      = ((∑ s, cl Q L v s * sg (C.g1 s.1 i)) - (∑ s, cl Q L v s * sg (C.g2 s.2 i))) / 2 := by
    unfold cmean halfDiff Av Bv Asg Bsg
    rw [← sum_sub_distrib, sum_div]
    exact sum_congr rfl fun s _ => by ring
  have ey : cmean Q L (C.Yv i) v = ∑ s, cl Q L v s * sg (C.g0 s.1 s.2 i) := rfl
  have eϱ : cmean Q L (fun m => ind (C.g0 m.1 m.2 i) (C.g1 m.1 i)
      + ind (C.g0 m.1 m.2 i) (C.g2 m.2 i)) v
      = ∑ s, cl Q L v s * (ind (C.g0 s.1 s.2 i) (C.g1 s.1 i) + ind (C.g0 s.1 s.2 i) (C.g2 s.2 i)) :=
    rfl
  simp only [hφ]
  rw [em, ez, ey, eϱ]
  have hca := le_abs_self (∑ s, cl Q L v s * (sg (C.g1 s.1 i) * sg (C.g2 s.2 i))
      - (∑ s, cl Q L v s * sg (C.g1 s.1 i)) * (∑ s, cl Q L v s * sg (C.g2 s.2 i)))
  nlinarith [h, hc]

lemma abs_le_mul_sqrt (a b c : ℝ) (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2 * c) : |a| ≤ b * Real.sqrt c := by
  rw [← Real.sqrt_sq_eq_abs]
  calc Real.sqrt (a ^ 2) ≤ Real.sqrt (b ^ 2 * c) := Real.sqrt_le_sqrt h
    _ = b * Real.sqrt c := by rw [Real.sqrt_mul (sq_nonneg b), Real.sqrt_sq hb]

lemma kC_sq : kC ^ 2 = 1 / 2 := by
  rw [kC_eq, div_pow, sqrt2_sq]; norm_num

/-- `E_L` of Lemma 6, normalized by `n`. -/
noncomputable def Eterm (L : ℕ) (η : ℕ → ℝ) : ℝ :=
  (∑ j ∈ range L, (covC Q j C.Av C.Bv - covC Q (j + 1) C.Av C.Bv) / η (j + 1)) / n

/-- `Z = ‖z_L‖²`. -/
noncomputable def Zterm (L : ℕ) : ℝ := nsq Q L (halfDiff C.Av C.Bv) / n

/-- `M_eq = ‖|m_L| - s‖²`. -/
noncomputable def Meq (L : ℕ) : ℝ :=
  (∑ i, EQ Q (fun x => (|proj Q L (halfSum C.Av C.Bv i) x| - sC) ^ 2)) / n

lemma anti_le (L : ℕ) (η : ℕ → ℝ) (hanti : ∀ j < L, η (j + 1) ≤ η j) (j k : ℕ) (hjk : j ≤ k)
    (hk : k ≤ L) : η k ≤ η j := by
  induction k with
  | zero =>
    have : j = 0 := by omega
    subst this; exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hjk with h | h
    · rw [h]
    · exact (hanti k (by omega)).trans (ih (by omega) (by omega))

lemma sum_lin5 (n : ℕ) (a b c : Fin n → ℝ) (s k h b0 e : ℝ) :
    ∑ i, (s - k * a i + h * b i + b0 * c i - e)
      = n * s - k * ∑ i, a i + h * ∑ i, b i + b0 * ∑ i, c i - n * e := by
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]

lemma master_alg (n D d' A s k b0 η dY Err IPY PE ipj Meq Z W zz : ℝ) (hn : 0 < n) (hA : 0 ≤ A)
    (hR : D = 2 * d' + A * dY - Err / n)
    (hT : n * s - k * IPY + (1 / 2) * (n * Meq) + b0 * (n * Z) - n * (η / 2) ≤ n * dY)
    (hX : ipj = A * IPY + PE) (hipj : |k * ipj| ≤ n * W) (herr : |Err - k * PE| ≤ n * zz) :
    (2 * d' + A * s - D) + A / 2 * Meq + A * b0 * Z ≤ A * η / 2 + W + zz := by
  have h1 := mul_le_mul_of_nonneg_left hT hA
  have h2 : k * ipj ≤ n * W := (le_abs_self _).trans hipj
  have h3 : Err - k * PE ≤ n * zz := (abs_le.mp herr).2
  have hD : n * D = 2 * n * d' + A * (n * dY) - Err := by rw [hR]; field_simp
  have hX' : k * ipj = A * (k * IPY) + k * PE := by rw [hX]; ring
  have key : n * ((2 * d' + A * s - D) + A / 2 * Meq + A * b0 * Z) ≤ n * (A * η / 2 + W + zz) := by
    nlinarith
  exact le_of_mul_le_mul_left key hn

lemma sq_bound_alg (n MI Es Zs δ ip k : ℝ) (hn : 0 < n) (hδ : 0 < δ) (hk : k ^ 2 = 1 / 2)
    (h : ip ^ 2 ≤ (2 * MI) * (Es + Zs / δ)) :
    |k * ip| ≤ n * Real.sqrt (MI / n * (Es / n + Zs / n / δ)) := by
  apply abs_le_mul_sqrt _ _ _ hn.le
  have e : n ^ 2 * (MI / n * (Es / n + Zs / n / δ)) = MI * (Es + Zs / δ) := by
    field_simp
  rw [e, mul_pow, hk]; linarith

lemma halfSum_sq_le (i : Fin n) (m) : halfSum C.Av C.Bv i m ^ 2 ≤ 1 := by
  unfold halfSum Av Bv Asg Bsg
  cases C.g1 m.1 i <;> cases C.g2 m.2 i <;> norm_num [sg]

lemma halfDiff_abs_le (i : Fin n) (m) : |halfDiff C.Av C.Bv i m| ≤ 1 := by
  unfold halfDiff Av Bv Asg Bsg
  cases C.g1 m.1 i <;> cases C.g2 m.2 i <;> norm_num [sg]

/-- `‖(A+B)/2 - k m_L‖² ≤ 1`, coordinatewise. -/
lemma resid_le (hF : IsFilt L η C.PM Q) (i : Fin n) :
    EQ Q (fun x => (halfSum C.Av C.Bv i x.1 - kC * proj Q L (halfSum C.Av C.Bv i) x) ^ 2) ≤ 1 := by
  have hQ := hF.nonneg
  have htow := proj_tower Q hQ L (halfSum C.Av C.Bv i) (halfSum C.Av C.Bv i)
  have e : EQ Q (fun x => (halfSum C.Av C.Bv i x.1 - kC * proj Q L (halfSum C.Av C.Bv i) x) ^ 2)
      = EQ Q (fun x => halfSum C.Av C.Bv i x.1 ^ 2)
        - 2 * kC * EQ Q (fun x => proj Q L (halfSum C.Av C.Bv i) x * halfSum C.Av C.Bv i x.1)
        + kC ^ 2 * EQ Q (fun x => proj Q L (halfSum C.Av C.Bv i) x
            * proj Q L (halfSum C.Av C.Bv i) x) := by
    rw [← EQ_smul, ← EQ_smul, ← EQ_sub, ← EQ_add]
    exact EQ_congr Q fun x => by ring
  rw [e, htow]
  have h1 : EQ Q (fun x => halfSum C.Av C.Bv i x.1 ^ 2) ≤ 1 := by
    rw [← EQ_one Q C.PM C.PM_isLaw hF.marg]
    exact EQ_mono Q hQ fun x => C.halfSum_sq_le i x.1
  have h2 : 0 ≤ EQ Q (fun x => proj Q L (halfSum C.Av C.Bv i) x
      * proj Q L (halfSum C.Av C.Bv i) x) := EQ_nonneg Q hQ _ fun x => mul_self_nonneg _
  have hk := kC_sq
  have h3 : 0 ≤ (2 * kC - kC ^ 2) * EQ Q (fun x => proj Q L (halfSum C.Av C.Bv i) x
      * proj Q L (halfSum C.Av C.Bv i) x) :=
    mul_nonneg (by rw [hk]; linarith [kC_bounds.1]) h2
  linarith

lemma ipj_zero (hF : IsFilt L η C.PM Q) (F : Fin n → Fin K1 × Fin K2 → ℝ) :
    ipj Q 0 F C.ξv = 0 := by
  unfold ipj
  refine sum_eq_zero fun i _ => ?_
  have : ∀ x, proj Q 0 (F i) x * proj Q 0 (C.ξv i) x = 0 := fun x => by
    rw [proj_zero Q C.PM C.PM_isLaw hF.marg (C.ξv i)]
    unfold ξv; rw [C.mean_xi i, mul_zero]
  unfold EQ; simp [this]

/-- **Proposition 2 (master inequality)**, in nats, for the multiscale filtration. -/
theorem master (hF : IsFilt L η C.PM Q) (hn : 0 < n) (d' : ℝ) (hd0 : 0 < d') (hd1 : d' < 1 / 2)
    (hη0 : η 0 = 1) (hpos : ∀ j ≤ L, 0 < η j) (hanti : ∀ j < L, η (j + 1) ≤ η j)
    (hηnn : ∀ j, 0 ≤ η j) :
    (2 * d' + Ad d' * sC - (C.dist1 + C.dist2)) + Ad d' / 2 * C.Meq Q L
      + Ad d' * b0C * C.Zterm Q L
      ≤ Ad d' * η L / 2 + Real.sqrt (C.ωN * (C.Eterm Q L η + C.Zterm Q L / η L))
        + Real.sqrt (2 * C.zN d') := by
  have hQ := hF.nonneg
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hA : 0 < Ad d' := by unfold Ad; linarith
  have hδ := hpos L le_rfl
  -- transport (Lemma 7), summed over coordinates
  have hT0 := sum_le_sum fun i (_ : i ∈ univ) => C.transport_coord Q hF hηnn hη0 i
  have hT1 := (sum_lin5 n _ _ _ sC kC (1 / 2) b0C (η L / 2)).symm.trans_le hT0
  have hM : ∑ i, EQ Q (fun x => (|proj Q L (halfSum C.Av C.Bv i) x| - sC) ^ 2) = n * C.Meq Q L := by
    unfold Meq; rw [mul_div_cancel₀ _ hnR.ne']
  have hZ : ∑ i, EQ Q (fun x => proj Q L (halfDiff C.Av C.Bv i) x ^ 2) = n * C.Zterm Q L := by
    unfold Zterm nsq; rw [mul_div_cancel₀ _ hnR.ne']
  have hS : ∑ i, ∑ m, C.PM m * (ind (C.g0 m.1 m.2 i) (C.g1 m.1 i)
      + ind (C.g0 m.1 m.2 i) (C.g2 m.2 i)) = n * C.dY := by
    unfold dY; rw [mul_div_cancel₀ _ hnR.ne']
  rw [hM, hZ, hS] at hT1
  -- the decomposition ξ = A' Y + e under the tower property
  have hX : ipj Q L (halfSum C.Av C.Bv) C.ξv
      = Ad d' * ∑ i, EQ Q (fun x => proj Q L (halfSum C.Av C.Bv i) x * proj Q L (C.Yv i) x)
        + ∑ i, EQ Q (fun x => proj Q L (halfSum C.Av C.Bv i) x * C.err d' i x.1) := by
    unfold ipj
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← proj_tower Q hQ L _ (C.ξv i), ← proj_tower Q hQ L _ (C.Yv i), ← EQ_smul, ← EQ_add]
    refine EQ_congr Q fun x => ?_
    simp only [ξv, Yv, err, Ad]; ring
  -- energies (Lemma 6)
  have hEa := C.energy_a_code Q hF hanti (fun j hj => (hpos j hj).le)
  have hEb := energy_b Q hQ C.Av C.Bv η (η L) hδ
    (fun j hj => anti_le L η hanti (j + 1) L (by omega) le_rfl)
  have hEc := energy_c Q hQ (halfSum C.Av C.Bv) C.ξv η (fun j hj => hpos (j + 1) (by omega))
    (C.ipj_zero Q hF _)
  have hnn : 0 ≤ ∑ j ∈ range L, dsq Q j (halfSum C.Av C.Bv) / η (j + 1) :=
    sum_nonneg fun j hj => div_nonneg (dsq_nonneg Q hQ _ _)
      (hpos (j + 1) (by have := mem_range.mp hj; omega)).le
  have hprod := hEc.trans (mul_le_mul hEa hEb hnn
    (by have := MI_nonneg C.PM C.PM_isLaw; linarith))
  have hipj := sq_bound_alg n (MI C.PM) _ _ (η L) _ kC hnR hδ kC_sq hprod
  -- the error term (Lemma 3 and Cauchy–Schwarz)
  have hErr : ∑ i, ∑ m, C.PM m * (C.err d' i m * ((C.Asg i m + C.Bsg i m) / 2))
      - kC * ∑ i, EQ Q (fun x => proj Q L (halfSum C.Av C.Bv i) x * C.err d' i x.1)
      = ∑ i, EQ Q (fun x => C.err d' i x.1
          * (halfSum C.Av C.Bv i x.1 - kC * proj Q L (halfSum C.Av C.Bv i) x)) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← EQ_fst Q C.PM hF.marg (fun m => C.err d' i m * ((C.Asg i m + C.Bsg i m) / 2)),
      ← EQ_smul, ← EQ_sub]
    refine EQ_congr Q fun x => ?_
    simp only [halfSum, Av, Bv]; ring
  have hcs := cs_of_pointwise univ (fun i => EQ Q (fun x => C.err d' i x.1 ^ 2))
    (fun i => EQ Q (fun x => (halfSum C.Av C.Bv i x.1
      - kC * proj Q L (halfSum C.Av C.Bv i) x) ^ 2))
    (fun i => EQ Q (fun x => C.err d' i x.1
      * (halfSum C.Av C.Bv i x.1 - kC * proj Q L (halfSum C.Av C.Bv i) x)))
    (fun i _ => EQ_nonneg Q hQ _ fun x => sq_nonneg _)
    (fun i _ => EQ_nonneg Q hQ _ fun x => sq_nonneg _)
    (fun i _ => EQ_cs Q hQ _ _)
  have he2 : ∑ i, EQ Q (fun x => C.err d' i x.1 ^ 2) ≤ n * (2 * C.zN d') := by
    have h := C.err_sq_le d' hd0 (by linarith)
    rw [div_le_iff₀ hnR] at h
    have e : ∑ i, EQ Q (fun x => C.err d' i x.1 ^ 2) = ∑ i, ∑ m, C.PM m * C.err d' i m ^ 2 :=
      sum_congr rfl fun i _ => EQ_fst Q C.PM hF.marg (fun m => C.err d' i m ^ 2)
    rw [e]; linarith
  have hu : ∑ i, EQ Q (fun x => (halfSum C.Av C.Bv i x.1
      - kC * proj Q L (halfSum C.Av C.Bv i) x) ^ 2) ≤ n := by
    calc _ ≤ ∑ _i : Fin n, (1 : ℝ) := sum_le_sum fun i _ => C.resid_le Q hF i
      _ = n := by simp
  have hherr : |∑ i, ∑ m, C.PM m * (C.err d' i m * ((C.Asg i m + C.Bsg i m) / 2))
      - kC * ∑ i, EQ Q (fun x => proj Q L (halfSum C.Av C.Bv i) x * C.err d' i x.1)|
      ≤ n * Real.sqrt (2 * C.zN d') := by
    rw [hErr]
    apply abs_le_mul_sqrt _ _ _ hnR.le
    refine hcs.trans ?_
    have h0 : 0 ≤ ∑ i, EQ Q (fun x => C.err d' i x.1 ^ 2) :=
      sum_nonneg fun i _ => EQ_nonneg Q hQ _ fun x => sq_nonneg _
    calc _ ≤ (n * (2 * C.zN d')) * n := mul_le_mul he2 hu
          (sum_nonneg fun i _ => EQ_nonneg Q hQ _ fun x => sq_nonneg _) (h0.trans he2)
      _ = n ^ 2 * (2 * C.zN d') := by ring
  exact master_alg n (C.dist1 + C.dist2) d' (Ad d') sC kC b0C (η L) C.dY _ _ _ _ _ _ _ _ hnR
    hA.le (by have := C.replacement_identity hn d'; unfold Ad; linarith) hT1 hX hipj hherr

end MDCode

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
