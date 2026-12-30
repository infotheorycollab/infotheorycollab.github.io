import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Theorem1
import InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRateSupport.Theorem2Cell

/-!
# Theorem 2, upper bound: the bound for a single code

Steps 1–4 of the proof of the upper bound in Theorem 2 for one length-`n` code, with
`δ = √σ'` and the geometric thresholds `η_j = δ^{j/L}`.

* `covC_level`: Step 2 averaged over the cells of `W_j` (from `cell_bound`);
* `covC_level2`: the same with the Markov weight bounded through the martingale identities,
  `C_j ≤ n (η_j a + η_j² K₂)` with `a = κ + ε + (4δ + 6Z + 4M_eq)/γ²`;
* `abel_id`, `Eterm_thr`: Step 3 (summation by parts);
* `code_bound2`: Steps 1 and 4, giving
  `2D_*(d') - (d̄₁ + d̄₂) ≤ √σ' (√(ln 2 · E*(√σ')) + c₁)`.
-/

namespace InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate

open Real Finset

/-- The conclusion of `cell_bound` for given `ε` and `γ`. -/
def CellBound (ε γ : ℝ) : Prop :=
  ∀ η : ℝ, 0 ≤ η → ∀ P : Bool × Bool → ℝ, (∀ x, 0 ≤ P x) → ∑ x, P x = 1 → CellIneq η P →
    ∑ x, P x * (sg x.1 * sg x.2) - (∑ x, P x * sg x.1) * (∑ x, P x * sg x.2)
      ≤ η * (kappaC + ε) + η ^ 2 * (46 + 1 / γ)
        + η * (2 * (|((∑ x, P x * sg x.1) + (∑ x, P x * sg x.2)) / 2| - sC) ^ 2
            + 2 * (((∑ x, P x * sg x.1) - (∑ x, P x * sg x.2)) / 2) ^ 2) / γ ^ 2

section Gen

variable {S : Type} [Fintype S] {L N n : ℕ} (Q : S × (Fin L → Fin (N + 1)) → ℝ)

/-- Martingale increments over several levels: `Σ_i E[(G_{k,i} - G_{j,i})²] = nsq_k - nsq_j`. -/
lemma nsq_diff (hQ : ∀ x, 0 ≤ Q x) (j k : ℕ) (hjk : j ≤ k) (G : Fin n → S → ℝ) :
    ∑ i, EQ Q (fun x => (proj Q k (G i) x - proj Q j (G i) x) ^ 2) = nsq Q k G - nsq Q j G := by
  unfold nsq
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := proj_mart Q hQ j k hjk (G i) (G i)
  have e : EQ Q (fun x => (proj Q k (G i) x - proj Q j (G i) x) ^ 2)
      = EQ Q (fun x => proj Q k (G i) x ^ 2)
        - 2 * EQ Q (fun x => proj Q j (G i) x * proj Q k (G i) x)
        + EQ Q (fun x => proj Q j (G i) x * proj Q j (G i) x) := by
    rw [← EQ_smul, ← EQ_sub, ← EQ_add]; exact EQ_congr Q fun x => by ring
  have e2 : EQ Q (fun x => proj Q j (G i) x ^ 2)
      = EQ Q (fun x => proj Q j (G i) x * proj Q j (G i) x) := EQ_congr Q fun x => by ring
  rw [e, h, e2]; ring

lemma nsq_mono (hQ : ∀ x, 0 ≤ Q x) (j k : ℕ) (hjk : j ≤ k) (G : Fin n → S → ℝ) :
    nsq Q j G ≤ nsq Q k G := by
  have := nsq_diff Q hQ j k hjk G
  have h0 : 0 ≤ ∑ i, EQ Q (fun x => (proj Q k (G i) x - proj Q j (G i) x) ^ 2) :=
    Finset.sum_nonneg fun i _ => EQ_nonneg Q hQ _ fun x => sq_nonneg _
  linarith

end Gen

lemma abs_sub_sq_le (a b s : ℝ) : (|a| - s) ^ 2 ≤ 2 * (b - a) ^ 2 + 2 * (|b| - s) ^ 2 := by
  have h2 : (|a| - |b|) ^ 2 ≤ (a - b) ^ 2 := sq_le_sq.mpr (abs_abs_sub_abs_le a b)
  have e : (a - b) ^ 2 = (b - a) ^ 2 := by ring
  nlinarith [sq_nonneg (|a| - |b| - (|b| - s))]

/-- Summation by parts (exact form). -/
lemma abel_id (L : ℕ) (η C : ℕ → ℝ) (hη0 : η 0 = 1) :
    ∑ j ∈ range L, (C j - C (j + 1)) / η (j + 1)
      = C 0 + ∑ j ∈ range L, C j * (1 / η (j + 1) - 1 / η j) - C L / η L := by
  induction L with
  | zero => simp [hη0]
  | succ m ih => rw [sum_range_succ, sum_range_succ, ih]; ring

/-- `K₂ = 46 + 1/γ + 4/γ²`. -/
noncomputable def K2c (γ : ℝ) : ℝ := 46 + 1 / γ + 4 / γ ^ 2

namespace MDCode

variable {n K1 K2 : ℕ} (C : MDCode n K1 K2)
variable {L : ℕ} (Q : (Fin K1 × Fin K2) × (Fin L → Fin (NP (Fin K1) (Fin K2) + 1)) → ℝ)
variable {η : ℕ → ℝ}

lemma cell_ineq_level (hF : IsFilt L η C.PM Q) (hη : ∀ j, 0 ≤ η j) (hη0 : η 0 = 1) (j : ℕ)
    (hj : j ≤ L) (i : Fin n) (v) (hv : 0 < wt Q j v) :
    CellIneq (η j) (push (fun x => ((fun a => C.g1 a i) x.1, (fun b => C.g2 b i) x.2))
      (cl Q j v)) := by
  have hcl := cl_isLaw Q hF.nonneg j v hv
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0; rw [hη0]; exact cellIneq_one _ (push_isLaw _ _ hcl)
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact filt_cell L η hη C.PM Q hF k (by omega) v hv (fun a => C.g1 a i) (fun b => C.g2 b i)

lemma cmean_halfSum (j : ℕ) (i : Fin n) (v) :
    cmean Q j (halfSum C.Av C.Bv i) v = (cmean Q j (C.Av i) v + cmean Q j (C.Bv i) v) / 2 := by
  unfold cmean halfSum
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun s _ => by ring

lemma cmean_halfDiff (j : ℕ) (i : Fin n) (v) :
    cmean Q j (halfDiff C.Av C.Bv i) v = (cmean Q j (C.Av i) v - cmean Q j (C.Bv i) v) / 2 := by
  unfold cmean halfDiff
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- Step 2 for one coordinate and one cell. -/
lemma level_cov_cell (ε γ : ℝ) (hγ : CellBound ε γ) (hF : IsFilt L η C.PM Q)
    (hη : ∀ j, 0 ≤ η j) (hη0 : η 0 = 1) (j : ℕ) (hj : j ≤ L) (i : Fin n) (v)
    (hv : 0 < wt Q j v) :
    cmean Q j (fun s => C.Av i s * C.Bv i s) v - cmean Q j (C.Av i) v * cmean Q j (C.Bv i) v
      ≤ (η j * (kappaC + ε) + η j ^ 2 * (46 + 1 / γ))
        + 2 * η j / γ ^ 2 * (|cmean Q j (halfSum C.Av C.Bv i) v| - sC) ^ 2
        + 2 * η j / γ ^ 2 * cmean Q j (halfDiff C.Av C.Bv i) v ^ 2 := by
  have hcl := cl_isLaw Q hF.nonneg j v hv
  set f := fun x : Fin K1 × Fin K2 => ((fun a => C.g1 a i) x.1, (fun b => C.g2 b i) x.2) with hf
  have hl := push_isLaw f (cl Q j v) hcl
  have h := hγ (η j) (hη j) (push f (cl Q j v)) hl.1 hl.2 (C.cell_ineq_level Q hF hη hη0 j hj i v hv)
  have e1 : ∑ t, push f (cl Q j v) t * sg t.1 = cmean Q j (C.Av i) v :=
    (sum_mul_comp f (cl Q j v) (fun t => sg t.1)).symm
  have e2 : ∑ t, push f (cl Q j v) t * sg t.2 = cmean Q j (C.Bv i) v :=
    (sum_mul_comp f (cl Q j v) (fun t => sg t.2)).symm
  have e3 : ∑ t, push f (cl Q j v) t * (sg t.1 * sg t.2)
      = cmean Q j (fun s => C.Av i s * C.Bv i s) v :=
    (sum_mul_comp f (cl Q j v) (fun t => sg t.1 * sg t.2)).symm
  rw [e1, e2, e3] at h
  rw [C.cmean_halfSum Q j i v, C.cmean_halfDiff Q j i v]
  have e : η j * (2 * (|(cmean Q j (C.Av i) v + cmean Q j (C.Bv i) v) / 2| - sC) ^ 2
      + 2 * ((cmean Q j (C.Av i) v - cmean Q j (C.Bv i) v) / 2) ^ 2) / γ ^ 2
      = 2 * η j / γ ^ 2 * (|(cmean Q j (C.Av i) v + cmean Q j (C.Bv i) v) / 2| - sC) ^ 2
        + 2 * η j / γ ^ 2 * ((cmean Q j (C.Av i) v - cmean Q j (C.Bv i) v) / 2) ^ 2 := by ring
  linarith

/-- **Step 2 of Theorem 2, averaged over the cells of `W_j`.** -/
theorem covC_level (ε γ : ℝ) (hγ : CellBound ε γ) (hF : IsFilt L η C.PM Q)
    (hη : ∀ j, 0 ≤ η j) (hη0 : η 0 = 1) (j : ℕ) (hj : j ≤ L) :
    covC Q j C.Av C.Bv ≤ n * (η j * (kappaC + ε) + η j ^ 2 * (46 + 1 / γ))
      + 2 * η j / γ ^ 2 * ∑ i, EQ Q (fun x => (|proj Q j (halfSum C.Av C.Bv i) x| - sC) ^ 2)
      + 2 * η j / γ ^ 2 * nsq Q j (halfDiff C.Av C.Bv) := by
  have hQ := hF.nonneg
  have hw := sum_wt Q C.PM C.PM_isLaw hF.marg j
  set T := η j * (kappaC + ε) + η j ^ 2 * (46 + 1 / γ) with hT
  set t := 2 * η j / γ ^ 2 with ht
  have hi : ∀ i, EQ Q (fun x => C.Av i x.1 * C.Bv i x.1)
      - EQ Q (fun x => proj Q j (C.Av i) x * proj Q j (C.Bv i) x)
      ≤ T + t * EQ Q (fun x => (|proj Q j (halfSum C.Av C.Bv i) x| - sC) ^ 2)
        + t * EQ Q (fun x => proj Q j (halfDiff C.Av C.Bv i) x ^ 2) := by
    intro i
    have hM : EQ Q (fun x => (|proj Q j (halfSum C.Av C.Bv i) x| - sC) ^ 2)
        = ∑ v, wt Q j v * (|cmean Q j (halfSum C.Av C.Bv i) v| - sC) ^ 2 :=
      EQ_cells Q j (fun v => (|cmean Q j (halfSum C.Av C.Bv i) v| - sC) ^ 2)
    have hZ : EQ Q (fun x => proj Q j (halfDiff C.Av C.Bv i) x ^ 2)
        = ∑ v, wt Q j v * cmean Q j (halfDiff C.Av C.Bv i) v ^ 2 :=
      EQ_cells Q j (fun v => cmean Q j (halfDiff C.Av C.Bv i) v ^ 2)
    rw [EQ_fst_cells Q hQ j (fun s => C.Av i s * C.Bv i s), EQ_proj_mul Q hQ, ← sum_sub_distrib,
      hM, hZ]
    have h := sum_wt_le Q hQ j _ _ (fun v hv => C.level_cov_cell Q ε γ hγ hF hη hη0 j hj i v hv)
    have e1 : ∑ v, (wt Q j v * cmean Q j (fun s => C.Av i s * C.Bv i s) v
        - wt Q j v * (cmean Q j (C.Av i) v * cmean Q j (C.Bv i) v))
        = ∑ v, wt Q j v * (cmean Q j (fun s => C.Av i s * C.Bv i s) v
          - cmean Q j (C.Av i) v * cmean Q j (C.Bv i) v) :=
      sum_congr rfl fun v _ => by ring
    have e2 : ∑ v, wt Q j v * (T + t * (|cmean Q j (halfSum C.Av C.Bv i) v| - sC) ^ 2
        + t * cmean Q j (halfDiff C.Av C.Bv i) v ^ 2)
        = T * ∑ v, wt Q j v + t * ∑ v, wt Q j v * (|cmean Q j (halfSum C.Av C.Bv i) v| - sC) ^ 2
          + t * ∑ v, wt Q j v * cmean Q j (halfDiff C.Av C.Bv i) v ^ 2 := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun v _ => by ring
    rw [e1]
    rw [e2, hw] at h
    linarith
  unfold covC nsq
  calc ∑ i, (EQ Q (fun x => C.Av i x.1 * C.Bv i x.1)
        - EQ Q (fun x => proj Q j (C.Av i) x * proj Q j (C.Bv i) x))
      ≤ ∑ i, (T + t * EQ Q (fun x => (|proj Q j (halfSum C.Av C.Bv i) x| - sC) ^ 2)
        + t * EQ Q (fun x => proj Q j (halfDiff C.Av C.Bv i) x ^ 2)) := sum_le_sum fun i _ => hi i
    _ = n * T + t * ∑ i, EQ Q (fun x => (|proj Q j (halfSum C.Av C.Bv i) x| - sC) ^ 2)
        + t * ∑ i, EQ Q (fun x => proj Q j (halfDiff C.Av C.Bv i) x ^ 2) := by
      rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_sum, mul_sum]

/-- **Step 2 with the Markov weight bounded** (`j ≤ L`, `δ = η_L`):
`C_j ≤ n (η_j (κ + ε + (4δ + 6Z + 4M_eq)/γ²) + η_j² K₂)`. -/
theorem covC_level2 (ε γ : ℝ) (hγ0 : 0 < γ) (hγ : CellBound ε γ) (hF : IsFilt L η C.PM Q)
    (hη : ∀ j, 0 ≤ η j) (hη0 : η 0 = 1) (hn : 0 < n) (j : ℕ) (hj : j ≤ L) :
    covC Q j C.Av C.Bv ≤ n * (η j * (kappaC + ε
        + (4 * η L + 6 * C.Zterm Q L + 4 * C.Meq Q L) / γ ^ 2) + η j ^ 2 * K2c γ) := by
  have hQ := hF.nonneg
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := C.covC_level Q ε γ hγ hF hη hη0 j hj
  -- the Markov weight: `Σ_i E(|m_j| - s)² ≤ 2(nsq_L m - nsq_j m) + 2 n M_eq`
  have hpt : ∑ i, EQ Q (fun x => (|proj Q j (halfSum C.Av C.Bv i) x| - sC) ^ 2)
      ≤ 2 * (nsq Q L (halfSum C.Av C.Bv) - nsq Q j (halfSum C.Av C.Bv)) + 2 * (n * C.Meq Q L) := by
    rw [← nsq_diff Q hQ j L hj]
    have hM : n * C.Meq Q L = ∑ i, EQ Q (fun x => (|proj Q L (halfSum C.Av C.Bv i) x| - sC) ^ 2) := by
      unfold Meq; rw [mul_div_cancel₀ _ hnR.ne']
    rw [hM, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← EQ_smul, ← EQ_smul, ← EQ_add]
    exact EQ_mono Q hQ fun x => abs_sub_sq_le _ _ _
  -- `nsq_L m - nsq_j m = C_j - C_L + nsq_L z - nsq_j z`
  have hmz1 := nsq_m_sub_z Q j C.Av C.Bv
  have hmz2 := nsq_m_sub_z Q L C.Av C.Bv
  have hCj := C.covC_abs_le Q hF hη hη0 j hj
  have hCL := C.covC_abs_le Q hF hη hη0 L le_rfl
  have hzj : 0 ≤ nsq Q j (halfDiff C.Av C.Bv) := by
    unfold nsq; exact sum_nonneg fun i _ => EQ_nonneg Q hQ _ fun x => sq_nonneg _
  have hzL : nsq Q j (halfDiff C.Av C.Bv) ≤ nsq Q L (halfDiff C.Av C.Bv) := nsq_mono Q hQ j L hj _
  have hZ : nsq Q L (halfDiff C.Av C.Bv) = n * C.Zterm Q L := by
    unfold Zterm; rw [mul_div_cancel₀ _ hnR.ne']
  have hdiff : nsq Q L (halfSum C.Av C.Bv) - nsq Q j (halfSum C.Av C.Bv)
      ≤ n * η j + n * η L + n * C.Zterm Q L := by
    have := (abs_le.mp hCj).2; have := (abs_le.mp hCL).1
    linarith
  have ht : 0 ≤ 2 * η j / γ ^ 2 := by have := hη j; positivity
  have hA := mul_le_mul_of_nonneg_left (hpt.trans (by linarith [hdiff] :
    2 * (nsq Q L (halfSum C.Av C.Bv) - nsq Q j (halfSum C.Av C.Bv)) + 2 * (n * C.Meq Q L)
      ≤ 2 * (n * η j + n * η L + n * C.Zterm Q L) + 2 * (n * C.Meq Q L))) ht
  have hB := mul_le_mul_of_nonneg_left (hzL.trans hZ.le) ht
  calc covC Q j C.Av C.Bv
      ≤ n * (η j * (kappaC + ε) + η j ^ 2 * (46 + 1 / γ))
        + 2 * η j / γ ^ 2 * (2 * (n * η j + n * η L + n * C.Zterm Q L) + 2 * (n * C.Meq Q L))
        + 2 * η j / γ ^ 2 * (n * C.Zterm Q L) := by linarith
    _ = n * (η j * (kappaC + ε + (4 * η L + 6 * C.Zterm Q L + 4 * C.Meq Q L) / γ ^ 2)
        + η j ^ 2 * K2c γ) := by unfold K2c; ring

/-- **Step 3 (summation by parts) for the geometric thresholds.** -/
theorem Eterm_thr (δ : ℝ) (hF : IsFilt L (thr δ L) C.PM Q) (hn : 0 < n) (hδ0 : 0 < δ)
    (hδ1 : δ < 1) (hL : 0 < L) (hLa : Real.log (1 / δ) ≤ L) (a K : ℝ) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hcov : ∀ j ≤ L, covC Q j C.Av C.Bv ≤ n * (thr δ L j * a + thr δ L j ^ 2 * K)) :
    C.Eterm Q L (thr δ L) ≤ a * (1 + Real.log (1 / δ) + Real.log (1 / δ) ^ 2 / L) + 4 * K + 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h0, hLδ, hpos, hanti, hrat⟩ := thr_facts δ hδ0 hδ1 L hL
  have hTL := thr_sum_le δ hδ0 hδ1 L hL hLa
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  set α := Real.exp (Real.log (1 / δ) / L) with hα
  have hα3 : α ≤ 3 := by
    have : Real.log (1 / δ) / L ≤ 1 := (div_le_one hLR).mpr hLa
    have := Real.exp_le_exp.mpr this
    have := Real.exp_one_lt_d9
    linarith
  have hsumα : ∑ j ∈ range L, (thr δ L j / thr δ L (j + 1) - 1)
      ≤ Real.log (1 / δ) + Real.log (1 / δ) ^ 2 / L := by
    unfold Tdel at hTL; linarith
  -- per-term bound
  have hterm : ∀ j ∈ range L, covC Q j C.Av C.Bv * (1 / thr δ L (j + 1) - 1 / thr δ L j)
      ≤ n * (a * (thr δ L j / thr δ L (j + 1) - 1)
        + K * α * (thr δ L j - thr δ L (j + 1))) := by
    intro j hj
    have hj' := mem_range.mp hj
    have hp1 := hpos (j + 1)
    have hp := hpos j
    have hco : 0 ≤ 1 / thr δ L (j + 1) - 1 / thr δ L j :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hp1 (hanti j))
    have h1 := mul_le_mul_of_nonneg_right (hcov j hj'.le) hco
    refine h1.trans (le_of_eq ?_)
    have hr := hrat j
    have hjα : thr δ L j = α * thr δ L (j + 1) := by
      rw [← hr, div_mul_cancel₀ _ hp1.ne']
    have hα0 : α ≠ 0 := (Real.exp_pos _).ne'
    rw [hr, hjα]
    field_simp
  have hsum := sum_le_sum hterm
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, sum_range_sub' (thr δ L), h0, hLδ] at hsum
  have hC0 := hcov 0 (Nat.zero_le _)
  rw [h0] at hC0
  have hCL := C.covC_abs_le Q hF (fun j => (hpos j).le) h0 L le_rfl
  rw [hLδ] at hCL
  have hCLd : -covC Q L C.Av C.Bv / δ ≤ n := by
    rw [div_le_iff₀ hδ0]; linarith [(abs_le.mp hCL).1]
  have hid := abel_id L (thr δ L) (fun j => covC Q j C.Av C.Bv) h0
  have hKα : K * α * (1 - δ) ≤ 3 * K := by
    have hα0 : 0 < α := Real.exp_pos _
    have : α * (1 - δ) ≤ 3 := by nlinarith
    calc K * α * (1 - δ) = K * (α * (1 - δ)) := by ring
      _ ≤ K * 3 := mul_le_mul_of_nonneg_left this hK
      _ = 3 * K := by ring
  have ha2 : a * ∑ j ∈ range L, (thr δ L j / thr δ L (j + 1) - 1)
      ≤ a * (Real.log (1 / δ) + Real.log (1 / δ) ^ 2 / L) := mul_le_mul_of_nonneg_left hsumα ha
  have hfin := mul_le_mul_of_nonneg_left (add_le_add ha2 hKα) hnR.le
  unfold Eterm
  rw [div_le_iff₀ hnR, hid, hLδ]
  simp only [one_pow, one_mul] at hC0
  rw [neg_div] at hCLd
  linarith

end MDCode

end InfoTheory.PaperProofs.BinaryMultipleDescriptionsExcessRate
