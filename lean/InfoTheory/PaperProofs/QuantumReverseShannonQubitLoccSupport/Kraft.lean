import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.EntTools

/-!
# The Kraft--Shannon root and its variational characterization
-/

open scoped BigOperators Matrix ComplexOrder Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace InfoTheory.PaperProofs.QubitLocc

open InfoTheory

variable {d : ℕ}

/-- The Kraft weight `2^{-E/g}`. -/
noncomputable def kw (E g : ℝ) : ℝ := Real.exp (-(E * Real.log 2 / g))

theorem kw_eq_rpow (E g : ℝ) : kw E g = (2 : ℝ) ^ (-(E / g)) := by
  rw [kw, Real.rpow_def_of_pos two_pos]; congr 1; ring

theorem kw_pos (E g : ℝ) : 0 < kw E g := Real.exp_pos _

theorem kw_lt {E E' g : ℝ} (hg : 0 < g) (h : E < E') : kw E' g < kw E g := by
  rw [kw, kw, Real.exp_lt_exp, neg_lt_neg_iff]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h log_two_pos'') hg

/-- `E` is the Kraft--Shannon root for the squared singular values `g`. -/
def IsRoot (g : Fin d → ℝ) (E : ℝ) : Prop := 0 < E ∧ ∑ i, kw E (g i) = 1

theorem root_unique {g : Fin d → ℝ} (hg : ∀ i, 0 < g i) {E E' : ℝ} (h : ∑ i, kw E (g i) = 1)
    (h' : ∑ i, kw E' (g i) = 1) : E = E' := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := by
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    rw [hcon] at h; simp at h
  rcases lt_trichotomy E E' with hlt | heq | hlt
  · have := Finset.sum_lt_sum_of_nonempty hne fun i _ => kw_lt (hg i) hlt
    rw [h, h'] at this; exact absurd this (lt_irrefl _)
  · exact heq
  · have := Finset.sum_lt_sum_of_nonempty hne fun i _ => kw_lt (hg i) hlt
    rw [h, h'] at this; exact absurd this (lt_irrefl _)

/-- Existence, uniqueness and range of the root. -/
theorem exists_root (hd : 2 ≤ d) {g : Fin d → ℝ} (hg : ∀ i, 0 < g i) (hg1 : ∀ i, g i ≤ 1) :
    ∃! E, IsRoot g E ∧ E ≤ log2 d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hL : 0 ≤ log2 (d : ℝ) := (div_pos (Real.log_pos hd1) log_two_pos'').le
  let f : ℝ → ℝ := fun E => ∑ i, kw E (g i)
  have hf : Continuous f := by unfold f kw; fun_prop
  have h0 : f 0 = d := by simp [f, kw]
  have h1 : f (log2 d) ≤ 1 := by
    have : ∀ i, kw (log2 d) (g i) ≤ 1 / d := fun i => by
      rw [kw, log2, div_mul_cancel₀ _ log_two_pos''.ne']
      have h2 : Real.log d ≤ Real.log d / g i := by
        rw [le_div_iff₀ (hg i)]
        exact mul_le_of_le_one_right (Real.log_nonneg hd1.le) (hg1 i)
      calc Real.exp (-(Real.log d / g i)) ≤ Real.exp (-Real.log d) :=
            Real.exp_le_exp.2 (neg_le_neg h2)
        _ = 1 / d := by rw [Real.exp_neg, Real.exp_log hd0, one_div]
    calc f (log2 d) ≤ ∑ _i : Fin d, (1 : ℝ) / d := Finset.sum_le_sum fun i _ => this i
      _ = 1 := by simp [hd0.ne']
  obtain ⟨E, ⟨hE0, hE1⟩, hE⟩ : (1 : ℝ) ∈ f '' Set.Icc 0 (log2 d) :=
    intermediate_value_Icc' hL hf.continuousOn ⟨h1, by rw [h0]; exact hd1.le⟩
  have hE0' : 0 < E := by
    refine lt_of_le_of_ne hE0 fun h => ?_
    rw [← h, h0] at hE; exact absurd hE hd1.ne'
  exact ⟨E, ⟨⟨hE0', hE⟩, hE1⟩, fun E' h => root_unique hg h.1.2 hE⟩

/-! ### Gibbs' inequality -/

theorem gibbs_term {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    Real.negMulLog p ≤ -(p * Real.log q) + q - p ∧
      (Real.negMulLog p = -(p * Real.log q) + q - p → p = q) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp only [Real.negMulLog_zero, zero_mul, neg_zero, zero_add, sub_zero]
    exact ⟨hq.le, fun h => h⟩
  have hlog : Real.log (q / p) = Real.log q - Real.log p := Real.log_div hq.ne' hp.ne'
  have e : p * (q / p - 1) = q - p := by field_simp
  constructor
  · have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq hp)) hp.le
    rw [e, hlog] at h2; rw [Real.negMulLog]; linarith
  · intro h
    by_contra hne
    have h2 := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hq hp)
      (fun h1 => hne ((div_eq_one_iff_eq hp.ne').1 h1).symm)) hp
    rw [e, hlog] at h2; rw [Real.negMulLog] at h; linarith

theorem negPLogP_eq {x : ℝ} (hx : 0 ≤ x) : negPLogP x = Real.negMulLog x / Real.log 2 :=
  Known.negPLogP_eq_negMulLog hx

/-- The entropy of a probability vector is at most `E ∑ vᵢ/gᵢ`, with equality only at the Kraft
weights. -/
theorem kraft_gibbs {g : Fin d → ℝ} {E : ℝ} (hE : ∑ i, kw E (g i) = 1)
    {v : Fin d → ℝ} (hv0 : ∀ i, 0 ≤ v i) (hv1 : ∑ i, v i = 1) :
    ∑ i, negPLogP (v i) ≤ E * ∑ i, v i / g i ∧
      (∑ i, negPLogP (v i) = E * ∑ i, v i / g i → ∀ i, v i = kw E (g i)) := by
  have hr : ∀ i, -(v i * Real.log (kw E (g i))) + kw E (g i) - v i =
      Real.log 2 * (E * (v i / g i)) + kw E (g i) - v i := fun i => by
    rw [kw, Real.log_exp]; ring
  have hsum : ∑ i, (Real.log 2 * (E * (v i / g i)) + kw E (g i) - v i) =
      Real.log 2 * (E * ∑ i, v i / g i) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hE, hv1, ← Finset.mul_sum,
      ← Finset.mul_sum]; ring
  have hle : ∀ i, Real.negMulLog (v i) ≤ Real.log 2 * (E * (v i / g i)) + kw E (g i) - v i :=
    fun i => by rw [← hr]; exact (gibbs_term (hv0 i) (kw_pos _ _)).1
  have hs' : ∑ i, negPLogP (v i) = (∑ i, Real.negMulLog (v i)) / Real.log 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => negPLogP_eq (hv0 i)
  constructor
  · rw [hs', div_le_iff₀ log_two_pos'', mul_comm _ (Real.log 2), ← hsum]
    exact Finset.sum_le_sum fun i _ => hle i
  · intro h i
    rw [hs', div_eq_iff log_two_pos''.ne', mul_comm _ (Real.log 2), ← hsum] at h
    have := (Finset.sum_eq_sum_iff_of_le fun i _ => hle i).1 h i (Finset.mem_univ i)
    rw [← hr] at this
    exact (gibbs_term (hv0 i) (kw_pos _ _)).2 this

/-! ### Pinching -/

section pinch
variable {B R : Type} [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]

theorem matEntropy_le_diag (T : Matrix (Fin d) B ℂ) :
    matEntropy (T * Tᴴ) ≤ ∑ i, negPLogP (hv (T i)) := by
  have hH := Matrix.isHermitian_mul_conjTranspose_self T
  obtain ⟨E, hEE, hEE', hYY, hrow, -⟩ := exists_spectral T hH
  rw [matEntropy_gram]
  change ∑ i, negPLogP (hH.eigenvalues i) ≤ _
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = hH.eigenvalues := ⟨_, rfl⟩
  rw [← hlam] at hYY hrow ⊢
  have hl0 : ∀ i, 0 ≤ lam i := fun i => by rw [← hrow]; exact hv_nonneg _
  have hdiag : ∀ i, hv (T i) = ∑ j, ‖E i j‖ ^ 2 * lam j := fun i => by
    have h1 : T * Tᴴ = E * Matrix.diagonal (fun j => (lam j : ℂ)) * Eᴴ := by
      rw [← hYY, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc T * Tᴴ = (E * Eᴴ) * (T * Tᴴ) * (E * Eᴴ) := by rw [hEE', Matrix.one_mul, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    have h2 : (hv (T i) : ℂ) = (T * Tᴴ) i i := by
      rw [← star_dot_self, Matrix.mul_apply, dotProduct]
      exact Finset.sum_congr rfl fun j _ => by
        rw [Pi.star_apply, Matrix.conjTranspose_apply, mul_comm]
    have h3 : (T * Tᴴ) i i = ((∑ j, ‖E i j‖ ^ 2 * lam j : ℝ) : ℂ) := by
      rw [h1, Matrix.mul_apply]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, RCLike.star_def,
        ← Complex.mul_conj' (E i j)]
      ring
    rw [h3] at h2; exact_mod_cast h2
  have hr1 : ∀ i, ∑ j, ‖E i j‖ ^ 2 = 1 := fun i => by
    have := congrFun (congrFun hEE' i) i
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj'] at this
    exact_mod_cast this
  have hc1 : ∀ j, ∑ i, ‖E i j‖ ^ 2 = 1 := fun j => by
    have := congrFun (congrFun hEE j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    simp only [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_mul'] at this
    exact_mod_cast this
  calc ∑ j, negPLogP (lam j) = ∑ j, ∑ i, ‖E i j‖ ^ 2 * negPLogP (lam j) :=
        Finset.sum_congr rfl fun j _ => by rw [← Finset.sum_mul, hc1, one_mul]
    _ = ∑ i, ∑ j, ‖E i j‖ ^ 2 * negPLogP (lam j) := Finset.sum_comm
    _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hdiag i]
        have := Bridge.concaveOn_negPLogP.le_map_sum (t := Finset.univ)
          (w := fun j => ‖E i j‖ ^ 2) (p := lam) (fun j _ => sq_nonneg _) (hr1 i)
          (fun j _ => hl0 j)
        simpa only [smul_eq_mul] using this

/-- Homogeneous pinching bound, with the second system diagonal. -/
theorem ent_le_cols (M : Matrix R (Fin d) ℂ) :
    ent M ≤ hs M * ∑ i, negPLogP (hv (fun r => M r i) / hs M) := by
  by_cases h0 : hs M = 0
  · rw [ent_of_hs_zero h0, h0, zero_mul]
  rw [← ent_transpose, ent_def, hs_transpose, vN_fin]
  refine mul_le_mul_of_nonneg_left ((matEntropy_le_diag _).trans (le_of_eq ?_)) (hs_nonneg _)
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have : nrm Mᵀ i = ((1 / Real.sqrt (hs M) : ℝ) : ℂ) • fun r => M r i := by
    funext r; simp [nrm, hs_transpose]
  rw [this, hv_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
    Real.sq_sqrt (hs_nonneg _)]
  ring

/-- The coherent output of any input has entropy at most the Kraft--Shannon root times its norm. -/
theorem ent_diag_le {g : Fin d → ℝ} (hg : ∀ i, 0 < g i) {E : ℝ} (hE : ∑ i, kw E (g i) = 1)
    (X : Matrix R (Fin d) ℂ) :
    ent (X * Matrix.diagonal fun i => ((Real.sqrt (g i) : ℝ) : ℂ)) ≤ E * hs X := by
  set M := X * Matrix.diagonal fun i => ((Real.sqrt (g i) : ℝ) : ℂ)
  have hcol : ∀ i, hv (fun r => M r i) = g i * hv (fun r => X r i) := fun i => by
    simp only [M, Matrix.mul_diagonal, hv, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (hg i).le, ← Finset.sum_mul]
    ring
  by_cases h0 : hs M = 0
  · rw [ent_of_hs_zero h0]
    have hz : ∀ i, hv (fun r => X r i) = 0 := fun i => by
      rw [hs_eq_sum_col] at h0
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hv_nonneg _).1 h0 i (Finset.mem_univ i)
      rw [hcol] at this
      exact (mul_eq_zero.1 this).resolve_left (hg i).ne'
    rw [hs_eq_sum_col, Finset.sum_eq_zero fun i _ => hz i, mul_zero]
  have hp : 0 < hs M := lt_of_le_of_ne (hs_nonneg _) (Ne.symm h0)
  refine (ent_le_cols M).trans ?_
  have h1 := (kraft_gibbs hE (v := fun i => hv (fun r => M r i) / hs M)
    (fun i => div_nonneg (hv_nonneg _) hp.le)
    (by rw [← Finset.sum_div, ← hs_eq_sum_col, div_self h0])).1
  refine (mul_le_mul_of_nonneg_left h1 hp.le).trans (le_of_eq ?_)
  rw [hs_eq_sum_col X, mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcol]; have := (hg i).ne'; field_simp

/-- Entropy of a diagonal coefficient matrix. -/
theorem ent_diagonal {v : Fin d → ℝ} (hv0 : ∀ i, 0 ≤ v i) :
    ent (Matrix.diagonal fun i => ((Real.sqrt (v i) : ℝ) : ℂ)) =
      (∑ i, v i) * ∑ i, negPLogP (v i / ∑ j, v j) := by
  set M : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i => ((Real.sqrt (v i) : ℝ) : ℂ)
  have hg : M * Mᴴ = Matrix.diagonal fun i => (v i : ℂ) := by
    simp only [M]
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hv0 i)]
  have hs1 : hs M = ∑ i, v i := by
    have : (hs M : ℂ) = ((∑ i, v i : ℝ) : ℂ) := by
      rw [← trace_mul_conjTranspose, hg, Matrix.trace_diagonal]; push_cast; rfl
    exact_mod_cast this
  rw [ent_def, hs1, nrm_gram, hg, vN_fin, hs1]
  congr 1
  have : ((1 / ∑ i, v i : ℝ) : ℂ) • Matrix.diagonal (fun i => (v i : ℂ)) =
      Matrix.diagonal fun i => ((v i / ∑ j, v j : ℝ) : ℂ) := by
    rw [← Matrix.diagonal_smul]; congr 1; funext i
    simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
  rw [this, Bridge.matEntropy_diag_real]

end pinch

/-! ### The Choi input -/

/-- `z_i = g_i / ∑ g_j`. -/
noncomputable def zw (g : Fin d → ℝ) (i : Fin d) : ℝ := g i / ∑ j, g j

/-- Coherent entropy for the maximally entangled input. -/
noncomputable def choiVal (g : Fin d → ℝ) : ℝ := (∑ i, g i) / d * ∑ i, negPLogP (zw g i)

theorem choi_facts (hd : 0 < d) {g : Fin d → ℝ} (hg : ∀ i, 0 < g i) :
    0 < ∑ j, g j ∧ (∀ i, 0 < zw g i) ∧ ∑ i, zw g i = 1 ∧ ∑ i, zw g i / g i = d / ∑ j, g j := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hS : 0 < ∑ j, g j := Finset.sum_pos (fun i _ => hg i) Finset.univ_nonempty
  refine ⟨hS, fun i => div_pos (hg i) hS, by rw [← hS.ne'.isUnit.div_self, Finset.sum_div]; rfl, ?_⟩
  have : ∀ i, zw g i / g i = 1 / ∑ j, g j := fun i => by
    have := (hg i).ne'; rw [zw]; field_simp
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Theorem 4, part 3.** The Choi input is never better than optimal, and it is optimal exactly
when `z_i log₂(1/z_i)` does not depend on `i`. -/
theorem choiVal_criterion (hd : 0 < d) {g : Fin d → ℝ} (hg : ∀ i, 0 < g i) {E : ℝ}
    (hE : ∑ i, kw E (g i) = 1) :
    choiVal g ≤ E ∧ (choiVal g = E ↔ ∀ i j, negPLogP (zw g i) = negPLogP (zw g j)) := by
  obtain ⟨hS, hz, hz1, hzg⟩ := choi_facts hd hg
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨h1, h2⟩ := kraft_gibbs hE (fun i => (hz i).le) hz1
  rw [hzg] at h1 h2
  have hmul : ∀ x : ℝ, (∑ i, g i) / d * x = E ↔ x = E * (d / ∑ i, g i) := fun x => by
    constructor
    · intro h; rw [← h]; field_simp
    · intro h; rw [h]; field_simp
  refine ⟨?_, ?_⟩
  · calc choiVal g ≤ (∑ i, g i) / d * (E * (d / ∑ i, g i)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = E := by field_simp
  · rw [choiVal, hmul]
    constructor
    · intro h i j
      have h3 : ∀ i, negPLogP (zw g i) = E / ∑ j, g j := fun i => by
        have h4 := h2 h i
        rw [negPLogP_eq (hz i).le, Real.negMulLog]
        have h5 : Real.log (zw g i) = -(E * Real.log 2 / g i) := by rw [h4, kw, Real.log_exp]
        rw [h5, zw]
        have := (hg i).ne'; have := log_two_pos''.ne'
        field_simp
      rw [h3 i, h3 j]
    · intro h
      let i₀ : Fin d := ⟨0, hd⟩
      let c := negPLogP (zw g i₀)
      have hc : ∀ i, negPLogP (zw g i) = c := fun i => h i i₀
      have h3 : ∑ i, kw ((∑ j, g j) * c) (g i) = 1 := by
        rw [← hz1]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h4 := hc i
        rw [negPLogP_eq (hz i).le, Real.negMulLog] at h4
        have h5 : (∑ j, g j) * c * Real.log 2 / g i = -Real.log (zw g i) := by
          rw [← h4, zw]
          have := (hg i).ne'; have := log_two_pos''.ne'
          field_simp
        rw [kw, h5, neg_neg, Real.exp_log (hz i)]
      have h6 := root_unique hg h3 hE
      simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← h6]; field_simp

theorem negPLogP_zw_iff {g : Fin d → ℝ} (hz : ∀ i, 0 < zw g i) (i j : Fin d) :
    negPLogP (zw g i) = negPLogP (zw g j) ↔ Real.negMulLog (zw g i) = Real.negMulLog (zw g j) := by
  rw [negPLogP_eq (hz i).le, negPLogP_eq (hz j).le, div_left_inj' log_two_pos''.ne']

/-- For qubit inputs the Choi input is optimal only for equal singular values. -/
theorem choiVal_two {g : Fin 2 → ℝ} (hg : ∀ i, 0 < g i) (hne : g 0 ≠ g 1) {E : ℝ}
    (hE : ∑ i, kw E (g i) = 1) : choiVal g < E := by
  obtain ⟨h1, h2⟩ := choiVal_criterion two_pos hg hE
  refine lt_of_le_of_ne h1 fun h => ?_
  obtain ⟨hS, hz, hz1, -⟩ := choi_facts two_pos hg
  have h3 := (negPLogP_zw_iff hz 0 1).1 (h2.1 h 0 1)
  rw [Fin.sum_univ_two] at hz1
  have key : ∀ z : ℝ, 0 < z → z < 1 - z → Real.negMulLog (1 - z) < Real.negMulLog z := by
    intro z hz0 hz2
    have hy : 0 < 1 - z := by linarith
    have hc := strictConcaveOn_log_Ioi.2 (Set.mem_Ioi.2 hz0) (Set.mem_Ioi.2 one_pos)
      (show z ≠ 1 from (by linarith : z < 1).ne) (div_pos hz0 hy)
      (show 0 < 1 - z / (1 - z) by rw [sub_pos, div_lt_one hy]; exact hz2)
      (show z / (1 - z) + (1 - z / (1 - z)) = 1 by ring)
    simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero, mul_one] at hc
    have e : z / (1 - z) * z + (1 - z / (1 - z)) = 1 - z := by field_simp; ring
    rw [e, div_mul_eq_mul_div, div_lt_iff₀ hy] at hc
    rw [Real.negMulLog, Real.negMulLog]; linarith
  have hzne : zw g 0 ≠ zw g 1 := fun h => hne (by
    rw [zw, zw, div_left_inj' hS.ne'] at h; exact h)
  rcases lt_or_gt_of_ne hzne with hlt | hlt
  · have := key _ (hz 0) (by linarith)
    rw [show 1 - zw g 0 = zw g 1 by linarith] at this
    exact absurd h3 this.ne'
  · have := key _ (hz 1) (by linarith)
    rw [show 1 - zw g 1 = zw g 0 by linarith] at this
    exact absurd h3 this.ne

/-- With three distinct singular values the Choi input is not optimal. -/
theorem choiVal_three {g : Fin d → ℝ} (hg : ∀ i, 0 < g i) {i j k : Fin d} (hij : g i < g j)
    (hjk : g j < g k) {E : ℝ} (hE : ∑ i, kw E (g i) = 1) : choiVal g < E := by
  have hd : 0 < d := i.pos
  obtain ⟨h1, h2⟩ := choiVal_criterion hd hg hE
  refine lt_of_le_of_ne h1 fun h => ?_
  obtain ⟨hS, hz, -, -⟩ := choi_facts hd hg
  have a := (negPLogP_zw_iff hz i j).1 (h2.1 h i j)
  have b := (negPLogP_zw_iff hz k j).1 (h2.1 h k j)
  have l1 : zw g i < zw g j := div_lt_div_of_pos_right hij hS
  have l2 : zw g j < zw g k := div_lt_div_of_pos_right hjk hS
  have := Real.strictConcaveOn_negMulLog.slope_anti_adjacent (x := zw g i) (y := zw g j)
    (z := zw g k) (hz i).le (hz k).le l1 l2
  rw [a, b, sub_self, zero_div, zero_div] at this
  exact lt_irrefl _ this

/-- The coincidence `(1, 1/2, 1/2)`: both values equal one bit. -/
theorem choiVal_example : choiVal ![1, 1 / 2, 1 / 2] = 1 ∧
    ∑ i, kw 1 ((![1, 1 / 2, 1 / 2] : Fin 3 → ℝ) i) = 1 := by
  have hk : ∑ i, kw 1 ((![1, 1 / 2, 1 / 2] : Fin 3 → ℝ) i) = 1 := by
    have e1 : kw 1 1 = 1 / 2 := by
      rw [kw_eq_rpow, div_one, Real.rpow_neg_one]; norm_num
    have e2 : kw 1 (1 / 2) = 1 / 4 := by
      rw [kw_eq_rpow, show -((1 : ℝ) / (1 / 2)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg two_pos.le,
        Real.rpow_natCast]; norm_num
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    norm_num [e1, e2]
  refine ⟨?_, hk⟩
  have hg : ∀ i, 0 < (![1, 1 / 2, 1 / 2] : Fin 3 → ℝ) i := fun i => by fin_cases i <;> norm_num
  refine ((choiVal_criterion (by norm_num) hg hk).2).2 ?_
  have hS : ∑ j, (![1, 1 / 2, 1 / 2] : Fin 3 → ℝ) j = 2 := by
    simp [Fin.sum_univ_three]; norm_num
  have h0 : negPLogP (1 / 2) = 1 / 2 := by
    rw [negPLogP_eq (by norm_num), Real.negMulLog, one_div, Real.log_inv]
    have := log_two_pos''.ne'; field_simp
  have h1 : negPLogP (1 / 4) = 1 / 2 := by
    rw [negPLogP_eq (by norm_num), Real.negMulLog, one_div, Real.log_inv,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := log_two_pos''.ne'; push_cast; field_simp
  have hz : ∀ i, negPLogP (zw ![1, 1 / 2, 1 / 2] i) = 1 / 2 := fun i => by
    rw [zw, hS]
    fin_cases i
    · simpa using h0
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show (1 / 2 / 2 : ℝ) = 1 / 4 by norm_num, h1]
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [show (1 / 2 / 2 : ℝ) = 1 / 4 by norm_num, h1]
  intro i j; rw [hz, hz]

end InfoTheory.PaperProofs.QubitLocc
