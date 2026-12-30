import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.BinaryReduction
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Lemma2States
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.RepetitionBound

/-!
# Pure-Binary CQ Channel Exact Formula and Classical Overshoot (Theorem 2(2),(3))

This module closes **Handover Item 3** (Theorem 2(2) and Theorem 2(3)):
1. Defines the pure-binary classical–quantum channel `pureBinaryCqChannel c` (`0 < c < 1`)
   encoding `|0⟩ ↦ |ψ₀⟩⟨ψ₀|` and `|1⟩ ↦ |ψ₁⟩⟨ψ₁|` with `|⟨ψ₀|ψ₁⟩| = c`.
2. Computes the exact local BKM ratio `a(q) = 1 - c^2 φ(u(q))` for any pair of pure states
   with overlap `c ∈ (0, 1)` via isometric reduction to `ℂ²` and basis-free trace identities.
3. Proves **Theorem 2(2)**:
   - `theorem2_pureBinary_single`: `η_D(M_c) = c(M_c) = F(1 - c^2)`.
   - `theorem2_pureBinary_nCopy`: `η_D(M_c^{⊗ n}) = c(M_c^{⊗ n}) = F(1 - c^{2n})` for all `n ≥ 1`.
4. Proves **Theorem 2(3)** (`theorem2_pureBinary_overshoot`):
   the exact `(n/2) log n` asymptotic overshoot of `f_n(η_D(M_c))` over `η_D(M_c^{⊗ n})` as
   `δ = 1 - c^2 → 0⁺`.
-/

open scoped Matrix BigOperators Topology ComplexOrder
open MeasureTheory Set Filter InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

/-! ### 1. Pure-Binary CQ Channel Definition -/

/-- The two canonical qubit pure-state vectors with overlap `c ∈ (0, 1)`:
`|ψ₀⟩ = (1, 0)` and `|ψ₁⟩ = (c, √(1 - c²))`. -/
def pureBinaryVec (c : ℝ) : Fin 2 → (Fin 2 → ℂ)
  | 0 => ![1, 0]
  | 1 => ![(c : ℂ), (Real.sqrt (1 - c ^ 2) : ℂ)]

lemma pureBinaryVec_norm_sq (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (x : Fin 2) :
    ∑ i : Fin 2, ‖pureBinaryVec c x i‖ ^ 2 = 1 := by
  fin_cases x
  · simp [pureBinaryVec]
  · simp only [pureBinaryVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Real.sq_sqrt (by nlinarith : 0 ≤ 1 - c ^ 2)]; ring

lemma pureBinaryVec_inner (c : ℝ) :
    star (pureBinaryVec c 0) ⬝ᵥ pureBinaryVec c 1 = (c : ℂ) := by
  simp [pureBinaryVec, dotProduct, Fin.sum_univ_two]

/-- The two canonical qubit pure states with overlap `c ∈ (0, 1)`. -/
def pureBinaryState (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (x : Fin 2) : DensityMatrix 2 :=
  pureState (pureBinaryVec c x) (pureBinaryVec_norm_sq c hc0 hc1 x)

/-- The pure-binary classical–quantum channel `M_c : ℂ² → ℂ²` mapping
`ρ ↦ ρ_{00} |ψ₀⟩⟨ψ₀| + ρ_{11} |ψ₁⟩⟨ψ₁|` with `|⟨ψ₀|ψ₁⟩| = c`. -/
def pureBinaryCqChannel (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) : QuantumChannel 2 2 :=
  cqChannel (pureBinaryState c hc0 hc1)

/-! ### 2. Exact Local BKM Ratio for the Canonical 2×2 Pure-Binary Mixture -/

private lemma binaryMix_etaD_eq_sup_div {d : ℕ} (A B : DensityMatrix d) :
    etaD umegakiRelEntropy (cqChannel ![A, B]) =
      sSup { r : ℝ | ∃ (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1), p ≠ q ∧
        r = (umegakiD (mixDensity p hp0.le hp1.le A B)
              (mixDensity q hq0.le hq1.le A B)).toReal / bernKl p q } := by
  let Sdiv := { r : ℝ | ∃ (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1), p ≠ q ∧
    r = (umegakiD (mixDensity p hp0.le hp1.le A B)
          (mixDensity q hq0.le hq1.le A B)).toReal / bernKl p q }
  have hSdiv_ne : Sdiv.Nonempty :=
    ⟨_, 1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
  have hSdiv_bdd : BddAbove Sdiv := by
    refine ⟨1, ?_⟩
    rintro r ⟨p, q, hp0, hp1, hq0, hq1, hne, rfl⟩
    let ρ2 : DensityMatrix 2 :=
      { mat := diagProbMat ![p, 1 - p]
        posSemidef := Matrix.PosSemidef.diagonal fun i => by
          fin_cases i
          · exact Complex.zero_le_real.mpr (by simp; linarith)
          · exact Complex.zero_le_real.mpr (by simp; linarith)
        trace_one := by simp [diagProbMat, Matrix.trace_diagonal, Fin.sum_univ_two] }
    let σ2 : DensityMatrix 2 :=
      { mat := diagProbMat ![q, 1 - q]
        posSemidef := Matrix.PosSemidef.diagonal fun i => by
          fin_cases i
          · exact Complex.zero_le_real.mpr (by simp; linarith)
          · exact Complex.zero_le_real.mpr (by simp; linarith)
        trace_one := by simp [diagProbMat, Matrix.trace_diagonal, Fin.sum_univ_two] }
    have hρ : applyDensity (cqChannel ![A, B]) ρ2 = mixDensity p hp0.le hp1.le A B := by
      refine densityMatrix_ext ?_
      change (cqChannel ![A, B]).applyMat ρ2.mat = _
      rw [cqChannel_applyMat, Fin.sum_univ_two]
      simp [ρ2, diagProbMat, mixDensity]
    have hσ : applyDensity (cqChannel ![A, B]) σ2 = mixDensity q hq0.le hq1.le A B := by
      refine densityMatrix_ext ?_
      change (cqChannel ![A, B]).applyMat σ2.mat = _
      rw [cqChannel_applyMat, Fin.sum_univ_two]
      simp [σ2, diagProbMat, mixDensity]
    have hbk_pos := bernKl_pos hp0.le hp1.le hq0 hq1 hne
    have hD2 : umegakiD ρ2 σ2 = ENNReal.ofReal (bernKl p q) := by
      change umegakiRelEntropy.D ρ2 σ2 = _
      rw [umegakiRelEntropy.diag_eq_kl _ _ ρ2 σ2 rfl rfl]
      unfold klDivENN bernKl
      have hno : ¬ ∃ b : Fin 2, 0 < ![p, 1 - p] b ∧ ![q, 1 - q] b ≤ 0 := by
        rintro ⟨b, _, hle⟩; fin_cases b <;> simp at hle <;> linarith
      rw [if_neg hno, Fin.sum_univ_two]; rfl
    have hdpi := umegakiD_dpi (cqChannel ![A, B]) ρ2 σ2
    rw [hρ, hσ, hD2] at hdpi
    rw [div_le_one hbk_pos]
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdpi
    rwa [ENNReal.toReal_ofReal hbk_pos.le] at hle
  have hge : sSup Sdiv ≤ etaD umegakiRelEntropy (cqChannel ![A, B]) := by
    refine csSup_le hSdiv_ne ?_
    rintro r ⟨p, q, hp0, hp1, hq0, hq1, hne, rfl⟩
    let ρ2 : DensityMatrix 2 :=
      { mat := diagProbMat ![p, 1 - p]
        posSemidef := Matrix.PosSemidef.diagonal fun i => by
          fin_cases i
          · exact Complex.zero_le_real.mpr (by simp; linarith)
          · exact Complex.zero_le_real.mpr (by simp; linarith)
        trace_one := by simp [diagProbMat, Matrix.trace_diagonal, Fin.sum_univ_two] }
    let σ2 : DensityMatrix 2 :=
      { mat := diagProbMat ![q, 1 - q]
        posSemidef := Matrix.PosSemidef.diagonal fun i => by
          fin_cases i
          · exact Complex.zero_le_real.mpr (by simp; linarith)
          · exact Complex.zero_le_real.mpr (by simp; linarith)
        trace_one := by simp [diagProbMat, Matrix.trace_diagonal, Fin.sum_univ_two] }
    have hρ : applyDensity (cqChannel ![A, B]) ρ2 = mixDensity p hp0.le hp1.le A B := by
      refine densityMatrix_ext ?_
      change (cqChannel ![A, B]).applyMat ρ2.mat = _
      rw [cqChannel_applyMat, Fin.sum_univ_two]; simp [ρ2, diagProbMat, mixDensity]
    have hσ : applyDensity (cqChannel ![A, B]) σ2 = mixDensity q hq0.le hq1.le A B := by
      refine densityMatrix_ext ?_
      change (cqChannel ![A, B]).applyMat σ2.mat = _
      rw [cqChannel_applyMat, Fin.sum_univ_two]; simp [σ2, diagProbMat, mixDensity]
    have hbk_pos := bernKl_pos hp0.le hp1.le hq0 hq1 hne
    have hD2 : umegakiRelEntropy.D ρ2 σ2 = ENNReal.ofReal (bernKl p q) := by
      rw [umegakiRelEntropy.diag_eq_kl _ _ ρ2 σ2 rfl rfl]
      unfold klDivENN bernKl
      have hno : ¬ ∃ b : Fin 2, 0 < ![p, 1 - p] b ∧ ![q, 1 - q] b ≤ 0 := by
        rintro ⟨b, _, hle⟩; fin_cases b <;> simp at hle <;> linarith
      rw [if_neg hno, Fin.sum_univ_two]; rfl
    have hden : (umegakiRelEntropy.D ρ2 σ2).toReal = bernKl p q := by
      rw [hD2, ENNReal.toReal_ofReal hbk_pos.le]
    rw [← hρ, ← hσ, ← hden]
    exact le_csSup (etaD_bddAbove umegakiRelEntropy _)
      ⟨ρ2, σ2, by rw [hD2]; exact ENNReal.ofReal_pos.mpr hbk_pos,
        by rw [hD2]; exact ENNReal.ofReal_lt_top, rfl⟩
  have hle : etaD umegakiRelEntropy (cqChannel ![A, B]) ≤ sSup Sdiv := by
    refine csSup_le (etaD_set_nonempty (by norm_num) _) ?_
    rintro r ⟨ρ, σ, hpos, hfin, rfl⟩
    let p : ℝ := (ρ.mat 0 0).re
    let q : ℝ := (σ.mat 0 0).re
    have hp0 : 0 ≤ p := (posSemidef_diag_entry ρ.posSemidef 0).1
    have hp1_nn : 0 ≤ (ρ.mat 1 1).re := (posSemidef_diag_entry ρ.posSemidef 1).1
    have hp_sum : p + (ρ.mat 1 1).re = 1 := by
      have h := congrArg Complex.re ρ.trace_one
      simpa [Matrix.trace, Fin.sum_univ_two, p] using h
    have hp1 : p ≤ 1 := by linarith
    have hq0 : 0 ≤ q := (posSemidef_diag_entry σ.posSemidef 0).1
    have hq1_nn : 0 ≤ (σ.mat 1 1).re := (posSemidef_diag_entry σ.posSemidef 1).1
    have hq_sum : q + (σ.mat 1 1).re = 1 := by
      have h := congrArg Complex.re σ.trace_one
      simpa [Matrix.trace, Fin.sum_univ_two, q] using h
    have hq1 : q ≤ 1 := by linarith
    have hρ_out : applyDensity (cqChannel ![A, B]) ρ = mixDensity p hp0 hp1 A B := by
      refine densityMatrix_ext ?_
      change (cqChannel ![A, B]).applyMat ρ.mat = _
      rw [cqChannel_applyMat, Fin.sum_univ_two]
      have h0 : ρ.mat 0 0 = (p : ℂ) := Complex.ext rfl (posSemidef_diag_entry ρ.posSemidef 0).2
      have h1 : ρ.mat 1 1 = ((1 - p : ℝ) : ℂ) :=
        Complex.ext (by simp; linarith) (posSemidef_diag_entry ρ.posSemidef 1).2
      simp [mixDensity, h0, h1]
    have hσ_out : applyDensity (cqChannel ![A, B]) σ = mixDensity q hq0 hq1 A B := by
      refine densityMatrix_ext ?_
      change (cqChannel ![A, B]).applyMat σ.mat = _
      rw [cqChannel_applyMat, Fin.sum_univ_two]
      have h0 : σ.mat 0 0 = (q : ℂ) := Complex.ext rfl (posSemidef_diag_entry σ.posSemidef 0).2
      have h1 : σ.mat 1 1 = ((1 - q : ℝ) : ℂ) :=
        Complex.ext (by simp; linarith) (posSemidef_diag_entry σ.posSemidef 1).2
      simp [mixDensity, h0, h1]
    by_cases hpq : p = q
    · have hout_eq : applyDensity (cqChannel ![A, B]) ρ = applyDensity (cqChannel ![A, B]) σ := by
        rw [hρ_out, hσ_out]; refine densityMatrix_ext ?_; simp [mixDensity, hpq]
      rw [hout_eq, (umegakiRelEntropy.eq_zero_iff _ _).mpr rfl, ENNReal.toReal_zero, zero_div]
      obtain ⟨r₀, hr₀⟩ := hSdiv_ne
      rcases hr₀ with ⟨p₀, q₀, hp₀0, hp₀1, hq₀0, hq₀1, hne₀, rfl⟩
      exact le_trans (div_nonneg ENNReal.toReal_nonneg (bernKl_pos hp₀0.le hp₀1.le hq₀0 hq₀1 hne₀).le)
        (le_csSup hSdiv_bdd ⟨p₀, q₀, hp₀0, hp₀1, hq₀0, hq₀1, hne₀, rfl⟩)
    · have hdeph := umegakiD_dpi (dephasingChannel 2) ρ σ
      have hD_deph_lt : umegakiD (applyDensity (dephasingChannel 2) ρ)
          (applyDensity (dephasingChannel 2) σ) < ⊤ := lt_of_le_of_lt hdeph hfin
      have hdeph_ρ : (applyDensity (dephasingChannel 2) ρ).mat = diagProbMat ![p, 1 - p] := by
        change (dephasingChannel 2).applyMat ρ.mat = _
        rw [dephasingChannel_applyMat]
        have hρ1 : (ρ.mat 1 1).re = 1 - p := by
          have h := congrArg Complex.re ρ.trace_one
          simp [Matrix.trace, Fin.sum_univ_two] at h; linarith
        ext i j; fin_cases i <;> fin_cases j <;> simp [diagProbMat, p]
        · exact Complex.ext rfl (posSemidef_diag_entry ρ.posSemidef 0).2
        · exact Complex.ext hρ1 (by simp [(posSemidef_diag_entry ρ.posSemidef 1).2])
      have hdeph_σ : (applyDensity (dephasingChannel 2) σ).mat = diagProbMat ![q, 1 - q] := by
        change (dephasingChannel 2).applyMat σ.mat = _
        rw [dephasingChannel_applyMat]
        have hσ1 : (σ.mat 1 1).re = 1 - q := by
          have h := congrArg Complex.re σ.trace_one
          simp [Matrix.trace, Fin.sum_univ_two] at h; linarith
        ext i j; fin_cases i <;> fin_cases j <;> simp [diagProbMat, q]
        · exact Complex.ext rfl (posSemidef_diag_entry σ.posSemidef 0).2
        · exact Complex.ext hσ1 (by simp [(posSemidef_diag_entry σ.posSemidef 1).2])
      have hkl_deph : umegakiD (applyDensity (dephasingChannel 2) ρ)
          (applyDensity (dephasingChannel 2) σ) = klDivENN ![p, 1 - p] ![q, 1 - q] :=
        umegakiRelEntropy.diag_eq_kl _ _ _ _ hdeph_ρ hdeph_σ
      have hq_pos : 0 < q := by
        by_contra h0
        have hq0' : q = 0 := le_antisymm (not_lt.mp h0) hq0
        have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm (by rwa [hq0'] at hpq))
        have htop : klDivENN ![p, 1 - p] ![q, 1 - q] = ⊤ := by
          unfold klDivENN; rw [if_pos ⟨0, by simpa using hp_pos, by simp [hq0']⟩]
        rw [hkl_deph, htop] at hD_deph_lt; exact lt_irrefl ⊤ hD_deph_lt
      have hq_lt1 : q < 1 := by
        by_contra h1
        have hq1' : q = 1 := le_antisymm hq1 (not_lt.mp h1)
        have hp_lt1 : p < 1 := lt_of_le_of_ne hp1 (by rwa [hq1'] at hpq)
        have htop : klDivENN ![p, 1 - p] ![q, 1 - q] = ⊤ := by
          unfold klDivENN; rw [if_pos ⟨1, by simp; linarith, by simp [hq1']⟩]
        rw [hkl_deph, htop] at hD_deph_lt; exact lt_irrefl ⊤ hD_deph_lt
      have hbk_pos : 0 < bernKl p q := bernKl_pos hp0 hp1 hq_pos hq_lt1 hpq
      have hkl_eq : klDivENN ![p, 1 - p] ![q, 1 - q] = ENNReal.ofReal (bernKl p q) := by
        unfold klDivENN bernKl
        have hno : ¬ ∃ b : Fin 2, 0 < ![p, 1 - p] b ∧ ![q, 1 - q] b ≤ 0 := by
          rintro ⟨b, _, hle⟩; fin_cases b <;> simp at hle <;> linarith
        rw [if_neg hno, Fin.sum_univ_two]; rfl
      have hden_ge : bernKl p q ≤ (umegakiRelEntropy.D ρ σ).toReal := by
        rw [← ENNReal.toReal_ofReal hbk_pos.le, ← hkl_eq, ← hkl_deph]
        exact ENNReal.toReal_mono hfin.ne hdeph
      have hstep : (umegakiRelEntropy.D (applyDensity (cqChannel ![A, B]) ρ)
            (applyDensity (cqChannel ![A, B]) σ)).toReal / (umegakiRelEntropy.D ρ σ).toReal ≤
          (umegakiD (mixDensity p hp0 hp1 A B) (mixDensity q hq0 hq1 A B)).toReal / bernKl p q := by
        rw [hρ_out, hσ_out]
        exact div_le_div_of_nonneg_left ENNReal.toReal_nonneg hbk_pos hden_ge
      refine hstep.trans ?_
      by_cases hp_int : 0 < p ∧ p < 1
      · exact le_csSup hSdiv_bdd ⟨p, q, hp_int.1, hp_int.2, hq_pos, hq_lt1, hpq, rfl⟩
      · refine le_of_forall_pos_le_add fun ε hε => ?_
        have hp_bdry : p = 0 ∨ p = 1 := by
          by_cases h0 : p = 0
          · exact Or.inl h0
          · right; have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
            by_contra h1; exact hp_int ⟨hp_pos, lt_of_le_of_ne hp1 h1⟩
        obtain ⟨p', hp'0, hp'1, hp'ne, hbound⟩ :=
          binaryMix_ratio_perturb_interior A B hp_bdry hq_pos hq_lt1 ε hε
        have hmem : (umegakiD (mixDensity p' hp'0.le hp'1.le A B)
              (mixDensity q hq_pos.le hq_lt1.le A B)).toReal / bernKl p' q ≤ sSup Sdiv :=
          le_csSup hSdiv_bdd ⟨p', q, hp'0, hp'1, hq_pos, hq_lt1, hp'ne, rfl⟩
        linarith
  exact le_antisymm hle hge

private lemma weightedMatrixForm_reindex {r d : ℕ} (e : Fin r ≃ Fin d)
    (w : Fin d → Fin d → ℝ) (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ i j, A i j = B (e i) (e j)) :
    weightedMatrixForm (fun i j => w (e i) (e j)) A = weightedMatrixForm w B := by
  unfold weightedMatrixForm
  simp_rw [h]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← e.sum_comp]

private lemma unitary_reindex_right {r d : ℕ} (e : Fin r ≃ Fin d)
    (M : Matrix (Fin r) (Fin d) ℂ) (hMMh : M * Mᴴ = 1) :
    let W : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j => M i (e j)
    W * Wᴴ = 1 := by
  intro W
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply, Matrix.one_apply]
  have h := congrFun (congrFun hMMh i) j
  rw [Matrix.mul_apply] at h
  rw [← e.sum_comp] at h
  simpa [Matrix.conjTranspose_apply, Matrix.one_apply] using h

private lemma unitary_reindex_left {r d : ℕ} (e : Fin r ≃ Fin d)
    (M : Matrix (Fin r) (Fin d) ℂ) (hMhM : Mᴴ * M = 1) :
    let W : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j => M i (e j)
    Wᴴ * W = 1 := by
  intro W
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply, Matrix.one_apply]
  have h := congrFun (congrFun hMhM (e i)) (e j)
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, e.injective.eq_iff] using h

private lemma conj_reindex {r d : ℕ} (e : Fin r ≃ Fin d)
    (M : Matrix (Fin r) (Fin d) ℂ) (X : Matrix (Fin r) (Fin r) ℂ) (i j : Fin r) :
    let W : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun a b => M a (e b)
    (Wᴴ * X * W) i j = (Mᴴ * X * M) (e i) (e j) := by
  intro W
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, W, Matrix.of_apply]

set_option maxHeartbeats 400000 in
/-- For a strictly positive-definite mixture `S(q) = q A + (1-q) B`, `binaryMixLocalBkm A B`
equals `q * (1 - q) * petzPrimalNormSq bkmMean S(q) hSq (A - B)`. -/
lemma binaryMixLocalBkm_eq_of_posDef {d : ℕ} (A B : DensityMatrix d)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hSq : (mixDensity q hq0.le hq1.le A B).mat.PosDef) :
    binaryMixLocalBkm A B hq0 hq1 =
      q * (1 - q) * petzPrimalNormSq bkmMean (mixDensity q hq0.le hq1.le A B).mat hSq (A.mat - B.mat) := by
  let V := pairSuppIso A B
  have hV_iso : Vᴴ * V = 1 := pairSuppIso_mul_self A B
  -- Since `S(q)` is positive definite, `pairSuppRank A B = d` and `V` is unitary (`V * Vᴴ = 1`).
  have hV_unitary : V * Vᴴ = 1 := by
    have hP : (V * Vᴴ) * (mixDensity q hq0.le hq1.le A B).mat * (V * Vᴴ) =
        (mixDensity q hq0.le hq1.le A B).mat := by
      have hproj := pairSuppIso_proj_eq A B
      simp only [mixDensity, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [hproj.1, hproj.2]
    have h1P : ∀ v : Fin d → ℂ, (1 - V * Vᴴ).mulVec v = 0 := fun v => by
      let w := (1 - V * Vᴴ).mulVec v
      have hP_idem : (V * Vᴴ).mulVec w = 0 := by
        dsimp [w]
        rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one]
        have hsq : (V * Vᴴ) * (V * Vᴴ) = V * Vᴴ := by
          calc (V * Vᴴ) * (V * Vᴴ) = V * (Vᴴ * V) * Vᴴ := by simp only [Matrix.mul_assoc]
            _ = V * Vᴴ := by rw [hV_iso, Matrix.mul_one]
        rw [hsq, sub_self, Matrix.zero_mulVec]
      have hSw : star w ⬝ᵥ (mixDensity q hq0.le hq1.le A B).mat.mulVec w = 0 := by
        rw [← hP, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP_idem,
          Matrix.mulVec_zero, Matrix.mulVec_zero, dotProduct_zero]
      by_contra hw
      exact ((Matrix.posDef_iff_dotProduct_mulVec.mp hSq).2 hw).ne' hSw
    have h0 : 1 - V * Vᴴ = 0 := by
      ext i j
      have := congrFun (h1P (Pi.single j 1)) i
      simpa [Matrix.mulVec_single] using this
    exact (sub_eq_zero.mp h0).symm
  have hrank : pairSuppRank A B = d := by
    have htr : ((Vᴴ * V).trace).re = ((V * Vᴴ).trace).re := by rw [Matrix.trace_mul_comm]
    rw [hV_iso, hV_unitary, Matrix.trace_one, Matrix.trace_one, Fintype.card_fin, Fintype.card_fin] at htr
    exact_mod_cast htr
  unfold binaryMixLocalBkm
  rw [petzPrimalNormSq_real_smul, Real.sq_sqrt (mul_pos hq0 (sub_pos.mpr hq1)).le]
  congr 1
  -- `petzPrimalNormSq` is invariant under unitary conjugation `Vᴴ * · * V` (using `pairSuppRank A B = d`).
  let Sr := (mixDensity q hq0.le hq1.le (pairCorestrictA A B) (pairCorestrictB A B)).mat
  have hSr_eq : Sr = Vᴴ * (mixDensity q hq0.le hq1.le A B).mat * V := by
    simp only [Sr, mixDensity, pairCorestrictA, pairCorestrictB, V,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hXr_eq : (pairCorestrictA A B).mat - (pairCorestrictB A B).mat = Vᴴ * (A.mat - B.mat) * V := by
    simp only [pairCorestrictA, pairCorestrictB, V, Matrix.mul_sub, Matrix.sub_mul]
  let U := hermEigUnitary hSq.isHermitian
  let ev := hSq.isHermitian.eigenvalues
  let e : Fin (pairSuppRank A B) ≃ Fin d := finCongr hrank
  let W : Matrix (Fin (pairSuppRank A B)) (Fin (pairSuppRank A B)) ℂ :=
    Matrix.of fun i j => (Vᴴ * U) i (e j)
  have hW_l : Wᴴ * W = 1 := by
    have hVU : (Vᴴ * U)ᴴ * (Vᴴ * U) = 1 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc V Vᴴ, hV_unitary, Matrix.one_mul, hermEigUnitary_mul_self]
    exact unitary_reindex_left e (Vᴴ * U) hVU
  have hW_r : W * Wᴴ = 1 := by
    have hUV : (Vᴴ * U) * (Vᴴ * U)ᴴ = 1 := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc U Uᴴ, hermEigUnitary_self_mul, Matrix.one_mul, hV_iso]
    exact unitary_reindex_right e (Vᴴ * U) hUV
  have hW_diag : Wᴴ * Sr * W = Matrix.diagonal (fun i => (ev (e i) : ℂ)) := by
    have hdiag_VU : (Vᴴ * U)ᴴ * Sr * (Vᴴ * U) = Matrix.diagonal (fun k => (ev k : ℂ)) := by
      rw [hSr_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc Uᴴ * V * (Vᴴ * (mixDensity q hq0.le hq1.le A B).mat * V) * (Vᴴ * U)
          = Uᴴ * (V * Vᴴ) * (mixDensity q hq0.le hq1.le A B).mat * (V * Vᴴ) * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (mixDensity q hq0.le hq1.le A B).mat * U := by rw [hV_unitary, Matrix.mul_one, Matrix.mul_one]
        _ = Matrix.diagonal (fun k => (ev k : ℂ)) := by
            rw [hermEig_spectral hSq.isHermitian]
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Uᴴ U, hermEigUnitary_mul_self, Matrix.one_mul, Matrix.mul_one]
    ext i j
    rw [conj_reindex e (Vᴴ * U) Sr i j, hdiag_VU]
    simp only [Matrix.diagonal_apply, e.injective.eq_iff]
  unfold petzPrimalNormSq
  rw [weightedMatrixForm_unitary_diag (fun a b => (bkmMean.m a b)⁻¹)
    (pairCorestrictMix_posDef A B hq0 hq1).isHermitian hW_l hW_r (fun i => ev (e i)) hW_diag]
  have hconj : ∀ i j, (Wᴴ * ((pairCorestrictA A B).mat - (pairCorestrictB A B).mat) * W) i j =
      (Uᴴ * (A.mat - B.mat) * U) (e i) (e j) := fun i j => by
    have hVU_X : (Vᴴ * U)ᴴ * ((pairCorestrictA A B).mat - (pairCorestrictB A B).mat) * (Vᴴ * U) =
        Uᴴ * (A.mat - B.mat) * U := by
      rw [hXr_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      calc Uᴴ * V * (Vᴴ * (A.mat - B.mat) * V) * (Vᴴ * U)
          = Uᴴ * (V * Vᴴ) * (A.mat - B.mat) * (V * Vᴴ) * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (A.mat - B.mat) * U := by rw [hV_unitary, Matrix.mul_one, Matrix.mul_one]
    rw [conj_reindex e (Vᴴ * U) _ i j, hVU_X]
  exact weightedMatrixForm_reindex e (fun i j => (bkmMean.m (ev i) (ev j))⁻¹) _ _ hconj

/-- Exact local BKM ratio of the canonical 2×2 pure-binary mixture:
`a(q) = 1 - c^2 φ(u(q))` where `u(q) = √(1 - 4 q (1 - q) (1 - c^2))`. -/
lemma pureBinary2x2_localBkm_eq {c q : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    let u := Real.sqrt (1 - 4 * q * (1 - q) * (1 - c ^ 2))
    binaryMixLocalBkm (pureBinaryState c hc0 hc1 0) (pureBinaryState c hc0 hc1 1) hq0 hq1 =
      1 - c ^ 2 * pureBinaryPhi u := by
  intro u
  let A := pureBinaryState c hc0 hc1 0
  let B := pureBinaryState c hc0 hc1 1
  let S := (mixDensity q hq0.le hq1.le A B).mat
  let H := A.mat - B.mat
  have hs_sq : 1 - c ^ 2 > 0 := by nlinarith
  have hu_sq_eq : u ^ 2 = 1 - 4 * q * (1 - q) * (1 - c ^ 2) :=
    Real.sq_sqrt (by nlinarith [sq_nonneg (2 * q - 1)])
  have hu_ge_c : c ≤ u := by
    have : c ^ 2 ≤ 1 - 4 * q * (1 - q) * (1 - c ^ 2) := by nlinarith [sq_nonneg (2 * q - 1)]
    have := Real.sqrt_le_sqrt this
    rwa [Real.sqrt_sq hc0.le] at this
  have hu_pos : 0 < u := lt_of_lt_of_le hc0 hu_ge_c
  have hu_lt1 : u < 1 := by
    have : 1 - 4 * q * (1 - q) * (1 - c ^ 2) < 1 := by nlinarith [mul_pos hq0 (sub_pos.mpr hq1), hs_sq]
    calc u = Real.sqrt (1 - 4 * q * (1 - q) * (1 - c ^ 2)) := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (by nlinarith [sq_nonneg (2 * q - 1)]) this
      _ = 1 := Real.sqrt_one
  -- Explicit entries of `S` and `H`:
  have hS00 : S 0 0 = ((q + (1 - q) * c ^ 2 : ℝ) : ℂ) := by
    simp only [S, mixDensity, A, B, pureBinaryState, pureState, pureBinaryVec, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
      Complex.star_def, Complex.conj_ofReal, map_one, mul_one]
    push_cast; ring
  have hS01 : S 0 1 = (((1 - q) * c * Real.sqrt (1 - c ^ 2) : ℝ) : ℂ) := by
    simp only [S, mixDensity, A, B, pureBinaryState, pureState, pureBinaryVec, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Complex.star_def, Complex.conj_ofReal, map_zero,
      mul_zero, zero_add]
    push_cast; ring
  have hS10 : S 1 0 = (((1 - q) * c * Real.sqrt (1 - c ^ 2) : ℝ) : ℂ) := by
    simp only [S, mixDensity, A, B, pureBinaryState, pureState, pureBinaryVec, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Complex.star_def, Complex.conj_ofReal, map_one,
      zero_mul, mul_zero, zero_add]
    push_cast; ring
  have hS11 : S 1 1 = (((1 - q) * (1 - c ^ 2) : ℝ) : ℂ) := by
    simp only [S, mixDensity, A, B, pureBinaryState, pureState, pureBinaryVec, Matrix.add_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Complex.star_def, Complex.conj_ofReal, map_zero,
      mul_zero, zero_add]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hs_sq.le]; push_cast; ring
  -- `S` is strictly positive definite (2×2 Hermitian with `S 0 0 > 0` and `det S = q(1-q)(1-c²) > 0`).
  have hS_pd : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨(mixDensity q hq0.le hq1.le A B).posSemidef.isHermitian, fun v hv => ?_⟩
    have hquad : (star v ⬝ᵥ S.mulVec v) =
        ((q : ℂ) * (star (v 0) * v 0) +
         ((1 - q : ℝ) : ℂ) * (star ((c : ℂ) * v 0 + (Real.sqrt (1 - c ^ 2) : ℂ) * v 1) *
           ((c : ℂ) * v 0 + (Real.sqrt (1 - c ^ 2) : ℂ) * v 1))) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hS00, hS01, hS10, hS11,
        Pi.star_apply, Complex.star_def, map_add, map_mul, Complex.conj_ofReal]
      have hsq : (Real.sqrt (1 - c ^ 2) : ℂ) * (Real.sqrt (1 - c ^ 2) : ℂ) = 1 - (c : ℂ) ^ 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hs_sq.le]; push_cast; ring
      push_cast; linear_combination -(((1 - q : ℂ) * (starRingEnd ℂ) (v 1) * v 1)) * hsq
    rw [hquad, star_mul_eq_norm_sq, star_mul_eq_norm_sq, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_add, Complex.zero_lt_real]
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun h => hv (by ext i; fin_cases i <;> assumption)
      simp only [hv0, mul_zero, zero_add, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
      have hpos1 : 0 < ‖(Real.sqrt (1 - c ^ 2) : ℂ) * v 1‖ :=
        norm_pos_iff.mpr (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs_sq).ne') hv1)
      exact mul_pos (sub_pos.mpr hq1) (sq_pos_of_pos hpos1)
    · have hpos0 : 0 < ‖v 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
      nlinarith [sq_nonneg ‖(c : ℂ) * v 0 + (Real.sqrt (1 - c ^ 2) : ℂ) * v 1‖]
  rw [binaryMixLocalBkm_eq_of_posDef A B hq0 hq1 hS_pd]
  -- Spectral invariants of `S`:
  let U := hermEigUnitary hS_pd.isHermitian
  let ev := hS_pd.isHermitian.eigenvalues
  have hS_diag : Uᴴ * S * U = Matrix.diagonal (fun i => (ev i : ℂ)) := by
    rw [hermEig_spectral hS_pd.isHermitian]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hermEigUnitary_mul_self, Matrix.one_mul, Matrix.mul_one]
  have hev_sum : ev 0 + ev 1 = 1 := by
    have htr := (mixDensity q hq0.le hq1.le A B).trace_one
    have h1 : S.trace = ((ev 0 + ev 1 : ℝ) : ℂ) := by
      calc S.trace = (U * Uᴴ * S).trace := by rw [hermEigUnitary_self_mul, Matrix.one_mul]
        _ = (Uᴴ * S * U).trace := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun i => (ev i : ℂ))).trace := by rw [hS_diag]
        _ = ((ev 0 + ev 1 : ℝ) : ℂ) := by simp [Matrix.trace_diagonal, Fin.sum_univ_two]
    have := congrArg Complex.re (h1.symm.trans htr)
    simpa using this
  have hev_prod : ev 0 * ev 1 = q * (1 - q) * (1 - c ^ 2) := by
    have hdetS : S.det = ((q * (1 - q) * (1 - c ^ 2) : ℝ) : ℂ) := by
      rw [Matrix.det_fin_two, hS00, hS01, hS10, hS11]
      have hsq : (Real.sqrt (1 - c ^ 2) : ℂ) * (Real.sqrt (1 - c ^ 2) : ℂ) = 1 - (c : ℂ) ^ 2 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hs_sq.le]; push_cast; ring
      push_cast; linear_combination -((1 - (q : ℂ)) * (c : ℂ)) ^ 2 * hsq
    have hdetD : (Uᴴ * S * U).det = ((ev 0 * ev 1 : ℝ) : ℂ) := by
      rw [hS_diag, Matrix.det_diagonal, Fin.prod_univ_two, Complex.ofReal_mul]
    have hdetU : (Uᴴ * S * U).det = S.det := by
      rw [Matrix.det_mul, Matrix.det_mul, mul_comm Uᴴ.det, mul_assoc S.det, ← Matrix.det_mul,
        hermEigUnitary_mul_self, Matrix.det_one, mul_one]
    have h := congrArg Complex.re (hdetD.symm.trans (hdetU.trans hdetS))
    rw [Complex.ofReal_re, Complex.ofReal_re] at h
    exact h
  have hev_diff_sq : (ev 0 - ev 1) ^ 2 = u ^ 2 := by nlinarith [hu_sq_eq, hev_sum, hev_prod]
  have hev_pos : ∀ i, 0 < ev i := fun i => hS_pd.eigenvalues_pos i
  -- Basis-free trace identities for `K = Uᴴ * H * U`:
  let K := Uᴴ * H * U
  have hK_H : K.IsHermitian := by
    have hH : H.IsHermitian := A.posSemidef.isHermitian.sub B.posSemidef.isHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH.eq, ← Matrix.mul_assoc]
  have hK_tr : K.trace = 0 := by
    have h1 : K.trace = H.trace := by
      calc (Uᴴ * H * U).trace = (U * (Uᴴ * H)).trace := Matrix.trace_mul_comm _ _
        _ = ((U * Uᴴ) * H).trace := by rw [Matrix.mul_assoc]
        _ = H.trace := by rw [hermEigUnitary_self_mul, Matrix.one_mul]
    rw [h1, Matrix.trace_sub, A.trace_one, B.trace_one, sub_self]
  have hK11 : (K 1 1).re = -(K 0 0).re := by
    have h := congrArg Complex.re hK_tr
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Complex.add_re, Complex.zero_re] at h
    linarith
  have hK00_im : (K 0 0).im = 0 := by
    have := congrArg Complex.im (congrFun (congrFun hK_H.eq 0) 0)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this; linarith
  have hK11_im : (K 1 1).im = 0 := by
    have := congrArg Complex.im (congrFun (congrFun hK_H.eq 1) 1)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at this; linarith
  have hK01_eq : Complex.normSq (K 1 0) = Complex.normSq (K 0 1) := by
    have h := congrFun (congrFun hK_H.eq 1) 0
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
    rw [← h, Complex.normSq_conj]
  -- `Tr(S * H) = (2q - 1)(1 - c²)` and `Tr(S * H) = (ev 0 - ev 1) * (K 0 0).re`:
  have hSH_lhs : (S * H).trace.re = (ev 0 - ev 1) * (K 0 0).re := by
    have h1 : (S * H).trace = (Matrix.diagonal (fun i => (ev i : ℂ)) * K).trace := by
      calc (S * H).trace = (U * Uᴴ * (S * H)).trace := by rw [hermEigUnitary_self_mul, Matrix.one_mul]
        _ = (Uᴴ * S * H * U).trace := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm U]; simp only [Matrix.mul_assoc]
        _ = ((Uᴴ * S * U) * (Uᴴ * H * U)).trace := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U Uᴴ, hermEigUnitary_self_mul, Matrix.one_mul]
        _ = (Matrix.diagonal (fun i => (ev i : ℂ)) * K).trace := by rw [hS_diag]
    rw [h1, Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, Matrix.diagonal_mul, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hK11]
    ring
  have hSH_rhs : (S * H).trace.re = (2 * q - 1) * (1 - c ^ 2) := by
    have hH00 : H 0 0 = ((1 - c ^ 2 : ℝ) : ℂ) := by
      simp [H, A, B, pureBinaryState, pureState, pureBinaryVec]; push_cast; ring
    have hH01 : H 0 1 = (-(c * Real.sqrt (1 - c ^ 2) : ℝ) : ℂ) := by
      simp [H, A, B, pureBinaryState, pureState, pureBinaryVec]
    have hH10 : H 1 0 = (-(c * Real.sqrt (1 - c ^ 2) : ℝ) : ℂ) := by
      simp [H, A, B, pureBinaryState, pureState, pureBinaryVec]; push_cast; ring
    have hH11 : H 1 1 = (-(1 - c ^ 2 : ℝ) : ℂ) := by
      simp [H, A, B, pureBinaryState, pureState, pureBinaryVec]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hs_sq.le]; push_cast; ring
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      hS00, hS01, hS10, hS11, hH00, hH01, hH10, hH11]
    have hsq : Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - c ^ 2) = 1 - c ^ 2 := Real.mul_self_sqrt hs_sq.le
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.neg_im, mul_zero, sub_zero, neg_zero]
    rw [show (1 - q) * c * Real.sqrt (1 - c ^ 2) * -(c * Real.sqrt (1 - c ^ 2)) =
      -(1 - q) * c ^ 2 * (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - c ^ 2)) by ring, hsq]
    ring
  have hK00_sq : (K 0 0).re ^ 2 = (2 * q - 1) ^ 2 * (1 - c ^ 2) ^ 2 / u ^ 2 := by
    have h := hSH_lhs.symm.trans hSH_rhs
    have hsq : (ev 0 - ev 1) ^ 2 * (K 0 0).re ^ 2 = (2 * q - 1) ^ 2 * (1 - c ^ 2) ^ 2 := by
      calc (ev 0 - ev 1) ^ 2 * (K 0 0).re ^ 2
          = ((ev 0 - ev 1) * (K 0 0).re) ^ 2 := by ring
        _ = ((2 * q - 1) * (1 - c ^ 2)) ^ 2 := by rw [h]
        _ = (2 * q - 1) ^ 2 * (1 - c ^ 2) ^ 2 := by ring
    rw [hev_diff_sq] at hsq
    field_simp [hu_pos.ne']; linarith
  -- `Tr(H²) = 2(1 - c²)` and `Tr(K²) = 2 (K 0 0).re² + 2 normSq (K 0 1)`:
  have hK2_lhs : (H * H).trace.re = 2 * (K 0 0).re ^ 2 + 2 * Complex.normSq (K 0 1) := by
    have h1 : (H * H).trace = (K * K).trace := by
      calc (H * H).trace = (U * Uᴴ * (H * H)).trace := by rw [hermEigUnitary_self_mul, Matrix.one_mul]
        _ = (Uᴴ * H * H * U).trace := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm U]; simp only [Matrix.mul_assoc]
        _ = ((Uᴴ * H * U) * (Uᴴ * H * U)).trace := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U Uᴴ, hermEigUnitary_self_mul, Matrix.one_mul]
    rw [h1, Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, Complex.add_re]
    have h01 : K 1 0 = star (K 0 1) := by
      have := congrFun (congrFun hK_H.eq 1) 0; simpa [Matrix.conjTranspose_apply] using this.symm
    have hmul01 : (K 0 1 * K 1 0).re = Complex.normSq (K 0 1) := by
      rw [h01, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    have hmul10 : (K 1 0 * K 0 1).re = Complex.normSq (K 0 1) := by
      rw [h01, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
    have h00 : (K 0 0 * K 0 0).re = (K 0 0).re ^ 2 := by
      simp [Complex.mul_re, hK00_im, sq]
    have h11 : (K 1 1 * K 1 1).re = (K 0 0).re ^ 2 := by
      simp [Complex.mul_re, hK11_im, hK11, sq]
    linarith [hmul01, hmul10, h00, h11]
  have hK2_rhs : (H * H).trace.re = 2 * (1 - c ^ 2) := by
    have hH00 : H 0 0 = ((1 - c ^ 2 : ℝ) : ℂ) := by
      simp [H, A, B, pureBinaryState, pureState, pureBinaryVec]; push_cast; ring
    have hH01 : H 0 1 = (-(c * Real.sqrt (1 - c ^ 2) : ℝ) : ℂ) := by
      simp [H, A, B, pureBinaryState, pureState, pureBinaryVec]
    have hH10 : H 1 0 = (-(c * Real.sqrt (1 - c ^ 2) : ℝ) : ℂ) := by
      simp [H, A, B, pureBinaryState, pureState, pureBinaryVec]; push_cast; ring
    have hH11 : H 1 1 = (-(1 - c ^ 2 : ℝ) : ℂ) := by
      simp [H, A, B, pureBinaryState, pureState, pureBinaryVec]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hs_sq.le]; push_cast; ring
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      hH00, hH01, hH10, hH11, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.neg_im, mul_zero, sub_zero, neg_zero]
    have hsq : Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - c ^ 2) = 1 - c ^ 2 := Real.mul_self_sqrt hs_sq.le
    rw [show -(c * Real.sqrt (1 - c ^ 2)) * -(c * Real.sqrt (1 - c ^ 2)) =
      c ^ 2 * (Real.sqrt (1 - c ^ 2) * Real.sqrt (1 - c ^ 2)) by ring, hsq]
    ring
  have hK01_sq : Complex.normSq (K 0 1) = (1 - c ^ 2) * c ^ 2 / u ^ 2 := by
    have h := hK2_lhs.symm.trans hK2_rhs
    have hu_id : u ^ 2 - (2 * q - 1) ^ 2 * (1 - c ^ 2) = c ^ 2 := by nlinarith [hu_sq_eq]
    set x := Complex.normSq (K 0 1)
    rw [hK00_sq] at h
    field_simp [hu_pos.ne'] at h ⊢
    linear_combination h + (1 - c ^ 2) * hu_id
  -- Logarithmic mean of `ev 0` and `ev 1`:
  have hlogMean : (logMean (ev 0) (ev 1))⁻¹ = Real.log ((1 + u) / (1 - u)) / u := by
    have hcases : (ev 0 = (1 + u) / 2 ∧ ev 1 = (1 - u) / 2) ∨
        (ev 0 = (1 - u) / 2 ∧ ev 1 = (1 + u) / 2) := by
      have hsq : (ev 0 - ev 1 - u) * (ev 0 - ev 1 + u) = 0 := by linarith [hev_diff_sq]
      rcases mul_eq_zero.mp hsq with h1 | h2
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    have hlm_val : logMean ((1 + u) / 2) ((1 - u) / 2) = u / Real.log ((1 + u) / (1 - u)) := by
      unfold logMean
      have hne : (1 + u) / 2 ≠ (1 - u) / 2 := by linarith
      rw [if_neg hne, ← Real.log_div (by linarith) (by linarith)]
      have hdiv : (1 + u) / 2 / ((1 - u) / 2) = (1 + u) / (1 - u) := by field_simp
      have hsub : (1 + u) / 2 - (1 - u) / 2 = u := by ring
      rw [hdiv, hsub]
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1, hlm_val, inv_div]
    · rw [h0, h1, logMean_symm, hlm_val, inv_div]
  -- Evaluate `petzPrimalNormSq bkmMean S hS_pd H`:
  have hnorm00 : Complex.normSq (K 0 0) = (K 0 0).re ^ 2 := by
    simp [Complex.normSq_apply, hK00_im, sq]
  have hnorm11 : Complex.normSq (K 1 1) = (K 0 0).re ^ 2 := by
    simp [Complex.normSq_apply, hK11_im, hK11, sq]
  unfold petzPrimalNormSq weightedMatrixForm
  change q * (1 - q) * (∑ i : Fin 2, ∑ j : Fin 2, (logMean (ev i) (ev j))⁻¹ * Complex.normSq (K i j)) = _
  have hlm0 : logMean (ev 0) (ev 0) = ev 0 := by simp [logMean]
  have hlm1 : logMean (ev 1) (ev 1) = ev 1 := by simp [logMean]
  simp only [Fin.sum_univ_two, hlm0, hlm1,
    logMean_symm (ev 1) (ev 0), hnorm00, hnorm11, hK01_eq, hlogMean]
  unfold pureBinaryPhi
  rw [hK00_sq, hK01_sq]
  have hq_pos : 0 < q * (1 - q) := mul_pos hq0 (sub_pos.mpr hq1)
  have hinv_sum : (ev 0)⁻¹ + (ev 1)⁻¹ = 1 / (q * (1 - q) * (1 - c ^ 2)) := by
    field_simp [(hev_pos 0).ne', (hev_pos 1).ne', hq0.ne', (sub_pos.mpr hq1).ne', hs_sq.ne']
    linear_combination q * (1 - q) * (1 - c ^ 2) * hev_sum - hev_prod
  have hfactor : q * (1 - q) * ((ev 0)⁻¹ * ((2 * q - 1) ^ 2 * (1 - c ^ 2) ^ 2 / u ^ 2) +
      Real.log ((1 + u) / (1 - u)) / u * ((1 - c ^ 2) * c ^ 2 / u ^ 2) +
      (Real.log ((1 + u) / (1 - u)) / u * ((1 - c ^ 2) * c ^ 2 / u ^ 2) +
        (ev 1)⁻¹ * ((2 * q - 1) ^ 2 * (1 - c ^ 2) ^ 2 / u ^ 2))) =
      q * (1 - q) * ((ev 0)⁻¹ + (ev 1)⁻¹) * ((2 * q - 1) ^ 2 * (1 - c ^ 2) ^ 2 / u ^ 2) +
      2 * q * (1 - q) * (1 - c ^ 2) * c ^ 2 * Real.log ((1 + u) / (1 - u)) / u ^ 3 := by ring
  rw [hfactor, hinv_sum]
  have hterm1 : q * (1 - q) * (1 / (q * (1 - q) * (1 - c ^ 2))) *
      ((2 * q - 1) ^ 2 * (1 - c ^ 2) ^ 2 / u ^ 2) = (u ^ 2 - c ^ 2) / u ^ 2 := by
    have hu_id1 : (2 * q - 1) ^ 2 * (1 - c ^ 2) = u ^ 2 - c ^ 2 := by
      linear_combination -hu_sq_eq
    have h1 : q * (1 - q) * (1 / (q * (1 - q) * (1 - c ^ 2))) *
        ((2 * q - 1) ^ 2 * (1 - c ^ 2) ^ 2 / u ^ 2) =
        ((2 * q - 1) ^ 2 * (1 - c ^ 2)) / u ^ 2 := by
      field_simp [hq0.ne', (sub_pos.mpr hq1).ne', hs_sq.ne', hu_pos.ne']
    rw [h1, hu_id1]
  have hterm2 : 2 * q * (1 - q) * (1 - c ^ 2) * c ^ 2 * Real.log ((1 + u) / (1 - u)) / u ^ 3 =
      c ^ 2 * ((1 - u ^ 2) / (2 * u ^ 3) * Real.log ((1 + u) / (1 - u))) := by
    have hu_id2 : 4 * q * (1 - q) * (1 - c ^ 2) = 1 - u ^ 2 := by
      linear_combination hu_sq_eq
    calc 2 * q * (1 - q) * (1 - c ^ 2) * c ^ 2 * Real.log ((1 + u) / (1 - u)) / u ^ 3
        = (4 * q * (1 - q) * (1 - c ^ 2)) * c ^ 2 * Real.log ((1 + u) / (1 - u)) / (2 * u ^ 3) := by ring
      _ = (1 - u ^ 2) * c ^ 2 * Real.log ((1 + u) / (1 - u)) / (2 * u ^ 3) := by rw [hu_id2]
      _ = c ^ 2 * ((1 - u ^ 2) / (2 * u ^ 3) * Real.log ((1 + u) / (1 - u))) := by ring
  rw [hterm1, hterm2]
  field_simp [hu_pos.ne']
  ring

/-! ### 3. General Pair of Pure States with Overlap `c ∈ (0, 1)` -/

/-- Any binary cq channel with two pure-state outputs `|ψ₀⟩, |ψ₁⟩` of overlap `|⟨ψ₀|ψ₁⟩| = c ∈ (0, 1)`
has exact contraction coefficient `η_D = F(1 - c^2)`. -/
theorem purePair_cq_etaD_eq {d : ℕ} (ψ₀ ψ₁ : Fin d → ℂ)
    (hψ₀ : ∑ i, ‖ψ₀ i‖ ^ 2 = 1) (hψ₁ : ∑ i, ‖ψ₁ i‖ ^ 2 = 1)
    {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hoverlap : ‖star ψ₀ ⬝ᵥ ψ₁‖ = c) :
    etaD umegakiRelEntropy (cqChannel ![pureState ψ₀ hψ₀, pureState ψ₁ hψ₁]) =
      curvatureF (1 - c ^ 2) := by
  -- Adjust global phase of `ψ₁` so `star ψ₀ ⬝ᵥ ψ₁' = c`:
  let z := star ψ₀ ⬝ᵥ ψ₁
  have hz_ne : z ≠ 0 := by intro h; dsimp [z] at h; rw [h, norm_zero] at hoverlap; linarith
  let α : ℂ := star z / (c : ℂ)
  have hα_norm : ‖α‖ = 1 := by
    simp [α, norm_div, Complex.norm_real, abs_of_pos hc0, z, hoverlap, hc0.ne']
  have hα_mul : star α * α = 1 := by
    rw [star_mul_eq_norm_sq, hα_norm]; simp
  let ψ₁' : Fin d → ℂ := fun i => α * ψ₁ i
  have hψ₁'_norm : ∑ i, ‖ψ₁' i‖ ^ 2 = 1 := by
    simp only [ψ₁', norm_mul, hα_norm, one_mul]; exact hψ₁
  have hψ₁'_state : pureState ψ₁' hψ₁'_norm = pureState ψ₁ hψ₁ := by
    refine densityMatrix_ext ?_
    ext i j
    simp only [pureState, ψ₁', Matrix.of_apply, Complex.star_def, map_mul]
    calc α * ψ₁ i * ((starRingEnd ℂ) α * (starRingEnd ℂ) (ψ₁ j))
        = (star α * α) * (ψ₁ i * star (ψ₁ j)) := by simp only [Complex.star_def]; ring
      _ = ψ₁ i * star (ψ₁ j) := by rw [hα_mul, one_mul]
  have hinner : star ψ₀ ⬝ᵥ ψ₁' = (c : ℂ) := by
    have h1 : star ψ₀ ⬝ᵥ ψ₁' = α * z := by
      simp only [dotProduct, ψ₁', z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    dsimp [α]
    rw [div_mul_eq_mul_div, ← Complex.star_def, star_mul_eq_norm_sq, show ‖z‖ = c from hoverlap,
      Complex.ofReal_pow, sq]
    exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hc0.ne')
  have hψ₀_dot : star ψ₀ ⬝ᵥ ψ₀ = 1 := by
    simp only [dotProduct, Pi.star_apply, star_mul_eq_norm_sq, ← Complex.ofReal_sum, hψ₀, Complex.ofReal_one]
  have hψ₁'_dot : star ψ₁' ⬝ᵥ ψ₁' = 1 := by
    simp only [dotProduct, Pi.star_apply, star_mul_eq_norm_sq, ← Complex.ofReal_sum, hψ₁'_norm, Complex.ofReal_one]
  -- Construct Gram–Schmidt isometry `V : Matrix (Fin d) (Fin 2) ℂ`:
  let s : ℝ := Real.sqrt (1 - c ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hs_sq : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  let e₁ : Fin d → ℂ := fun i => (s⁻¹ : ℂ) * (ψ₁' i - (c : ℂ) * ψ₀ i)
  let V : Matrix (Fin d) (Fin 2) ℂ := Matrix.of fun i j => if j = 0 then ψ₀ i else e₁ i
  have he₁_orth : star ψ₀ ⬝ᵥ e₁ = 0 := by
    have h1 : star ψ₀ ⬝ᵥ e₁ = (s⁻¹ : ℂ) * (star ψ₀ ⬝ᵥ ψ₁' - (c : ℂ) * (star ψ₀ ⬝ᵥ ψ₀)) := by
      simp only [dotProduct, e₁, Pi.star_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hinner, hψ₀_dot, mul_one, sub_self, mul_zero]
  have he₁_norm : star e₁ ⬝ᵥ e₁ = 1 := by
    have hinner' : star ψ₁' ⬝ᵥ ψ₀ = (c : ℂ) := by
      have h := congrArg star hinner
      simpa [dotProduct, map_sum, map_mul, mul_comm] using h
    have h1 : star e₁ ⬝ᵥ e₁ = ((s⁻¹ : ℂ) * (s⁻¹ : ℂ)) *
        (star ψ₁' ⬝ᵥ ψ₁' - (c : ℂ) * (star ψ₁' ⬝ᵥ ψ₀) - (c : ℂ) * (star ψ₀ ⬝ᵥ ψ₁') +
          (c : ℂ) * (c : ℂ) * (star ψ₀ ⬝ᵥ ψ₀)) := by
      simp only [dotProduct, e₁, Pi.star_apply, Complex.star_def, map_mul, map_sub,
        map_inv₀, Complex.conj_ofReal]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, hψ₁'_dot, hinner', hinner, hψ₀_dot]
    have hcs : ((s⁻¹ : ℂ) * (s⁻¹ : ℂ)) * ((1 - (c : ℂ) * (c : ℂ))) = 1 := by
      have : (1 - (c : ℂ) * (c : ℂ)) = ((s * s : ℝ) : ℂ) := by
        rw [show s * s = s ^ 2 from (sq s).symm, hs_sq]; push_cast; ring
      rw [this, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      have : s⁻¹ * s⁻¹ * (s * s) = 1 := by field_simp [hs_pos.ne']
      rw [this, Complex.ofReal_one]
    calc ((s⁻¹ : ℂ) * (s⁻¹ : ℂ)) * (1 - (c : ℂ) * (c : ℂ) - (c : ℂ) * (c : ℂ) + (c : ℂ) * (c : ℂ) * 1)
        = ((s⁻¹ : ℂ) * (s⁻¹ : ℂ)) * (1 - (c : ℂ) * (c : ℂ)) := by ring
      _ = 1 := hcs
  have hV_iso : Vᴴ * V = 1 := by
    ext j k; fin_cases j <;> fin_cases k
    · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, V, dotProduct] using hψ₀_dot
    · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, V, dotProduct] using he₁_orth
    · have h := congrArg star he₁_orth
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, V, dotProduct, map_sum, map_mul, mul_comm] using h
    · simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, V, dotProduct] using he₁_norm
  have hV_A : V * (pureBinaryState c hc0 hc1 0).mat * Vᴴ = (pureState ψ₀ hψ₀).mat := by
    ext i j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, V,
      pureBinaryState, pureState, pureBinaryVec]
  have hV_B : V * (pureBinaryState c hc0 hc1 1).mat * Vᴴ = (pureState ψ₁' hψ₁'_norm).mat := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, V,
      pureBinaryState, pureState, pureBinaryVec, Matrix.of_apply, ↓reduceIte,
      Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, e₁]
    have hsi : (s : ℂ) * (s⁻¹ : ℂ) = 1 := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hs_pos.ne', Complex.ofReal_one]
    have hv_eq : ∀ k : Fin d, ψ₀ k * (c : ℂ) + (s⁻¹ : ℂ) * (ψ₁' k - (c : ℂ) * ψ₀ k) * (s : ℂ) = ψ₁' k := fun k => by
      calc ψ₀ k * (c : ℂ) + (s⁻¹ : ℂ) * (ψ₁' k - (c : ℂ) * ψ₀ k) * (s : ℂ)
          = ψ₀ k * (c : ℂ) + ((s : ℂ) * (s⁻¹ : ℂ)) * (ψ₁' k - (c : ℂ) * ψ₀ k) := by ring
        _ = ψ₁' k := by rw [hsi, one_mul]; ring
    have hv_eq' : ∀ k : Fin d,
        (c : ℂ) * star (ψ₀ k) + (s : ℂ) * star ((s⁻¹ : ℂ) * (ψ₁' k - (c : ℂ) * ψ₀ k)) = star (ψ₁' k) := fun k => by
      have h := congrArg star (hv_eq k)
      simpa [map_add, map_mul, Complex.conj_ofReal, mul_comm] using h
    calc (ψ₀ i * ((c : ℂ) * star (c : ℂ)) + (s⁻¹ : ℂ) * (ψ₁' i - (c : ℂ) * ψ₀ i) * ((s : ℂ) * star (c : ℂ))) * star (ψ₀ j) +
         (ψ₀ i * ((c : ℂ) * star (s : ℂ)) + (s⁻¹ : ℂ) * (ψ₁' i - (c : ℂ) * ψ₀ i) * ((s : ℂ) * star (s : ℂ))) *
           star ((s⁻¹ : ℂ) * (ψ₁' j - (c : ℂ) * ψ₀ j))
        = (ψ₀ i * (c : ℂ) + (s⁻¹ : ℂ) * (ψ₁' i - (c : ℂ) * ψ₀ i) * (s : ℂ)) *
          ((c : ℂ) * star (ψ₀ j) + (s : ℂ) * star ((s⁻¹ : ℂ) * (ψ₁' j - (c : ℂ) * ψ₀ j))) := by
            simp only [Complex.star_def, Complex.conj_ofReal]; ring
      _ = ψ₁' i * star (ψ₁' j) := by rw [hv_eq i, hv_eq' j]
  -- Now `umegakiD` of every mixture matches the 2×2 canonical mixture via `umegakiD_isometry_eq`:
  rw [← hψ₁'_state, binaryMix_etaD_eq_sup_div]
  have hset_eq : { r : ℝ | ∃ (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1), p ≠ q ∧
        r = (umegakiD (mixDensity p hp0.le hp1.le (pureState ψ₀ hψ₀) (pureState ψ₁' hψ₁'_norm))
              (mixDensity q hq0.le hq1.le (pureState ψ₀ hψ₀) (pureState ψ₁' hψ₁'_norm))).toReal / bernKl p q } =
      { r : ℝ | ∃ (p q : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) (hq1 : q < 1), p ≠ q ∧
        r = (umegakiD (mixDensity p hp0.le hp1.le (pureBinaryState c hc0 hc1 0) (pureBinaryState c hc0 hc1 1))
              (mixDensity q hq0.le hq1.le (pureBinaryState c hc0 hc1 0) (pureBinaryState c hc0 hc1 1))).toReal / bernKl p q } := by
    ext r; constructor <;> rintro ⟨p, q, hp0, hp1, hq0, hq1, hne, rfl⟩ <;>
      refine ⟨p, q, hp0, hp1, hq0, hq1, hne, ?_⟩
    · have hD := umegakiD_isometry_eq V hV_iso
        (mixDensity p hp0.le hp1.le (pureBinaryState c hc0 hc1 0) (pureBinaryState c hc0 hc1 1))
        (mixDensity q hq0.le hq1.le (pureBinaryState c hc0 hc1 0) (pureBinaryState c hc0 hc1 1))
        (mixDensity p hp0.le hp1.le (pureState ψ₀ hψ₀) (pureState ψ₁' hψ₁'_norm))
        (mixDensity q hq0.le hq1.le (pureState ψ₀ hψ₀) (pureState ψ₁' hψ₁'_norm))
        (by simp [mixDensity, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hV_A, hV_B])
        (by simp [mixDensity, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hV_A, hV_B])
      rw [hD]
    · have hD := umegakiD_isometry_eq V hV_iso
        (mixDensity p hp0.le hp1.le (pureBinaryState c hc0 hc1 0) (pureBinaryState c hc0 hc1 1))
        (mixDensity q hq0.le hq1.le (pureBinaryState c hc0 hc1 0) (pureBinaryState c hc0 hc1 1))
        (mixDensity p hp0.le hp1.le (pureState ψ₀ hψ₀) (pureState ψ₁' hψ₁'_norm))
        (mixDensity q hq0.le hq1.le (pureState ψ₀ hψ₀) (pureState ψ₁' hψ₁'_norm))
        (by simp [mixDensity, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hV_A, hV_B])
        (by simp [mixDensity, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hV_A, hV_B])
      rw [hD]
  rw [hset_eq, lemma2_sup_div_eq_sup_localBkm]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, 1 / 2, by norm_num, by norm_num, rfl⟩ ?_
    rintro r ⟨q, hq0, hq1, rfl⟩
    rw [pureBinary2x2_localBkm_eq hc0 hc1 hq0 hq1]
    exact pureBinary_localBkm_le_half hc0 hc1 hq0 hq1
  · have hhalf : binaryMixLocalBkm (pureBinaryState c hc0 hc1 0) (pureBinaryState c hc0 hc1 1)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) = curvatureF (1 - c ^ 2) := by
      rw [pureBinary2x2_localBkm_eq hc0 hc1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
      have hu : Real.sqrt (1 - 4 * (1 / 2) * (1 - 1 / 2) * (1 - c ^ 2)) = c := by
        rw [show 1 - 4 * (1 / 2 : ℝ) * (1 - 1 / 2) * (1 - c ^ 2) = c ^ 2 by ring, Real.sqrt_sq hc0.le]
      rw [hu, curvatureF_explicit (by nlinarith) (by nlinarith)]
      have hsqrt : Real.sqrt (1 - (1 - c ^ 2)) = c := by
        rw [show 1 - (1 - c ^ 2) = c ^ 2 by ring, Real.sqrt_sq hc0.le]
      rw [hsqrt]; unfold pureBinaryPhi; field_simp [hc0.ne']; ring
    rw [← hhalf]
    refine le_csSup ⟨1, ?_⟩ ⟨1 / 2, by norm_num, by norm_num, rfl⟩
    rintro r ⟨q, hq0, hq1, rfl⟩
    exact binaryMixLocalBkm_le_one _ _ hq0 hq1

/-! ### 4. Theorem 2(2): Exact Single-Copy and `n`-Copy Pure-Binary CQ Formula -/

/-- **Theorem 2(2) (single-copy):** For the pure-binary cq channel `M_c` with overlap `c ∈ (0, 1)`,
`η_D(M_c) = c(M_c) = F(1 - c^2)`. -/
theorem theorem2_pureBinary_single {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    etaD umegakiRelEntropy (pureBinaryCqChannel c hc0 hc1) = curvatureF (1 - c ^ 2) ∧
    commutingEtaD umegakiRelEntropy (pureBinaryCqChannel c hc0 hc1) = curvatureF (1 - c ^ 2) := by
  have hcomm := cq_etaD_eq_commuting (by norm_num) (pureBinaryState c hc0 hc1)
  have heq : pureBinaryState c hc0 hc1 = ![pureBinaryState c hc0 hc1 0, pureBinaryState c hc0 hc1 1] := by
    ext x i j; fin_cases x <;> rfl
  have hval : etaD umegakiRelEntropy (pureBinaryCqChannel c hc0 hc1) = curvatureF (1 - c ^ 2) := by
    unfold pureBinaryCqChannel
    rw [heq]
    exact purePair_cq_etaD_eq (pureBinaryVec c 0) (pureBinaryVec c 1)
      (pureBinaryVec_norm_sq c hc0 hc1 0) (pureBinaryVec_norm_sq c hc0 hc1 1)
      hc0 hc1 (by rw [pureBinaryVec_inner, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0])
  exact ⟨hval, hcomm.symm.trans hval⟩

/-- Recursive product pure-state vectors `|ψ_x⟩ = ⨂_{i=1}^n |ψ_{x_i}⟩` indexed by `Fin (2 ^ n)`,
matching `channelPower` (`2 ^ (n + 1) = 2 ^ n * 2`) definitionally. -/
def pureBinaryProdVec (c : ℝ) : (n : ℕ) → Fin (2 ^ n) → (Fin (2 ^ n) → ℂ)
  | 0, _ => fun _ => 1
  | n + 1, x =>
    let p := finProdFinEquiv.symm x
    fun j =>
      let q := finProdFinEquiv.symm j
      pureBinaryProdVec c n p.1 q.1 * pureBinaryVec c p.2 q.2

/-- Recursive Hamming distance on `Fin (2 ^ n)`. -/
def hammingDist2 : (n : ℕ) → Fin (2 ^ n) → Fin (2 ^ n) → ℕ
  | 0, _, _ => 0
  | n + 1, x, y =>
    let px := finProdFinEquiv.symm x
    let py := finProdFinEquiv.symm y
    hammingDist2 n px.1 py.1 + (if px.2 = py.2 then 0 else 1)

lemma hammingDist2_le : ∀ (n : ℕ) (x y : Fin (2 ^ n)), hammingDist2 n x y ≤ n
  | 0, _, _ => le_rfl
  | n + 1, x, y => by
    dsimp [hammingDist2]
    have ih := hammingDist2_le n (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1
    split_ifs <;> omega

lemma hammingDist2_pos_of_ne : ∀ (n : ℕ) {x y : Fin (2 ^ n)}, x ≠ y → 0 < hammingDist2 n x y
  | 0, x, y, hne => absurd (Fin.ext (by
      have hx : x.1 < 1 := by simpa using x.2
      have hy : y.1 < 1 := by simpa using y.2
      omega)) hne
  | n + 1, x, y, hne => by
    dsimp [hammingDist2]
    by_cases h2 : (finProdFinEquiv.symm x).2 = (finProdFinEquiv.symm y).2
    · have h1 : (finProdFinEquiv.symm x).1 ≠ (finProdFinEquiv.symm y).1 := fun h =>
        hne (finProdFinEquiv.symm.injective (Prod.ext h h2))
      have ih := hammingDist2_pos_of_ne n h1
      rw [if_pos h2]; omega
    · rw [if_neg h2]; omega

lemma exists_hammingDist2_eq : ∀ n : ℕ, ∃ x y : Fin (2 ^ n), hammingDist2 n x y = n
  | 0 => ⟨0, 0, rfl⟩
  | n + 1 => by
    obtain ⟨x, y, hxy⟩ := exists_hammingDist2_eq n
    refine ⟨finProdFinEquiv (x, 0), finProdFinEquiv (y, 1), ?_⟩
    simp [hammingDist2, hxy]

lemma pureBinaryProdVec_norm_sq (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    ∀ (n : ℕ) (x : Fin (2 ^ n)), ∑ j : Fin (2 ^ n), ‖pureBinaryProdVec c n x j‖ ^ 2 = 1
  | 0, _ => by simp [pureBinaryProdVec]
  | n + 1, x => by
    let p := finProdFinEquiv.symm x
    have h1 : ∑ j : Fin (2 ^ (n + 1)), ‖pureBinaryProdVec c (n + 1) x j‖ ^ 2 =
        ∑ q : Fin (2 ^ n) × Fin 2, ‖pureBinaryProdVec c n p.1 q.1‖ ^ 2 * ‖pureBinaryVec c p.2 q.2‖ ^ 2 := by
      refine Fintype.sum_equiv (finProdFinEquiv (m := 2 ^ n) (n := 2)).symm _ _ fun j => ?_
      simp [pureBinaryProdVec, p, norm_mul, mul_pow]
    rw [h1, Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, pureBinaryVec_norm_sq c hc0 hc1 p.2, mul_one]
    exact pureBinaryProdVec_norm_sq c hc0 hc1 n p.1

lemma pureBinaryProdVec_inner (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    ∀ (n : ℕ) (x y : Fin (2 ^ n)),
      star (pureBinaryProdVec c n x) ⬝ᵥ pureBinaryProdVec c n y = ((c ^ hammingDist2 n x y : ℝ) : ℂ)
  | 0, _, _ => by simp [pureBinaryProdVec, hammingDist2, dotProduct]
  | n + 1, x, y => by
    let px := finProdFinEquiv.symm x
    let py := finProdFinEquiv.symm y
    have h1 : star (pureBinaryProdVec c (n + 1) x) ⬝ᵥ pureBinaryProdVec c (n + 1) y =
        (star (pureBinaryProdVec c n px.1) ⬝ᵥ pureBinaryProdVec c n py.1) *
        (star (pureBinaryVec c px.2) ⬝ᵥ pureBinaryVec c py.2) := by
      unfold dotProduct
      have hsum : ∑ j : Fin (2 ^ (n + 1)), star (pureBinaryProdVec c (n + 1) x) j * pureBinaryProdVec c (n + 1) y j =
          ∑ q : Fin (2 ^ n) × Fin 2,
            (star (pureBinaryProdVec c n px.1 q.1) * pureBinaryProdVec c n py.1 q.1) *
            (star (pureBinaryVec c px.2 q.2) * pureBinaryVec c py.2 q.2) := by
        refine Fintype.sum_equiv (finProdFinEquiv (m := 2 ^ n) (n := 2)).symm _ _ fun j => ?_
        change star (pureBinaryProdVec c n px.1 (finProdFinEquiv.symm j).1 *
            pureBinaryVec c px.2 (finProdFinEquiv.symm j).2) *
          (pureBinaryProdVec c n py.1 (finProdFinEquiv.symm j).1 *
            pureBinaryVec c py.2 (finProdFinEquiv.symm j).2) = _
        rw [star_mul']; ring
      rw [hsum, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by
        dsimp only [Pi.star_apply]; rw [Finset.mul_sum]
    rw [h1, pureBinaryProdVec_inner c hc0 hc1 n px.1 py.1]
    have hlast : star (pureBinaryVec c px.2) ⬝ᵥ pureBinaryVec c py.2 =
        ((c ^ (if px.2 = py.2 then 0 else 1) : ℝ) : ℂ) := by
      generalize px.2 = a
      generalize py.2 = b
      fin_cases a <;> fin_cases b
      · simp [pureBinaryVec, dotProduct, Fin.sum_univ_two]
      · simpa using pureBinaryVec_inner c
      · have h := congrArg star (pureBinaryVec_inner c)
        simpa [dotProduct, map_sum, map_mul, mul_comm] using h
      · have h := pureBinaryVec_norm_sq c hc0 hc1 1
        simp only [Fin.sum_univ_two, dotProduct, Pi.star_apply, star_mul_eq_norm_sq,
          ← Complex.ofReal_add]
        simpa [Fin.sum_univ_two] using congrArg (fun r : ℝ => (r : ℂ)) h
    rw [hlast, ← Complex.ofReal_mul, ← pow_add]; rfl

/-- Product pure state `|ψ_x⟩⟨ψ_x|` for `x ∈ Fin (2 ^ n)`. -/
def pureBinaryProdState (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (n : ℕ) (x : Fin (2 ^ n)) :
    DensityMatrix (2 ^ n) :=
  pureState (pureBinaryProdVec c n x) (pureBinaryProdVec_norm_sq c hc0 hc1 n x)

lemma pureBinaryProdState_succ_mat (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (n : ℕ)
    (x : Fin (2 ^ (n + 1))) :
    (pureBinaryProdState c hc0 hc1 (n + 1) x).mat =
      kronMat (pureBinaryProdState c hc0 hc1 n (finProdFinEquiv.symm x).1).mat
        (pureBinaryState c hc0 hc1 (finProdFinEquiv.symm x).2).mat := by
  ext i j
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := (finProdFinEquiv (m := 2 ^ n) (n := 2)).surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := (finProdFinEquiv (m := 2 ^ n) (n := 2)).surjective j
  change pureBinaryProdVec c (n + 1) x (finProdFinEquiv (i₁, i₂)) *
      star (pureBinaryProdVec c (n + 1) x (finProdFinEquiv (j₁, j₂))) =
    kronMat (pureBinaryProdState c hc0 hc1 n (finProdFinEquiv.symm x).1).mat
      (pureBinaryState c hc0 hc1 (finProdFinEquiv.symm x).2).mat
      (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂))
  rw [kronMat_finProdFinEquiv]
  simp only [pureBinaryProdState, pureBinaryState, pureState, pureBinaryProdVec, Matrix.of_apply,
    Equiv.symm_apply_apply, star_mul']
  ring

private lemma matrix_eq_sum_kron_single {d₁ d₂ : ℕ} (X : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) :
    X = ∑ r : Fin (d₁ * d₂), ∑ s : Fin (d₁ * d₂),
      X r s • kronMat (Matrix.single (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm s).1 (1 : ℂ))
        (Matrix.single (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm s).2 (1 : ℂ)) := by
  ext i j
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := (finProdFinEquiv (m := d₁) (n := d₂)).surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := (finProdFinEquiv (m := d₁) (n := d₂)).surjective j
  rw [Matrix.sum_apply]
  simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kronMat_finProdFinEquiv]
  rw [Finset.sum_eq_single (finProdFinEquiv (i₁, i₂)) _ (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single (finProdFinEquiv (j₁, j₂)) _ (fun h => absurd (Finset.mem_univ _) h)]
  · simp [Matrix.single_apply]
  · intro s _ hs
    obtain ⟨⟨s₁, s₂⟩, rfl⟩ := (finProdFinEquiv (m := d₁) (n := d₂)).surjective s
    simp only [Equiv.symm_apply_apply, Matrix.single_apply]
    by_cases ha : s₁ = j₁
    · subst ha
      have hb : s₂ ≠ j₂ := fun hb => hs (by rw [hb])
      simp [hb, Ne.symm hb]
    · simp [ha, Ne.symm ha]
  · intro r _ hr
    obtain ⟨⟨r₁, r₂⟩, rfl⟩ := (finProdFinEquiv (m := d₁) (n := d₂)).surjective r
    refine Finset.sum_eq_zero fun s _ => ?_
    simp only [Equiv.symm_apply_apply, Matrix.single_apply]
    by_cases ha : r₁ = i₁
    · subst ha
      have hb : r₂ ≠ i₂ := fun hb => hr (by rw [hb])
      simp [hb, Ne.symm hb]
    · simp [ha, Ne.symm ha]

private lemma quantumChannel_applyMat_sum {m₁ m₂ : ℕ} (Φ : QuantumChannel m₁ m₂) {ι : Type*}
    (s : Finset ι) (f : ι → Matrix (Fin m₁) (Fin m₁) ℂ) :
    Φ.applyMat (∑ i ∈ s, f i) = ∑ i ∈ s, Φ.applyMat (f i) := by
  unfold QuantumChannel.applyMat
  simp_rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_comm

private lemma quantumChannel_applyMat_smul {m₁ m₂ : ℕ} (Φ : QuantumChannel m₁ m₂) (c : ℂ)
    (M : Matrix (Fin m₁) (Fin m₁) ℂ) :
    Φ.applyMat (c • M) = c • Φ.applyMat M := by
  unfold QuantumChannel.applyMat
  simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- Tensor product of two cq channels acts identically to the product cq channel. -/
private lemma channelTensor_cqChannel_applyMat {d₁ d₂ e₁ e₂ : ℕ}
    (τ₁ : Fin d₁ → DensityMatrix e₁) (τ₂ : Fin d₂ → DensityMatrix e₂)
    (τ₁₂ : Fin (d₁ * d₂) → DensityMatrix (e₁ * e₂))
    (hτ : ∀ x, (τ₁₂ x).mat = kronMat (τ₁ (finProdFinEquiv.symm x).1).mat
        (τ₂ (finProdFinEquiv.symm x).2).mat)
    (X : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) :
    (channelTensor (cqChannel τ₁) (cqChannel τ₂)).applyMat X =
      (cqChannel τ₁₂).applyMat X := by
  rw [cqChannel_applyMat]
  conv_lhs => rw [matrix_eq_sum_kron_single X]
  rw [quantumChannel_applyMat_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  obtain ⟨⟨r₁, r₂⟩, rfl⟩ := (finProdFinEquiv (m := d₁) (n := d₂)).surjective r
  rw [quantumChannel_applyMat_sum]
  rw [Finset.sum_eq_single (finProdFinEquiv (r₁, r₂)) _ (fun h => absurd (Finset.mem_univ _) h)]
  · rw [quantumChannel_applyMat_smul, channelTensor_applyMat_kron, cqChannel_applyMat, cqChannel_applyMat]
    simp only [Equiv.symm_apply_apply]
    have h1 : (∑ i : Fin d₁, Matrix.single r₁ r₁ (1 : ℂ) i i • (τ₁ i).mat) = (τ₁ r₁).mat := by
      rw [Finset.sum_eq_single r₁
        (fun i _ hi => by simp [Matrix.single_apply, hi, Ne.symm hi])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp [Matrix.single_apply]
    have h2 : (∑ i : Fin d₂, Matrix.single r₂ r₂ (1 : ℂ) i i • (τ₂ i).mat) = (τ₂ r₂).mat := by
      rw [Finset.sum_eq_single r₂
        (fun i _ hi => by simp [Matrix.single_apply, hi, Ne.symm hi])
        (fun h => absurd (Finset.mem_univ _) h)]
      simp [Matrix.single_apply]
    have hτr := hτ (finProdFinEquiv (r₁, r₂))
    simp only [Equiv.symm_apply_apply] at hτr
    rw [h1, h2, ← hτr]
  · intro s _ hs
    obtain ⟨⟨s₁, s₂⟩, rfl⟩ := (finProdFinEquiv (m := d₁) (n := d₂)).surjective s
    rw [quantumChannel_applyMat_smul, channelTensor_applyMat_kron, cqChannel_applyMat, cqChannel_applyMat]
    simp only [Equiv.symm_apply_apply]
    by_cases h1 : r₁ = s₁
    · subst h1
      have h2 : r₂ ≠ s₂ := fun h2 => hs (by rw [h2])
      have hz : (∑ i : Fin d₂, Matrix.single r₂ s₂ (1 : ℂ) i i • (τ₂ i).mat) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have : ¬ (r₂ = i ∧ s₂ = i) := fun ⟨a, b⟩ => h2 (a.trans b.symm)
          simp [Matrix.single_apply, this]
      rw [hz]; ext a b; simp [kronMat]
    · have hz : (∑ i : Fin d₁, Matrix.single r₁ s₁ (1 : ℂ) i i • (τ₁ i).mat) = 0 :=
        Finset.sum_eq_zero fun i _ => by
          have : ¬ (r₁ = i ∧ s₁ = i) := fun ⟨a, b⟩ => h1 (a.trans b.symm)
          simp [Matrix.single_apply, this]
      rw [hz]; ext a b; simp [kronMat]

lemma channelPower_pureBinary_applyMat (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    ∀ (n : ℕ) (X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
      (channelPower (pureBinaryCqChannel c hc0 hc1) n).applyMat X =
        (cqChannel (pureBinaryProdState c hc0 hc1 n)).applyMat X
  | 0, X => by
    change (idQuantumChannel 1).applyMat X = _
    have hid : (idQuantumChannel 1).applyMat X = X := by
      unfold idQuantumChannel QuantumChannel.applyMat
      simp
    rw [hid, cqChannel_applyMat]
    ext i j
    have hi : i = j := Fin.ext (by omega)
    subst hi
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    simp [pureBinaryProdState, pureState, pureBinaryProdVec]
  | n + 1, X => by
    change (channelTensor (channelPower (pureBinaryCqChannel c hc0 hc1) n)
      (pureBinaryCqChannel c hc0 hc1)).applyMat X = _
    have hpow_eq : ∀ Y : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
        (channelPower (pureBinaryCqChannel c hc0 hc1) n).applyMat Y =
          (cqChannel (pureBinaryProdState c hc0 hc1 n)).applyMat Y :=
      channelPower_pureBinary_applyMat c hc0 hc1 n
    have htensor_eq : (channelTensor (channelPower (pureBinaryCqChannel c hc0 hc1) n)
          (pureBinaryCqChannel c hc0 hc1)).applyMat X =
        (channelTensor (cqChannel (pureBinaryProdState c hc0 hc1 n))
          (pureBinaryCqChannel c hc0 hc1)).applyMat X := by
      conv_lhs => rw [matrix_eq_sum_kron_single X]
      conv_rhs => rw [matrix_eq_sum_kron_single X]
      rw [quantumChannel_applyMat_sum, quantumChannel_applyMat_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [quantumChannel_applyMat_sum, quantumChannel_applyMat_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [quantumChannel_applyMat_smul, quantumChannel_applyMat_smul,
        channelTensor_applyMat_kron, channelTensor_applyMat_kron, hpow_eq]
    rw [htensor_eq]
    exact channelTensor_cqChannel_applyMat (pureBinaryProdState c hc0 hc1 n)
      (pureBinaryState c hc0 hc1) (pureBinaryProdState c hc0 hc1 (n + 1))
      (pureBinaryProdState_succ_mat c hc0 hc1 n) X

set_option maxHeartbeats 400000 in
/-- **Theorem 2(2) (`n`-copy):** For every `n ≥ 1` and `c ∈ (0, 1)`,
`η_D(M_c^{⊗ n}) = c(M_c^{⊗ n}) = F(1 - c^{2n})`. -/
theorem theorem2_pureBinary_nCopy {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {n : ℕ} (hn : 1 ≤ n) :
    etaD umegakiRelEntropy (channelPower (pureBinaryCqChannel c hc0 hc1) n) =
      curvatureF (1 - c ^ (2 * n)) ∧
    commutingEtaD umegakiRelEntropy (channelPower (pureBinaryCqChannel c hc0 hc1) n) =
      curvatureF (1 - c ^ (2 * n)) := by
  let τ := pureBinaryProdState c hc0 hc1 n
  have happly_eq : ∀ ρ : DensityMatrix (2 ^ n),
      applyDensity (channelPower (pureBinaryCqChannel c hc0 hc1) n) ρ = applyDensity (cqChannel τ) ρ := fun ρ =>
    densityMatrix_ext (channelPower_pureBinary_applyMat c hc0 hc1 n ρ.mat)
  have heta_eq : etaD umegakiRelEntropy (channelPower (pureBinaryCqChannel c hc0 hc1) n) =
      etaD umegakiRelEntropy (cqChannel τ) := by
    unfold etaD; simp_rw [happly_eq]
  have hcomm_eq : commutingEtaD umegakiRelEntropy (channelPower (pureBinaryCqChannel c hc0 hc1) n) =
      commutingEtaD umegakiRelEntropy (cqChannel τ) := by
    unfold commutingEtaD; simp_rw [happly_eq]
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hc_eq : commutingEtaD umegakiRelEntropy (cqChannel τ) = etaD umegakiRelEntropy (cqChannel τ) :=
    (cq_etaD_eq_commuting h2n τ).symm
  have hval : etaD umegakiRelEntropy (cqChannel τ) = curvatureF (1 - c ^ (2 * n)) := by
    rw [cq_etaD_eq_sup_binary h2n τ]
    have hpair_val : ∀ (x y : Fin (2 ^ n)), x ≠ y →
        etaD umegakiRelEntropy (cqBinaryRestriction τ x y) = curvatureF (1 - c ^ (2 * hammingDist2 n x y)) := by
      intro x y hxy
      have hd_pos : 0 < hammingDist2 n x y := hammingDist2_pos_of_ne n hxy
      have hcd0 : 0 < c ^ hammingDist2 n x y := pow_pos hc0 _
      have hcd1 : c ^ hammingDist2 n x y < 1 := pow_lt_one₀ hc0.le hc1 hd_pos.ne'
      have hpow2 : (c ^ hammingDist2 n x y) ^ 2 = c ^ (2 * hammingDist2 n x y) := by
        rw [← pow_mul, mul_comm]
      have hov : ‖star (pureBinaryProdVec c n x) ⬝ᵥ pureBinaryProdVec c n y‖ = c ^ hammingDist2 n x y := by
        rw [pureBinaryProdVec_inner c hc0 hc1 n x y, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcd0]
      have hres : cqBinaryRestriction τ x y =
          cqChannel ![pureState (pureBinaryProdVec c n x) (pureBinaryProdVec_norm_sq c hc0 hc1 n x),
            pureState (pureBinaryProdVec c n y) (pureBinaryProdVec_norm_sq c hc0 hc1 n y)] := by
        unfold cqBinaryRestriction
        congr 1
        funext i; fin_cases i <;> rfl
      rw [hres]
      have h := purePair_cq_etaD_eq (pureBinaryProdVec c n x) (pureBinaryProdVec c n y)
        (pureBinaryProdVec_norm_sq c hc0 hc1 n x) (pureBinaryProdVec_norm_sq c hc0 hc1 n y)
        hcd0 hcd1 hov
      rwa [hpow2] at h
    obtain ⟨x₀, y₀, hd₀⟩ := exists_hammingDist2_eq n
    have hxy₀ : x₀ ≠ y₀ := by
      intro heq; subst heq
      have h0 : ∀ (m : ℕ) (z : Fin (2 ^ m)), hammingDist2 m z z = 0 := by
        intro m; induction m with
        | zero => intro z; rfl
        | succ k ih => intro z; simp [hammingDist2, ih]
      have := h0 n x₀
      omega
    have hne : { r : ℝ | ∃ x y : Fin (2 ^ n), x ≠ y ∧
        r = etaD umegakiRelEntropy (cqBinaryRestriction τ x y) }.Nonempty :=
      ⟨_, x₀, y₀, hxy₀, rfl⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le hne ?_
      rintro r ⟨x, y, hxy, rfl⟩
      rw [hpair_val x y hxy]
      have hd_le : hammingDist2 n x y ≤ n := hammingDist2_le n x y
      have hcpow : c ^ (2 * n) ≤ c ^ (2 * hammingDist2 n x y) :=
        pow_le_pow_of_le_one hc0.le hc1.le (by omega)
      exact curvatureF_strictMonoOn.monotoneOn
        ⟨by linarith [pow_le_one₀ hc0.le hc1.le (n := 2 * hammingDist2 n x y)],
         by linarith [pow_nonneg hc0.le (2 * hammingDist2 n x y)]⟩
        ⟨by linarith [pow_le_one₀ hc0.le hc1.le (n := 2 * n)],
         by linarith [pow_nonneg hc0.le (2 * n)]⟩
        (by linarith)
    · have hmem : curvatureF (1 - c ^ (2 * n)) ∈
          { r : ℝ | ∃ x y : Fin (2 ^ n), x ≠ y ∧ r = etaD umegakiRelEntropy (cqBinaryRestriction τ x y) } :=
        ⟨x₀, y₀, hxy₀, by rw [hpair_val x₀ y₀ hxy₀, hd₀]⟩
      refine le_csSup ⟨1, ?_⟩ hmem
      rintro r ⟨x, y, _, rfl⟩
      exact etaD_le_one umegakiRelEntropy _ (etaD_set_nonempty (by norm_num) _)
  exact ⟨heta_eq.trans hval, hcomm_eq.trans (hc_eq.trans hval)⟩

/-! ### 5. Theorem 2(3): Asymptotic Classical Overshoot for `M_c^{⊗ n}` -/

/-- **Theorem 2(3) (exact asymptotic classical overshoot):**
For every fixed `n ≥ 2`, setting `c(δ) = √(1 - δ)` so that `δ = 1 - c^2 ∈ (0, 1)`,
as `δ → 0⁺`:
`(f_n(η_D(M_{c(δ)})) - η_D(M_{c(δ)}^{⊗ n})) / δ → (n / 2) log n`. -/
theorem theorem2_pureBinary_overshoot {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun δ : ℝ =>
      if hδ : 0 < δ ∧ δ < 1 then
        let c := Real.sqrt (1 - δ)
        let hc0 : 0 < c := Real.sqrt_pos.mpr (by linarith [hδ.2])
        let hc1 : c < 1 := by
          calc c = Real.sqrt (1 - δ) := rfl
            _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith [hδ.2]) (by linarith [hδ.1])
            _ = 1 := Real.sqrt_one
        (scalarRepetition n (etaD umegakiRelEntropy (pureBinaryCqChannel c hc0 hc1)) -
          etaD umegakiRelEntropy (channelPower (pureBinaryCqChannel c hc0 hc1) n)) / δ
      else 0) (𝓝[>] 0) (𝓝 ((n : ℝ) / 2 * Real.log n)) := by
  refine (pureBinary_overshoot_asymptotic hn).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with δ hδ
  have hδ' : 0 < δ ∧ δ < 1 := hδ
  rw [dite_eq_left hδ']
  let c := Real.sqrt (1 - δ)
  have hc0 : 0 < c := Real.sqrt_pos.mpr (by linarith [hδ.2])
  have hc1 : c < 1 := by
    calc c = Real.sqrt (1 - δ) := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith [hδ.2]) (by linarith [hδ.1])
      _ = 1 := Real.sqrt_one
  have hc_sq : c ^ 2 = 1 - δ := Real.sq_sqrt (by linarith [hδ.2])
  have hsingle := (theorem2_pureBinary_single hc0 hc1).1
  have hncopy := (theorem2_pureBinary_nCopy hc0 hc1 (by omega : 1 ≤ n)).1
  dsimp only
  rw [hsingle, hncopy]
  have h1 : 1 - c ^ 2 = δ := by linarith [hc_sq]
  have h2 : c ^ (2 * n) = (1 - δ) ^ n := by rw [pow_mul, hc_sq]
  rw [h1, h2]

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
