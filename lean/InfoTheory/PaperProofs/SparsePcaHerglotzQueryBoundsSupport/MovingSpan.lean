import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.ExteriorWedge
import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.ShiftMoments
import InfoTheory.PaperProofs.SparsePcaHerglotzQueryBoundsSupport.DyadicEnvelope
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Algebra.MvPolynomial.Equiv

/-! # Lemma 3: Exterior-Wedge Moving Gradient Span Control (Appendix B)

Formalizes:
1. Unconditional proof of `PolynomialZeroSetNull` (zero sets of nonzero polynomials are
   standard-Gaussian null), removing the cited-input assumption from Lemma 1 and Lemma 3.
2. Perturbed full-rank map `F_ε(z, w) = F(z) + ε w`, exterior-wedge polynomial
   `U(x) = ∇(F_ε)_1(x) ∧ ⋯ ∧ ∇(F_ε)_r(x)`, lower bound `‖U(x)‖ ≥ ε^r > 0`, and degree bound
   `deg U ≤ D - r`.
3. Adapted orthonormal basis for the gradient span `V_x` and exact orthogonal projection
   identities for `P_x` and `Q_x = I - P_x` via `ExteriorWedge.bladeInner_interiorMult_wedge_ortho`.
4. Exact multivariate polynomial Taylor expansion `U(z + t s) = ∑_j t^j U_j` and Leibniz-rule
   contraction bound `∑_b ‖ι_{Q e_b} ∂_a U‖² ≤ j ‖∂_a U‖²`.
5. Lemma 3(1) (conditional RMS bounds for `U_j` and `ι_{Q s} U_j`), Lemma 3(2) (uniform path
   control `‖U(z + t s)‖ ≥ ‖U_0‖/2` and `‖P_t s‖ ≤ 2 M` on `G`), and Lemma 3(3)
   (`Pr(G^c) ≤ C_G D M` with `C_G < 8.8 × 10^7`).
-/

open MeasureTheory ProbabilityTheory Real Filter Topology Matrix
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds

noncomputable section

/-! ### Section 1: Unconditional proof of `PolynomialZeroSetNull` -/

private theorem prod_le_prod_ms {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private theorem integrable_sum_ms {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω => ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [integrable_zero]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem integral_sum_ms {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
      (integrable_sum_ms s f fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private theorem continuous_sum_ms {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem totalDegree_prod_le {σ : Type*} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ ℝ) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private theorem gaussianReal_std_singleton (x : ℝ) : gaussianReal 0 1 {x} = 0 := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero]
  rw [withDensity_apply _ (measurableSet_singleton x)]
  simp

private theorem gaussianReal_std_finset (s : Finset ℝ) : gaussianReal 0 1 (s : Set ℝ) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.coe_insert, Set.insert_eq, measure_union_null (gaussianReal_std_singleton x) ih]

theorem polynomialZeroSetNull_holds : PolynomialZeroSetNull := by
  intro d
  induction d with
  | zero =>
    intro g hg
    have hdeg : g.totalDegree = 0 := by
      rw [MvPolynomial.totalDegree]
      refine le_antisymm ?_ (Nat.zero_le _)
      refine Finset.sup_le fun s _ => ?_
      have hs0 : s = 0 := by ext i; exact Fin.elim0 i
      simp [hs0]
    have hconst : g = MvPolynomial.C (g.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
    have hc0 : g.coeff 0 ≠ 0 := by
      intro h; apply hg; rw [hconst, h, map_zero]
    have hempty : {z : Fin 0 → ℝ | MvPolynomial.eval z g = 0} = ∅ := by
      ext z; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rw [hconst, MvPolynomial.eval_C]; exact hc0
    rw [hempty, measure_empty]
  | succ d ih =>
    intro g hg
    let P : Polynomial (MvPolynomial (Fin d) ℝ) := MvPolynomial.finSuccEquiv ℝ d g
    have hPne : P ≠ 0 := by
      intro h; apply hg
      exact (MvPolynomial.finSuccEquiv ℝ d).injective (by simpa [P] using h)
    have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
    have hnull_lc : gaussVec d {y : Fin d → ℝ | MvPolynomial.eval y P.leadingCoeff = 0} = 0 :=
      ih P.leadingCoeff hlc
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) 0
    have hmp : MeasurePreserving e (gaussVec (d + 1)) ((gaussianReal 0 1).prod (gaussVec d)) := by
      simpa [gaussVec, e] using
        measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) => gaussianReal 0 1) 0
    have hset_eq : {z : Fin (d + 1) → ℝ | MvPolynomial.eval z g = 0} =
        e ⁻¹' {p : ℝ × (Fin d → ℝ) | MvPolynomial.eval (e.symm p) g = 0} := by
      ext z; simp
    have hmeas_S : MeasurableSet {p : ℝ × (Fin d → ℝ) | MvPolynomial.eval (e.symm p) g = 0} := by
      have hcont : Continuous (fun p : ℝ × (Fin d → ℝ) => MvPolynomial.eval (e.symm p) g) := by
        have he_cont : Continuous (fun p : ℝ × (Fin d → ℝ) => e.symm p) := by
          refine continuous_pi fun i => ?_
          refine Fin.cases ?_ ?_ i
          · simpa [e] using continuous_fst
          · intro j
            have h1 : (fun p : ℝ × (Fin d → ℝ) => e.symm p j.succ) = fun p => p.2 j := by
              ext p; simp [e]
            rw [h1]
            exact (continuous_apply j).comp continuous_snd
        exact (MvPolynomial.continuous_eval g).comp he_cont
      exact isClosed_eq hcont continuous_const |>.measurableSet
    rw [hset_eq, hmp.measure_preimage hmeas_S.nullMeasurableSet]
    rw [Measure.prod_apply_symm hmeas_S]
    have hae : ∀ᵐ y ∂(gaussVec d),
        gaussianReal 0 1 ((fun x => (x, y)) ⁻¹' {p : ℝ × (Fin d → ℝ) | MvPolynomial.eval (e.symm p) g = 0}) = 0 := by
      have hae_lc : ∀ᵐ y ∂(gaussVec d), MvPolynomial.eval y P.leadingCoeff ≠ 0 := by
        rw [ae_iff]; simpa [not_not] using hnull_lc
      filter_upwards [hae_lc] with y hy
      let q : Polynomial ℝ := P.map (MvPolynomial.eval y)
      have hq_ne : q ≠ 0 := by
        intro hq0
        have hcoeff := congr_arg (fun r : Polynomial ℝ => r.coeff P.natDegree) hq0
        simp only [q, Polynomial.coeff_map, Polynomial.coeff_zero] at hcoeff
        exact hy hcoeff
      have hsub : ((fun x => (x, y)) ⁻¹' {p : ℝ × (Fin d → ℝ) | MvPolynomial.eval (e.symm p) g = 0}) ⊆
          (q.roots.toFinset : Set ℝ) := by
        intro x hx
        simp only [Set.mem_preimage, Set.mem_setOf_eq] at hx
        have heval : q.eval x = MvPolynomial.eval (e.symm (x, y)) g := by
          have hcons : e.symm (x, y) = Fin.cons x y := by
            ext i; refine Fin.cases ?_ ?_ i <;> simp [e]
          rw [hcons, Polynomial.eval_map]
          -- Prove `Polynomial.eval₂ (MvPolynomial.eval y) x (MvPolynomial.finSuccEquiv ℝ d g) = MvPolynomial.eval (Fin.cons x y) g`
          have hev_cons : ∀ r : MvPolynomial (Fin (d + 1)) ℝ,
              Polynomial.eval₂ (MvPolynomial.eval y) x (MvPolynomial.finSuccEquiv ℝ d r) =
                MvPolynomial.eval (Fin.cons x y) r := by
            intro r
            induction r using MvPolynomial.induction_on with
            | C c =>
              have hC : MvPolynomial.finSuccEquiv ℝ d (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) :=
                (MvPolynomial.finSuccEquiv ℝ d).commutes c
              simp [hC]
            | add r₁ r₂ ih₁ ih₂ => simp [map_add, Polynomial.eval₂_add, ih₁, ih₂]
            | mul_X r₁ i ih =>
              refine Fin.cases ?_ ?_ i
              · simp [map_mul, MvPolynomial.finSuccEquiv_X_zero, Polynomial.eval₂_mul, ih]
              · intro j; simp [map_mul, MvPolynomial.finSuccEquiv_X_succ, Polynomial.eval₂_mul, ih]
          exact hev_cons g
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot, heval]
        exact hx
      exact measure_mono_null hsub (gaussianReal_std_finset q.roots.toFinset)
    rw [lintegral_congr_ae hae, lintegral_zero]

/-! ### Section 2: Perturbed map `F_ε`, exterior wedge `U`, and moving projection `P_x, Q_x` -/

/-- The perturbed polynomial map `F_ε(z, w) = (f_1(z) + ε w_1, ..., f_r(z) + ε w_r)`. -/
def feps {d r' : ℕ} (ε : ℝ) (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ) :
    Fin (r' + 1) → MvPolynomial (Fin (d + (r' + 1))) ℝ :=
  fun i => MvPolynomial.rename (Fin.castAdd (r' + 1)) (f i) +
    MvPolynomial.C ε * MvPolynomial.X (Fin.natAdd d i)

/-- Partial derivative `∂_a (F_ε)_i`. -/
def gradFeps {d r' : ℕ} (ε : ℝ) (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    (i : Fin (r' + 1)) (a : Fin (d + (r' + 1))) : MvPolynomial (Fin (d + (r' + 1))) ℝ :=
  MvPolynomial.pderiv a (feps ε f i)

/-- Evaluation of `∇(F_ε)_i(x)` as a vector in `ℝ^{d + r}`. -/
def gradFepsEval {d r' : ℕ} (ε : ℝ) (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    (x : Fin (d + (r' + 1)) → ℝ) (i : Fin (r' + 1)) : Fin (d + (r' + 1)) → ℝ :=
  fun a => MvPolynomial.eval x (gradFeps ε f i a)

/-- Exterior-wedge polynomial `U(x) = ∇(F_ε)_1(x) ∧ ⋯ ∧ ∇(F_ε)_r(x)` in Plücker coordinates. -/
def Uwedge {d r' : ℕ} (ε : ℝ) (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ) :
    BladeIdx (d + (r' + 1)) (r' + 1) → MvPolynomial (Fin (d + (r' + 1))) ℝ :=
  fun I => Matrix.det (Matrix.of fun (i k : Fin (r' + 1)) => gradFeps ε f i (I.1 k))

/-- Evaluation of `U(x)` in Plücker coordinates. -/
def UwedgeEval {d r' : ℕ} (ε : ℝ) (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    (x : Fin (d + (r' + 1)) → ℝ) : BladeIdx (d + (r' + 1)) (r' + 1) → ℝ :=
  fun I => MvPolynomial.eval x (Uwedge ε f I)

theorem gradFeps_natAdd {d r' : ℕ} (ε : ℝ) (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    (i b : Fin (r' + 1)) :
    gradFeps ε f i (Fin.natAdd d b) = if i = b then MvPolynomial.C ε else 0 := by
  unfold gradFeps feps
  rw [map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add, MvPolynomial.pderiv_X]
  have h0 : MvPolynomial.pderiv (Fin.natAdd d b)
      (MvPolynomial.rename (Fin.castAdd (r' + 1)) (f i)) = 0 := by
    refine MvPolynomial.pderiv_eq_zero_of_notMem_vars ?_
    intro hmem
    have hvars := MvPolynomial.vars_rename (Fin.castAdd (r' + 1)) (f i) hmem
    rcases Finset.mem_image.mp hvars with ⟨a, _, ha⟩
    have hlt : (Fin.castAdd (r' + 1) a).val < d := a.isLt
    have hge : d ≤ (Fin.natAdd d b).val := Nat.le_add_right d b.val
    rw [ha] at hlt; omega
  rw [h0, zero_add]
  by_cases hib : i = b
  · subst hib; simp
  · have hne : Fin.natAdd d i ≠ Fin.natAdd d b := fun h => hib (Fin.ext (by
      have := congr_arg Fin.val h; simp only [Fin.val_natAdd] at this; omega))
    simp [hib, hne]

theorem gradFeps_totalDegree_le {d r' : ℕ} (ε : ℝ) (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    (i : Fin (r' + 1)) (a : Fin (d + (r' + 1))) :
    (gradFeps ε f i a).totalDegree ≤ (f i).totalDegree - 1 := by
  unfold gradFeps feps
  rw [map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add, MvPolynomial.pderiv_X]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_pderiv_le a _).trans ?_
    have hren : (MvPolynomial.rename (Fin.castAdd (r' + 1)) (f i)).totalDegree ≤ (f i).totalDegree :=
      MvPolynomial.totalDegree_rename_le _ _
    omega
  · by_cases h : Fin.natAdd d i = a
    · simp [h]
    · simp [h]

theorem UwedgeEval_eq_wedge {d r' : ℕ} (ε : ℝ) (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    (x : Fin (d + (r' + 1)) → ℝ) :
    UwedgeEval ε f x = wedge (gradFepsEval ε f x) := by
  ext I
  unfold UwedgeEval Uwedge wedge gradFepsEval
  rw [RingHom.map_det]
  congr 1

/-- The Plücker multi-index `(d, d+1, ..., d+r')` corresponding to `e_{d+1} ∧ ⋯ ∧ e_{d+r}`. -/
def tailBladeIdx (d r' : ℕ) : BladeIdx (d + (r' + 1)) (r' + 1) :=
  ⟨fun k => Fin.natAdd d k, fun _ _ h => Nat.add_lt_add_left h d⟩

theorem UwedgeEval_tail {d r' : ℕ} (ε : ℝ) (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    (x : Fin (d + (r' + 1)) → ℝ) :
    UwedgeEval ε f x (tailBladeIdx d r') = ε ^ (r' + 1) := by
  rw [UwedgeEval_eq_wedge]
  unfold wedge gradFepsEval tailBladeIdx
  have hmat : Matrix.of (fun i k : Fin (r' + 1) =>
      MvPolynomial.eval x (gradFeps ε f i (Fin.natAdd d k))) =
      Matrix.diagonal (fun _ : Fin (r' + 1) => ε) := by
    ext i k
    simp only [Matrix.of_apply, gradFeps_natAdd, Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [hmat, Matrix.det_diagonal, Finset.prod_const, Finset.card_fin]

theorem bladeNormSq_UwedgeEval_ge {d r' : ℕ} (ε : ℝ) (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    (x : Fin (d + (r' + 1)) → ℝ) :
    ε ^ (2 * (r' + 1)) ≤ bladeNormSq (UwedgeEval ε f x) := by
  unfold bladeNormSq
  calc ε ^ (2 * (r' + 1)) = (ε ^ (r' + 1)) ^ 2 := by rw [mul_comm, pow_mul]
    _ = (UwedgeEval ε f x (tailBladeIdx d r')) ^ 2 := by rw [UwedgeEval_tail]
    _ ≤ ∑ I : BladeIdx (d + (r' + 1)) (r' + 1), (UwedgeEval ε f x I) ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

theorem bladeNormSq_UwedgeEval_pos {d r' : ℕ} {ε : ℝ} (hε : 0 < ε)
    (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ) (x : Fin (d + (r' + 1)) → ℝ) :
    0 < bladeNormSq (UwedgeEval ε f x) :=
  lt_of_lt_of_le (pow_pos hε _) (bladeNormSq_UwedgeEval_ge ε f x)

theorem vecNorm_Uwedge_eq {d r' : ℕ} (ε : ℝ) (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    (x : Fin (d + (r' + 1)) → ℝ) :
    vecNorm (Uwedge ε f) x = Real.sqrt (bladeNormSq (UwedgeEval ε f x)) := rfl

theorem totalDegree_Uwedge_le {d r' D : ℕ} (ε : ℝ) (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    (hf1 : ∀ i, 1 ≤ (f i).totalDegree) (hsum : ∑ i, (f i).totalDegree ≤ D)
    (I : BladeIdx (d + (r' + 1)) (r' + 1)) :
    (Uwedge ε f I).totalDegree ≤ D - (r' + 1) := by
  unfold Uwedge
  rw [Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ _ => ?_)
  have hsmul : (Equiv.Perm.sign σ • ∏ i : Fin (r' + 1), gradFeps ε f (σ i) (I.1 i)).totalDegree ≤
      (∏ i : Fin (r' + 1), gradFeps ε f (σ i) (I.1 i)).totalDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  refine hsmul.trans ((totalDegree_prod_le _ _).trans ?_)
  calc ∑ i : Fin (r' + 1), (gradFeps ε f (σ i) (I.1 i)).totalDegree
      ≤ ∑ i : Fin (r' + 1), ((f (σ i)).totalDegree - 1) :=
        Finset.sum_le_sum fun i _ => gradFeps_totalDegree_le ε f (σ i) (I.1 i)
    _ = ∑ i : Fin (r' + 1), ((f i).totalDegree - 1) :=
        Equiv.sum_comp σ (fun i => (f i).totalDegree - 1)
    _ = (∑ i : Fin (r' + 1), (f i).totalDegree) - (r' + 1) := by
        have hadd : (∑ i : Fin (r' + 1), ((f i).totalDegree - 1)) + (r' + 1) =
            ∑ i : Fin (r' + 1), (f i).totalDegree := by
          calc _ = ∑ i : Fin (r' + 1), ((f i).totalDegree - 1) + ∑ _i : Fin (r' + 1), 1 := by simp
            _ = ∑ i : Fin (r' + 1), ((f i).totalDegree - 1 + 1) := (Finset.sum_add_distrib).symm
            _ = ∑ i : Fin (r' + 1), (f i).totalDegree :=
                Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hf1 i)
        omega
    _ ≤ D - (r' + 1) := Nat.sub_le_sub_right hsum _

/-- Moving orthogonal projection `P_x s` onto `V_x = span {∇(F_ε)_i(x)}`, defined directly
via Plücker coordinates (Eq. (12) of the paper). -/
def projV {d r' : ℕ} (ε : ℝ) (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    (x : Fin (d + (r' + 1)) → ℝ) (s : Fin (d + (r' + 1)) → ℝ) : Fin (d + (r' + 1)) → ℝ :=
  fun a => bladeInner (interiorMult (Pi.single a 1) (UwedgeEval ε f x))
    (interiorMult s (UwedgeEval ε f x)) / bladeNormSq (UwedgeEval ε f x)

/-- Complementary orthogonal projection `Q_x s = s - P_x s`. -/
def Qproj {d r' : ℕ} (ε : ℝ) (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    (x : Fin (d + (r' + 1)) → ℝ) (s : Fin (d + (r' + 1)) → ℝ) : Fin (d + (r' + 1)) → ℝ :=
  fun a => s a - projV ε f x s a

set_option maxHeartbeats 400000 in
/-- Existence of an orthogonal matrix `O` adapted to `V_x = span {∇(F_ε)_i(x)}`:
its first `r'+1` columns form an ONB of `V_x`, and `∇(F_ε)_i(x)` is a linear combination of them. -/
theorem exists_adapted_onb_gradFeps {d r' : ℕ} {ε : ℝ} (hε : 0 < ε)
    (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ) (x : Fin (d + (r' + 1)) → ℝ) :
    ∃ (O : Matrix (Fin (d + (r' + 1))) (Fin (d + (r' + 1))) ℝ)
      (C : Matrix (Fin (r' + 1)) (Fin (r' + 1)) ℝ),
      Oᵀ * O = 1 ∧
      (∀ i a, gradFepsEval ε f x i a =
        ∑ k : Fin (r' + 1), C i k * O a (Fin.castLE (Nat.le_add_left (r' + 1) d) k)) ∧
      Matrix.det C ≠ 0 := by
  let N := d + (r' + 1)
  have hle : r' + 1 ≤ N := Nat.le_add_left (r' + 1) d
  let vE : Fin (r' + 1) → EuclideanSpace ℝ (Fin N) :=
    fun i => WithLp.toLp 2 (gradFepsEval ε f x i)
  have hv_linind : LinearIndependent ℝ vE := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hcoord := congr_arg (fun u : EuclideanSpace ℝ (Fin N) => u.ofLp (Fin.natAdd d i)) hc
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_zero, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vE, gradFepsEval, gradFeps_natAdd] at hcoord
    have hsimp : ∑ j : Fin (r' + 1), c j * MvPolynomial.eval x (if j = i then MvPolynomial.C ε else 0) =
        c i * ε := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsimp] at hcoord
    exact (mul_eq_zero.mp hcoord).resolve_right hε.ne'
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := Submodule.span ℝ (Set.range vE)
  have hdimV : Module.finrank ℝ V = r' + 1 := by
    rw [finrank_span_eq_card hv_linind, Fintype.card_fin]
  have hdimW : Module.finrank ℝ (Vᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) = d := by
    have hadd := Submodule.finrank_add_finrank_orthogonal V
    rw [hdimV, finrank_euclideanSpace_fin] at hadd
    omega
  let bV0 := stdOrthonormalBasis ℝ V
  let bW0 := stdOrthonormalBasis ℝ (Vᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin N)))
  let eV : Fin (r' + 1) ≃ Fin (Module.finrank ℝ V) := finCongr hdimV.symm
  let eW : Fin d ≃ Fin (Module.finrank ℝ (Vᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin N)))) := finCongr hdimW.symm
  let bV : OrthonormalBasis (Fin (r' + 1)) ℝ V := bV0.reindex eV.symm
  let bW : OrthonormalBasis (Fin d) ℝ (Vᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) := bW0.reindex eW.symm
  let colVec : Fin N → EuclideanSpace ℝ (Fin N) := fun j =>
    if hj : j.val < r' + 1 then (bV ⟨j.val, hj⟩ : EuclideanSpace ℝ (Fin N))
    else (bW ⟨j.val - (r' + 1), by have := j.isLt; omega⟩ : EuclideanSpace ℝ (Fin N))
  have hcol_ortho : Orthonormal ℝ colVec := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    by_cases h1 : j₁.val < r' + 1 <;> by_cases h2 : j₂.val < r' + 1
    · simp only [colVec, dif_pos h1, dif_pos h2]
      have h := orthonormal_iff_ite.mp bV.orthonormal ⟨j₁.val, h1⟩ ⟨j₂.val, h2⟩
      have hinner_eq : @inner ℝ (EuclideanSpace ℝ (Fin N)) _ (bV ⟨j₁.val, h1⟩ : EuclideanSpace ℝ (Fin N))
          (bV ⟨j₂.val, h2⟩ : EuclideanSpace ℝ (Fin N)) = @inner ℝ V _ (bV ⟨j₁.val, h1⟩) (bV ⟨j₂.val, h2⟩) := rfl
      rw [hinner_eq, h]
      by_cases heq : j₁ = j₂
      · subst heq; simp
      · have hne : (⟨j₁.val, h1⟩ : Fin (r' + 1)) ≠ ⟨j₂.val, h2⟩ := fun hh =>
          heq (Fin.ext (congr_arg (fun t : Fin (r' + 1) => t.val) hh))
        simp [heq, hne]
    · simp only [colVec, dif_pos h1, dif_neg h2]
      have hne : j₁ ≠ j₂ := fun hh => h2 (hh ▸ h1)
      rw [if_neg hne]
      exact Submodule.inner_right_of_mem_orthogonal (bV ⟨j₁.val, h1⟩).2
        (bW ⟨j₂.val - (r' + 1), by have := j₂.isLt; omega⟩).2
    · simp only [colVec, dif_neg h1, dif_pos h2]
      have hne : j₁ ≠ j₂ := fun hh => h1 (hh ▸ h2)
      rw [if_neg hne]
      exact Submodule.inner_left_of_mem_orthogonal (bV ⟨j₂.val, h2⟩).2
        (bW ⟨j₁.val - (r' + 1), by have := j₁.isLt; omega⟩).2
    · simp only [colVec, dif_neg h1, dif_neg h2]
      have h := orthonormal_iff_ite.mp bW.orthonormal
        ⟨j₁.val - (r' + 1), by have := j₁.isLt; omega⟩ ⟨j₂.val - (r' + 1), by have := j₂.isLt; omega⟩
      have hinner_eq : @inner ℝ (EuclideanSpace ℝ (Fin N)) _
          (bW ⟨j₁.val - (r' + 1), by have := j₁.isLt; omega⟩ : EuclideanSpace ℝ (Fin N))
          (bW ⟨j₂.val - (r' + 1), by have := j₂.isLt; omega⟩ : EuclideanSpace ℝ (Fin N)) =
          @inner ℝ (Vᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin N))) _
            (bW ⟨j₁.val - (r' + 1), by have := j₁.isLt; omega⟩)
            (bW ⟨j₂.val - (r' + 1), by have := j₂.isLt; omega⟩) := rfl
      rw [hinner_eq, h]
      by_cases heq : j₁ = j₂
      · subst heq; simp
      · have hne : (⟨j₁.val - (r' + 1), by have := j₁.isLt; omega⟩ : Fin d) ≠
            ⟨j₂.val - (r' + 1), by have := j₂.isLt; omega⟩ := fun hh =>
          heq (Fin.ext (by
            have hv := congr_arg (fun t : Fin d => t.val) hh
            dsimp only at hv
            have : r' + 1 ≤ j₁.val := Nat.le_of_not_lt h1
            have : r' + 1 ≤ j₂.val := Nat.le_of_not_lt h2
            omega))
        simp [heq, hne]
  let O : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun a j => (colVec j).ofLp a
  have hO : Oᵀ * O = 1 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, O, Matrix.of_apply]
    have hinner := orthonormal_iff_ite.mp hcol_ortho j₁ j₂
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hinner
    rw [← hinner]
    refine Finset.sum_congr rfl fun a _ => by rw [star_trivial, mul_comm]
  let C : Matrix (Fin (r' + 1)) (Fin (r' + 1)) ℝ :=
    Matrix.of fun i k => bV.repr ⟨vE i, Submodule.subset_span ⟨i, rfl⟩⟩ k
  have hrep : ∀ i a, gradFepsEval ε f x i a =
      ∑ k : Fin (r' + 1), C i k * O a (Fin.castLE hle k) := by
    intro i a
    have hsum := bV.sum_repr ⟨vE i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hval := congr_arg (fun u : V => (u : EuclideanSpace ℝ (Fin N)).ofLp a) hsum
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, WithLp.ofLp_sum, WithLp.ofLp_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
    change (vE i).ofLp a = _
    rw [← hval]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [C, O, Matrix.of_apply, colVec, Fin.coe_castLE, dif_pos k.isLt, Fin.eta]
  have hdetC : Matrix.det C ≠ 0 := by
    intro hdet0
    have hU0 : UwedgeEval ε f x = 0 := by
      rw [UwedgeEval_eq_wedge]
      ext I
      unfold wedge
      have hmat : Matrix.of (fun i k : Fin (r' + 1) => gradFepsEval ε f x i (I.1 k)) =
          C * Matrix.of (fun m k : Fin (r' + 1) => O (I.1 k) (Fin.castLE hle m)) := by
        ext i k; simp [Matrix.mul_apply, hrep]
      rw [hmat, Matrix.det_mul, hdet0, zero_mul]
      rfl
    have hpos := bladeNormSq_UwedgeEval_pos hε f x
    rw [hU0] at hpos
    unfold bladeNormSq at hpos
    simp at hpos
  exact ⟨O, C, hO, hrep, hdetC⟩

private theorem hspan_of_hrep {d r' : ℕ} {ε : ℝ}
    {f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ} {x : Fin (d + (r' + 1)) → ℝ}
    {O : Matrix (Fin (d + (r' + 1))) (Fin (d + (r' + 1))) ℝ}
    {C : Matrix (Fin (r' + 1)) (Fin (r' + 1)) ℝ}
    (hO : Oᵀ * O = 1)
    (hrep : ∀ i a, gradFepsEval ε f x i a =
      ∑ k : Fin (r' + 1), C i k * O a (Fin.castLE (Nat.le_add_left (r' + 1) d) k)) :
    ∀ (i : Fin (r' + 1)) (a : Fin (d + (r' + 1))), r' + 1 ≤ a.val →
      Oᵀ.mulVec (gradFepsEval ε f x i) a = 0 := by
  intro i a ha
  have hle : r' + 1 ≤ d + (r' + 1) := Nat.le_add_left (r' + 1) d
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hrep i]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : ∀ c : Fin (d + (r' + 1)), O c a * (C i k * O c (Fin.castLE hle k)) =
      C i k * (O c a * O c (Fin.castLE hle k)) := fun c => by ring
  simp_rw [this, ← Finset.mul_sum]
  have ho := congr_fun (congr_fun hO a) (Fin.castLE hle k)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at ho
  rw [ho]
  have hne : a ≠ Fin.castLE hle k := fun h => by
    have hv := congr_arg Fin.val h; simp only [Fin.coe_castLE] at hv; have := k.isLt; omega
  simp [hne]

/-- Exact formula for `projV` in terms of any adapted orthonormal matrix `O`:
`projV ε f x s a = ∑ k : Fin (r'+1), (∑ b, O b k * s b) * O a k`. -/
theorem projV_eq_adapted_proj {d r' : ℕ} {ε : ℝ} (hε : 0 < ε)
    (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ) (x : Fin (d + (r' + 1)) → ℝ)
    {O : Matrix (Fin (d + (r' + 1))) (Fin (d + (r' + 1))) ℝ}
    {C : Matrix (Fin (r' + 1)) (Fin (r' + 1)) ℝ}
    (hO : Oᵀ * O = 1)
    (hrep : ∀ i a, gradFepsEval ε f x i a =
      ∑ k : Fin (r' + 1), C i k * O a (Fin.castLE (Nat.le_add_left (r' + 1) d) k))
    (s : Fin (d + (r' + 1)) → ℝ) (a : Fin (d + (r' + 1))) :
    projV ε f x s a =
      ∑ k : Fin (r' + 1),
        (∑ b : Fin (d + (r' + 1)), O b (Fin.castLE (Nat.le_add_left (r' + 1) d) k) * s b) *
        O a (Fin.castLE (Nat.le_add_left (r' + 1) d) k) := by
  have hle : r' + 1 ≤ d + (r' + 1) := Nat.le_add_left (r' + 1) d
  have hpos := bladeNormSq_UwedgeEval_pos hε f x
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  unfold projV
  rw [UwedgeEval_eq_wedge]
  have hid := bladeInner_interiorMult_wedge_ortho hle hO hO' (gradFepsEval ε f x)
    (hspan_of_hrep hO hrep) (Pi.single a 1) s
  rw [← UwedgeEval_eq_wedge] at hid ⊢
  rw [hid, mul_div_cancel_right₀ _ hpos.ne']
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have h1 : ∑ b : Fin (d + (r' + 1)),
      O b ⟨k.val, lt_of_lt_of_le k.isLt hle⟩ * Pi.single (M := fun _ => ℝ) a (1 : ℝ) b =
      O a (Fin.castLE hle k) := by
    rw [Finset.sum_eq_single a]
    · simp; rfl
    · intro b _ hba; simp [Pi.single_eq_of_ne hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [h1, mul_comm]; rfl

theorem projV_normSq_eq_interiorMult {d r' : ℕ} {ε : ℝ} (hε : 0 < ε)
    (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ) (x s : Fin (d + (r' + 1)) → ℝ) :
    ∑ a : Fin (d + (r' + 1)), (projV ε f x s a) ^ 2 =
      bladeNormSq (interiorMult s (UwedgeEval ε f x)) / bladeNormSq (UwedgeEval ε f x) := by
  obtain ⟨O, C, hO, hrep, _⟩ := exists_adapted_onb_gradFeps hε f x
  have hle : r' + 1 ≤ d + (r' + 1) := Nat.le_add_left (r' + 1) d
  have hpos := bladeNormSq_UwedgeEval_pos hε f x
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  have hid := bladeInner_interiorMult_wedge_ortho hle hO hO' (gradFepsEval ε f x)
    (hspan_of_hrep hO hrep) s s
  rw [← UwedgeEval_eq_wedge, bladeInner_self] at hid
  rw [hid, mul_div_cancel_right₀ _ hpos.ne']
  simp_rw [projV_eq_adapted_proj hε f x hO hrep s]
  let c : Fin (r' + 1) → ℝ := fun k => ∑ b, O b (Fin.castLE hle k) * s b
  have hsq : ∀ a, (∑ k : Fin (r' + 1), c k * O a (Fin.castLE hle k)) ^ 2 =
      ∑ k₁ : Fin (r' + 1), ∑ k₂ : Fin (r' + 1),
        (c k₁ * c k₂) * (O a (Fin.castLE hle k₁) * O a (Fin.castLE hle k₂)) := by
    intro a
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ => by ring
  refine (Finset.sum_congr rfl fun a _ => hsq a).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₁ _ => ?_
  rw [Finset.sum_comm]
  have hinner : ∀ k₂ : Fin (r' + 1),
      ∑ a : Fin (d + (r' + 1)), (c k₁ * c k₂) * (O a (Fin.castLE hle k₁) * O a (Fin.castLE hle k₂)) =
        if k₁ = k₂ then c k₁ * c k₁ else 0 := by
    intro k₂
    rw [← Finset.mul_sum]
    have ho := congr_fun (congr_fun hO (Fin.castLE hle k₁)) (Fin.castLE hle k₂)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at ho
    rw [ho]
    by_cases hk : k₁ = k₂
    · subst hk; simp
    · have hne : Fin.castLE hle k₁ ≠ Fin.castLE hle k₂ := fun h => hk (Fin.ext (congr_arg (fun t : Fin (d + (r' + 1)) => t.val) h))
      simp [hk, hne]
  refine (Finset.sum_congr rfl fun k₂ _ => hinner k₂).trans ?_
  rw [Finset.sum_ite_eq Finset.univ k₁ (fun _ => c k₁ * c k₁), if_pos (Finset.mem_univ k₁)]
  rfl

theorem projV_add {d r' : ℕ} (ε : ℝ) (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    (x s₁ s₂ : Fin (d + (r' + 1)) → ℝ) (a : Fin (d + (r' + 1))) :
    projV ε f x (s₁ + s₂) a = projV ε f x s₁ a + projV ε f x s₂ a := by
  unfold projV
  rw [interiorMult_add_left]
  unfold bladeInner
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]

theorem projV_contraction {d r' : ℕ} {ε : ℝ} (hε : 0 < ε)
    (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ) (x s : Fin (d + (r' + 1)) → ℝ) :
    ∑ a : Fin (d + (r' + 1)), (projV ε f x s a) ^ 2 ≤ ∑ a : Fin (d + (r' + 1)), (s a) ^ 2 := by
  obtain ⟨O, C, hO, hrep, _⟩ := exists_adapted_onb_gradFeps hε f x
  have hle : r' + 1 ≤ d + (r' + 1) := Nat.le_add_left (r' + 1) d
  have hOOt : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  have hnorm_s : ∑ a : Fin (d + (r' + 1)), (s a) ^ 2 =
      ∑ j : Fin (d + (r' + 1)), (∑ b : Fin (d + (r' + 1)), O b j * s b) ^ 2 := by
    have hsq : ∀ j, (∑ b : Fin (d + (r' + 1)), O b j * s b) ^ 2 =
        ∑ b₁, ∑ b₂, (s b₁ * s b₂) * (O b₁ j * O b₂ j) := by
      intro j; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b₂ _ => by ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ b₂, ∑ j, (s b₁ * s b₂) * (O b₁ j * O b₂ j) = if b₁ = b₂ then s b₁ ^ 2 else 0 := by
      intro b₂
      rw [← Finset.mul_sum]
      have ho := congr_fun (congr_fun hOOt b₁) b₂
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at ho
      rw [ho]; split_ifs with h <;> simp [h, sq]
    simp_rw [hinner]; simp
  rw [hnorm_s]
  have hproj_norm : ∑ a : Fin (d + (r' + 1)), (projV ε f x s a) ^ 2 =
      ∑ k : Fin (r' + 1), (∑ b : Fin (d + (r' + 1)), O b (Fin.castLE hle k) * s b) ^ 2 := by
    rw [projV_normSq_eq_interiorMult hε f x s]
    have hpos := bladeNormSq_UwedgeEval_pos hε f x
    have hid := bladeInner_interiorMult_wedge_ortho hle hO hOOt (gradFepsEval ε f x)
      (hspan_of_hrep hO hrep) s s
    rw [← UwedgeEval_eq_wedge, bladeInner_self] at hid
    rw [hid, mul_div_cancel_right₀ _ hpos.ne']
    refine Finset.sum_congr rfl fun k _ => by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sq]; rfl
  rw [hproj_norm]
  -- Sum over `Fin (r' + 1)` is a subset of the sum over `Fin (d + (r' + 1))`
  have hinj : Function.Injective (Fin.castLE hle) := fun _ _ h =>
    Fin.ext (congr_arg (fun t : Fin (d + (r' + 1)) => t.val) h)
  rw [← Finset.sum_image (f := fun j => (∑ b, O b j * s b) ^ 2) (fun _ _ _ _ h => hinj h)]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _

theorem interiorMult_Qproj_UwedgeEval {d r' : ℕ} {ε : ℝ} (hε : 0 < ε)
    (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ) (x s : Fin (d + (r' + 1)) → ℝ) :
    interiorMult (Qproj ε f x s) (UwedgeEval ε f x) = 0 := by
  -- Show `bladeNormSq (interiorMult (Qproj ε f x s) (UwedgeEval ε f x)) = 0`
  obtain ⟨O, C, hO, hrep, _⟩ := exists_adapted_onb_gradFeps hε f x
  have hle : r' + 1 ≤ d + (r' + 1) := Nat.le_add_left (r' + 1) d
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  have hsq0 : bladeNormSq (interiorMult (Qproj ε f x s) (UwedgeEval ε f x)) = 0 := by
    have hid := bladeInner_interiorMult_wedge_ortho hle hO hO' (gradFepsEval ε f x)
      (hspan_of_hrep hO hrep) (Qproj ε f x s) (Qproj ε f x s)
    rw [← UwedgeEval_eq_wedge, bladeInner_self] at hid
    rw [hid]
    have hzero : ∀ k : Fin (r' + 1),
        Oᵀ.mulVec (Qproj ε f x s) ⟨k.val, lt_of_lt_of_le k.isLt hle⟩ = 0 := by
      intro k
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      change ∑ b : Fin (d + (r' + 1)), O b (Fin.castLE hle k) * Qproj ε f x s b = 0
      unfold Qproj
      simp_rw [mul_sub, Finset.sum_sub_distrib, projV_eq_adapted_proj hε f x hO hrep s]
      have hterm : ∑ b : Fin (d + (r' + 1)),
          O b (Fin.castLE hle k) *
            ∑ k' : Fin (r' + 1), (∑ c, O c (Fin.castLE hle k') * s c) * O b (Fin.castLE hle k') =
          ∑ c, O c (Fin.castLE hle k) * s c := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        have hin : ∀ k' : Fin (r' + 1),
            ∑ b : Fin (d + (r' + 1)),
              O b (Fin.castLE hle k) * ((∑ c, O c (Fin.castLE hle k') * s c) * O b (Fin.castLE hle k')) =
              if k = k' then ∑ c, O c (Fin.castLE hle k) * s c else 0 := by
          intro k'
          have : ∀ b, O b (Fin.castLE hle k) *
              ((∑ c, O c (Fin.castLE hle k') * s c) * O b (Fin.castLE hle k')) =
              (∑ c, O c (Fin.castLE hle k') * s c) * (O b (Fin.castLE hle k) * O b (Fin.castLE hle k')) := by
            intro b; ring
          simp_rw [this, ← Finset.mul_sum]
          have ho := congr_fun (congr_fun hO (Fin.castLE hle k)) (Fin.castLE hle k')
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at ho
          rw [ho]
          by_cases hk : k = k'
          · subst hk; simp
          · have hne : Fin.castLE hle k ≠ Fin.castLE hle k' := fun h =>
              hk (Fin.ext (congr_arg (fun t : Fin (d + (r' + 1)) => t.val) h))
            simp [hk, hne]
        simp_rw [hin]; simp
      rw [hterm, sub_self]
    simp [hzero]
  ext I
  unfold bladeNormSq at hsq0
  have hle0 : (interiorMult (Qproj ε f x s) (UwedgeEval ε f x) I) ^ 2 ≤ 0 := by
    calc _ ≤ ∑ J, (interiorMult (Qproj ε f x s) (UwedgeEval ε f x) J) ^ 2 :=
          Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ I)
      _ = 0 := hsq0
  exact sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _))

/-! ### Section 3: Multivariate polynomial Taylor expansion and Leibniz contraction bound -/

/-- Exact Taylor expansion of a multivariate polynomial along a line `t ↦ z + t • s`. -/
theorem mvPoly_taylor {N : ℕ} (p : MvPolynomial (Fin N) ℝ) :
    ∀ (D_p : ℕ), p.totalDegree ≤ D_p → ∀ (z s : Fin N → ℝ) (t : ℝ),
      MvPolynomial.eval (z + t • s) p =
        ∑ j ∈ Finset.range (D_p + 1),
          (t ^ j / (j.factorial : ℝ)) *
            ∑ a : Fin j → Fin N, (∏ m : Fin j, s (a m)) * MvPolynomial.eval z (iterPd j a p) := by
  -- Prove first for `D_p` arbitrary by induction on `D_p`, or by `MvPolynomial.induction_on'`
  -- Cleanest: prove via `HasDerivAt` and Taylor's formula for a polynomial in `t`!
  -- Actually, proving by `MvPolynomial.induction_on` on `p` (for all `D_p ≥ p.totalDegree`)
  -- is purely algebraic and avoids all calculus!
  -- Let's prove the stronger statement for `∑ j ∈ range (D_p + 1)` using `iterPd_eq_zero` to reduce
  -- to `D_p = p.totalDegree`, or just prove the coefficient identity for `t ↦ eval (z + t • s) p`
  -- as a `Polynomial ℝ`!
  intro D_p hdeg z s t
  -- Build the univariate polynomial `q(T) = eval (fun a => C (z a) + C (s a) * X) p`
  let q : Polynomial ℝ :=
    MvPolynomial.aeval (fun a : Fin N => Polynomial.C (z a) + Polynomial.C (s a) * Polynomial.X) p
  have hq_eval : q.eval t = MvPolynomial.eval (z + t • s) p := by
    clear hdeg
    simp only [q]
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p₁ p₂ ih₁ ih₂ => simp [map_add, Polynomial.eval_add, ih₁, ih₂]
    | mul_X p₁ a ih =>
      simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, Polynomial.eval_mul,
        Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, ih]
      ring
  -- Show `q.natDegree ≤ p.totalDegree` and `j! * q.coeff j = ∑ a, (∏ m, s (a m)) * eval z (iterPd j a p)`
  -- Even simpler: prove by induction on `j` that
  -- `Polynomial.derivative^[j] q = aeval (fun a => C (z a) + C (s a) * X) (∑ a : Fin j → Fin N, C (∏ m, s (a m)) * iterPd j a p)`!
  have hderiv_iter : ∀ (j : ℕ) (r : MvPolynomial (Fin N) ℝ),
      Polynomial.derivative^[j]
        (MvPolynomial.aeval (fun a : Fin N => Polynomial.C (z a) + Polynomial.C (s a) * Polynomial.X) r) =
      MvPolynomial.aeval (fun a : Fin N => Polynomial.C (z a) + Polynomial.C (s a) * Polynomial.X)
        (∑ a : Fin j → Fin N, MvPolynomial.C (∏ m : Fin j, s (a m)) * iterPd j a r) := by
    intro j
    induction j with
    | zero =>
      intro r
      simp [iterPd]
    | succ j ih =>
      intro r
      rw [Function.iterate_succ_apply', ih r]
      -- Prove `derivative (aeval L u) = aeval L (∑ b, C (s b) * pderiv b u)` for any `u`
      have hchain : ∀ u : MvPolynomial (Fin N) ℝ,
          Polynomial.derivative
            (MvPolynomial.aeval (fun a : Fin N => Polynomial.C (z a) + Polynomial.C (s a) * Polynomial.X) u) =
          MvPolynomial.aeval (fun a : Fin N => Polynomial.C (z a) + Polynomial.C (s a) * Polynomial.X)
            (∑ b : Fin N, MvPolynomial.C (s b) * MvPolynomial.pderiv b u) := by
        intro u
        induction u using MvPolynomial.induction_on with
        | C c => simp
        | add u₁ u₂ ih₁ ih₂ =>
          simp only [map_add, Polynomial.derivative_add, ih₁, ih₂, mul_add, Finset.sum_add_distrib]
        | mul_X u₁ c ih₁ =>
          have hrhs : ∑ b : Fin N, MvPolynomial.C (s b) * MvPolynomial.pderiv b (u₁ * MvPolynomial.X c) =
              (∑ b : Fin N, MvPolynomial.C (s b) * MvPolynomial.pderiv b u₁) * MvPolynomial.X c +
              MvPolynomial.C (s c) * u₁ := by
            rw [Finset.sum_mul]
            have hpd : ∀ b : Fin N, MvPolynomial.C (s b) * MvPolynomial.pderiv b (u₁ * MvPolynomial.X c) =
                (MvPolynomial.C (s b) * MvPolynomial.pderiv b u₁) * MvPolynomial.X c +
                if c = b then MvPolynomial.C (s b) * u₁ else 0 := by
              intro b
              rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
              by_cases hcb : c = b
              · subst hcb; simp; ring
              · simp [hcb]; ring
            simp_rw [hpd, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single c]
            · simp
            · intro b _ hbc; simp [Ne.symm hbc]
            · intro hc; exact absurd (Finset.mem_univ c) hc
          rw [hrhs, map_add, map_mul (MvPolynomial.aeval _), map_mul (MvPolynomial.aeval _),
            map_mul (MvPolynomial.aeval _), MvPolynomial.aeval_X, MvPolynomial.aeval_C,
            Polynomial.algebraMap_eq, Polynomial.derivative_mul, ih₁]
          simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_mul,
            Polynomial.derivative_X, zero_add, mul_one, zero_mul, add_zero]
          ring
      rw [hchain]
      congr 1
      -- Combine `∑ b, C (s b) * pderiv b (∑ a : Fin j → Fin N, C (∏ m, s (a m)) * iterPd j a r)`
      simp_rw [map_sum, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul, zero_add, Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (snocEq j) _ _ fun p => ?_
      simp only [snocEq, Equiv.coe_fn_mk, iterPd_snoc, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
        Fin.snoc_last, map_mul]
      ring
  -- Now evaluate `(derivative^[j] q).eval 0 = j! * q.coeff j`
  have hiter_coeff : ∀ (j : ℕ) (r : Polynomial ℝ),
      (Polynomial.derivative^[j] r).eval 0 = (j.factorial : ℝ) * r.coeff j := by
    intro j
    induction j with
    | zero => intro r; simp [Polynomial.coeff_zero_eq_eval_zero]
    | succ j ih =>
      intro r
      rw [Function.iterate_succ_apply, ih (Polynomial.derivative r), Polynomial.coeff_derivative,
        Nat.factorial_succ]
      push_cast; ring
  have hcoeff : ∀ j : ℕ, (j.factorial : ℝ) * q.coeff j =
      ∑ a : Fin j → Fin N, (∏ m : Fin j, s (a m)) * MvPolynomial.eval z (iterPd j a p) := by
    intro j
    have h1 := hiter_coeff j q
    have h2 := congr_arg (Polynomial.eval 0) (hderiv_iter j p)
    rw [h1] at h2
    rw [h2]
    -- Show `eval 0 (aeval (fun a => C (z a) + C (s a) * X) u) = MvPolynomial.eval z u`
    have hev0 : ∀ u : MvPolynomial (Fin N) ℝ,
        Polynomial.eval 0 (MvPolynomial.aeval
          (fun a : Fin N => Polynomial.C (z a) + Polynomial.C (s a) * Polynomial.X) u) =
        MvPolynomial.eval z u := by
      intro u
      induction u using MvPolynomial.induction_on with
      | C c => simp
      | add u₁ u₂ ih₁ ih₂ => simp [map_add, Polynomial.eval_add, ih₁, ih₂]
      | mul_X u₁ a ih => simp [map_mul, Polynomial.eval_mul, ih]
    rw [hev0, map_sum]
    refine Finset.sum_congr rfl fun a _ => by simp
  -- Also `q.natDegree ≤ D_p` since for `j > D_p`, `iterPd j a p = 0`, so `q.coeff j = 0`
  have hq_deg : q.natDegree ≤ D_p := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    have h0 := hcoeff j
    have hsum0 : ∑ a : Fin j → Fin N, (∏ m : Fin j, s (a m)) * MvPolynomial.eval z (iterPd j a p) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [iterPd_eq_zero p hdeg j hj a, map_zero, mul_zero]
    rw [hsum0] at h0
    have hfac : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
    exact (mul_eq_zero.mp h0).resolve_left hfac
  rw [← hq_eval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq_deg)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hfac : (j.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  rw [← hcoeff j]
  field_simp [hfac]

/-- Leibniz rule for iterated partial derivatives of a determinant of polynomial rows:
`iterPd j a (det M)` is a sum over `φ : Fin j → Fin m` of determinants where row `i` is
differentiated only by the indices in `φ⁻¹(i)`. -/
private theorem iterPd_det_eq_sum {N m : ℕ} (M : Fin m → Fin m → MvPolynomial (Fin N) ℝ) :
    ∀ (j : ℕ) (a : Fin j → Fin N),
      iterPd j a (Matrix.det (Matrix.of fun i k => M i k)) =
      ∑ φ : Fin j → Fin m,
        Matrix.det (Matrix.of fun i k =>
          (List.ofFn (fun t : Fin j => if φ t = i then some (a t) else none)).reduceOption.foldl
            (fun acc b => MvPolynomial.pderiv b acc) (M i k)) := by
  intro j
  induction j with
  | zero =>
    intro a
    simp [iterPd, Fintype.sum_unique]
  | succ j ih =>
    intro a
    rw [iterPd_succ, ih (Fin.init a), map_sum]
    -- Differentiating a determinant wrt `b` sums over choosing which row `i₀` to differentiate
    have hpderiv_det : ∀ (b : Fin N) (A : Fin m → Fin m → MvPolynomial (Fin N) ℝ),
        MvPolynomial.pderiv b (Matrix.det (Matrix.of fun i k => A i k)) =
        ∑ i₀ : Fin m, Matrix.det (Matrix.of fun i k =>
          if i = i₀ then MvPolynomial.pderiv b (A i k) else A i k) := by
      intro b A
      rw [Matrix.det_apply, map_sum]
      simp only [Matrix.of_apply]
      have hterm : ∀ σ : Equiv.Perm (Fin m),
          MvPolynomial.pderiv b (Equiv.Perm.sign σ • ∏ i : Fin m, A (σ i) i) =
          ∑ i₀ : Fin m, Equiv.Perm.sign σ •
            ∏ i : Fin m, (if σ i = i₀ then MvPolynomial.pderiv b (A (σ i) i) else A (σ i) i) := by
        intro σ
        -- Product rule for `pderiv b (∏ i, f i)`
        have hprod : ∀ (s : Finset (Fin m)) (g : Fin m → MvPolynomial (Fin N) ℝ),
            MvPolynomial.pderiv b (∏ i ∈ s, g i) =
            ∑ i₀ ∈ s, ∏ i ∈ s, (if i = i₀ then MvPolynomial.pderiv b (g i) else g i) := by
          intro s g
          induction s using Finset.induction_on with
          | empty => simp
          | @insert u s hu ihs =>
            rw [Finset.prod_insert hu, MvPolynomial.pderiv_mul, ihs, Finset.sum_insert hu,
              Finset.mul_sum]
            congr 1
            · rw [Finset.prod_insert hu, if_pos rfl]
              congr 1
              refine Finset.prod_congr rfl fun i hi => by
                rw [if_neg (fun h : i = u => hu (h ▸ hi))]
            · refine Finset.sum_congr rfl fun i₀ hi₀ => ?_
              rw [Finset.prod_insert hu, if_neg (fun h : u = i₀ => hu (h ▸ hi₀))]
        have hsmul : ∀ (u : Units ℤ) (p : MvPolynomial (Fin N) ℝ),
            MvPolynomial.pderiv b (u • p) = u • MvPolynomial.pderiv b p := by
          intro u p; rcases Int.units_eq_one_or u with h | h <;> simp [h]
        rw [hsmul, hprod Finset.univ (fun i => A (σ i) i), Finset.smul_sum]
        -- Reindex `i₀` by `σ⁻¹ i₀`
        refine (Equiv.sum_comp σ.symm _).symm.trans ?_
        refine Finset.sum_congr rfl fun i₀ _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        by_cases h : σ i = i₀
        · have h' : i = σ.symm i₀ := by rw [← h, Equiv.symm_apply_apply]
          rw [if_pos h, if_pos h']
        · have h' : i ≠ σ.symm i₀ := fun heq => h (by rw [heq, Equiv.apply_symm_apply])
          rw [if_neg h, if_neg h']
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i₀ _ => ?_
      rw [Matrix.det_apply]
      rfl
    simp_rw [hpderiv_det]
    rw [← Fintype.sum_prod_type']
    let eφ : (Fin j → Fin m) × Fin m ≃ (Fin (j + 1) → Fin m) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun φ => (Fin.init φ, φ (Fin.last j))
        left_inv := fun p => by simp
        right_inv := fun φ => by simp }
    refine (Fintype.sum_equiv eφ _ _ fun p => ?_)
    congr 1; ext i k
    simp only [Matrix.of_apply, eφ, Equiv.coe_fn_mk]
    -- Show `List.ofFn` on `Fin (j + 1)` appends the `Fin.last j` entry to `Fin j`
    have hofFn : List.ofFn (fun t : Fin (j + 1) =>
          if Fin.snoc (α := fun _ => Fin m) p.1 p.2 t = i then some (a t) else none) =
        List.ofFn (fun t : Fin j => if p.1 t = i then some (Fin.init a t) else none) ++
          [if p.2 = i then some (a (Fin.last j)) else none] := by
      refine List.ext_getElem ?_ ?_
      · simp
      · intro idx h1 h2
        simp only [List.length_ofFn] at h1
        by_cases hlt : idx < j
        · rw [List.getElem_ofFn, List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
          have hcast : (⟨idx, h1⟩ : Fin (j + 1)) = Fin.castSucc ⟨idx, hlt⟩ := rfl
          rw [hcast, Fin.snoc_castSucc]
          rfl
        · have hidx : idx = j := by omega
          rcases hidx with rfl
          rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
          have hlast : (⟨idx, h1⟩ : Fin (idx + 1)) = Fin.last idx := rfl
          rw [hlast, Fin.snoc_last]
          simp
    rw [hofFn]
    have hred : ∀ (l : List (Option (Fin N))) (o : Option (Fin N)),
        (l ++ [o]).reduceOption = l.reduceOption ++ o.toList := by
      intro l o
      dsimp only [List.reduceOption]
      rw [List.filterMap_append]
      cases o <;> simp
    rw [hred, List.foldl_append]
    by_cases hi : i = p.2
    · subst hi; simp
    · have hne : p.2 ≠ i := Ne.symm hi
      simp [hi, hne]

/-- Core exterior-algebra contraction bound for Lemma 3(1) (Eq. (16) / Section IV-A):
For every multi-index `a : Fin j → Fin (d + r)` and every `z`,
`∑ b, ‖ι_{Q_z e_b} (∂_a U(z))‖² ≤ j ‖∂_a U(z)‖²`. -/
theorem iterPd_Uwedge_Q_contraction_le {d r' : ℕ} {ε : ℝ} (hε : 0 < ε)
    (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ) (z : Fin (d + (r' + 1)) → ℝ)
    (j : ℕ) (a : Fin j → Fin (d + (r' + 1))) :
    ∑ b : Fin (d + (r' + 1)),
        bladeNormSq (interiorMult (Qproj ε f z (Pi.single b 1))
          (fun I => MvPolynomial.eval z (iterPd j a (Uwedge ε f I)))) ≤
      (j : ℝ) * bladeNormSq (fun I => MvPolynomial.eval z (iterPd j a (Uwedge ε f I))) := by
  let N := d + (r' + 1)
  have hle : r' + 1 ≤ N := Nat.le_add_left (r' + 1) d
  obtain ⟨O, C, hO, hrep, _⟩ := exists_adapted_onb_gradFeps hε f z
  let W : BladeIdx N (r' + 1) → ℝ := fun I => MvPolynomial.eval z (iterPd j a (Uwedge ε f I))
  -- Step 1: Rewrite `∑ b, ‖ι_{Q e_b} W‖² = ∑ β ≥ r'+1, ‖ι_{O_β} W‖²`
  have hQ_eq : ∀ b : Fin N,
      Qproj ε f z (Pi.single b 1) =
        ∑ β : Fin N, (if r' + 1 ≤ β.val then O b β else 0) • (fun c => O c β) := by
    intro b
    have hOOt : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
    ext c
    unfold Qproj
    rw [projV_eq_adapted_proj hε f z hO hrep (Pi.single b 1) c]
    have hsingle_proj : ∀ k : Fin (r' + 1),
        ∑ u : Fin N, O u (Fin.castLE hle k) * Pi.single (M := fun _ => ℝ) b (1 : ℝ) u =
          O b (Fin.castLE hle k) := by
      intro k
      rw [Finset.sum_eq_single b]
      · simp
      · intro u _ hub; simp [Pi.single_eq_of_ne hub]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    have hsum_single : ∑ k : Fin (r' + 1),
        (∑ b_1 : Fin N, O b_1 (Fin.castLE hle k) * Pi.single (M := fun _ => ℝ) b (1 : ℝ) b_1) *
          O c (Fin.castLE hle k) =
        ∑ k : Fin (r' + 1), O b (Fin.castLE hle k) * O c (Fin.castLE hle k) :=
      Finset.sum_congr rfl fun k _ => by rw [hsingle_proj k]
    rw [hsum_single]
    have hfull : Pi.single (M := fun _ => ℝ) b (1 : ℝ) c = ∑ β : Fin N, O b β * O c β := by
      have ho := congr_fun (congr_fun hOOt b) c
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at ho
      rw [ho]
      by_cases hbc : c = b
      · subst hbc; simp
      · simp [Pi.single_eq_of_ne hbc, Ne.symm hbc]
    rw [hfull, Finset.sum_apply]
    -- Split `∑ β : Fin N` into `< r' + 1` and `≥ r' + 1`
    have hsplit : ∑ β : Fin N, O b β * O c β =
        (∑ β ∈ Finset.univ.filter (fun β : Fin N => β.val < r' + 1), O b β * O c β) +
        (∑ β ∈ Finset.univ.filter (fun β : Fin N => r' + 1 ≤ β.val), O b β * O c β) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun β : Fin N => β.val < r' + 1)]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext β; simp [Nat.not_lt]
    have hlt_eq : ∑ β ∈ Finset.univ.filter (fun β : Fin N => β.val < r' + 1), O b β * O c β =
        ∑ k : Fin (r' + 1), O b (Fin.castLE hle k) * O c (Fin.castLE hle k) := by
      refine (Finset.sum_bij (fun k _ => Fin.castLE hle k) ?_ ?_ ?_ ?_).symm
      · intro k _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castLE]; exact k.isLt
      · intro k₁ _ k₂ _ h; exact Fin.ext (congr_arg (fun t : Fin N => t.val) h)
      · intro β hβ
        have hlt : β.val < r' + 1 := (Finset.mem_filter.mp hβ).2
        exact ⟨⟨β.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro _ _; rfl
    rw [hsplit, hlt_eq, add_sub_cancel_left]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    split_ifs <;> simp
  have hsum_eq : ∑ b : Fin N, bladeNormSq (interiorMult (Qproj ε f z (Pi.single b 1)) W) =
      ∑ β ∈ Finset.univ.filter (fun a : Fin N => r' + 1 ≤ a.val),
        bladeNormSq (interiorMult (O.mulVec (Pi.single β (1 : ℝ))) W) := by
    have hmulVec_eq : ∀ β : Fin N, O.mulVec (Pi.single β (1 : ℝ)) = fun c => O c β := by
      intro β; ext c
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single β]
      · simp
      · intro u _ hub; simp [Pi.single_eq_of_ne hub]
      · intro hβ; exact absurd (Finset.mem_univ β) hβ
    simp_rw [hmulVec_eq]
    have hlin : ∀ b : Fin N,
        interiorMult (Qproj ε f z (Pi.single b 1)) W =
          ∑ β : Fin N, (if r' + 1 ≤ β.val then O b β else 0) • interiorMult (fun c => O c β) W := by
      intro b
      rw [hQ_eq b]
      have hsum_int : ∀ (s : Finset (Fin N)) (c : Fin N → ℝ),
          interiorMult (∑ β ∈ s, c β • (fun u => O u β)) W =
            ∑ β ∈ s, c β • interiorMult (fun u => O u β) W := by
        intro s c
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          ext J; unfold interiorMult; simp
        | @insert β s hβ ihs =>
          rw [Finset.sum_insert hβ, interiorMult_add_left, interiorMult_smul_left, ihs,
            Finset.sum_insert hβ]
      exact hsum_int Finset.univ _
    simp_rw [hlin]
    unfold bladeNormSq
    rw [Finset.sum_comm]
    have hcoord : ∀ J : BladeIdx N r',
        ∑ b : Fin N,
          ((∑ β : Fin N, (if r' + 1 ≤ β.val then O b β else 0) •
            interiorMult (fun c => O c β) W) J) ^ 2 =
        ∑ β ∈ Finset.univ.filter (fun a : Fin N => r' + 1 ≤ a.val),
          (interiorMult (fun c => O c β) W J) ^ 2 := by
      intro J
      let y : Fin N → ℝ := fun β => if r' + 1 ≤ β.val then interiorMult (fun c => O c β) W J else 0
      have hterm : ∀ b : Fin N,
          ((∑ β : Fin N, (if r' + 1 ≤ β.val then O b β else 0) •
            interiorMult (fun c => O c β) W) J) = ∑ β : Fin N, O b β * y β := by
        intro b
        rw [Finset.sum_apply]
        refine Finset.sum_congr rfl fun β _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, y]
        split_ifs <;> ring
      simp_rw [hterm]
      have hsq : ∀ b, (∑ β : Fin N, O b β * y β) ^ 2 =
          ∑ β₁ : Fin N, ∑ β₂ : Fin N, (y β₁ * y β₂) * (O b β₁ * O b β₂) := by
        intro b; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun β₁ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun β₂ _ => by ring
      simp_rw [hsq]
      rw [Finset.sum_comm]
      have h1 : ∀ β₁ : Fin N,
          ∑ b : Fin N, ∑ β₂ : Fin N, (y β₁ * y β₂) * (O b β₁ * O b β₂) = y β₁ ^ 2 := by
        intro β₁
        rw [Finset.sum_comm]
        have h2 : ∀ β₂ : Fin N,
            ∑ b : Fin N, (y β₁ * y β₂) * (O b β₁ * O b β₂) = if β₁ = β₂ then y β₁ ^ 2 else 0 := by
          intro β₂
          rw [← Finset.mul_sum]
          have ho := congr_fun (congr_fun hO β₁) β₂
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at ho
          rw [ho]; split_ifs with h <;> simp [h, sq]
        simp_rw [h2]; simp
      simp_rw [h1]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp only [y]; split_ifs <;> simp
    simp_rw [hcoord]
    rw [Finset.sum_comm]
  rw [hsum_eq]
  -- Step 2: Apply `adapted_onb_contraction` using `iterPd_det_eq_sum`
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  refine adapted_onb_contraction hO hO' W fun I hI => ?_
  -- Express `W = ∑ φ : Fin j → Fin (r' + 1), wedge (w φ)`
  let w : (Fin j → Fin (r' + 1)) → Fin (r' + 1) → (Fin N → ℝ) := fun φ i c =>
    MvPolynomial.eval z
      ((List.ofFn (fun t : Fin j => if φ t = i then some (a t) else none)).reduceOption.foldl
        (fun acc b => MvPolynomial.pderiv b acc) (gradFeps ε f i c))
  have hW_eq : W = ∑ φ : Fin j → Fin (r' + 1), wedge (w φ) := by
    ext K
    simp only [W, Uwedge, iterPd_det_eq_sum, map_sum, Finset.sum_apply, wedge]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [RingHom.map_det]
    congr 1
  have hext_sum : ∀ (s : Finset (Fin j → Fin (r' + 1))),
      extMap Oᵀ (∑ φ ∈ s, wedge (w φ)) = ∑ φ ∈ s, extMap Oᵀ (wedge (w φ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => ext K; simp [extMap]
    | @insert φ s hφ ihs =>
      rw [Finset.sum_insert hφ, extMap_add, ihs, Finset.sum_insert hφ]
  rw [hW_eq, hext_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun φ _ => ?_
  rw [extMap_wedge]
  unfold wedge
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  -- Pigeonhole: `S_hi` has card `> j ≥ |(image φ)|`, so some `m ∈ S_hi` has `σ m ∉ image φ`
  let S_hi : Finset (Fin (r' + 1)) := Finset.univ.filter fun m => r' + 1 ≤ (I.val m).val
  have hcard_lt : (Finset.image φ Finset.univ).card < (Finset.image σ S_hi).card := by
    rw [Finset.card_image_of_injective S_hi σ.injective]
    exact lt_of_le_of_lt (Finset.card_image_le.trans (by simp)) hI
  obtain ⟨i₀, hi₀_mem, hi₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  rcases Finset.mem_image.mp hi₀_mem with ⟨m₀, hm₀, hσm₀⟩
  have hm₀_ge : r' + 1 ≤ (I.val m₀).val := (Finset.mem_filter.mp hm₀).2
  have hnot_hit : ∀ t : Fin j, φ t ≠ σ m₀ := by
    intro t ht
    apply hi₀_not
    rw [← hσm₀]
    exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩
  have hw_eq : w φ (σ m₀) = gradFepsEval ε f z (σ m₀) := by
    ext c
    simp only [w, gradFepsEval]
    have hnil : (List.ofFn (fun t : Fin j => if φ t = σ m₀ then some (a t) else none)).reduceOption = [] := by
      have hall : ∀ x ∈ List.ofFn (fun t : Fin j => if φ t = σ m₀ then some (a t) else none), x = none := by
        intro x hx
        rcases List.mem_ofFn.mp hx with ⟨t, rfl⟩
        simp [hnot_hit t]
      clear hW_eq hext_sum hcard_lt hi₀_mem hi₀_not hm₀ hσm₀ hm₀_ge hnot_hit
      generalize List.ofFn (fun t : Fin j => if φ t = σ m₀ then some (a t) else none) = l at hall ⊢
      induction l with
      | nil => rfl
      | cons x xs ihx =>
        have hx : x = none := hall x (List.mem_cons_self ..)
        subst hx
        dsimp only [List.reduceOption] at ihx ⊢
        rw [List.filterMap_cons_none rfl]
        exact ihx (fun y hy => hall y (List.mem_cons_of_mem _ hy))
    rw [hnil, List.foldl_nil]
  have hzero_entry : (Oᵀ.mulVec (w φ (σ m₀))) (I.val m₀) = 0 := by
    rw [hw_eq]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hrep]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have : ∀ c : Fin N, O c (I.val m₀) * (C (σ m₀) k * O c (Fin.castLE hle k)) =
        C (σ m₀) k * (O c (I.val m₀) * O c (Fin.castLE hle k)) := fun c => by ring
    simp_rw [this, ← Finset.mul_sum]
    have ho := congr_fun (congr_fun hO (I.val m₀)) (Fin.castLE hle k)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at ho
    rw [ho]
    have hne : I.val m₀ ≠ Fin.castLE hle k := fun h => by
      have hv := congr_arg Fin.val h
      simp only [Fin.coe_castLE] at hv
      have hk := k.isLt; omega
    simp [hne]
  have hprod0 : ∏ m : Fin (r' + 1), (Oᵀ.mulVec (w φ (σ m))) (I.val m) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ m₀) hzero_entry
  simp [hprod0]

/-! ### Section 4: Taylor terms `U_j`, Event `G`, and Lemma 3 (Parts 1–3) -/

/-- The `j`-th Taylor term `U_j(z, s) = (1/j!) ∇^j U(z)[s^{⊗ j}]` in Plücker coordinates. -/
def Uterm {d r' : ℕ} (ε : ℝ) (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    (j : ℕ) (z s : Fin (d + (r' + 1)) → ℝ) : BladeIdx (d + (r' + 1)) (r' + 1) → ℝ :=
  fun I => (1 / (j.factorial : ℝ)) *
    ∑ a : Fin j → Fin (d + (r' + 1)),
      (∏ m : Fin j, s (a m)) * MvPolynomial.eval z (iterPd j a (Uwedge ε f I))

theorem UwedgeEval_taylor {d r' D_U : ℕ} (ε : ℝ) (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    (hdeg : ∀ I, (Uwedge ε f I).totalDegree ≤ D_U)
    (z s : Fin (d + (r' + 1)) → ℝ) (t : ℝ) (I : BladeIdx (d + (r' + 1)) (r' + 1)) :
    UwedgeEval ε f (z + t • s) I =
      ∑ j ∈ Finset.range (D_U + 1), t ^ j * Uterm ε f j z s I := by
  unfold UwedgeEval Uterm
  rw [mvPoly_taylor (Uwedge ε f I) D_U (hdeg I) z s t]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem Uterm_zero {d r' : ℕ} (ε : ℝ) (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    (z s : Fin (d + (r' + 1)) → ℝ) :
    Uterm ε f 0 z s = UwedgeEval ε f z := by
  ext I; unfold Uterm UwedgeEval; simp [iterPd]

/-- First part of good event `G`: `‖P_0 s‖ ≤ M`. -/
def eventG1 {d r' : ℕ} (ε : ℝ) (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    (M : ℝ) (z s : Fin (d + (r' + 1)) → ℝ) : Prop :=
  ∑ a : Fin (d + (r' + 1)), (projV ε f z s a) ^ 2 ≤ M ^ 2

/-- Second part of good event `G`: weighted Taylor series bound. -/
def eventG2 {d r' : ℕ} (ε : ℝ) (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    (D_U : ℕ) (M : ℝ) (z s : Fin (d + (r' + 1)) → ℝ) : Prop :=
  ∑ j ∈ Finset.Icc 1 D_U,
    (2 : ℝ) ^ j * (bladeNormSq (Uterm ε f j z s) +
      M⁻¹ ^ 2 * bladeNormSq (interiorMult (Qproj ε f z s) (Uterm ε f j z s))) ≤
    bladeNormSq (UwedgeEval ε f z) / 4

/-- Full good event `G = G_1 ∩ G_2` (Eq. (14) of the paper). -/
def eventG {d r' : ℕ} (ε : ℝ) (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    (D_U : ℕ) (M : ℝ) (z s : Fin (d + (r' + 1)) → ℝ) : Prop :=
  eventG1 ε f M z s ∧ eventG2 ε f D_U M z s

private theorem integrable_sq_sum_pow_ms (n j : ℕ) :
    Integrable (fun g : Fin n → ℝ => (∑ i : Fin n, g i ^ 2) ^ j) (gaussVec n) := by
  have hmeas : AEStronglyMeasurable (fun g : Fin n → ℝ => (∑ i : Fin n, g i ^ 2) ^ j) (gaussVec n) :=
    ((continuous_sum_ms Finset.univ (fun i (g : Fin n → ℝ) => g i ^ 2)
      fun i _ => (continuous_apply i).pow 2).pow j).aestronglyMeasurable
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp [integrable_const]
  · have hcoord : ∀ i : Fin n, Integrable (fun g : Fin n → ℝ => (g i) ^ (2 * j)) (gaussVec n) := by
      intro i
      have hm := (memLp_id_gaussianReal (μ := 0) (v := 1) ((2 * j : ℕ) : NNReal)).integrable_norm_rpow
        (by exact_mod_cast (by omega : 2 * j ≠ 0)) ENNReal.coe_ne_top
      have hm' : Integrable (fun x : ℝ => x ^ (2 * j)) (gaussianReal 0 1) := by
        refine hm.congr (Filter.Eventually.of_forall fun x => ?_)
        change ‖x‖ ^ ((((2 * j : ℕ) : NNReal) : ℝ≥0∞).toReal) = x ^ (2 * j)
        rw [Real.norm_eq_abs, ENNReal.coe_toReal, NNReal.coe_natCast, Real.rpow_natCast,
          pow_mul, sq_abs, ← pow_mul]
      exact (measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) i).integrable_comp_of_integrable hm'
    have hdom : Integrable (fun g : Fin n → ℝ =>
        ((n : ℝ) ^ (j - 1)) * ∑ i : Fin n, (g i) ^ (2 * j)) (gaussVec n) :=
      (integrable_sum_ms Finset.univ (fun i (g : Fin n → ℝ) => (g i) ^ (2 * j)) fun i _ => hcoord i).const_mul _
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) j)]
    have hr := Real.rpow_sum_le_const_mul_sum_rpow Finset.univ (fun i : Fin n => g i ^ 2)
      (by exact_mod_cast hjpos : (1 : ℝ) ≤ (j : ℝ))
    have hpow_l : (∑ i : Fin n, |g i ^ 2|) ^ (j : ℝ) = (∑ i : Fin n, g i ^ 2) ^ j := by
      rw [Real.rpow_natCast]
      congr 1
      exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (sq_nonneg (g i))
    have hpow_r : ∑ i : Fin n, |g i ^ 2| ^ (j : ℝ) = ∑ i : Fin n, (g i) ^ (2 * j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_of_nonneg (sq_nonneg _), Real.rpow_natCast, ← pow_mul]
    have hsub : ((Finset.univ : Finset (Fin n)).card : ℝ) ^ ((j : ℝ) - 1) = (n : ℝ) ^ (j - 1) := by
      rw [Finset.card_univ, Fintype.card_fin, ← Nat.cast_one, ← Nat.cast_sub hjpos, Real.rpow_natCast]
    rw [hpow_l, hpow_r, hsub] at hr
    exact hr

private theorem integrable_prod_P_shiftMat {n p k N : ℕ} {lam : ℝ}
    (hk : 1 ≤ k) (hkp : k ≤ p) (hlam : 0 < lam)
    (P : (Fin n × Fin p → ℝ) →ₗ[ℝ] (Fin N → ℝ)) (hP : IsLinearContraction P)
    (j : ℕ) (a b : Fin j → Fin N) :
    Integrable (fun gv : (Fin n → ℝ) × SpikeIndex p k =>
      (∏ m : Fin j, P (shiftMat lam gv.1 gv.2) (a m)) *
      (∏ m : Fin j, P (shiftMat lam gv.1 gv.2) (b m))) (shiftLaw n p k hkp) := by
  have hP_meas : Measurable (fun gv : (Fin n → ℝ) × SpikeIndex p k => P (shiftMat lam gv.1 gv.2)) := by
    refine measurable_pi_iff.mpr fun c => ?_
    have hlin : ∀ x : Fin n × Fin p → ℝ, P x c = ∑ ia : Fin n × Fin p, x ia * P (Pi.single ia 1) c := by
      intro x
      have hx : x = ∑ ia : Fin n × Fin p, x ia • Pi.single ia (1 : ℝ) := by
        ext ia'; rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      conv_lhs => rw [hx, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun ia _ => by
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
    have heq_lin : (fun gv : (Fin n → ℝ) × SpikeIndex p k => P (shiftMat lam gv.1 gv.2) c) =
        fun gv => ∑ ia : Fin n × Fin p, shiftMat lam gv.1 gv.2 ia * P (Pi.single ia 1) c :=
      funext fun gv => hlin _
    rw [heq_lin]
    refine Finset.measurable_sum _ fun ia _ => Measurable.mul_const ?_ _
    unfold shiftMat
    exact (((measurable_pi_apply ia.1).comp measurable_fst).const_mul _).mul
      ((measurable_of_countable (fun v : SpikeIndex p k => spikeVector v ia.2)).comp measurable_snd)
  have hmeas : AEStronglyMeasurable (fun gv : (Fin n → ℝ) × SpikeIndex p k =>
      (∏ m : Fin j, P (shiftMat lam gv.1 gv.2) (a m)) *
      (∏ m : Fin j, P (shiftMat lam gv.1 gv.2) (b m))) (shiftLaw n p k hkp) :=
    ((Finset.measurable_prod _ fun m _ => (measurable_pi_apply (a m)).comp hP_meas).mul
      (Finset.measurable_prod _ fun m _ => (measurable_pi_apply (b m)).comp hP_meas)).aestronglyMeasurable
  have hnorm_PS : ∀ gv : (Fin n → ℝ) × SpikeIndex p k,
      ∑ c : Fin N, (P (shiftMat lam gv.1 gv.2) c) ^ 2 ≤ lam * ∑ i : Fin n, gv.1 i ^ 2 := by
    intro gv
    refine (hP (shiftMat lam gv.1 gv.2)).trans ?_
    unfold shiftMat
    rw [Fintype.sum_prod_type]
    have hsq_lam : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
    have hv_norm : ∑ c : Fin p, (spikeVector gv.2 c) ^ 2 = 1 := by
      have hkpos : (0 : ℝ) < k := by exact_mod_cast (zero_lt_one.trans_le hk)
      have hterm : ∀ c : Fin p, (spikeVector gv.2 c) ^ 2 =
          if c ∈ gv.2.1.val then (k : ℝ)⁻¹ else 0 := by
        intro c; unfold spikeVector
        by_cases hc : c ∈ gv.2.1.val
        · simp only [PiLp.toLp_apply, dif_pos hc, div_pow, Real.sq_sqrt hkpos.le, one_div]
          cases gv.2.2 _ <;> simp [hc]
        · simp [PiLp.toLp_apply, dif_neg hc, hc]
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        (Finset.mem_powersetCard.mp gv.2.1.property).2, nsmul_eq_mul]
      exact mul_inv_cancel₀ hkpos.ne'
    have hrow : ∀ i : Fin n,
        ∑ c : Fin p, (Real.sqrt lam * gv.1 i * spikeVector gv.2 c) ^ 2 = lam * gv.1 i ^ 2 := by
      intro i
      have : ∀ c : Fin p, (Real.sqrt lam * gv.1 i * spikeVector gv.2 c) ^ 2 =
          (lam * gv.1 i ^ 2) * (spikeVector gv.2 c) ^ 2 := by
        intro c; rw [mul_pow, mul_pow, hsq_lam]
      simp_rw [this]
      rw [← Finset.mul_sum, hv_norm, mul_one]
    simp_rw [hrow, ← Finset.mul_sum]
    exact le_rfl
  have hdom : Integrable (fun gv : (Fin n → ℝ) × SpikeIndex p k =>
      lam ^ j * ((∑ i : Fin n, gv.1 i ^ 2) ^ j * (1 : ℝ))) (shiftLaw n p k hkp) :=
    ((integrable_sq_sum_pow_ms n j).mul_prod
      (Integrable.of_finite : Integrable (fun _ : SpikeIndex p k => (1 : ℝ)) _)).const_mul (lam ^ j)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun gv => ?_)
  rw [Real.norm_eq_abs, abs_mul, mul_one]
  have h1 : ∀ c : Fin j → Fin N,
      |∏ m : Fin j, P (shiftMat lam gv.1 gv.2) (c m)| ≤
        (Real.sqrt (lam * ∑ i : Fin n, gv.1 i ^ 2)) ^ j := by
    intro c; rw [Finset.abs_prod]
    calc ∏ m : Fin j, |P (shiftMat lam gv.1 gv.2) (c m)|
        ≤ ∏ _m : Fin j, Real.sqrt (lam * ∑ i : Fin n, gv.1 i ^ 2) := by
          refine prod_le_prod_ms _ _ _ (fun _ _ => abs_nonneg _) fun m _ => ?_
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt ((Finset.single_le_sum (fun _ _ => sq_nonneg _)
            (Finset.mem_univ (c m))).trans (hnorm_PS gv))
      _ = _ := by rw [Finset.prod_const, Finset.card_fin]
  calc |∏ m : Fin j, P (shiftMat lam gv.1 gv.2) (a m)| *
        |∏ m : Fin j, P (shiftMat lam gv.1 gv.2) (b m)|
      ≤ (Real.sqrt (lam * ∑ i : Fin n, gv.1 i ^ 2)) ^ j *
        (Real.sqrt (lam * ∑ i : Fin n, gv.1 i ^ 2)) ^ j :=
        mul_le_mul (h1 a) (h1 b) (abs_nonneg _) (by positivity)
    _ = ((Real.sqrt (lam * ∑ i : Fin n, gv.1 i ^ 2)) ^ 2) ^ j := by rw [← mul_pow, sq]
    _ = (lam * ∑ i : Fin n, gv.1 i ^ 2) ^ j := by
        rw [Real.sq_sqrt (mul_nonneg hlam.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))]
    _ = lam ^ j * (∑ i : Fin n, gv.1 i ^ 2) ^ j := mul_pow _ _ _

/-- **Lemma 3(1a) (Conditional RMS of `U_j`):**
For any linear contraction `P : ℝ^{n × p} → ℝ^{d + r}`,
`E_s[‖U_j(z, P s)‖²] ≤ (‖∇^j U(z)‖_F / j!)² * b_j^{2j}`. -/
theorem lemma3_part1_Uj {n p k d r' j : ℕ} {lam ε : ℝ}
    (hk : 1 ≤ k) (hkp : k ≤ p) (hlam : 0 < lam) (hj : 1 ≤ j)
    (P : (Fin n × Fin p → ℝ) →ₗ[ℝ] (Fin (d + (r' + 1)) → ℝ)) (hP : IsLinearContraction P)
    (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ) (z : Fin (d + (r' + 1)) → ℝ) :
    ∫ gv : (Fin n → ℝ) × SpikeIndex p k,
        bladeNormSq (Uterm ε f j z (P (shiftMat lam gv.1 gv.2)))
        ∂(shiftLaw n p k hkp) ≤
      (tnorm (Uwedge ε f) j z / (j.factorial : ℝ)) ^ 2 *
        (momentTensorNorm (shiftLaw n p k hkp)
          (fun gv => P (shiftMat lam gv.1 gv.2)) j) ^ (2 * j) := by
  let N := d + (r' + 1)
  let B : (Fin j → Fin N) → BladeIdx N (r' + 1) → ℝ := fun a I =>
    (1 / (j.factorial : ℝ)) * MvPolynomial.eval z (iterPd j a (Uwedge ε f I))
  have hU_eq : ∀ s : Fin N → ℝ,
      bladeNormSq (Uterm ε f j z s) =
        ∑ I : BladeIdx N (r' + 1), (∑ a : Fin j → Fin N, B a I * ∏ m : Fin j, s (a m)) ^ 2 := by
    intro s
    unfold bladeNormSq Uterm
    refine Finset.sum_congr rfl fun I _ => ?_
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by simp only [B]; ring
  simp_rw [hU_eq]
  have hrms := tensor_contraction_rms_le (shiftLaw n p k hkp) hj
    (fun gv => P (shiftMat lam gv.1 gv.2))
    (integrable_prod_P_shiftMat hk hkp hlam P hP j) B
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrms 2
  rw [Real.sq_sqrt (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    mul_pow, ← pow_mul, mul_comm j 2,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
  refine hsq.trans_eq ?_
  rw [mul_comm]
  congr 1
  unfold tnorm vecNorm valVec tens
  rw [div_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fintype.sum_prod_type,
    Finset.sum_comm]
  rw [div_eq_mul_inv, mul_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  simp only [B, one_div, mul_pow, inv_pow]

/-- **Lemma 3(1b) (Conditional RMS of `ι_{Q s} U_j`):**
For any linear contraction `P : ℝ^{n × p} → ℝ^{d + r}` and `ε > 0`,
`E_s[‖ι_{Q_z (P s)} U_j(z, P s)‖²] ≤ (√j * ‖∇^j U(z)‖_F / j!)² * b_{j+1}^{2(j+1)}`. -/
theorem lemma3_part1_iota {n p k d r' j : ℕ} {lam ε : ℝ}
    (hk : 1 ≤ k) (hkp : k ≤ p) (hlam : 0 < lam) (hε : 0 < ε) (hj : 1 ≤ j)
    (P : (Fin n × Fin p → ℝ) →ₗ[ℝ] (Fin (d + (r' + 1)) → ℝ)) (hP : IsLinearContraction P)
    (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ) (z : Fin (d + (r' + 1)) → ℝ) :
    ∫ gv : (Fin n → ℝ) × SpikeIndex p k,
        bladeNormSq (interiorMult (Qproj ε f z (P (shiftMat lam gv.1 gv.2)))
          (Uterm ε f j z (P (shiftMat lam gv.1 gv.2))))
        ∂(shiftLaw n p k hkp) ≤
      ((j : ℝ) * (tnorm (Uwedge ε f) j z / (j.factorial : ℝ)) ^ 2) *
        (momentTensorNorm (shiftLaw n p k hkp)
          (fun gv => P (shiftMat lam gv.1 gv.2)) (j + 1)) ^ (2 * (j + 1)) := by
  let N := d + (r' + 1)
  let B : (Fin (j + 1) → Fin N) → BladeIdx N r' → ℝ := fun a J =>
    (1 / (j.factorial : ℝ)) *
      interiorMult (Qproj ε f z (Pi.single (a (Fin.last j)) 1))
        (fun I => MvPolynomial.eval z (iterPd j (Fin.init a) (Uwedge ε f I))) J
  have hiota_eq : ∀ s : Fin N → ℝ,
      bladeNormSq (interiorMult (Qproj ε f z s) (Uterm ε f j z s)) =
        ∑ J : BladeIdx N r', (∑ a : Fin (j + 1) → Fin N, B a J * ∏ m : Fin (j + 1), s (a m)) ^ 2 := by
    intro s
    unfold bladeNormSq
    refine Finset.sum_congr rfl fun J _ => ?_
    congr 1
    have hQs : Qproj ε f z s = ∑ b : Fin N, s b • Qproj ε f z (Pi.single b 1) := by
      have hs : s = ∑ b : Fin N, s b • Pi.single b (1 : ℝ) := by
        ext c; simp [Finset.sum_apply, Pi.single_apply]
      have hQlin : ∀ (t : Finset (Fin N)) (c : Fin N → ℝ),
          Qproj ε f z (∑ b ∈ t, c b • Pi.single b (1 : ℝ)) =
            ∑ b ∈ t, c b • Qproj ε f z (Pi.single b (1 : ℝ)) := by
        intro t c
        induction t using Finset.induction_on with
        | empty =>
          ext u; unfold Qproj projV interiorMult bladeInner; simp
        | @insert b t hb iht =>
          rw [Finset.sum_insert hb, Finset.sum_insert hb]
          ext u
          have hadd : ∀ s₁ s₂, Qproj ε f z (s₁ + s₂) u = Qproj ε f z s₁ u + Qproj ε f z s₂ u := by
            intro s₁ s₂; unfold Qproj; rw [projV_add]; simp [Pi.add_apply]; ring
          have hsmul : ∀ (α : ℝ) (s₁ : Fin N → ℝ), Qproj ε f z (α • s₁) u = α * Qproj ε f z s₁ u := by
            intro α s₁; unfold Qproj projV
            rw [interiorMult_smul_left]
            unfold bladeInner
            simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum, mul_div_assoc]
            ring
          rw [hadd, hsmul, iht]
          simp [Pi.add_apply, Pi.smul_apply]
      conv_lhs => rw [hs]
      exact hQlin Finset.univ s
    have hint_lin_left : ∀ (t : Finset (Fin N)) (c : Fin N → ℝ) (u : BladeIdx N (r' + 1) → ℝ),
        interiorMult (∑ b ∈ t, c b • Qproj ε f z (Pi.single b (1 : ℝ))) u =
          ∑ b ∈ t, c b • interiorMult (Qproj ε f z (Pi.single b (1 : ℝ))) u := by
      intro t c u
      induction t using Finset.induction_on with
      | empty => ext K; simp [interiorMult]
      | @insert b t hb iht =>
        rw [Finset.sum_insert hb, interiorMult_add_left, interiorMult_smul_left, iht,
          Finset.sum_insert hb]
    have hU_sum : Uterm ε f j z s =
        ∑ a₀ : Fin j → Fin N, ((1 / (j.factorial : ℝ)) * ∏ m : Fin j, s (a₀ m)) •
          (fun I => MvPolynomial.eval z (iterPd j a₀ (Uwedge ε f I))) := by
      ext I; unfold Uterm
      rw [Finset.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₀ _ => by simp [Pi.smul_apply]; ring
    rw [hQs, hint_lin_left, Finset.sum_apply]
    simp_rw [Pi.smul_apply, smul_eq_mul, hU_sum, interiorMult_sum_right, Finset.sum_apply,
      interiorMult_smul_right, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm, ← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv (snocEq j) _ _ fun p => ?_)
    simp only [snocEq, Equiv.coe_fn_mk, B, Fin.init_snoc, Fin.snoc_last,
      Fin.prod_univ_castSucc, Fin.snoc_castSucc]
    ring
  simp_rw [hiota_eq]
  have hrms := tensor_contraction_rms_le (shiftLaw n p k hkp) (Nat.succ_pos j)
    (fun gv => P (shiftMat lam gv.1 gv.2))
    (integrable_prod_P_shiftMat hk hkp hlam P hP (j + 1)) B
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrms 2
  rw [Real.sq_sqrt (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    mul_pow, ← pow_mul, mul_comm (j + 1) 2,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
  refine hsq.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by unfold momentTensorNorm; positivity) _)
  rw [← (snocEq j).sum_comp, Fintype.sum_prod_type]
  have hinner : ∀ a₀ : Fin j → Fin N,
      ∑ b : Fin N, ∑ J : BladeIdx N r', (B (snocEq j (a₀, b)) J) ^ 2 ≤
        ((j : ℝ) / (j.factorial : ℝ) ^ 2) *
          bladeNormSq (fun I => MvPolynomial.eval z (iterPd j a₀ (Uwedge ε f I))) := by
    intro a₀
    have hfac : ∀ b : Fin N,
        ∑ J : BladeIdx N r', (B (snocEq j (a₀, b)) J) ^ 2 =
          (1 / (j.factorial : ℝ) ^ 2) *
            bladeNormSq (interiorMult (Qproj ε f z (Pi.single b 1))
              (fun I => MvPolynomial.eval z (iterPd j a₀ (Uwedge ε f I)))) := by
      intro b
      unfold bladeNormSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      simp only [B, snocEq, Equiv.coe_fn_mk, Fin.init_snoc, Fin.snoc_last, one_div, mul_pow, inv_pow]
    simp_rw [hfac, ← Finset.mul_sum]
    calc (1 / (j.factorial : ℝ) ^ 2) *
          ∑ b : Fin N, bladeNormSq (interiorMult (Qproj ε f z (Pi.single b 1))
            (fun I => MvPolynomial.eval z (iterPd j a₀ (Uwedge ε f I))))
        ≤ (1 / (j.factorial : ℝ) ^ 2) *
            ((j : ℝ) * bladeNormSq (fun I => MvPolynomial.eval z (iterPd j a₀ (Uwedge ε f I)))) :=
          mul_le_mul_of_nonneg_left (iterPd_Uwedge_Q_contraction_le hε f z j a₀) (by positivity)
      _ = _ := by ring
  calc ∑ a₀ : Fin j → Fin N, ∑ b : Fin N, ∑ J : BladeIdx N r', (B (snocEq j (a₀, b)) J) ^ 2
      ≤ ∑ a₀ : Fin j → Fin N, ((j : ℝ) / (j.factorial : ℝ) ^ 2) *
          bladeNormSq (fun I => MvPolynomial.eval z (iterPd j a₀ (Uwedge ε f I))) :=
        Finset.sum_le_sum fun a₀ _ => hinner a₀
    _ = ((j : ℝ) / (j.factorial : ℝ) ^ 2) *
          ∑ a₀ : Fin j → Fin N, bladeNormSq (fun I => MvPolynomial.eval z (iterPd j a₀ (Uwedge ε f I))) :=
        (Finset.mul_sum ..).symm
    _ = (j : ℝ) * (tnorm (Uwedge ε f) j z / (j.factorial : ℝ)) ^ 2 := by
        unfold bladeNormSq tnorm vecNorm valVec tens
        rw [div_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Fintype.sum_prod_type, Finset.sum_comm]
        ring

set_option maxHeartbeats 600000 in
/-- **Lemma 3(2) (Uniform path control on `G`):**
On the event `G`, for every `t ∈ [0, 1]`,
`‖U(z + t s)‖² ≥ ‖U(z)‖² / 4` and `‖P_{z + t s} s‖² ≤ (2 M)²`. -/
theorem lemma3_part2_path_control {d r' D_U : ℕ} {ε M : ℝ}
    (hε : 0 < ε) (hM : 0 < M)
    (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    (hdeg : ∀ I, (Uwedge ε f I).totalDegree ≤ D_U)
    {z s : Fin (d + (r' + 1)) → ℝ}
    (hG : eventG ε f D_U M z s)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    bladeNormSq (UwedgeEval ε f z) / 4 ≤ bladeNormSq (UwedgeEval ε f (z + t • s)) ∧
    ∑ a : Fin (d + (r' + 1)), (projV ε f (z + t • s) s a) ^ 2 ≤ (2 * M) ^ 2 := by
  let N := d + (r' + 1)
  rcases hG with ⟨hG1, hG2⟩
  have hgeom : ∑ j ∈ Finset.Icc 1 D_U, ((2 : ℝ) ^ j)⁻¹ ≤ 1 := by
    have hsub : Finset.Icc 1 D_U ⊆ Finset.range (D_U + 1) \ {0} := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton]
      omega
    have hsum_range : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ j = 2 - (1 / 2 : ℝ) ^ m := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm, pow_succ]
        ring
    calc ∑ j ∈ Finset.Icc 1 D_U, ((2 : ℝ) ^ j)⁻¹
        = ∑ j ∈ Finset.Icc 1 D_U, (1 / 2 : ℝ) ^ j := by
          refine Finset.sum_congr rfl fun j _ => by rw [one_div, inv_pow]
      _ ≤ ∑ j ∈ Finset.range (D_U + 1) \ {0}, (1 / 2 : ℝ) ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (∑ j ∈ Finset.range (D_U + 1), (1 / 2 : ℝ) ^ j) - 1 := by
          have h0 : ({0} : Finset ℕ) ⊆ Finset.range (D_U + 1) := by simp
          have hsd := Finset.sum_sdiff h0 (f := fun j => (1 / 2 : ℝ) ^ j)
          simp only [Finset.sum_singleton, pow_zero] at hsd
          linarith
      _ = 1 - (1 / 2 : ℝ) ^ D_U := by rw [hsum_range D_U]; ring
      _ ≤ 1 := by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) D_U]
  -- Helper: Cauchy-Schwarz for `‖∑_{j=1}^{D_U} t^j v_j‖² ≤ (∑ 2^{-j}) (∑ 2^j ‖v_j‖²)`
  have hcs_sum : ∀ {ι : Type} [Fintype ι] (v : ℕ → ι → ℝ),
      ∑ I : ι, (∑ j ∈ Finset.Icc 1 D_U, t ^ j * v j I) ^ 2 ≤
        ∑ j ∈ Finset.Icc 1 D_U, (2 : ℝ) ^ j * ∑ I : ι, (v j I) ^ 2 := by
    intro ι _ v
    have hpt : ∀ I : ι, (∑ j ∈ Finset.Icc 1 D_U, t ^ j * v j I) ^ 2 ≤
        (∑ j ∈ Finset.Icc 1 D_U, ((2 : ℝ) ^ j)⁻¹) *
          (∑ j ∈ Finset.Icc 1 D_U, (2 : ℝ) ^ j * (v j I) ^ 2) := by
      intro I
      have hrewrite : ∑ j ∈ Finset.Icc 1 D_U, t ^ j * v j I =
          ∑ j ∈ Finset.Icc 1 D_U, (t ^ j * (Real.sqrt ((2 : ℝ) ^ j))⁻¹) *
            (Real.sqrt ((2 : ℝ) ^ j) * v j I) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hpos : Real.sqrt ((2 : ℝ) ^ j) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hpos]
      rw [hrewrite]
      calc (∑ j ∈ Finset.Icc 1 D_U, (t ^ j * (Real.sqrt ((2 : ℝ) ^ j))⁻¹) *
              (Real.sqrt ((2 : ℝ) ^ j) * v j I)) ^ 2
          ≤ (∑ j ∈ Finset.Icc 1 D_U, (t ^ j * (Real.sqrt ((2 : ℝ) ^ j))⁻¹) ^ 2) *
              (∑ j ∈ Finset.Icc 1 D_U, (Real.sqrt ((2 : ℝ) ^ j) * v j I) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ (∑ j ∈ Finset.Icc 1 D_U, ((2 : ℝ) ^ j)⁻¹) *
              (∑ j ∈ Finset.Icc 1 D_U, (2 : ℝ) ^ j * (v j I) ^ 2) := by
            refine mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
              (Finset.sum_nonneg fun _ _ => by positivity)
            · refine Finset.sum_le_sum fun j _ => ?_
              rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
              have ht2 : (t ^ j) ^ 2 ≤ 1 := pow_le_one₀ (pow_nonneg ht0 j) (pow_le_one₀ ht0 ht1)
              exact mul_le_of_le_one_left (by positivity) ht2
            · refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
              rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc ∑ I : ι, (∑ j ∈ Finset.Icc 1 D_U, t ^ j * v j I) ^ 2
        ≤ ∑ I : ι, (∑ j ∈ Finset.Icc 1 D_U, ((2 : ℝ) ^ j)⁻¹) *
            (∑ j ∈ Finset.Icc 1 D_U, (2 : ℝ) ^ j * (v j I) ^ 2) :=
          Finset.sum_le_sum fun I _ => hpt I
      _ = (∑ j ∈ Finset.Icc 1 D_U, ((2 : ℝ) ^ j)⁻¹) *
            ∑ j ∈ Finset.Icc 1 D_U, (2 : ℝ) ^ j * ∑ I : ι, (v j I) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
      _ ≤ 1 * ∑ j ∈ Finset.Icc 1 D_U, (2 : ℝ) ^ j * ∑ I : ι, (v j I) ^ 2 :=
          mul_le_mul_of_nonneg_right hgeom
            (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ = _ := one_mul _
  -- Split `range (D_U + 1)` into `{0}` and `Icc 1 D_U`
  have hrange_split : ∀ (g : ℕ → ℝ),
      ∑ j ∈ Finset.range (D_U + 1), g j = g 0 + ∑ j ∈ Finset.Icc 1 D_U, g j := by
    intro g
    have hdisj : Disjoint ({0} : Finset ℕ) (Finset.Icc 1 D_U) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_Icc]; omega
    have hunion : ({0} : Finset ℕ) ∪ Finset.Icc 1 D_U = Finset.range (D_U + 1) := by
      ext j; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Icc, Finset.mem_range]
      omega
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton]
  -- Bound 1: `‖U(z + t s) - U(z)‖² ≤ ‖U(z)‖² / 4`, hence `‖U(z + t s)‖ ≥ ‖U(z)‖ / 2`
  have hdiff_U : bladeNormSq (fun I => UwedgeEval ε f (z + t • s) I - UwedgeEval ε f z I) ≤
      bladeNormSq (UwedgeEval ε f z) / 4 := by
    have hdiff_eq : ∀ I, UwedgeEval ε f (z + t • s) I - UwedgeEval ε f z I =
        ∑ j ∈ Finset.Icc 1 D_U, t ^ j * Uterm ε f j z s I := by
      intro I
      rw [UwedgeEval_taylor ε f hdeg z s t I, hrange_split, pow_zero, one_mul, Uterm_zero]
      ring
    unfold bladeNormSq
    simp_rw [hdiff_eq]
    refine (hcs_sum (fun j => Uterm ε f j z s)).trans ?_
    refine le_trans ?_ hG2
    refine Finset.sum_le_sum fun j _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold bladeNormSq
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg M⁻¹) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hnorm_U : Real.sqrt (bladeNormSq (UwedgeEval ε f z)) / 2 ≤
      Real.sqrt (bladeNormSq (UwedgeEval ε f (z + t • s))) := by
    -- Triangle inequality: `‖U_0‖ ≤ ‖U_t‖ + ‖U_t - U_0‖`
    have htri : Real.sqrt (bladeNormSq (UwedgeEval ε f z)) ≤
        Real.sqrt (bladeNormSq (UwedgeEval ε f (z + t • s))) +
        Real.sqrt (bladeNormSq (fun I => UwedgeEval ε f (z + t • s) I - UwedgeEval ε f z I)) := by
      have hsq : bladeNormSq (UwedgeEval ε f z) ≤
          (Real.sqrt (bladeNormSq (UwedgeEval ε f (z + t • s))) +
            Real.sqrt (bladeNormSq (fun I => UwedgeEval ε f (z + t • s) I - UwedgeEval ε f z I))) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (bladeNormSq_nonneg _), Real.sq_sqrt (bladeNormSq_nonneg _)]
        have hcs : bladeInner (UwedgeEval ε f (z + t • s))
              (fun I => UwedgeEval ε f (z + t • s) I - UwedgeEval ε f z I) ≤
            Real.sqrt (bladeNormSq (UwedgeEval ε f (z + t • s))) *
              Real.sqrt (bladeNormSq (fun I => UwedgeEval ε f (z + t • s) I - UwedgeEval ε f z I)) := by
          rw [← Real.sqrt_mul (bladeNormSq_nonneg _)]
          refine Real.le_sqrt_of_sq_le ?_
          exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        have hiden : bladeNormSq (UwedgeEval ε f z) =
            bladeNormSq (UwedgeEval ε f (z + t • s)) +
            bladeNormSq (fun I => UwedgeEval ε f (z + t • s) I - UwedgeEval ε f z I) -
            2 * bladeInner (UwedgeEval ε f (z + t • s))
              (fun I => UwedgeEval ε f (z + t • s) I - UwedgeEval ε f z I) := by
          unfold bladeNormSq bladeInner
          rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun I _ => by ring
        -- Wait: we want `U_0 = U_t - (U_t - U_0)`, so `‖U_0‖² = ‖U_t‖² + ‖U_t - U_0‖² - 2 ⟨U_t, U_t - U_0⟩`
        -- and `-⟨U_t, U_t - U_0⟩ ≤ ‖U_t‖ ‖U_t - U_0‖`!
        have hcs_neg : -bladeInner (UwedgeEval ε f (z + t • s))
              (fun I => UwedgeEval ε f (z + t • s) I - UwedgeEval ε f z I) ≤
            Real.sqrt (bladeNormSq (UwedgeEval ε f (z + t • s))) *
              Real.sqrt (bladeNormSq (fun I => UwedgeEval ε f (z + t • s) I - UwedgeEval ε f z I)) := by
          rw [← Real.sqrt_mul (bladeNormSq_nonneg _)]
          refine Real.le_sqrt_of_sq_le ?_
          rw [neg_sq]
          exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        linarith
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    have hdiff_sqrt : Real.sqrt (bladeNormSq (fun I => UwedgeEval ε f (z + t • s) I - UwedgeEval ε f z I)) ≤
        Real.sqrt (bladeNormSq (UwedgeEval ε f z)) / 2 := by
      have : Real.sqrt (bladeNormSq (UwedgeEval ε f z) / 4) =
          Real.sqrt (bladeNormSq (UwedgeEval ε f z)) / 2 := by
        rw [Real.sqrt_div (bladeNormSq_nonneg _), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      rw [← this]
      exact Real.sqrt_le_sqrt hdiff_U
    linarith
  have hU_lb : bladeNormSq (UwedgeEval ε f z) / 4 ≤ bladeNormSq (UwedgeEval ε f (z + t • s)) := by
    have hsq := pow_le_pow_left₀ (by positivity) hnorm_U 2
    rw [div_pow, Real.sq_sqrt (bladeNormSq_nonneg _), Real.sq_sqrt (bladeNormSq_nonneg _)] at hsq
    linarith
  -- Bound 2: `‖ι_{Q_0 s} U(z + t s)‖² ≤ M² ‖U(z)‖² / 4`, hence `‖P_t (Q_0 s)‖ ≤ M` and `‖P_t s‖ ≤ 2 M`
  have hiota_bd : bladeNormSq (interiorMult (Qproj ε f z s) (UwedgeEval ε f (z + t • s))) ≤
      M ^ 2 * bladeNormSq (UwedgeEval ε f z) / 4 := by
    have hU_lin : UwedgeEval ε f (z + t • s) =
        ∑ j ∈ Finset.range (D_U + 1), t ^ j • Uterm ε f j z s := by
      ext I; rw [UwedgeEval_taylor ε f hdeg z s t I, Finset.sum_apply]; simp
    have hiota_eq : interiorMult (Qproj ε f z s) (UwedgeEval ε f (z + t • s)) =
        fun J => ∑ j ∈ Finset.Icc 1 D_U, t ^ j * interiorMult (Qproj ε f z s) (Uterm ε f j z s) J := by
      rw [hU_lin, interiorMult_sum_right]
      ext J
      rw [Finset.sum_apply, hrange_split]
      simp only [interiorMult_smul_right, Pi.smul_apply, smul_eq_mul, pow_zero, one_mul,
        Uterm_zero, interiorMult_Qproj_UwedgeEval hε f z s, Pi.zero_apply, zero_add]
    unfold bladeNormSq
    rw [hiota_eq]
    refine (hcs_sum (fun j => interiorMult (Qproj ε f z s) (Uterm ε f j z s))).trans ?_
    have hmul := mul_le_mul_of_nonneg_left hG2 (sq_nonneg M)
    refine le_trans ?_ (hmul.trans_eq (by unfold bladeNormSq; ring))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hM2 : M ^ 2 * (M⁻¹ ^ 2) = 1 := by field_simp [hM.ne']
    have hnn := bladeNormSq_nonneg (Uterm ε f j z s)
    unfold bladeNormSq
    calc (2 : ℝ) ^ j * ∑ I, (interiorMult (Qproj ε f z s) (Uterm ε f j z s) I) ^ 2
        = M ^ 2 * ((2 : ℝ) ^ j * (M⁻¹ ^ 2 *
            ∑ I, (interiorMult (Qproj ε f z s) (Uterm ε f j z s) I) ^ 2)) := by
          rw [← mul_assoc, mul_comm (M ^ 2) ((2 : ℝ) ^ j), mul_assoc ((2 : ℝ) ^ j),
            ← mul_assoc (M ^ 2), hM2, one_mul]
      _ ≤ M ^ 2 * ((2 : ℝ) ^ j * (bladeNormSq (Uterm ε f j z s) +
            M⁻¹ ^ 2 * ∑ I, (interiorMult (Qproj ε f z s) (Uterm ε f j z s) I) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (sq_nonneg M)
          linarith
  have hPt_Qs : ∑ a : Fin N, (projV ε f (z + t • s) (Qproj ε f z s) a) ^ 2 ≤ M ^ 2 := by
    rw [projV_normSq_eq_interiorMult hε f (z + t • s) (Qproj ε f z s)]
    rw [div_le_iff₀ (bladeNormSq_UwedgeEval_pos hε f (z + t • s))]
    calc bladeNormSq (interiorMult (Qproj ε f z s) (UwedgeEval ε f (z + t • s)))
        ≤ M ^ 2 * (bladeNormSq (UwedgeEval ε f z) / 4) := by linarith
      _ ≤ M ^ 2 * bladeNormSq (UwedgeEval ε f (z + t • s)) :=
          mul_le_mul_of_nonneg_left hU_lb (sq_nonneg M)
  have hPt_P0s : ∑ a : Fin N, (projV ε f (z + t • s) (projV ε f z s) a) ^ 2 ≤ M ^ 2 :=
    (projV_contraction hε f (z + t • s) (projV ε f z s)).trans hG1
  have hPt_s : ∑ a : Fin N, (projV ε f (z + t • s) s a) ^ 2 ≤ (2 * M) ^ 2 := by
    have hadd : ∀ a, projV ε f (z + t • s) s a =
        projV ε f (z + t • s) (projV ε f z s) a + projV ε f (z + t • s) (Qproj ε f z s) a := by
      intro a
      have hs_split : s = projV ε f z s + Qproj ε f z s := by
        ext c; unfold Qproj; simp [Pi.add_apply]
      calc projV ε f (z + t • s) s a
          = projV ε f (z + t • s) (projV ε f z s + Qproj ε f z s) a := by rw [← hs_split]
        _ = projV ε f (z + t • s) (projV ε f z s) a + projV ε f (z + t • s) (Qproj ε f z s) a :=
            projV_add ε f (z + t • s) _ _ a
    simp_rw [hadd]
    have h2ab : ∀ a : Fin N,
        (projV ε f (z + t • s) (projV ε f z s) a + projV ε f (z + t • s) (Qproj ε f z s) a) ^ 2 ≤
          2 * (projV ε f (z + t • s) (projV ε f z s) a) ^ 2 +
          2 * (projV ε f (z + t • s) (Qproj ε f z s) a) ^ 2 := by
      intro a; nlinarith [sq_nonneg (projV ε f (z + t • s) (projV ε f z s) a -
        projV ε f (z + t • s) (Qproj ε f z s) a)]
    calc ∑ a : Fin N, (projV ε f (z + t • s) (projV ε f z s) a +
            projV ε f (z + t • s) (Qproj ε f z s) a) ^ 2
        ≤ ∑ a : Fin N, (2 * (projV ε f (z + t • s) (projV ε f z s) a) ^ 2 +
            2 * (projV ε f (z + t • s) (Qproj ε f z s) a) ^ 2) :=
          Finset.sum_le_sum fun a _ => h2ab a
      _ = 2 * (∑ a : Fin N, (projV ε f (z + t • s) (projV ε f z s) a) ^ 2) +
          2 * (∑ a : Fin N, (projV ε f (z + t • s) (Qproj ε f z s) a) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * M ^ 2 + 2 * M ^ 2 := by linarith
      _ = (2 * M) ^ 2 := by ring
  exact ⟨hU_lb, hPt_s⟩

/-! ### Section 5: Explicit constants `C_4, C_G` and Lemma 3(3) (`Pr(G^c) ≤ C_G D M`) -/

/-- Constant `C_4 = 6 · 2^{1/4} e C_2 C_b² = 24 √2 e C_b² ≈ 806.82` from Appendix B. -/
def C4_const : ℝ :=
  6 * (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp 1 * (4 * (2 : ℝ) ^ (1 / 4 : ℝ)) * Cb ^ 2

/-- Constant `C_G = 1 + (1 + 2 · 9604) √32 C_4 ≈ 8.767 × 10^7 < 8.8 × 10^7` from Lemma 3(3). -/
def CG_const : ℝ :=
  1 + (1 + 2 * 9604) * Real.sqrt 32 * C4_const

theorem C4_const_pos : 0 < C4_const := by
  unfold C4_const; have := Cb_pos; positivity

theorem CG_const_pos : 0 < CG_const := by
  unfold CG_const; have := C4_const_pos; positivity

theorem C4_const_lt : C4_const < 809 := by
  have h2_eq : (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt 2 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.sqrt_eq_rpow]; norm_num
  have hC4_eq : C4_const = 24 * Real.sqrt 2 * Real.exp 1 * Cb ^ 2 := by
    unfold C4_const
    calc _ = 24 * ((2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (1 / 4 : ℝ)) * Real.exp 1 * Cb ^ 2 := by ring
      _ = _ := by rw [h2_eq]
  have hsqrt2 : Real.sqrt 2 < 1.4143 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hexp1 : Real.exp 1 < 2.7183 := by
    exact Real.exp_one_lt_d9.trans (by norm_num)
  have hCb : Cb < 2.96 := Cb_lt_296
  have hCb2 : Cb ^ 2 < 2.96 ^ 2 := pow_lt_pow_left₀ hCb Cb_pos.le (by norm_num)
  rw [hC4_eq]
  have h1 : 24 * Real.sqrt 2 < 24 * 1.4143 := by linarith
  have h2 : 24 * Real.sqrt 2 * Real.exp 1 < 24 * 1.4143 * 2.7183 :=
    mul_lt_mul h1 hexp1.le (Real.exp_pos 1) (by positivity)
  have h3 : 24 * Real.sqrt 2 * Real.exp 1 * Cb ^ 2 < 24 * 1.4143 * 2.7183 * 2.96 ^ 2 :=
    mul_lt_mul h2 hCb2.le (sq_pos_of_pos Cb_pos) (by positivity)
  linarith

theorem CG_const_lt : CG_const < 8.8e7 := by
  unfold CG_const
  have hsqrt32 : Real.sqrt 32 < 5.6569 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hC4 := C4_const_lt
  have h1 : Real.sqrt 32 * C4_const < 5.6569 * 809 :=
    mul_lt_mul hsqrt32 hC4.le C4_const_pos (by norm_num)
  linarith

/-- Elementary factorial lower bound: `(j / e)^j ≤ j!` for all `j : ℕ`. -/
private theorem div_exp_pow_le_factorial (j : ℕ) :
    ((j : ℝ) / Real.exp 1) ^ j ≤ (j.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (j : ℝ) (Nat.cast_nonneg j) j
  rw [div_pow, ← Real.exp_nat_mul, mul_one]
  rw [div_le_iff₀ (Real.exp_pos (j : ℝ))]
  rwa [div_le_iff₀ (by positivity : (0 : ℝ) < (j.factorial : ℝ)), mul_comm] at h

/-- Elementary inequality `e * √j * (j + 1) ≤ 6^j` for all `j ≥ 1`. -/
private theorem exp_sqrt_succ_le_six_pow {j : ℕ} (hj : 1 ≤ j) :
    Real.exp 1 * Real.sqrt (j : ℝ) * ((j : ℝ) + 1) ≤ (6 : ℝ) ^ j := by
  induction j, hj using Nat.le_induction with
  | base =>
    have he : Real.exp 1 < 2.7183 := Real.exp_one_lt_d9.trans (by norm_num)
    simp only [Nat.cast_one, Real.sqrt_one, mul_one, pow_one]
    linarith
  | succ m hm ih =>
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hsqrt : Real.sqrt ((m : ℝ) + 1) ≤ 2 * Real.sqrt (m : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hlin : ((m : ℝ) + 1 + 1) ≤ 3 * ((m : ℝ) + 1) := by linarith
    calc Real.exp 1 * Real.sqrt ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + 1)
        = Real.exp 1 * Real.sqrt ((m : ℝ) + 1) * ((m : ℝ) + 1 + 1) := by push_cast; ring
      _ ≤ Real.exp 1 * (2 * Real.sqrt (m : ℝ)) * (3 * ((m : ℝ) + 1)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hsqrt (Real.exp_pos 1).le) hlin
            (by positivity) (by positivity)
      _ = 6 * (Real.exp 1 * Real.sqrt (m : ℝ) * ((m : ℝ) + 1)) := by ring
      _ ≤ 6 * (6 : ℝ) ^ m := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (6 : ℝ) ^ (m + 1) := (pow_succ' 6 m).symm

/-- Elementary inequality `(1 + 1/j)^j ≤ e` for `j ≥ 1`. -/
private theorem one_add_inv_pow_le_exp {j : ℕ} (hj : 1 ≤ j) :
    (1 + (j : ℝ)⁻¹) ^ j ≤ Real.exp 1 := by
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (zero_lt_one.trans_le hj)
  have h1 : 1 + (j : ℝ)⁻¹ ≤ Real.exp ((j : ℝ)⁻¹) := by
    have := Real.add_one_le_exp ((j : ℝ)⁻¹); linarith
  calc (1 + (j : ℝ)⁻¹) ^ j ≤ (Real.exp ((j : ℝ)⁻¹)) ^ j := pow_le_pow_left₀ (by positivity) h1 j
    _ = Real.exp ((j : ℝ) * (j : ℝ)⁻¹) := (Real.exp_nat_mul _ _).symm
    _ = Real.exp 1 := by rw [mul_inv_cancel₀ hjpos.ne']

/-- Weight ratio bound `w_{j+1} ≤ 2^{1/4} w_j` for `j ≥ 1, A > 0`. -/
private theorem dyadW_succ_le {A : ℝ} (hA : 0 < A) {j : ℕ} (hj : 1 ≤ j) :
    dyadW A (j + 1) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * dyadW A j := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjpos : (0 : ℝ) < j := by linarith
  unfold dyadW
  rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  refine min_le_min ?_ ?_
  · rw [div_le_iff₀ hA]
    calc (j : ℝ) + 1 ≤ 2 * (j : ℝ) := by linarith
      _ = 2 * ((j : ℝ) / A) * A := by field_simp [hA.ne']
  · calc A / ((j : ℝ) + 1) ≤ A / (j : ℝ) :=
          div_le_div_of_nonneg_left hA.le hjpos (by linarith)
      _ ≤ 2 * (A / (j : ℝ)) := by linarith [div_nonneg hA.le hjpos.le]

private theorem continuous_projV_normSq {d r' : ℕ} {ε : ℝ} (hε : 0 < ε)
    (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ) :
    Continuous (fun p : (Fin (d + (r' + 1)) → ℝ) × (Fin (d + (r' + 1)) → ℝ) =>
      ∑ a : Fin (d + (r' + 1)), (projV ε f p.1 p.2 a) ^ 2) := by
  let N := d + (r' + 1)
  have hU_cont : ∀ I, Continuous (fun z : Fin N → ℝ => UwedgeEval ε f z I) :=
    fun I => MvPolynomial.continuous_eval (Uwedge ε f I)
  have hden_cont : Continuous (fun z : Fin N → ℝ => bladeNormSq (UwedgeEval ε f z)) := by
    unfold bladeNormSq
    exact continuous_sum_ms _ _ fun I _ => (hU_cont I).pow 2
  have hint_cont : ∀ (v : (Fin N → ℝ) × (Fin N → ℝ) → Fin N → ℝ),
      (∀ c, Continuous (fun p => v p c)) →
      ∀ J, Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) =>
        interiorMult (v p) (UwedgeEval ε f p.1) J) := by
    intro v hv J
    unfold interiorMult
    exact continuous_sum_ms _ _ fun I _ =>
      ((hU_cont I).comp continuous_fst).mul
        (continuous_sum_ms _ _ fun k _ => by
          split_ifs
          · exact continuous_const.mul (hv _)
          · exact continuous_const)
  refine continuous_sum_ms _ _ fun a _ => Continuous.pow ?_ 2
  unfold projV bladeInner
  refine Continuous.div ?_ (hden_cont.comp continuous_fst) (fun p => (bladeNormSq_UwedgeEval_pos hε f p.1).ne')
  refine continuous_sum_ms _ _ fun J _ => ?_
  exact (hint_cont (fun _ => Pi.single a 1) (fun _ => continuous_const) J).mul
    (hint_cont Prod.snd (fun c => (continuous_apply c).comp continuous_snd) J)

set_option maxHeartbeats 1200000 in
/-- **Lemma 3(3) (Failure probability `Pr(G^c) ≤ C_G D M`):**
Under the hypotheses of Theorem 2 (`1 ≤ r' + 1 ≤ D ≤ n`, `1 ≤ k < √p`, `λ > 0`, `λ/p ≤ M^3`),
with `D_U := D - (r' + 1)` and any linear contraction `P : ℝ^{n × p} → ℝ^{d + r' + 1}`,
`Pr_{Z, g, v}(¬ G(Z, P S)) ≤ C_G D M` with `C_G < 8.8 × 10^7`. -/
theorem lemma3_part3_failure_prob {n p k d r' D : ℕ} {lam ε : ℝ}
    (hk : 1 ≤ k) (hkp : k ^ 2 < p) (hlam : 0 < lam) (hε : 0 < ε)
    (hrD : r' + 1 ≤ D) (hDn : D ≤ n)
    (hlam_M : lam / (p : ℝ) ≤ (paramM n p k lam) ^ 3)
    (P : (Fin n × Fin p → ℝ) →ₗ[ℝ] (Fin (d + (r' + 1)) → ℝ)) (hP : IsLinearContraction P)
    (f : Fin (r' + 1) → MvPolynomial (Fin d) ℝ)
    (hf1 : ∀ i, 1 ≤ (f i).totalDegree) (hsum : ∑ i, (f i).totalDegree ≤ D) :
    let hkp' : k ≤ p := le_trans (Nat.le_self_pow (by norm_num) k) hkp.le
    let μ := (gaussVec (d + (r' + 1))).prod (shiftLaw n p k hkp')
    μ.real {q | ¬ eventG ε f (D - (r' + 1)) (paramM n p k lam) q.1 (P (shiftMat lam q.2.1 q.2.2))} ≤
      CG_const * (D : ℝ) * paramM n p k lam := by
  intro hkp' μ
  let N := d + (r' + 1)
  let D_U := D - (r' + 1)
  let A := paramA p k
  let M := paramM n p k lam
  have hD1 : 1 ≤ D := le_trans (Nat.succ_pos r') hrD
  have hn1 : 1 ≤ n := le_trans hD1 hDn
  have hA : 0 < A := paramA_pos hk hkp
  have hM : 0 < M := paramM_pos hn1 hk hkp hlam
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (zero_lt_one.trans_le hD1)
  -- Measurability of the bad sets `G₁^c` and `G₂^c`
  have hP_meas : Measurable (fun gv : (Fin n → ℝ) × SpikeIndex p k => P (shiftMat lam gv.1 gv.2)) := by
    refine measurable_pi_iff.mpr fun a => ?_
    have hlin : ∀ x : Fin n × Fin p → ℝ, P x a = ∑ ia : Fin n × Fin p, x ia * P (Pi.single ia 1) a := by
      intro x
      have hx : x = ∑ ia : Fin n × Fin p, x ia • Pi.single ia (1 : ℝ) := by
        ext ia'; rw [Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      conv_lhs => rw [hx, map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun ia _ => by
        rw [map_smul, Pi.smul_apply, smul_eq_mul]
    have heq_lin : (fun gv : (Fin n → ℝ) × SpikeIndex p k => P (shiftMat lam gv.1 gv.2) a) =
        fun gv => ∑ ia : Fin n × Fin p, shiftMat lam gv.1 gv.2 ia * P (Pi.single ia 1) a :=
      funext fun gv => hlin _
    rw [heq_lin]
    refine Finset.measurable_sum _ fun ia _ => ?_
    refine Measurable.mul_const ?_ _
    unfold shiftMat
    refine (Measurable.const_mul ?_ _).mul ?_
    · exact (measurable_pi_apply ia.1).comp measurable_fst
    · exact (measurable_of_countable (fun v : SpikeIndex p k => spikeVector v ia.2)).comp measurable_snd
  -- Split `Pr(G^c) ≤ Pr(G₁^c) + Pr(G₂^c)`
  set S1 : Set ((Fin N → ℝ) × ((Fin n → ℝ) × SpikeIndex p k)) :=
    {q | ¬ eventG1 ε f M q.1 (P (shiftMat lam q.2.1 q.2.2))}
  set S2 : Set ((Fin N → ℝ) × ((Fin n → ℝ) × SpikeIndex p k)) :=
    {q | ¬ eventG2 ε f D_U M q.1 (P (shiftMat lam q.2.1 q.2.2))}
  have hsub : {q | ¬ eventG ε f D_U M q.1 (P (shiftMat lam q.2.1 q.2.2))} ⊆ S1 ∪ S2 := by
    intro q hq
    simp only [Set.mem_setOf_eq, eventG, not_and_or] at hq
    exact hq
  have hunion : μ.real {q | ¬ eventG ε f D_U M q.1 (P (shiftMat lam q.2.1 q.2.2))} ≤
      μ.real S1 + μ.real S2 := by
    calc μ.real {q | ¬ eventG ε f D_U M q.1 (P (shiftMat lam q.2.1 q.2.2))}
        ≤ μ.real (S1 ∪ S2) := measureReal_mono hsub
      _ ≤ μ.real S1 + μ.real S2 := measureReal_union_le S1 S2
  -- Part A: `Pr(G₁^c) ≤ D M`
  have hS1_meas : MeasurableSet S1 := by
    have hU_meas : ∀ I, Measurable (fun q : (Fin N → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
        UwedgeEval ε f q.1 I) := fun I =>
      (MvPolynomial.continuous_eval (Uwedge ε f I)).measurable.comp measurable_fst
    have hden_meas : Measurable (fun q : (Fin N → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
        bladeNormSq (UwedgeEval ε f q.1)) :=
      Finset.measurable_sum _ fun I _ => (hU_meas I).pow_const 2
    have hint_meas : ∀ (v : (Fin N → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) → Fin N → ℝ),
        (∀ c, Measurable (fun q => v q c)) →
        ∀ J, Measurable (fun q => interiorMult (v q) (UwedgeEval ε f q.1) J) := by
      intro v hv J; unfold interiorMult
      refine Finset.measurable_sum _ fun I _ => (hU_meas I).mul (Finset.measurable_sum _ fun k _ => ?_)
      split_ifs
      · exact measurable_const.mul (hv _)
      · exact measurable_const
    have hmeas_fn : Measurable (fun q : (Fin N → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
        ∑ a : Fin N, (projV ε f q.1 (P (shiftMat lam q.2.1 q.2.2)) a) ^ 2) := by
      refine Finset.measurable_sum _ fun a _ => Measurable.pow_const ?_ 2
      unfold projV bladeInner
      refine (Finset.measurable_sum _ fun J _ => ?_).div hden_meas
      exact (hint_meas (fun _ => Pi.single a 1) (fun _ => measurable_const) J).mul
        (hint_meas (fun q => P (shiftMat lam q.2.1 q.2.2))
          (fun c => (measurable_pi_apply c).comp (hP_meas.comp measurable_snd)) J)
    have hS1_eq : S1 = {q | M ^ 2 < ∑ a : Fin N, (projV ε f q.1 (P (shiftMat lam q.2.1 q.2.2)) a) ^ 2} := by
      ext q; simp only [S1, Set.mem_setOf_eq, eventG1, not_le]; rfl
    rw [hS1_eq]
    exact measurableSet_lt measurable_const hmeas_fn
  have hPr1 : μ.real S1 ≤ (D : ℝ) * M := by
    -- Compute `E_s[‖P_z (P S)‖²] ≤ (r' + 1) * λ / p ≤ D * λ / p` for every fixed `z`
    have hcond1 : ∀ z : Fin N → ℝ,
        (shiftLaw n p k hkp').real {gv | ¬ eventG1 ε f M z (P (shiftMat lam gv.1 gv.2))} ≤
          (D : ℝ) * M := by
      intro z
      obtain ⟨O, C, hO, hrep, _⟩ := exists_adapted_onb_gradFeps hε f z
      have hle : r' + 1 ≤ N := Nat.le_add_left (r' + 1) d
      -- For each `k : Fin (r' + 1)`, `E[(O_k · P S)^2] ≤ λ / p` by `shift_cov_contraction`
      have hcoord_sq : ∀ m : Fin (r' + 1),
          ∫ gv : (Fin n → ℝ) × SpikeIndex p k,
            (∑ b : Fin N, O b (Fin.castLE hle m) * P (shiftMat lam gv.1 gv.2) b) ^ 2
            ∂(shiftLaw n p k hkp') ≤ lam / (p : ℝ) := by
        intro m
        have h1 := shift_cov_contraction hk hkp' hlam.le P hP (fun b => O b (Fin.castLE hle m))
        have hnorm1 : ∑ b : Fin N, (O b (Fin.castLE hle m)) ^ 2 = 1 := by
          have ho := congr_fun (congr_fun hO (Fin.castLE hle m)) (Fin.castLE hle m)
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ↓reduceIte] at ho
          simpa [sq] using ho
        rw [hnorm1, mul_one] at h1
        exact h1
      have hnorm_eq : ∀ s : Fin N → ℝ,
          ∑ a : Fin N, (projV ε f z s a) ^ 2 =
            ∑ m : Fin (r' + 1), (∑ b : Fin N, O b (Fin.castLE hle m) * s b) ^ 2 := by
        intro s
        rw [projV_normSq_eq_interiorMult hε f z s]
        have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
        have hid := bladeInner_interiorMult_wedge_ortho hle hO hO' (gradFepsEval ε f z)
          (hspan_of_hrep hO hrep) s s
        rw [← UwedgeEval_eq_wedge, bladeInner_self] at hid
        rw [hid, mul_div_cancel_right₀ _ (bladeNormSq_UwedgeEval_pos hε f z).ne']
        refine Finset.sum_congr rfl fun m _ => by
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, sq]; rfl
      have hint_m : ∀ m : Fin (r' + 1),
          Integrable (fun gv : (Fin n → ℝ) × SpikeIndex p k =>
            (∑ b : Fin N, O b (Fin.castLE hle m) * P (shiftMat lam gv.1 gv.2) b) ^ 2)
            (shiftLaw n p k hkp') := by
        intro m
        simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine integrable_sum_ms _ _ fun b₁ _ => integrable_sum_ms _ _ fun b₂ _ => ?_
        have hconst : (fun gv : (Fin n → ℝ) × SpikeIndex p k =>
            O b₁ (Fin.castLE hle m) * P (shiftMat lam gv.1 gv.2) b₁ *
            (O b₂ (Fin.castLE hle m) * P (shiftMat lam gv.1 gv.2) b₂)) =
            fun gv => (O b₁ (Fin.castLE hle m) * O b₂ (Fin.castLE hle m)) *
              ((∏ _i : Fin 1, P (shiftMat lam gv.1 gv.2) b₁) *
                (∏ _i : Fin 1, P (shiftMat lam gv.1 gv.2) b₂)) := by
          ext gv; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]; ring
        rw [hconst]
        exact (integrable_prod_P_shiftMat hk hkp' hlam P hP 1 (fun _ => b₁) (fun _ => b₂)).const_mul _
      have hint_all : Integrable (fun gv : (Fin n → ℝ) × SpikeIndex p k =>
          ∑ a : Fin N, (projV ε f z (P (shiftMat lam gv.1 gv.2)) a) ^ 2) (shiftLaw n p k hkp') := by
        simp_rw [hnorm_eq]
        exact integrable_sum_ms _ _ fun m _ => hint_m m
      have hmarkov : (shiftLaw n p k hkp').real {gv | ¬ eventG1 ε f M z (P (shiftMat lam gv.1 gv.2))} ≤
          (∫ gv, ∑ a : Fin N, (projV ε f z (P (shiftMat lam gv.1 gv.2)) a) ^ 2
            ∂(shiftLaw n p k hkp')) / M ^ 2 := by
        have hset : {gv : (Fin n → ℝ) × SpikeIndex p k | ¬ eventG1 ε f M z (P (shiftMat lam gv.1 gv.2))} ⊆
            {gv : (Fin n → ℝ) × SpikeIndex p k | M ^ 2 ≤ ∑ a : Fin N, (projV ε f z (P (shiftMat lam gv.1 gv.2)) a) ^ 2} := by
          intro gv hgv; simp only [Set.mem_setOf_eq, eventG1, not_le] at hgv ⊢; exact hgv.le
        refine (measureReal_mono hset).trans ?_
        have hm := mul_meas_ge_le_integral_of_nonneg (μ := shiftLaw n p k hkp')
          (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          hint_all (M ^ 2)
        rwa [le_div_iff₀ (sq_pos_of_pos hM), mul_comm]
      refine hmarkov.trans ?_
      rw [div_le_iff₀ (sq_pos_of_pos hM)]
      simp_rw [hnorm_eq]
      rw [integral_sum_ms _ _ fun m _ => hint_m m]
      calc ∑ m : Fin (r' + 1),
            ∫ gv, (∑ b : Fin N, O b (Fin.castLE hle m) * P (shiftMat lam gv.1 gv.2) b) ^ 2
              ∂(shiftLaw n p k hkp')
          ≤ ∑ _m : Fin (r' + 1), (lam / (p : ℝ)) := Finset.sum_le_sum fun m _ => hcoord_sq m
        _ = ((r' + 1 : ℕ) : ℝ) * (lam / (p : ℝ)) := by simp
        _ ≤ (D : ℝ) * M ^ 3 :=
            mul_le_mul (by exact_mod_cast hrD) hlam_M (by positivity) (by positivity)
        _ = (D : ℝ) * M * M ^ 2 := by ring
    -- Integrate over `z` via Tonelli (`Measure.prod_apply`)
    rw [measureReal_def, Measure.prod_apply hS1_meas]
    have hle_lint : ∫⁻ z : Fin N → ℝ, shiftLaw n p k hkp' (Prod.mk z ⁻¹' S1) ∂(gaussVec N) ≤
        ∫⁻ _z : Fin N → ℝ, ENNReal.ofReal ((D : ℝ) * M) ∂(gaussVec N) := by
      refine lintegral_mono fun z => ?_
      have h1 := hcond1 z
      have hfin : shiftLaw n p k hkp' (Prod.mk z ⁻¹' S1) ≠ ⊤ := measure_ne_top _ _
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal h1
    calc (∫⁻ z : Fin N → ℝ, shiftLaw n p k hkp' (Prod.mk z ⁻¹' S1) ∂(gaussVec N)).toReal
        ≤ (∫⁻ _z : Fin N → ℝ, ENNReal.ofReal ((D : ℝ) * M) ∂(gaussVec N)).toReal :=
          ENNReal.toReal_mono (by rw [lintegral_const, measure_univ, mul_one]; exact ENNReal.ofReal_ne_top) hle_lint
      _ = (D : ℝ) * M := by
          rw [lintegral_const, measure_univ, mul_one, ENNReal.toReal_ofReal (by positivity)]
  -- Part B: `Pr(G₂^c) ≤ (1 + 2 * 9604) * √32 * C_4 * D * M`
  have hPr2 : μ.real S2 ≤ (1 + 2 * 9604) * Real.sqrt 32 * C4_const * (D : ℝ) * M := by
    by_cases hDU0 : D_U = 0
    · have hempty : S2 = ∅ := by
        ext q; simp only [S2, Set.mem_setOf_eq, eventG2, hDU0, Finset.Icc_eq_empty (by norm_num : ¬ 1 ≤ 0),
          Finset.sum_empty, Set.mem_empty_iff_false, iff_false, not_not]
        exact div_nonneg (bladeNormSq_nonneg _) (by norm_num)
      rw [hempty, measureReal_empty]
      have := C4_const_pos; positivity
    · have hDU_pos : 1 ≤ D_U := Nat.one_le_iff_ne_zero.mpr hDU0
      -- Apply Lemma 1 (`dyadic_envelope`) to `Uwedge ε f` (degree ≤ D_U ≤ D)
      have hdegU : ∀ I, (Uwedge ε f I).totalDegree ≤ D := fun I =>
        (totalDegree_Uwedge_le ε f hf1 hsum I).trans (Nat.sub_le D (r' + 1))
      obtain ⟨hK_meas, hK_ge1, hK_tail, hK_deriv⟩ :=
        dyadic_envelope (Uwedge ε f) hD1 hdegU hA
      have hK_ae := hK_deriv polynomialZeroSetNull_holds
      let K := Kenv (Uwedge ε f) D A
      let α : ℝ := Real.sqrt 32 * C4_const * (D : ℝ) * M
      have hα_pos : 0 < α := by have := C4_const_pos; positivity
      -- For a.e. `z`, `Pr_s(¬ G₂(z, P S)) ≤ min 1 (α² K(z)²)`
      have hcond2 : ∀ᵐ z ∂(gaussVec N),
          (shiftLaw n p k hkp').real {gv | ¬ eventG2 ε f D_U M z (P (shiftMat lam gv.1 gv.2))} ≤
            min 1 (α ^ 2 * (K z) ^ 2) := by
        filter_upwards [hK_ae] with z hz
        by_cases hsmall : C4_const * (D : ℝ) * K z * M ≤ 1 / 2
        · -- Conditional Markov on `∑_{j=1}^{D_U} 2^j (‖U_j‖² + M⁻² ‖ι_{Q S} U_j‖²) > ‖U_0‖² / 4`
          have hterm_bd : ∀ j ∈ Finset.Icc 1 D_U,
              (2 : ℝ) ^ j * (
                (∫ gv, bladeNormSq (Uterm ε f j z (P (shiftMat lam gv.1 gv.2))) ∂(shiftLaw n p k hkp')) +
                M⁻¹ ^ 2 * (∫ gv, bladeNormSq (interiorMult (Qproj ε f z (P (shiftMat lam gv.1 gv.2)))
                  (Uterm ε f j z (P (shiftMat lam gv.1 gv.2)))) ∂(shiftLaw n p k hkp'))) ≤
              2 * bladeNormSq (UwedgeEval ε f z) * (2 * (C4_const * (D : ℝ) * K z * M) ^ 2) ^ j := by
            intro j hj_mem
            have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj_mem).1
            have hjDU : j ≤ D_U := (Finset.mem_Icc.mp hj_mem).2
            have hj_n : j ≤ n := by omega
            have hj1_n : j + 1 ≤ n := by omega
            have hjpos : (0 : ℝ) < j := by exact_mod_cast (zero_lt_one.trans_le hj1)
            have hK1 : 1 ≤ K z := hK_ge1 z
            have hwj_pos : 0 < dyadW A j := dyadW_pos hA (by positivity)
            have hU0_nn : 0 ≤ vecNorm (Uwedge ε f) z := Real.sqrt_nonneg _
            have hU0_sq : (vecNorm (Uwedge ε f) z) ^ 2 = bladeNormSq (UwedgeEval ε f z) :=
              Real.sq_sqrt (bladeNormSq_nonneg _)
            have hderiv_j := hz j hj1
            have hfac_j := div_exp_pow_le_factorial j
            -- Bound 1: `(tnorm U j z / j!) * b_j^j ≤ ‖U_0‖ * (C4 * D * K * M)^j`
            have hb_j := shift_momentTensorNorm_le hk hkp hlam hj1 hj_n P hP
            have hCb1 : (1 : ℝ) ≤ Cb := by
              have hpow : (1 : ℝ) ^ 4 ≤ Cb ^ 4 := by
                have h6 : ((6 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 6 := by
                  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)]; norm_num
                have he : (Real.exp (-(3 / 4 : ℝ))) ^ 4 = (Real.exp 3)⁻¹ := by
                  rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
                have he3 : Real.exp 3 < 21 := by
                  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
                  have h0 : 0 < Real.exp 1 := Real.exp_pos 1
                  have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
                  rw [h3]; nlinarith [sq_nonneg (Real.exp 1)]
                calc (1 : ℝ) ^ 4 = 1 := by norm_num
                  _ ≤ 1536 * (Real.exp 3)⁻¹ := by
                      rw [le_mul_inv_iff₀ (Real.exp_pos 3)]; linarith
                  _ = Cb ^ 4 := by unfold Cb; rw [mul_pow, mul_pow, h6, he]; norm_num
              exact le_of_pow_le_pow_left₀ (by norm_num) Cb_pos.le hpow
            have hmtn_nn : ∀ t : ℕ, 0 ≤ momentTensorNorm (shiftLaw n p k hkp')
                (fun gv => P (shiftMat lam gv.1 gv.2)) t := fun t => by
              unfold momentTensorNorm; exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
            have h1_term : (tnorm (Uwedge ε f) j z / (j.factorial : ℝ)) *
                (momentTensorNorm (shiftLaw n p k hkp')
                  (fun gv => P (shiftMat lam gv.1 gv.2)) j) ^ j ≤
                vecNorm (Uwedge ε f) z * (C4_const * (D : ℝ) * K z * M) ^ j := by
              have hC3_le : Real.exp 1 * (4 * (2 : ℝ) ^ (1 / 4 : ℝ)) * Cb ≤ C4_const := by
                unfold C4_const
                have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
                have h6ge1 : (1 : ℝ) ≤ 6 * (2 : ℝ) ^ (1 / 4 : ℝ) * Cb := by nlinarith
                calc Real.exp 1 * (4 * (2 : ℝ) ^ (1 / 4 : ℝ)) * Cb
                    = 1 * (Real.exp 1 * (4 * (2 : ℝ) ^ (1 / 4 : ℝ)) * Cb) := (one_mul _).symm
                  _ ≤ (6 * (2 : ℝ) ^ (1 / 4 : ℝ) * Cb) * (Real.exp 1 * (4 * (2 : ℝ) ^ (1 / 4 : ℝ)) * Cb) :=
                      mul_le_mul_of_nonneg_right h6ge1 (by have := Cb_pos; positivity)
                  _ = _ := by ring
              have hratio1 : (tnorm (Uwedge ε f) j z / (j.factorial : ℝ)) *
                  (momentTensorNorm (shiftLaw n p k hkp')
                    (fun gv => P (shiftMat lam gv.1 gv.2)) j) ^ j ≤
                  vecNorm (Uwedge ε f) z *
                    (Real.exp 1 * (4 * (2 : ℝ) ^ (1 / 4 : ℝ)) * Cb * (D : ℝ) * K z * M) ^ j := by
                have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := by positivity
                calc (tnorm (Uwedge ε f) j z / (j.factorial : ℝ)) *
                      (momentTensorNorm (shiftLaw n p k hkp')
                        (fun gv => P (shiftMat lam gv.1 gv.2)) j) ^ j
                    ≤ (((4 * (2 : ℝ) ^ (1 / 4 : ℝ) * D * K z / dyadW A j) ^ j *
                          vecNorm (Uwedge ε f) z) / ((j : ℝ) / Real.exp 1) ^ j) *
                        (Cb * M * (j : ℝ) * dyadW A j) ^ j := by
                      refine mul_le_mul ?_ (pow_le_pow_left₀ (hmtn_nn j) hb_j j)
                        (pow_nonneg (hmtn_nn j) j) (by positivity)
                      exact div_le_div₀ (by positivity) hderiv_j (by positivity) hfac_j
                  _ = vecNorm (Uwedge ε f) z *
                        (((4 * (2 : ℝ) ^ (1 / 4 : ℝ) * D * K z / dyadW A j) ^ j /
                          ((j : ℝ) / Real.exp 1) ^ j) *
                          (Cb * M * (j : ℝ) * dyadW A j) ^ j) := by ring
                  _ = vecNorm (Uwedge ε f) z *
                        (Real.exp 1 * (4 * (2 : ℝ) ^ (1 / 4 : ℝ)) * Cb * (D : ℝ) * K z * M) ^ j := by
                      rw [← div_pow, ← mul_pow]
                      congr 2
                      field_simp [hjpos.ne', hwj_pos.ne', (Real.exp_pos 1).ne']
              exact hratio1.trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by have := Cb_pos; positivity)
                  (by nlinarith [mul_nonneg (mul_nonneg hDpos.le (le_trans zero_le_one hK1)) hM.le]) j)
                hU0_nn)
            -- Bound 2: `M⁻¹ * (√j * tnorm U j z / j!) * b_{j+1}^{j+1} ≤ ‖U_0‖ * (C4 * D * K * M)^j`
            have hb_j1 := shift_momentTensorNorm_le hk hkp hlam (by omega : 1 ≤ j + 1) hj1_n P hP
            have h2_term : M⁻¹ * (Real.sqrt (j : ℝ) * (tnorm (Uwedge ε f) j z / (j.factorial : ℝ))) *
                (momentTensorNorm (shiftLaw n p k hkp')
                  (fun gv => P (shiftMat lam gv.1 gv.2)) (j + 1)) ^ (j + 1) ≤
                vecNorm (Uwedge ε f) z * (C4_const * (D : ℝ) * K z * M) ^ j := by
              have hw_ratio := dyadW_succ_le hA hj1
              have hw_le1 : dyadW A (j + 1) ≤ 1 := dyadW_le_one hA (by positivity)
              have h1inv := one_add_inv_pow_le_exp hj1
              have h6j := exp_sqrt_succ_le_six_pow hj1
              have hCb_pow : Cb ≤ Cb ^ j := by
                conv_lhs => rw [← pow_one Cb]
                exact pow_le_pow_right₀ hCb1 hj1
              have hpow_j1 : (Cb * M * ((j + 1 : ℕ) : ℝ) * dyadW A (j + 1)) ^ (j + 1) =
                  (Cb * M * ((j : ℝ) + 1) * dyadW A (j + 1)) *
                    (Cb * M * (j : ℝ) * (1 + (j : ℝ)⁻¹) * dyadW A (j + 1)) ^ j := by
                rw [pow_succ']
                congr 1
                · push_cast; ring
                · congr 1; push_cast; field_simp [hjpos.ne']
              calc M⁻¹ * (Real.sqrt (j : ℝ) * (tnorm (Uwedge ε f) j z / (j.factorial : ℝ))) *
                    (momentTensorNorm (shiftLaw n p k hkp')
                      (fun gv => P (shiftMat lam gv.1 gv.2)) (j + 1)) ^ (j + 1)
                  ≤ M⁻¹ * (Real.sqrt (j : ℝ) *
                      (((4 * (2 : ℝ) ^ (1 / 4 : ℝ) * D * K z / dyadW A j) ^ j *
                        vecNorm (Uwedge ε f) z) / ((j : ℝ) / Real.exp 1) ^ j)) *
                      (Cb * M * ((j + 1 : ℕ) : ℝ) * dyadW A (j + 1)) ^ (j + 1) := by
                    have hb_j1' : momentTensorNorm (shiftLaw n p k hkp')
                        (fun gv => P (shiftMat lam gv.1 gv.2)) (j + 1) ≤
                        Cb * M * ((j + 1 : ℕ) : ℝ) * dyadW A (j + 1) := by
                      simpa only [Nat.cast_add, Nat.cast_one] using hb_j1
                    refine mul_le_mul ?_ (pow_le_pow_left₀ (hmtn_nn (j + 1)) hb_j1' (j + 1))
                      (pow_nonneg (hmtn_nn (j + 1)) _) (by positivity)
                    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                      (div_le_div₀ (by positivity) hderiv_j (by positivity) hfac_j) (Real.sqrt_nonneg _))
                      (inv_nonneg.mpr hM.le)
                _ = vecNorm (Uwedge ε f) z *
                      (Cb * dyadW A (j + 1) * Real.sqrt (j : ℝ) * ((j : ℝ) + 1) * (1 + (j : ℝ)⁻¹) ^ j *
                        (Real.exp 1 * (4 * (2 : ℝ) ^ (1 / 4 : ℝ)) * Cb *
                          (dyadW A (j + 1) / dyadW A j) * (D : ℝ) * K z * M) ^ j) := by
                    rw [hpow_j1]
                    have hsep : (Cb * M * (j : ℝ) * (1 + (j : ℝ)⁻¹) * dyadW A (j + 1)) ^ j =
                        (1 + (j : ℝ)⁻¹) ^ j * (Cb * M * (j : ℝ) * dyadW A (j + 1)) ^ j := by
                      rw [← mul_pow]; congr 1; ring
                    rw [hsep]
                    have hcomb : ((4 * (2 : ℝ) ^ (1 / 4 : ℝ) * D * K z / dyadW A j) ^ j /
                        ((j : ℝ) / Real.exp 1) ^ j) * (Cb * M * (j : ℝ) * dyadW A (j + 1)) ^ j =
                        (Real.exp 1 * (4 * (2 : ℝ) ^ (1 / 4 : ℝ)) * Cb *
                          (dyadW A (j + 1) / dyadW A j) * (D : ℝ) * K z * M) ^ j := by
                      rw [← div_pow, ← mul_pow]
                      congr 1; field_simp [hjpos.ne', hwj_pos.ne', (Real.exp_pos 1).ne']
                    have hM_cancel : M⁻¹ * M = 1 := inv_mul_cancel₀ hM.ne'
                    calc _ = vecNorm (Uwedge ε f) z * ((M⁻¹ * M) *
                              (Cb * dyadW A (j + 1) * Real.sqrt (j : ℝ) * ((j : ℝ) + 1) * (1 + (j : ℝ)⁻¹) ^ j) *
                              (((4 * (2 : ℝ) ^ (1 / 4 : ℝ) * D * K z / dyadW A j) ^ j /
                                ((j : ℝ) / Real.exp 1) ^ j) *
                                (Cb * M * (j : ℝ) * dyadW A (j + 1)) ^ j)) := by ring
                      _ = _ := by rw [hM_cancel, one_mul, hcomb]
                _ ≤ vecNorm (Uwedge ε f) z *
                      (Cb ^ j * 1 * (6 : ℝ) ^ j *
                        (Real.exp 1 * (4 * (2 : ℝ) ^ (1 / 4 : ℝ)) * Cb *
                          (2 : ℝ) ^ (1 / 4 : ℝ) * (D : ℝ) * K z * M) ^ j) := by
                    refine mul_le_mul_of_nonneg_left ?_ hU0_nn
                    have hdw_j1_pos : 0 < dyadW A (j + 1) := dyadW_pos hA (by positivity)
                    have hK_nn : 0 ≤ K z := le_trans zero_le_one hK1
                    have hfront : Cb * dyadW A (j + 1) * Real.sqrt (j : ℝ) * ((j : ℝ) + 1) * (1 + (j : ℝ)⁻¹) ^ j ≤
                        Cb ^ j * 1 * (6 : ℝ) ^ j := by
                      have hmid : Real.sqrt (j : ℝ) * ((j : ℝ) + 1) * (1 + (j : ℝ)⁻¹) ^ j ≤ (6 : ℝ) ^ j := by
                        calc Real.sqrt (j : ℝ) * ((j : ℝ) + 1) * (1 + (j : ℝ)⁻¹) ^ j
                            ≤ Real.sqrt (j : ℝ) * ((j : ℝ) + 1) * Real.exp 1 :=
                              mul_le_mul_of_nonneg_left h1inv (by positivity)
                          _ = Real.exp 1 * Real.sqrt (j : ℝ) * ((j : ℝ) + 1) := by ring
                          _ ≤ (6 : ℝ) ^ j := h6j
                      have hCb_w : Cb * dyadW A (j + 1) ≤ Cb ^ j * 1 :=
                        mul_le_mul hCb_pow hw_le1 hdw_j1_pos.le (by have := Cb_pos; positivity)
                      calc Cb * dyadW A (j + 1) * Real.sqrt (j : ℝ) * ((j : ℝ) + 1) * (1 + (j : ℝ)⁻¹) ^ j
                          = (Cb * dyadW A (j + 1)) * (Real.sqrt (j : ℝ) * ((j : ℝ) + 1) * (1 + (j : ℝ)⁻¹) ^ j) := by ring
                        _ ≤ (Cb ^ j * 1) * (6 : ℝ) ^ j :=
                            mul_le_mul hCb_w hmid (by positivity) (by have := Cb_pos; positivity)
                    have hback : (Real.exp 1 * (4 * (2 : ℝ) ^ (1 / 4 : ℝ)) * Cb *
                          (dyadW A (j + 1) / dyadW A j) * (D : ℝ) * K z * M) ^ j ≤
                        (Real.exp 1 * (4 * (2 : ℝ) ^ (1 / 4 : ℝ)) * Cb *
                          (2 : ℝ) ^ (1 / 4 : ℝ) * (D : ℝ) * K z * M) ^ j := by
                      refine pow_le_pow_left₀ (by have := Cb_pos; positivity) ?_ j
                      have hwr : dyadW A (j + 1) / dyadW A j ≤ (2 : ℝ) ^ (1 / 4 : ℝ) :=
                        (div_le_iff₀ hwj_pos).mpr hw_ratio
                      have hrest : 0 ≤ Real.exp 1 * (4 * (2 : ℝ) ^ (1 / 4 : ℝ)) * Cb * (D : ℝ) * K z * M := by
                        have := Cb_pos; positivity
                      nlinarith
                    exact mul_le_mul hfront hback (by have := Cb_pos; positivity) (by have := Cb_pos; positivity)
                _ = vecNorm (Uwedge ε f) z * (C4_const * (D : ℝ) * K z * M) ^ j := by
                    congr 1; unfold C4_const; rw [mul_one, ← mul_pow, ← mul_pow]; congr 1; ring
            -- Square both bounds and combine via Lemma 3(1a)-(1b)
            have h1_sq : ∫ gv, bladeNormSq (Uterm ε f j z (P (shiftMat lam gv.1 gv.2))) ∂(shiftLaw n p k hkp') ≤
                bladeNormSq (UwedgeEval ε f z) * ((C4_const * (D : ℝ) * K z * M) ^ 2) ^ j := by
              refine (lemma3_part1_Uj hk hkp' hlam hj1 P hP f z).trans ?_
              have hsq := pow_le_pow_left₀
                (mul_nonneg (div_nonneg (tnorm_nonneg _ _ _) (Nat.cast_nonneg _)) (pow_nonneg (hmtn_nn j) j))
                h1_term 2
              rw [mul_pow, ← pow_mul, mul_comm j 2, mul_pow, hU0_sq, ← pow_mul, mul_comm j 2,
                pow_mul (C4_const * (D : ℝ) * K z * M) 2 j] at hsq
              exact hsq
            have h2_sq : M⁻¹ ^ 2 * ∫ gv, bladeNormSq (interiorMult (Qproj ε f z (P (shiftMat lam gv.1 gv.2)))
                  (Uterm ε f j z (P (shiftMat lam gv.1 gv.2)))) ∂(shiftLaw n p k hkp') ≤
                bladeNormSq (UwedgeEval ε f z) * ((C4_const * (D : ℝ) * K z * M) ^ 2) ^ j := by
              refine (mul_le_mul_of_nonneg_left (lemma3_part1_iota hk hkp' hlam hε hj1 P hP f z) (sq_nonneg M⁻¹)).trans ?_
              have hsq := pow_le_pow_left₀
                (mul_nonneg (mul_nonneg (inv_nonneg.mpr hM.le)
                  (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (tnorm_nonneg _ _ _) (Nat.cast_nonneg _))))
                  (pow_nonneg (hmtn_nn (j + 1)) (j + 1)))
                h2_term 2
              rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg j), ← pow_mul,
                mul_comm (j + 1) 2, mul_pow, hU0_sq, ← pow_mul, mul_comm j 2,
                pow_mul (C4_const * (D : ℝ) * K z * M) 2 j] at hsq
              have hEq : M⁻¹ ^ 2 * ((j : ℝ) * (tnorm (Uwedge ε f) j z / (j.factorial : ℝ)) ^ 2 *
                  momentTensorNorm (shiftLaw n p k hkp')
                    (fun gv => P (shiftMat lam gv.1 gv.2)) (j + 1) ^ (2 * (j + 1))) =
                  M⁻¹ ^ 2 * ((j : ℝ) * (tnorm (Uwedge ε f) j z / (j.factorial : ℝ)) ^ 2) *
                    momentTensorNorm (shiftLaw n p k hkp')
                      (fun gv => P (shiftMat lam gv.1 gv.2)) (j + 1) ^ (2 * (j + 1)) := by ring
              rw [hEq]
              exact hsq
            calc (2 : ℝ) ^ j * ((∫ gv, bladeNormSq (Uterm ε f j z (P (shiftMat lam gv.1 gv.2)))
                    ∂(shiftLaw n p k hkp')) +
                  M⁻¹ ^ 2 * (∫ gv, bladeNormSq (interiorMult (Qproj ε f z (P (shiftMat lam gv.1 gv.2)))
                    (Uterm ε f j z (P (shiftMat lam gv.1 gv.2)))) ∂(shiftLaw n p k hkp')))
                ≤ (2 : ℝ) ^ j * (bladeNormSq (UwedgeEval ε f z) * ((C4_const * (D : ℝ) * K z * M) ^ 2) ^ j +
                    bladeNormSq (UwedgeEval ε f z) * ((C4_const * (D : ℝ) * K z * M) ^ 2) ^ j) :=
                  mul_le_mul_of_nonneg_left (add_le_add h1_sq h2_sq) (by positivity)
              _ = 2 * bladeNormSq (UwedgeEval ε f z) * (2 * (C4_const * (D : ℝ) * K z * M) ^ 2) ^ j := by
                  rw [mul_pow]; ring
          -- Sum the geometric series with ratio `q = 2 (C4 D K M)^2 ≤ 1/2`
          set r_geom : ℝ := 2 * (C4_const * (D : ℝ) * K z * M) ^ 2
          have hr_nn : 0 ≤ r_geom := by positivity
          have hr_half : r_geom ≤ 1 / 2 := by
            have hsq : (C4_const * (D : ℝ) * K z * M) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
              pow_le_pow_left₀ (by have := C4_const_pos; have := hK_ge1 z; positivity) hsmall 2
            linarith
          have hgeom_sum : ∑ j ∈ Finset.Icc 1 D_U, r_geom ^ j ≤ 2 * r_geom := by
            have hsub : Finset.Icc 1 D_U = (Finset.range D_U).image (· + 1) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
              constructor
              · intro ⟨h1, h2⟩; exact ⟨j - 1, by omega, by omega⟩
              · rintro ⟨m, hm, rfl⟩; omega
            rw [hsub, Finset.sum_image (fun _ _ _ _ h => by omega)]
            have h1 : ∀ m, r_geom ^ (m + 1) = r_geom * r_geom ^ m := fun m => pow_succ' r_geom m
            simp_rw [h1, ← Finset.mul_sum]
            have h2 : ∑ m ∈ Finset.range D_U, r_geom ^ m ≤ ∑ m ∈ Finset.range D_U, (1 / 2 : ℝ) ^ m :=
              Finset.sum_le_sum fun m _ => pow_le_pow_left₀ hr_nn hr_half m
            have h3 : ∑ m ∈ Finset.range D_U, (1 / 2 : ℝ) ^ m ≤ 2 := by
              have hsum_r : ∀ k : ℕ, ∑ m ∈ Finset.range k, (1 / 2 : ℝ) ^ m = 2 - 2 * (1 / 2 : ℝ) ^ k := by
                intro k; induction k with
                | zero => norm_num
                | succ k ihk => rw [Finset.sum_range_succ, ihk, pow_succ]; ring
              rw [hsum_r]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) D_U]
            exact (mul_le_mul_of_nonneg_left (h2.trans h3) hr_nn).trans_eq (mul_comm _ _)
          -- Prove `hint1_j` and `hint2_j` separately for every `j ∈ Icc 1 D_U`
          have hnorm_PS : ∀ gv : (Fin n → ℝ) × SpikeIndex p k,
              ∑ c : Fin N, (P (shiftMat lam gv.1 gv.2) c) ^ 2 ≤ lam * ∑ i : Fin n, gv.1 i ^ 2 := by
            intro gv
            refine (hP (shiftMat lam gv.1 gv.2)).trans ?_
            unfold shiftMat
            rw [Fintype.sum_prod_type]
            have hsq_lam : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
            have hv_norm : ∑ c : Fin p, (spikeVector gv.2 c) ^ 2 = 1 := by
              have hkpos : (0 : ℝ) < k := by exact_mod_cast (zero_lt_one.trans_le hk)
              have hterm : ∀ c : Fin p, (spikeVector gv.2 c) ^ 2 =
                  if c ∈ gv.2.1.val then (k : ℝ)⁻¹ else 0 := by
                intro c; unfold spikeVector
                by_cases hc : c ∈ gv.2.1.val
                · simp only [PiLp.toLp_apply, dif_pos hc, div_pow, Real.sq_sqrt hkpos.le, one_div]
                  cases gv.2.2 _ <;> simp [hc]
                · simp [PiLp.toLp_apply, dif_neg hc, hc]
              simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
                (Finset.mem_powersetCard.mp gv.2.1.property).2, nsmul_eq_mul]
              exact mul_inv_cancel₀ hkpos.ne'
            have hrow : ∀ i : Fin n,
                ∑ c : Fin p, (Real.sqrt lam * gv.1 i * spikeVector gv.2 c) ^ 2 = lam * gv.1 i ^ 2 := by
              intro i
              have : ∀ c : Fin p, (Real.sqrt lam * gv.1 i * spikeVector gv.2 c) ^ 2 =
                  (lam * gv.1 i ^ 2) * (spikeVector gv.2 c) ^ 2 := by
                intro c; rw [mul_pow, mul_pow, hsq_lam]
              simp_rw [this]
              rw [← Finset.mul_sum, hv_norm, mul_one]
            simp_rw [hrow, ← Finset.mul_sum]
            exact le_rfl
          have hUterm_bd : ∀ (j : ℕ) (I : BladeIdx N (r' + 1)) (gv : (Fin n → ℝ) × SpikeIndex p k),
              (Uterm ε f j z (P (shiftMat lam gv.1 gv.2)) I) ^ 2 ≤
                ((∑ a : Fin j → Fin N,
                  |((1 / (j.factorial : ℝ)) * MvPolynomial.eval z (iterPd j a (Uwedge ε f I)))|) ^ 2 *
                  lam ^ j) * (∑ i : Fin n, gv.1 i ^ 2) ^ j := by
            intro j I gv
            have hprod_le : ∀ a : Fin j → Fin N,
                |∏ m : Fin j, P (shiftMat lam gv.1 gv.2) (a m)| ≤
                  (Real.sqrt (lam * ∑ i : Fin n, gv.1 i ^ 2)) ^ j := by
              intro a
              rw [Finset.abs_prod]
              calc ∏ m : Fin j, |P (shiftMat lam gv.1 gv.2) (a m)|
                  ≤ ∏ _m : Fin j, Real.sqrt (lam * ∑ i : Fin n, gv.1 i ^ 2) := by
                    refine prod_le_prod_ms _ _ _ (fun _ _ => abs_nonneg _) fun m _ => ?_
                    rw [← Real.sqrt_sq_eq_abs]
                    exact Real.sqrt_le_sqrt ((Finset.single_le_sum (fun _ _ => sq_nonneg _)
                      (Finset.mem_univ (a m))).trans (hnorm_PS gv))
                _ = _ := by simp
            have hsum_le : |Uterm ε f j z (P (shiftMat lam gv.1 gv.2)) I| ≤
                (∑ a : Fin j → Fin N,
                  |((1 / (j.factorial : ℝ)) * MvPolynomial.eval z (iterPd j a (Uwedge ε f I)))|) *
                  (Real.sqrt (lam * ∑ i : Fin n, gv.1 i ^ 2)) ^ j := by
              unfold Uterm
              rw [Finset.mul_sum]
              calc _ ≤ ∑ a : Fin j → Fin N,
                      |((1 / (j.factorial : ℝ)) * MvPolynomial.eval z (iterPd j a (Uwedge ε f I))) *
                        ∏ m : Fin j, P (shiftMat lam gv.1 gv.2) (a m)| := by
                    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
                    refine Finset.sum_congr rfl fun a _ => by congr 1; ring
                _ ≤ ∑ a : Fin j → Fin N,
                      |((1 / (j.factorial : ℝ)) * MvPolynomial.eval z (iterPd j a (Uwedge ε f I)))| *
                        (Real.sqrt (lam * ∑ i : Fin n, gv.1 i ^ 2)) ^ j := by
                    refine Finset.sum_le_sum fun a _ => ?_
                    rw [abs_mul]
                    exact mul_le_mul_of_nonneg_left (hprod_le a) (abs_nonneg _)
                _ = _ := (Finset.sum_mul ..).symm
            have hsq_le := pow_le_pow_left₀ (abs_nonneg _) hsum_le 2
            rw [sq_abs, mul_pow, ← pow_mul, mul_comm j 2, pow_mul,
              Real.sq_sqrt (mul_nonneg hlam.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
              mul_pow] at hsq_le
            exact hsq_le.trans_eq (by ring)
          have hint1_j : ∀ j ∈ Finset.Icc 1 D_U,
              Integrable (fun gv : (Fin n → ℝ) × SpikeIndex p k =>
                bladeNormSq (Uterm ε f j z (P (shiftMat lam gv.1 gv.2)))) (shiftLaw n p k hkp') := by
            intro j _
            unfold bladeNormSq
            refine integrable_sum_ms _ _ fun I _ => ?_
            have hmeas : AEStronglyMeasurable (fun gv : (Fin n → ℝ) × SpikeIndex p k =>
                (Uterm ε f j z (P (shiftMat lam gv.1 gv.2)) I) ^ 2) (shiftLaw n p k hkp') := by
              unfold Uterm
              refine (Measurable.pow_const ?_ 2).aestronglyMeasurable
              refine Measurable.const_mul ?_ _
              refine Finset.measurable_sum _ fun a _ => Measurable.mul_const ?_ _
              refine Finset.measurable_prod _ fun m _ => (measurable_pi_apply (a m)).comp hP_meas
            let C_I : ℝ := (∑ a : Fin j → Fin N,
              |((1 / (j.factorial : ℝ)) * MvPolynomial.eval z (iterPd j a (Uwedge ε f I)))|) ^ 2 * lam ^ j
            have hdom : Integrable (fun gv : (Fin n → ℝ) × SpikeIndex p k =>
                C_I * ((∑ i : Fin n, gv.1 i ^ 2) ^ j * (1 : ℝ))) (shiftLaw n p k hkp') :=
              ((integrable_sq_sum_pow_ms n j).mul_prod
                (Integrable.of_finite : Integrable (fun _ : SpikeIndex p k => (1 : ℝ)) _)).const_mul C_I
            refine hdom.mono' hmeas (Filter.Eventually.of_forall fun gv => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_one]
            exact hUterm_bd j I gv
          have hint2_j : ∀ j ∈ Finset.Icc 1 D_U,
              Integrable (fun gv : (Fin n → ℝ) × SpikeIndex p k =>
                bladeNormSq (interiorMult (Qproj ε f z (P (shiftMat lam gv.1 gv.2)))
                  (Uterm ε f j z (P (shiftMat lam gv.1 gv.2))))) (shiftLaw n p k hkp') := by
            intro j _
            have hmeas : AEStronglyMeasurable (fun gv : (Fin n → ℝ) × SpikeIndex p k =>
                bladeNormSq (interiorMult (Qproj ε f z (P (shiftMat lam gv.1 gv.2)))
                  (Uterm ε f j z (P (shiftMat lam gv.1 gv.2))))) (shiftLaw n p k hkp') := by
              have hQ_meas : ∀ c, Measurable (fun gv : (Fin n → ℝ) × SpikeIndex p k =>
                  Qproj ε f z (P (shiftMat lam gv.1 gv.2)) c) := by
                intro c; unfold Qproj projV bladeInner
                refine ((measurable_pi_apply c).comp hP_meas).sub (Measurable.div_const ?_ _)
                refine Finset.measurable_sum _ fun J _ => Measurable.const_mul ?_ _
                unfold interiorMult
                refine Finset.measurable_sum _ fun I _ => Measurable.const_mul ?_ _
                refine Finset.measurable_sum _ fun k _ => by
                  split_ifs
                  · exact measurable_const.mul ((measurable_pi_apply _).comp hP_meas)
                  · exact measurable_const
              have hU_meas : ∀ I, Measurable (fun gv : (Fin n → ℝ) × SpikeIndex p k =>
                  Uterm ε f j z (P (shiftMat lam gv.1 gv.2)) I) := by
                intro I; unfold Uterm
                refine Measurable.const_mul (Finset.measurable_sum _ fun a _ =>
                  Measurable.mul_const ?_ _) _
                exact Finset.measurable_prod _ fun m _ => (measurable_pi_apply (a m)).comp hP_meas
              unfold bladeNormSq
              refine (Finset.measurable_sum _ fun J _ => (Measurable.pow_const ?_ 2)).aestronglyMeasurable
              unfold interiorMult
              refine Finset.measurable_sum _ fun I _ => (hU_meas I).mul ?_
              refine Finset.measurable_sum _ fun k _ => by
                split_ifs
                · exact measurable_const.mul (hQ_meas _)
                · exact measurable_const
            -- Coarse polynomial domination: `‖ι_{Q s} U_j‖² ≤ C_tot * (∑ g_i^2)^(j+1)`
            let C_U : ℝ := ∑ I : BladeIdx N (r' + 1),
              (∑ a : Fin j → Fin N,
                |((1 / (j.factorial : ℝ)) * MvPolynomial.eval z (iterPd j a (Uwedge ε f I)))|) ^ 2 * lam ^ j
            let C_tot : ℝ := (Fintype.card (BladeIdx N r') : ℝ) *
              (Fintype.card (BladeIdx N (r' + 1)) : ℝ) *
              (((r' + 1 : ℕ) : ℝ) ^ 2 * (4 * lam * C_U))
            have hdom : Integrable (fun gv : (Fin n → ℝ) × SpikeIndex p k =>
                C_tot * ((∑ i : Fin n, gv.1 i ^ 2) ^ (j + 1) * (1 : ℝ))) (shiftLaw n p k hkp') :=
              ((integrable_sq_sum_pow_ms n (j + 1)).mul_prod
                (Integrable.of_finite : Integrable (fun _ : SpikeIndex p k => (1 : ℝ)) _)).const_mul C_tot
            refine hdom.mono' hmeas (Filter.Eventually.of_forall fun gv => ?_)
            rw [Real.norm_eq_abs, abs_of_nonneg (bladeNormSq_nonneg _), mul_one]
            set s := P (shiftMat lam gv.1 gv.2)
            set Gsq := ∑ i : Fin n, gv.1 i ^ 2
            have hGsq_nn : 0 ≤ Gsq := Finset.sum_nonneg fun _ _ => sq_nonneg _
            have hQs_sq : ∀ c : Fin N, (Qproj ε f z s c) ^ 2 ≤ 4 * lam * Gsq := by
              intro c
              have hQs_le : ∑ u : Fin N, (Qproj ε f z s u) ^ 2 ≤ 4 * ∑ u : Fin N, (s u) ^ 2 := by
                have h1 : ∀ u, (Qproj ε f z s u) ^ 2 ≤ 2 * (s u) ^ 2 + 2 * (projV ε f z s u) ^ 2 := by
                  intro u; unfold Qproj; nlinarith [sq_nonneg (s u + projV ε f z s u)]
                calc ∑ u, (Qproj ε f z s u) ^ 2
                    ≤ ∑ u, (2 * (s u) ^ 2 + 2 * (projV ε f z s u) ^ 2) := Finset.sum_le_sum fun u _ => h1 u
                  _ = 2 * (∑ u, (s u) ^ 2) + 2 * (∑ u, (projV ε f z s u) ^ 2) := by
                      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
                  _ ≤ 2 * (∑ u, (s u) ^ 2) + 2 * (∑ u, (s u) ^ 2) := by linarith [projV_contraction hε f z s]
                  _ = 4 * ∑ u, (s u) ^ 2 := by ring
              calc (Qproj ε f z s c) ^ 2
                  ≤ ∑ u : Fin N, (Qproj ε f z s u) ^ 2 :=
                    Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
                _ ≤ 4 * ∑ u : Fin N, (s u) ^ 2 := hQs_le
                _ ≤ 4 * (lam * Gsq) := mul_le_mul_of_nonneg_left (hnorm_PS gv) (by norm_num)
                _ = 4 * lam * Gsq := by ring
            have hU_sq : bladeNormSq (Uterm ε f j z s) ≤ C_U * Gsq ^ j := by
              unfold bladeNormSq
              calc ∑ I : BladeIdx N (r' + 1), (Uterm ε f j z s I) ^ 2
                  ≤ ∑ I : BladeIdx N (r' + 1),
                      ((∑ a : Fin j → Fin N,
                        |((1 / (j.factorial : ℝ)) * MvPolynomial.eval z (iterPd j a (Uwedge ε f I)))|) ^ 2 *
                        lam ^ j) * Gsq ^ j :=
                    Finset.sum_le_sum fun I _ => hUterm_bd j I gv
                _ = C_U * Gsq ^ j := (Finset.sum_mul ..).symm
            have hJ_bd : ∀ J : BladeIdx N r',
                (interiorMult (Qproj ε f z s) (Uterm ε f j z s) J) ^ 2 ≤
                  (Fintype.card (BladeIdx N (r' + 1)) : ℝ) *
                    (((r' + 1 : ℕ) : ℝ) ^ 2 * (4 * lam * C_U)) * Gsq ^ (j + 1) := by
              intro J
              unfold interiorMult
              have hcs1 : (∑ I : BladeIdx N (r' + 1),
                    Uterm ε f j z s I *
                      ∑ k : Fin (r' + 1),
                        if (fun i : Fin r' => I.val (k.succAbove i)) = J.val then
                          (-1 : ℝ) ^ (k : ℕ) * Qproj ε f z s (I.val k) else 0) ^ 2 ≤
                  (Fintype.card (BladeIdx N (r' + 1)) : ℝ) *
                    ∑ I : BladeIdx N (r' + 1),
                      (Uterm ε f j z s I) ^ 2 *
                        (∑ k : Fin (r' + 1),
                          if (fun i : Fin r' => I.val (k.succAbove i)) = J.val then
                            (-1 : ℝ) ^ (k : ℕ) * Qproj ε f z s (I.val k) else 0) ^ 2 := by
                have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
                  (fun _ : BladeIdx N (r' + 1) => (1 : ℝ))
                  (fun I => Uterm ε f j z s I *
                    ∑ k : Fin (r' + 1),
                      if (fun i : Fin r' => I.val (k.succAbove i)) = J.val then
                        (-1 : ℝ) ^ (k : ℕ) * Qproj ε f z s (I.val k) else 0)
                simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                  mul_one, mul_pow] at h
                exact h
              refine hcs1.trans ?_
              have hinner_k : ∀ I : BladeIdx N (r' + 1),
                  (∑ k : Fin (r' + 1),
                    if (fun i : Fin r' => I.val (k.succAbove i)) = J.val then
                      (-1 : ℝ) ^ (k : ℕ) * Qproj ε f z s (I.val k) else 0) ^ 2 ≤
                  ((r' + 1 : ℕ) : ℝ) ^ 2 * (4 * lam * Gsq) := by
                intro I
                have habs : |∑ k : Fin (r' + 1),
                    if (fun i : Fin r' => I.val (k.succAbove i)) = J.val then
                      (-1 : ℝ) ^ (k : ℕ) * Qproj ε f z s (I.val k) else 0| ≤
                    ((r' + 1 : ℕ) : ℝ) * Real.sqrt (4 * lam * Gsq) := by
                  calc _ ≤ ∑ k : Fin (r' + 1),
                          |if (fun i : Fin r' => I.val (k.succAbove i)) = J.val then
                            (-1 : ℝ) ^ (k : ℕ) * Qproj ε f z s (I.val k) else 0| :=
                        Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ _k : Fin (r' + 1), Real.sqrt (4 * lam * Gsq) := by
                        refine Finset.sum_le_sum fun k _ => ?_
                        split_ifs
                        · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                            ← Real.sqrt_sq_eq_abs]
                          exact Real.sqrt_le_sqrt (hQs_sq (I.val k))
                        · rw [abs_zero]; exact Real.sqrt_nonneg _
                    _ = ((r' + 1 : ℕ) : ℝ) * Real.sqrt (4 * lam * Gsq) := by simp
                have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
                rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at hsq
                exact hsq
              calc (Fintype.card (BladeIdx N (r' + 1)) : ℝ) *
                    ∑ I : BladeIdx N (r' + 1), (Uterm ε f j z s I) ^ 2 *
                      (∑ k : Fin (r' + 1),
                        if (fun i : Fin r' => I.val (k.succAbove i)) = J.val then
                          (-1 : ℝ) ^ (k : ℕ) * Qproj ε f z s (I.val k) else 0) ^ 2
                  ≤ (Fintype.card (BladeIdx N (r' + 1)) : ℝ) *
                      ∑ I : BladeIdx N (r' + 1), (Uterm ε f j z s I) ^ 2 *
                        (((r' + 1 : ℕ) : ℝ) ^ 2 * (4 * lam * Gsq)) := by
                    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ =>
                      mul_le_mul_of_nonneg_left (hinner_k I) (sq_nonneg _)) (Nat.cast_nonneg _)
                _ = (Fintype.card (BladeIdx N (r' + 1)) : ℝ) *
                      (((r' + 1 : ℕ) : ℝ) ^ 2 * (4 * lam * Gsq)) * bladeNormSq (Uterm ε f j z s) := by
                    rw [← Finset.sum_mul]; unfold bladeNormSq; ring
                _ ≤ (Fintype.card (BladeIdx N (r' + 1)) : ℝ) *
                      (((r' + 1 : ℕ) : ℝ) ^ 2 * (4 * lam * Gsq)) * (C_U * Gsq ^ j) :=
                    mul_le_mul_of_nonneg_left hU_sq (by positivity)
                _ = (Fintype.card (BladeIdx N (r' + 1)) : ℝ) *
                      (((r' + 1 : ℕ) : ℝ) ^ 2 * (4 * lam * C_U)) * Gsq ^ (j + 1) := by
                    rw [pow_succ]; ring
            unfold bladeNormSq
            calc ∑ J : BladeIdx N r', (interiorMult (Qproj ε f z s) (Uterm ε f j z s) J) ^ 2
                ≤ ∑ _J : BladeIdx N r', (Fintype.card (BladeIdx N (r' + 1)) : ℝ) *
                    (((r' + 1 : ℕ) : ℝ) ^ 2 * (4 * lam * C_U)) * Gsq ^ (j + 1) :=
                  Finset.sum_le_sum fun J _ => hJ_bd J
              _ = C_tot * Gsq ^ (j + 1) := by
                  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, C_tot]; ring
          have hint_term : ∀ j ∈ Finset.Icc 1 D_U,
              Integrable (fun gv : (Fin n → ℝ) × SpikeIndex p k =>
                (2 : ℝ) ^ j * (bladeNormSq (Uterm ε f j z (P (shiftMat lam gv.1 gv.2))) +
                  M⁻¹ ^ 2 * bladeNormSq (interiorMult (Qproj ε f z (P (shiftMat lam gv.1 gv.2)))
                    (Uterm ε f j z (P (shiftMat lam gv.1 gv.2)))))) (shiftLaw n p k hkp') :=
            fun j hj => ((hint1_j j hj).add ((hint2_j j hj).const_mul _)).const_mul _
          -- Now apply Markov's inequality!
          have hsum_int : Integrable (fun gv : (Fin n → ℝ) × SpikeIndex p k =>
              ∑ j ∈ Finset.Icc 1 D_U, (2 : ℝ) ^ j * (bladeNormSq (Uterm ε f j z (P (shiftMat lam gv.1 gv.2))) +
                M⁻¹ ^ 2 * bladeNormSq (interiorMult (Qproj ε f z (P (shiftMat lam gv.1 gv.2)))
                  (Uterm ε f j z (P (shiftMat lam gv.1 gv.2)))))) (shiftLaw n p k hkp') :=
            integrable_sum_ms _ _ hint_term
          have hE_sum : ∫ gv, ∑ j ∈ Finset.Icc 1 D_U,
              (2 : ℝ) ^ j * (bladeNormSq (Uterm ε f j z (P (shiftMat lam gv.1 gv.2))) +
                M⁻¹ ^ 2 * bladeNormSq (interiorMult (Qproj ε f z (P (shiftMat lam gv.1 gv.2)))
                  (Uterm ε f j z (P (shiftMat lam gv.1 gv.2))))) ∂(shiftLaw n p k hkp') ≤
              8 * bladeNormSq (UwedgeEval ε f z) * (C4_const * (D : ℝ) * K z * M) ^ 2 := by
            rw [integral_sum_ms _ _ hint_term]
            calc _ ≤ ∑ j ∈ Finset.Icc 1 D_U,
                  2 * bladeNormSq (UwedgeEval ε f z) * r_geom ^ j := by
                  refine Finset.sum_le_sum fun j hj_mem => ?_
                  rw [integral_const_mul, integral_add (hint1_j j hj_mem)
                    ((hint2_j j hj_mem).const_mul _), integral_const_mul]
                  exact hterm_bd j hj_mem
              _ = 2 * bladeNormSq (UwedgeEval ε f z) * ∑ j ∈ Finset.Icc 1 D_U, r_geom ^ j :=
                  (Finset.mul_sum ..).symm
              _ ≤ 2 * bladeNormSq (UwedgeEval ε f z) * (2 * r_geom) :=
                  mul_le_mul_of_nonneg_left hgeom_sum (mul_nonneg (by norm_num) (bladeNormSq_nonneg _))
              _ = 8 * bladeNormSq (UwedgeEval ε f z) * (C4_const * (D : ℝ) * K z * M) ^ 2 := by
                  simp only [r_geom]; ring
          have hmarkov2 : (shiftLaw n p k hkp').real {gv | ¬ eventG2 ε f D_U M z (P (shiftMat lam gv.1 gv.2))} ≤
              α ^ 2 * (K z) ^ 2 := by
            have hset : {gv : (Fin n → ℝ) × SpikeIndex p k | ¬ eventG2 ε f D_U M z (P (shiftMat lam gv.1 gv.2))} ⊆
                {gv : (Fin n → ℝ) × SpikeIndex p k | bladeNormSq (UwedgeEval ε f z) / 4 ≤
                  ∑ j ∈ Finset.Icc 1 D_U, (2 : ℝ) ^ j * (bladeNormSq (Uterm ε f j z (P (shiftMat lam gv.1 gv.2))) +
                    M⁻¹ ^ 2 * bladeNormSq (interiorMult (Qproj ε f z (P (shiftMat lam gv.1 gv.2)))
                      (Uterm ε f j z (P (shiftMat lam gv.1 gv.2)))))} := by
              intro gv hgv; simp only [Set.mem_setOf_eq, eventG2, not_le] at hgv ⊢; exact hgv.le
            have hpos_U := bladeNormSq_UwedgeEval_pos hε f z
            have hm := mul_meas_ge_le_integral_of_nonneg (μ := shiftLaw n p k hkp')
              (Filter.Eventually.of_forall fun _ =>
                Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
                  (add_nonneg (bladeNormSq_nonneg _) (mul_nonneg (sq_nonneg _) (bladeNormSq_nonneg _))))
              hsum_int (bladeNormSq (UwedgeEval ε f z) / 4)
            have hle1 : (bladeNormSq (UwedgeEval ε f z) / 4) *
                (shiftLaw n p k hkp').real {gv | ¬ eventG2 ε f D_U M z (P (shiftMat lam gv.1 gv.2))} ≤
                8 * bladeNormSq (UwedgeEval ε f z) * (C4_const * (D : ℝ) * K z * M) ^ 2 :=
              (mul_le_mul_of_nonneg_left (measureReal_mono hset) (by positivity)).trans (hm.trans hE_sum)
            have hα2 : α ^ 2 * (K z) ^ 2 = 32 * (C4_const * (D : ℝ) * K z * M) ^ 2 := by
              simp only [α, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 32)]; ring
            rw [hα2]
            nlinarith
          exact le_min (measureReal_le_one) hmarkov2
        · -- When `C4 D K M > 1/2`, `α² K² = 32 (C4 D K M)² > 8 > 1`, so `min 1 (α² K²) = 1`
          push Not at hsmall
          have hgt1 : 1 ≤ α ^ 2 * (K z) ^ 2 := by
            have hα2 : α ^ 2 * (K z) ^ 2 = 32 * (C4_const * (D : ℝ) * K z * M) ^ 2 := by
              simp only [α, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 32)]; ring
            rw [hα2]; nlinarith
          rw [min_eq_left hgt1]
          exact measureReal_le_one
      -- Tail integral: `μ.real S2 ≤ E_z[min 1 (α² K²)] ≤ (1 + 2 * 9604) * α`
      have hS2_meas : MeasurableSet S2 := by
        have hU_meas : ∀ I, Measurable (fun q : (Fin N → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
            UwedgeEval ε f q.1 I) := fun I =>
          (MvPolynomial.continuous_eval (Uwedge ε f I)).measurable.comp measurable_fst
        have hden_meas : Measurable (fun q : (Fin N → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
            bladeNormSq (UwedgeEval ε f q.1)) :=
          Finset.measurable_sum _ fun I _ => (hU_meas I).pow_const 2
        have hint_meas : ∀ (v : (Fin N → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) → Fin N → ℝ),
            (∀ c, Measurable (fun q => v q c)) →
            ∀ J, Measurable (fun q => interiorMult (v q) (UwedgeEval ε f q.1) J) := by
          intro v hv J; unfold interiorMult
          refine Finset.measurable_sum _ fun I _ => (hU_meas I).mul (Finset.measurable_sum _ fun k _ => ?_)
          split_ifs
          · exact measurable_const.mul (hv _)
          · exact measurable_const
        have hQ_meas : ∀ c, Measurable (fun q : (Fin N → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
            Qproj ε f q.1 (P (shiftMat lam q.2.1 q.2.2)) c) := by
          intro c; unfold Qproj projV bladeInner
          refine ((measurable_pi_apply c).comp (hP_meas.comp measurable_snd)).sub ?_
          refine (Finset.measurable_sum _ fun J _ => ?_).div hden_meas
          exact (hint_meas (fun _ => Pi.single c 1) (fun _ => measurable_const) J).mul
            (hint_meas (fun q => P (shiftMat lam q.2.1 q.2.2))
              (fun u => (measurable_pi_apply u).comp (hP_meas.comp measurable_snd)) J)
        have hUterm_meas : ∀ j I, Measurable (fun q : (Fin N → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
            Uterm ε f j q.1 (P (shiftMat lam q.2.1 q.2.2)) I) := by
          intro j I; unfold Uterm
          refine Measurable.const_mul (Finset.measurable_sum _ fun a _ => ?_) _
          refine (Finset.measurable_prod _ fun m _ =>
            (measurable_pi_apply (a m)).comp (hP_meas.comp measurable_snd)).mul ?_
          exact (MvPolynomial.continuous_eval (iterPd j a (Uwedge ε f I))).measurable.comp measurable_fst
        have hmeas_fn : Measurable (fun q : (Fin N → ℝ) × ((Fin n → ℝ) × SpikeIndex p k) =>
            (∑ j ∈ Finset.Icc 1 D_U, (2 : ℝ) ^ j *
              (bladeNormSq (Uterm ε f j q.1 (P (shiftMat lam q.2.1 q.2.2))) +
                M⁻¹ ^ 2 * bladeNormSq (interiorMult (Qproj ε f q.1 (P (shiftMat lam q.2.1 q.2.2)))
                  (Uterm ε f j q.1 (P (shiftMat lam q.2.1 q.2.2)))))) -
            bladeNormSq (UwedgeEval ε f q.1) / 4) := by
          refine Measurable.sub
            (Finset.measurable_sum (Finset.Icc 1 D_U) fun j _ => Measurable.const_mul ?_ ((2 : ℝ) ^ j))
            (hden_meas.div_const 4)
          unfold bladeNormSq
          refine Measurable.add (Finset.measurable_sum _ fun I _ => (hUterm_meas j I).pow_const 2)
            (Measurable.const_mul (Finset.measurable_sum _ fun J _ => Measurable.pow_const ?_ 2) _)
          unfold interiorMult
          refine Finset.measurable_sum _ fun I _ => (hUterm_meas j I).mul (Finset.measurable_sum _ fun k _ => ?_)
          split_ifs
          · exact measurable_const.mul (hQ_meas _)
          · exact measurable_const
        have hS2_eq : S2 = {q | 0 < (∑ j ∈ Finset.Icc 1 D_U, (2 : ℝ) ^ j *
            (bladeNormSq (Uterm ε f j q.1 (P (shiftMat lam q.2.1 q.2.2))) +
              M⁻¹ ^ 2 * bladeNormSq (interiorMult (Qproj ε f q.1 (P (shiftMat lam q.2.1 q.2.2)))
                (Uterm ε f j q.1 (P (shiftMat lam q.2.1 q.2.2)))))) -
            bladeNormSq (UwedgeEval ε f q.1) / 4} := by
          ext q; simp only [S2, Set.mem_setOf_eq, eventG2, not_le, sub_pos]
        rw [hS2_eq]
        exact measurableSet_lt measurable_const hmeas_fn
      -- Bound `μ.real S2 ≤ (∫⁻ z, ENNReal.ofReal (min 1 (α^2 * (K z)^2)) ∂(gaussVec N)).toReal`
      have hS2_le_lint : μ.real S2 ≤
          (∫⁻ z : Fin N → ℝ, ENNReal.ofReal (min 1 (α ^ 2 * (K z) ^ 2)) ∂(gaussVec N)).toReal := by
        rw [measureReal_def, Measure.prod_apply hS2_meas]
        have hle_ae : ∫⁻ z : Fin N → ℝ, shiftLaw n p k hkp' (Prod.mk z ⁻¹' S2) ∂(gaussVec N) ≤
            ∫⁻ z : Fin N → ℝ, ENNReal.ofReal (min 1 (α ^ 2 * (K z) ^ 2)) ∂(gaussVec N) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hcond2] with z hz
          have hfin : shiftLaw n p k hkp' (Prod.mk z ⁻¹' S2) ≠ ⊤ := measure_ne_top _ _
          rw [← ENNReal.ofReal_toReal hfin]
          exact ENNReal.ofReal_le_ofReal hz
        have hne_top : ∫⁻ z : Fin N → ℝ, ENNReal.ofReal (min 1 (α ^ 2 * (K z) ^ 2)) ∂(gaussVec N) ≠ ⊤ := by
          refine ne_top_of_le_ne_top (by simp : (∫⁻ _z : Fin N → ℝ, (1 : ℝ≥0∞) ∂(gaussVec N)) ≠ ⊤) ?_
          refine lintegral_mono fun z => ?_
          calc ENNReal.ofReal (min 1 (α ^ 2 * (K z) ^ 2)) ≤ ENNReal.ofReal 1 :=
                ENNReal.ofReal_le_ofReal (min_le_left _ _)
            _ = 1 := ENNReal.ofReal_one
        exact ENNReal.toReal_mono hne_top hle_ae
      refine hS2_le_lint.trans ?_
      by_cases hα1 : 1 ≤ α
      · -- Trivial when `α ≥ 1`: `min 1 (α^2 K^2) ≤ 1 ≤ α ≤ (1 + 2 * 9604) * α`
        have hle1 : (∫⁻ z : Fin N → ℝ, ENNReal.ofReal (min 1 (α ^ 2 * (K z) ^ 2)) ∂(gaussVec N)).toReal ≤ 1 := by
          have h1 : ∫⁻ z : Fin N → ℝ, ENNReal.ofReal (min 1 (α ^ 2 * (K z) ^ 2)) ∂(gaussVec N) ≤ 1 := by
            calc _ ≤ ∫⁻ _z : Fin N → ℝ, (1 : ℝ≥0∞) ∂(gaussVec N) :=
                  lintegral_mono fun z => (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans_eq ENNReal.ofReal_one
              _ = 1 := by simp
          exact (ENNReal.toReal_mono ENNReal.one_ne_top h1).trans_eq ENNReal.toReal_one
        have : (1 + 2 * 9604) * Real.sqrt 32 * C4_const * (D : ℝ) * M = (1 + 2 * 9604) * α := by
          simp only [α]; ring
        rw [this]; linarith
      · -- `0 < α < 1`: layer-cake Fubini on `Ioc 0 1`
        push Not at hα1
        have hα2_lt : α ^ 2 < 1 := by nlinarith
        have hα2_pos : 0 < α ^ 2 := sq_pos_of_pos hα_pos
        let fK : (Fin N → ℝ) → ℝ := fun z => min 1 (α ^ 2 * (K z) ^ 2)
        have hfK_meas : Measurable fK :=
          measurable_const.min (measurable_const.mul (hK_meas.pow_const 2))
        let E : Set ((Fin N → ℝ) × ℝ) := {p | p.2 < fK p.1}
        have hE_meas : MeasurableSet E := measurableSet_lt measurable_snd (hfK_meas.comp measurable_fst)
        let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
        have hlayer : ∫⁻ z : Fin N → ℝ, ENNReal.ofReal (fK z) ∂(gaussVec N) =
            ∫⁻ u : ℝ, (gaussVec N) {z | u < fK z} ∂ν := by
          have hlhs : ∫⁻ z : Fin N → ℝ, ENNReal.ofReal (fK z) ∂(gaussVec N) =
              ((gaussVec N).prod ν) E := by
            rw [Measure.prod_apply hE_meas]
            refine lintegral_congr fun z => ?_
            have hf0 : 0 ≤ fK z := le_min zero_le_one (by positivity)
            have hf1 : fK z ≤ 1 := min_le_left _ _
            have hsec : Prod.mk z ⁻¹' E ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioo (0 : ℝ) (fK z) := by
              ext u; simp only [Set.mem_inter_iff, Set.mem_preimage, E, Set.mem_setOf_eq,
                Set.mem_Ioc, Set.mem_Ioo]
              constructor
              · rintro ⟨hu1, hu0, _⟩; exact ⟨hu0, hu1⟩
              · rintro ⟨hu0, hu1⟩; exact ⟨hu1, hu0, hu1.le.trans hf1⟩
            dsimp only [ν]
            have hpre_meas : MeasurableSet (Prod.mk z ⁻¹' E) :=
              hE_meas.preimage (measurable_const.prodMk measurable_id)
            rw [Measure.restrict_apply hpre_meas, hsec, Real.volume_Ioo, sub_zero]
          rw [hlhs, Measure.prod_apply_symm hE_meas]
          rfl
        rw [hlayer]
        -- Split `Ioc 0 1` into `Ioc 0 (α^2)` and `Ioc (α^2) 1`
        have hsplit_set : Set.Ioc (0 : ℝ) 1 = Set.Ioc (0 : ℝ) (α ^ 2) ∪ Set.Ioc (α ^ 2) 1 :=
          (Set.Ioc_union_Ioc_eq_Ioc hα2_pos.le hα2_lt.le).symm
        have hdisj : Disjoint (Set.Ioc (0 : ℝ) (α ^ 2)) (Set.Ioc (α ^ 2) 1) :=
          Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2.1
        have hlint_split : ∫⁻ u : ℝ, (gaussVec N) {z | u < fK z} ∂ν =
            (∫⁻ u in Set.Ioc (0 : ℝ) (α ^ 2), (gaussVec N) {z | u < fK z}) +
            (∫⁻ u in Set.Ioc (α ^ 2) 1, (gaussVec N) {z | u < fK z}) := by
          dsimp only [ν]
          rw [hsplit_set, lintegral_union measurableSet_Ioc hdisj]
        rw [hlint_split]
        have hpart1 : ∫⁻ u in Set.Ioc (0 : ℝ) (α ^ 2), (gaussVec N) {z | u < fK z} ≤
            ENNReal.ofReal (α ^ 2) := by
          calc _ ≤ ∫⁻ _u in Set.Ioc (0 : ℝ) (α ^ 2), (1 : ℝ≥0∞) :=
                lintegral_mono fun _ => (measure_mono (Set.subset_univ _)).trans_eq measure_univ
            _ = volume (Set.Ioc (0 : ℝ) (α ^ 2)) := by simp
            _ = ENNReal.ofReal (α ^ 2) := by rw [Real.volume_Ioc, sub_zero]
        have hpart2 : ∫⁻ u in Set.Ioc (α ^ 2) 1, (gaussVec N) {z | u < fK z} ≤
            ENNReal.ofReal (2 * 9604 * α * (1 - α)) := by
          have hpt : ∀ u ∈ Set.Ioc (α ^ 2) 1,
              (gaussVec N) {z | u < fK z} ≤ ENNReal.ofReal (9604 * α / Real.sqrt u) := by
            intro u hu
            have hu_pos : 0 < u := lt_trans hα2_pos hu.1
            have hx1 : 1 ≤ Real.sqrt u / α := by
              rw [le_div_iff₀ hα_pos, one_mul]
              exact (Real.sqrt_sq hα_pos.le).symm.trans_le (Real.sqrt_le_sqrt hu.1.le)
            have hsub_K : {z | u < fK z} ⊆ {z | Real.sqrt u / α < K z} := by
              intro z hz
              simp only [Set.mem_setOf_eq, fK, lt_min_iff] at hz ⊢
              rw [div_lt_iff₀ hα_pos]
              have hsq_lt : (Real.sqrt u) ^ 2 < (K z * α) ^ 2 := by
                rw [Real.sq_sqrt hu_pos.le]; nlinarith [hz.2]
              have hKnn : 0 ≤ K z * α := mul_nonneg (le_trans zero_le_one (hK_ge1 z)) hα_pos.le
              by_contra hle; push Not at hle
              have := pow_le_pow_left₀ hKnn hle 2
              linarith
            have htail := (hK_tail (Real.sqrt u / α) hx1).1.trans (hK_tail (Real.sqrt u / α) hx1).2
            have hmeas_le : (gaussVec N).real {z | u < fK z} ≤ 9604 * α / Real.sqrt u := by
              calc (gaussVec N).real {z | u < fK z}
                  ≤ (gaussVec N).real {z | Real.sqrt u / α < K z} := measureReal_mono hsub_K
                _ ≤ 9604 / (Real.sqrt u / α) := htail
                _ = 9604 * α / Real.sqrt u := by field_simp [hα_pos.ne', (Real.sqrt_pos.mpr hu_pos).ne']
            have hfin : (gaussVec N) {z | u < fK z} ≠ ⊤ := measure_ne_top _ _
            rw [← ENNReal.ofReal_toReal hfin]
            exact ENNReal.ofReal_le_ofReal hmeas_le
          have hle_ofReal : ∫⁻ u in Set.Ioc (α ^ 2) 1, (gaussVec N) {z | u < fK z} ≤
              ∫⁻ u in Set.Ioc (α ^ 2) 1, ENNReal.ofReal (9604 * α / Real.sqrt u) :=
            setLIntegral_mono' measurableSet_Ioc hpt
          refine hle_ofReal.trans ?_
          -- Compute `∫ u in α^2..1, 9604 * α / √u = 2 * 9604 * α * (1 - α)` via FTC
          have hcont_inv : ContinuousOn (fun u : ℝ => 9604 * α / Real.sqrt u) (Set.Icc (α ^ 2) 1) := by
            refine continuousOn_const.div (Real.continuous_sqrt.continuousOn) fun u hu => ?_
            exact (Real.sqrt_pos.mpr (lt_of_lt_of_le hα2_pos hu.1)).ne'
          have hint_Ioc : IntegrableOn (fun u : ℝ => 9604 * α / Real.sqrt u) (Set.Ioc (α ^ 2) 1) :=
            (hcont_inv.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioc
            (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => by
              have : 0 < u := lt_trans hα2_pos hu.1; positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← intervalIntegral.integral_of_le hα2_lt.le]
          have hftc : ∫ u in (α ^ 2)..1, 9604 * α / Real.sqrt u =
              2 * 9604 * α * Real.sqrt 1 - 2 * 9604 * α * Real.sqrt (α ^ 2) := by
            refine intervalIntegral.integral_eq_sub_of_hasDerivAt
              (f := fun u : ℝ => 2 * 9604 * α * Real.sqrt u) (fun u hu => ?_)
              ((Set.uIcc_of_le hα2_lt.le ▸ hcont_inv).intervalIntegrable)
            rw [Set.uIcc_of_le hα2_lt.le] at hu
            have hu_pos : 0 < u := lt_of_lt_of_le hα2_pos hu.1
            have hd := (Real.hasDerivAt_sqrt hu_pos.ne').const_mul (2 * 9604 * α)
            convert hd using 1
            field_simp [(Real.sqrt_pos.mpr hu_pos).ne']
          rw [hftc, Real.sqrt_one, Real.sqrt_sq hα_pos.le]
          linarith
        have hsum_le : (∫⁻ u in Set.Ioc (0 : ℝ) (α ^ 2), (gaussVec N) {z | u < fK z}) +
            (∫⁻ u in Set.Ioc (α ^ 2) 1, (gaussVec N) {z | u < fK z}) ≤
            ENNReal.ofReal (α ^ 2 + 2 * 9604 * α * (1 - α)) := by
          rw [ENNReal.ofReal_add (by positivity) (by nlinarith)]
          exact add_le_add hpart1 hpart2
        have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_le
        rw [ENNReal.toReal_ofReal (by nlinarith)] at htoReal
        have halg : (1 + 2 * 9604) * Real.sqrt 32 * C4_const * (D : ℝ) * M = (1 + 2 * 9604) * α := by
          simp only [α]; ring
        rw [halg]
        nlinarith
  calc μ.real {q | ¬ eventG ε f D_U M q.1 (P (shiftMat lam q.2.1 q.2.2))}
      ≤ μ.real S1 + μ.real S2 := hunion
    _ ≤ (D : ℝ) * M + (1 + 2 * 9604) * Real.sqrt 32 * C4_const * (D : ℝ) * M := add_le_add hPr1 hPr2
    _ = CG_const * (D : ℝ) * M := by unfold CG_const; ring

end

end InfoTheory.PaperProofs.SparsePcaHerglotzQueryBounds
