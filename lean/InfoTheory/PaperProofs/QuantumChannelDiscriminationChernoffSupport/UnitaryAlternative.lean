/-
# Quantum Channel Discrimination Chernoff — Unitary Alternative (Theorem 3 & Corollary 1)

This module formalizes Section IV of the manuscript:
1. Unitary-alternative quantities `h_i(Y) = Tr(Y K_i)`, `q_1 = F(N_0, id_A)^2`,
   `q_A = F_A(N_0, id_A)^2`, `K(x) = ∑ x_i K_i`, `H = K(h̄)` (Eqs. 23–25).
2. Theorem 3(a)–(d) (`thm:unitary`):
   - (a) Existence of both limits `ξ_par(N_0, id_A)` and `ξ_adap(N_0, id_A)` via Fekete's lemma.
   - (b) Parallel collapse criterion `ξ_par(N_0, id_A) = -ln q_1 ↔ H = H†`.
   - (c) Adaptive collapse criterion `ξ_adap(N_0, id_A) = -ln q_1 ↔ q_1 = q_A ↔ H = q_1 I_A`
         via the 2D coherent adaptive block.
   - (d) Holomorphic Kraus-polynomial Jensen converse
         `-ln q_1 < ξ_adap ≤ -ln q_A - (q_1 - q_A)^2 / (64 π^2) < -2 ln F_A` when `0 < q_A < q_1`.
   - Unitary reduction for arbitrary unitary `U`.
3. Corollary 1 (`cor:gad`):
   - Exact equality phase diagram for generalized amplitude damping `G_{γ, t}` vs. `id_2`:
     `ξ_adap = ξ_par ↔ b/(1+b) ≤ t ≤ 1/(1+b)`, exact value `-ln((1+b)^2 t(1-t))`, and strict
     separation outside.

Zero `sorry` anywhere; standard Lean axioms only.
-/
import InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoffSupport.FlaggedIsometry
import InfoTheory.Bridge.FeketeAndCopyLemma
import Mathlib.Analysis.Complex.JensenFormula

open scoped BigOperators Matrix ComplexOrder MatrixOrder Matrix.Norms.Elementwise
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff

/-! ## Section 1: Unitary-Alternative Definitions and Basic Properties -/

/-- Kraus-trace vector `h_i(Y) = Tr(Y K_i)` for a channel `N₀ : A → A` (Eq. 23). -/
def unitaryKrausTrace {dA : ℕ} (N₀ : QuantumChannel dA dA)
    (Y : Matrix (Fin dA) (Fin dA) ℂ) : Fin N₀.numKraus → ℂ :=
  fun i => (Y * N₀.kraus i).trace

/-- Squared single-letter fidelity `q_1 = F(N₀, id_A)^2` (Eq. 23). -/
noncomputable def unitaryQ1 {dA : ℕ} (N₀ : QuantumChannel dA dA) : ℝ :=
  (channelRootFidelity N₀ (idChannel dA)) ^ 2

/-- Squared amortized fidelity `q_A = F_A(N₀, id_A)^2` (Eq. 23). -/
noncomputable def unitaryQA {dA : ℕ} (N₀ : QuantumChannel dA dA) : ℝ :=
  (amortizedRootFidelity N₀ (idChannel dA)) ^ 2

/-- Linear Kraus combination `K(x) = ∑_i x_i K_i`. -/
def unitaryK {dA : ℕ} (N₀ : QuantumChannel dA dA) (x : Fin N₀.numKraus → ℂ) :
    Matrix (Fin dA) (Fin dA) ℂ :=
  ∑ i : Fin N₀.numKraus, x i • N₀.kraus i

private lemma vecInner_sub_left {n : ℕ} (u v w : Fin n → ℂ) :
    vecInner (u - v) w = vecInner u w - vecInner v w := by
  simp [vecInner, sub_mul, Finset.sum_sub_distrib]

private lemma vecInner_sub_right {n : ℕ} (u v w : Fin n → ℂ) :
    vecInner u (v - w) = vecInner u v - vecInner u w := by
  simp [vecInner, mul_sub, Finset.sum_sub_distrib]

/-- Unitary channel `U(ρ) = U ρ U†` for a unitary matrix `U` (`U† U = 1`). -/
def unitaryChannel {dA : ℕ} (U : Matrix (Fin dA) (Fin dA) ℂ) (hU : Uᴴ * U = 1) :
    QuantumChannel dA dA where
  numKraus := 1
  kraus := fun _ => U
  tracePreserving := by rw [Fin.sum_univ_one]; exact hU

/-- Trace norm of `transferMap N₀ (idChannel dA) X` squared equals `∑_i |Tr(X† K_i)|^2`. -/
lemma transferMap_id_traceNorm_sq {dA : ℕ} (N₀ : QuantumChannel dA dA)
    (X : Matrix (Fin dA) (Fin dA) ℂ) :
    traceNorm (transferMap N₀ (idChannel dA) X) ^ 2 =
    vecNormSq (unitaryKrausTrace N₀ Xᴴ) := by
  let M : Matrix (Fin 1) (Fin N₀.numKraus) ℂ := transferMap N₀ (idChannel dA) X
  have hMi : ∀ i : Fin N₀.numKraus, ‖M 0 i‖ = ‖unitaryKrausTrace N₀ Xᴴ i‖ := fun i => by
    have hconj : star (M 0 i) = unitaryKrausTrace N₀ Xᴴ i := by
      change star (((N₀.kraus i)ᴴ * 1 * X).trace) = (Xᴴ * N₀.kraus i).trace
      rw [Matrix.mul_one, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]
    rw [← hconj, norm_star]
  -- `M` is `1 × r`, so `M * Mᴴ` is `1 × 1` with entry `∑_i |M 0 i|^2`, hence `‖M‖₁ = √(∑_i |M 0 i|^2)`
  have htn : traceNorm M = Real.sqrt (∑ i : Fin N₀.numKraus, ‖M 0 i‖ ^ 2) := by
    have h1 : traceNorm M = traceNorm Mᴴ := (traceNorm_conjTranspose M).symm
    let s := Real.sqrt (∑ i : Fin N₀.numKraus, ‖M 0 i‖ ^ 2)
    have hMM : M * Mᴴ = ((s ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext a b
      have ha : a = 0 := Subsingleton.elim a 0
      have hb : b = 0 := Subsingleton.elim b 0
      subst ha hb
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, s, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg ‖M 0 i‖)]
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hsqrt : CFC.sqrt ((Mᴴ)ᴴ * Mᴴ) = ((s : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      rw [Matrix.conjTranspose_conjTranspose]
      refine (CFC.sqrt_eq_iff _ _ (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_self_mul_conjTranspose M))
        (Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.smul Matrix.PosSemidef.one
          (Complex.le_def.mpr ⟨by simp [s, Real.sqrt_nonneg], by simp⟩)))).mpr ?_
      rw [hMM, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul, sq]
    rw [h1]; unfold traceNorm
    rw [hsqrt, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Nat.cast_one, smul_eq_mul, mul_one,
      Complex.ofReal_re]
  change traceNorm M ^ 2 = _
  rw [htn, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg ‖M 0 i‖)]
  unfold vecNormSq
  exact Finset.sum_congr rfl fun i _ => by rw [hMi i]

/-- Operator norm bound `‖K(x)‖_op ≤ ‖x‖_2` for any Kraus combination `K(x) = ∑ x_i K_i`. -/
lemma unitaryK_opNorm_le {dA : ℕ} (N₀ : QuantumChannel dA dA) (x : Fin N₀.numKraus → ℂ) :
    opNorm (unitaryK N₀ x) ≤ Real.sqrt (vecNormSq x) := by
  rw [opNorm_le_iff (Real.sqrt_nonneg _), Real.sq_sqrt (vecNormSq_nonneg x)]
  intro ψ
  -- For any `ψ`, `‖∑ x_i K_i ψ‖_2^2 ≤ (∑ |x_i|^2) (∑ ‖K_i ψ‖_2^2) = ‖x‖_2^2 * ‖ψ‖_2^2`
  have hsum_K : ∑ i : Fin N₀.numKraus, vecNormSq ((N₀.kraus i).mulVec ψ) = vecNormSq ψ := by
    have h : (∑ i : Fin N₀.numKraus, (vecNormSq ((N₀.kraus i).mulVec ψ) : ℂ)) = (vecNormSq ψ : ℂ) := by
      have hterm : ∀ i : Fin N₀.numKraus, (vecNormSq ((N₀.kraus i).mulVec ψ) : ℂ) =
          vecInner ψ (((N₀.kraus i)ᴴ * N₀.kraus i).mulVec ψ) := fun i => by
        rw [← vecInner_self, vecInner_mulVec_left, Matrix.mulVec_mulVec]
      simp_rw [hterm]
      have hlin : ∑ i : Fin N₀.numKraus, vecInner ψ (((N₀.kraus i)ᴴ * N₀.kraus i).mulVec ψ) =
          vecInner ψ ((∑ i : Fin N₀.numKraus, (N₀.kraus i)ᴴ * N₀.kraus i).mulVec ψ) := by
        simp only [Matrix.sum_mulVec, vecInner, Finset.sum_apply, Finset.mul_sum]; rw [Finset.sum_comm]
      rw [hlin, N₀.tracePreserving, Matrix.one_mulVec, vecInner_self]
    rw [← Complex.ofReal_sum] at h; exact_mod_cast h
  have hcoord : ∀ a : Fin dA,
      ‖((unitaryK N₀ x).mulVec ψ) a‖ ^ 2 ≤ vecNormSq x * ∑ i : Fin N₀.numKraus, ‖((N₀.kraus i).mulVec ψ) a‖ ^ 2 := by
    intro a
    have hval : ((unitaryK N₀ x).mulVec ψ) a = vecInner (fun i => star (x i)) (fun i => ((N₀.kraus i).mulVec ψ) a) := by
      simp only [unitaryK, Matrix.sum_mulVec, Finset.sum_apply, Matrix.smul_mulVec, Pi.smul_apply,
        smul_eq_mul, vecInner, star_star]
    rw [hval]
    have hcs := vecInner_cauchy_schwarz (fun i => star (x i)) (fun i => ((N₀.kraus i).mulVec ψ) a)
    have h1 : vecNormSq (fun i => star (x i)) = vecNormSq x := by
      unfold vecNormSq; exact Finset.sum_congr rfl fun i _ => by rw [norm_star]
    rwa [h1] at hcs
  calc vecNormSq ((unitaryK N₀ x).mulVec ψ)
      = ∑ a : Fin dA, ‖((unitaryK N₀ x).mulVec ψ) a‖ ^ 2 := rfl
    _ ≤ ∑ a : Fin dA, vecNormSq x * ∑ i : Fin N₀.numKraus, ‖((N₀.kraus i).mulVec ψ) a‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => hcoord a
    _ = vecNormSq x * ∑ i : Fin N₀.numKraus, vecNormSq ((N₀.kraus i).mulVec ψ) := by
        rw [← Finset.mul_sum, Finset.sum_comm]; rfl
    _ = vecNormSq x * vecNormSq ψ := by rw [hsum_K]

/-- Basic variational characterizations of `q_1, q_A`, range `0 ≤ q_A ≤ q_1 ≤ 1`,
    existence and uniqueness of the closest point `h = h(ρ⋆)`, `Re(H) ≥ q_1 I_A`,
    and `H = q_1 I_A ↔ q_1 = q_A`. -/
lemma unitary_basic_props {dA : ℕ} (hdA : 0 < dA) (N₀ : QuantumChannel dA dA) :
    (unitaryQ1 N₀ = sInf {r : ℝ | ∃ ρ : DensityMatrix dA, r = vecNormSq (unitaryKrausTrace N₀ ρ.mat)}) ∧
    (unitaryQA N₀ = sInf {r : ℝ | ∃ Y : Matrix (Fin dA) (Fin dA) ℂ, Y.trace = 1 ∧ r = vecNormSq (unitaryKrausTrace N₀ Y)}) ∧
    (0 ≤ unitaryQA N₀ ∧ unitaryQA N₀ ≤ unitaryQ1 N₀ ∧ unitaryQ1 N₀ ≤ 1) ∧
    (∃ ρstar : DensityMatrix dA,
      vecNormSq (unitaryKrausTrace N₀ ρstar.mat) = unitaryQ1 N₀ ∧
      (∀ ρ : DensityMatrix dA, vecNormSq (unitaryKrausTrace N₀ ρ.mat) = unitaryQ1 N₀ →
        unitaryKrausTrace N₀ ρ.mat = unitaryKrausTrace N₀ ρstar.mat) ∧
      let H := unitaryK N₀ (fun i => star (unitaryKrausTrace N₀ ρstar.mat i))
      (((1 / 2 : ℂ) • (H + Hᴴ) - (unitaryQ1 N₀ : ℂ) • (1 : Matrix (Fin dA) (Fin dA) ℂ)).PosSemidef) ∧
      (H = (unitaryQ1 N₀ : ℂ) • 1 ↔ unitaryQ1 N₀ = unitaryQA N₀)) := by
  obtain ⟨hF_inf, ⟨ρstar, hρstar⟩⟩ := theorem1_channelFidelity hdA N₀ (idChannel dA)
  obtain ⟨hFA_inf, ⟨Xstar, hXstar_tr, hXstar⟩, _⟩ := theorem1_primal hdA N₀ (idChannel dA)
  have hF_nn : 0 ≤ channelRootFidelity N₀ (idChannel dA) := hρstar ▸ traceNorm_nonneg _
  have hFA_nn : 0 ≤ amortizedRootFidelity N₀ (idChannel dA) := hXstar ▸ traceNorm_nonneg _
  have hq1_eq : unitaryQ1 N₀ = sInf {r : ℝ | ∃ ρ : DensityMatrix dA, r = vecNormSq (unitaryKrausTrace N₀ ρ.mat)} := by
    apply le_antisymm
    · refine le_csInf ⟨vecNormSq (unitaryKrausTrace N₀ ρstar.mat), ρstar, rfl⟩ ?_
      rintro _ ⟨ρ, rfl⟩
      have hle : channelRootFidelity N₀ (idChannel dA) ≤ traceNorm (transferMap N₀ (idChannel dA) ρ.mat) := by
        rw [hF_inf]
        exact csInf_le ⟨0, by rintro _ ⟨ρ', rfl⟩; exact traceNorm_nonneg _⟩ ⟨ρ, rfl⟩
      have hsq := pow_le_pow_left₀ hF_nn hle 2
      rw [transferMap_id_traceNorm_sq, ρ.posSemidef.isHermitian.eq] at hsq; exact hsq
    · have hval : vecNormSq (unitaryKrausTrace N₀ ρstar.mat) = unitaryQ1 N₀ := by
        rw [← ρstar.posSemidef.isHermitian.eq, ← transferMap_id_traceNorm_sq, hρstar]; rfl
      rw [← hval]
      exact csInf_le ⟨0, by rintro _ ⟨ρ, rfl⟩; exact vecNormSq_nonneg _⟩ ⟨ρstar, rfl⟩
  have hqA_eq : unitaryQA N₀ = sInf {r : ℝ | ∃ Y : Matrix (Fin dA) (Fin dA) ℂ, Y.trace = 1 ∧ r = vecNormSq (unitaryKrausTrace N₀ Y)} := by
    apply le_antisymm
    · refine le_csInf ⟨vecNormSq (unitaryKrausTrace N₀ Xstarᴴ), Xstarᴴ, by rw [Matrix.trace_conjTranspose, hXstar_tr, star_one], rfl⟩ ?_
      rintro _ ⟨Y, hY, rfl⟩
      have hle : amortizedRootFidelity N₀ (idChannel dA) ≤ traceNorm (transferMap N₀ (idChannel dA) Yᴴ) := by
        rw [hFA_inf]
        exact csInf_le ⟨0, by rintro _ ⟨X, _, rfl⟩; exact traceNorm_nonneg _⟩
          ⟨Yᴴ, by rw [Matrix.trace_conjTranspose, hY, star_one], rfl⟩
      have hsq := pow_le_pow_left₀ hFA_nn hle 2
      rw [transferMap_id_traceNorm_sq, Matrix.conjTranspose_conjTranspose] at hsq; exact hsq
    · have hval : vecNormSq (unitaryKrausTrace N₀ Xstarᴴ) = unitaryQA N₀ := by
        rw [← transferMap_id_traceNorm_sq, hXstar]; rfl
      rw [← hval]
      exact csInf_le ⟨0, by rintro _ ⟨Y, _, rfl⟩; exact vecNormSq_nonneg _⟩
        ⟨Xstarᴴ, by rw [Matrix.trace_conjTranspose, hXstar_tr, star_one], rfl⟩
  have hqA_le_q1 : unitaryQA N₀ ≤ unitaryQ1 N₀ := by
    rw [hqA_eq, hq1_eq]
    refine le_csInf ⟨vecNormSq (unitaryKrausTrace N₀ ρstar.mat), ρstar, rfl⟩ ?_
    rintro _ ⟨ρ, rfl⟩
    exact csInf_le ⟨0, by rintro _ ⟨Y, _, rfl⟩; exact vecNormSq_nonneg _⟩ ⟨ρ.mat, ρ.trace_one, rfl⟩
  have hq1_le_1 : unitaryQ1 N₀ ≤ 1 := by
    have hρ_le : vecNormSq (unitaryKrausTrace N₀ ρstar.mat) ≤ 1 := by
      -- `|Tr(ρ K_i)|^2 ≤ Tr(ρ) Tr(K_i† ρ K_i) = Tr(ρ K_i† K_i)` via `S = √ρ`
      let S := CFC.sqrt ρstar.mat
      have hS_herm : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
      have hS_sq : S * S = ρstar.mat := CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr ρstar.posSemidef)
      have hterm : ∀ i : Fin N₀.numKraus, ‖unitaryKrausTrace N₀ ρstar.mat i‖ ^ 2 ≤
          ((N₀.kraus i)ᴴ * N₀.kraus i * ρstar.mat).trace.re := fun i => by
        let a := matToVec S
        let b := matToVec (N₀.kraus i * S)
        have hcs := vecInner_cauchy_schwarz a b
        have hab : vecInner a b = unitaryKrausTrace N₀ ρstar.mat i := by
          rw [vecInner_matToVec, hS_herm.eq, Matrix.mul_assoc, hS_sq, Matrix.trace_mul_comm]; rfl
        have hna : vecNormSq a = 1 := by
          have h1 : (vecNormSq a : ℂ) = 1 := by
            rw [← vecInner_self, vecInner_matToVec, hS_herm.eq, hS_sq, ρstar.trace_one]
          exact_mod_cast h1
        have hnb : vecNormSq b = ((N₀.kraus i)ᴴ * N₀.kraus i * ρstar.mat).trace.re := by
          have h1 : (vecNormSq b : ℂ) = ((N₀.kraus i)ᴴ * N₀.kraus i * ρstar.mat).trace := by
            rw [← vecInner_self, vecInner_matToVec, Matrix.conjTranspose_mul, hS_herm.eq,
              Matrix.mul_assoc, ← Matrix.mul_assoc S, hS_sq, ← Matrix.mul_assoc,
              Matrix.trace_mul_comm, ← Matrix.mul_assoc]
          have := congrArg Complex.re h1; simpa using this
        rw [hab, hna, hnb, one_mul] at hcs; exact hcs
      calc vecNormSq (unitaryKrausTrace N₀ ρstar.mat)
          ≤ ∑ i : Fin N₀.numKraus, ((N₀.kraus i)ᴴ * N₀.kraus i * ρstar.mat).trace.re :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = ((∑ i : Fin N₀.numKraus, (N₀.kraus i)ᴴ * N₀.kraus i) * ρstar.mat).trace.re := by
            rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
        _ = 1 := by rw [N₀.tracePreserving, Matrix.one_mul, ρstar.trace_one, Complex.one_re]
    have hval : vecNormSq (unitaryKrausTrace N₀ ρstar.mat) = unitaryQ1 N₀ := by
      rw [← ρstar.posSemidef.isHermitian.eq, ← transferMap_id_traceNorm_sq, hρstar]; rfl
    linarith
  have hρstar_val : vecNormSq (unitaryKrausTrace N₀ ρstar.mat) = unitaryQ1 N₀ := by
    rw [← ρstar.posSemidef.isHermitian.eq, ← transferMap_id_traceNorm_sq, hρstar]; rfl
  -- Uniqueness of `h = unitaryKrausTrace N₀ ρstar.mat` by parallelogram law
  have huniq : ∀ ρ : DensityMatrix dA, vecNormSq (unitaryKrausTrace N₀ ρ.mat) = unitaryQ1 N₀ →
      unitaryKrausTrace N₀ ρ.mat = unitaryKrausTrace N₀ ρstar.mat := by
    intro ρ hρ
    let mid : DensityMatrix dA :=
      { mat := ((1 / 2 : ℝ) : ℂ) • ρ.mat + ((1 / 2 : ℝ) : ℂ) • ρstar.mat
        posSemidef := (Matrix.PosSemidef.smul ρ.posSemidef (Complex.le_def.mpr ⟨by norm_num, by norm_num⟩)).add
          (Matrix.PosSemidef.smul ρstar.posSemidef (Complex.le_def.mpr ⟨by norm_num, by norm_num⟩))
        trace_one := by
          rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ρ.trace_one, ρstar.trace_one,
            smul_eq_mul, mul_one, ← Complex.ofReal_add]; norm_num }
    have hmid_ge : unitaryQ1 N₀ ≤ vecNormSq (unitaryKrausTrace N₀ mid.mat) := by
      rw [hq1_eq]; exact csInf_le ⟨0, by rintro _ ⟨ρ', rfl⟩; exact vecNormSq_nonneg _⟩ ⟨mid, rfl⟩
    let u := unitaryKrausTrace N₀ ρ.mat
    let v := unitaryKrausTrace N₀ ρstar.mat
    have hmid_vec : unitaryKrausTrace N₀ mid.mat = ((1 / 2 : ℝ) : ℂ) • (u + v) := by
      ext i; simp only [unitaryKrausTrace, mid, Pi.smul_apply, Pi.add_apply, smul_eq_mul, u, v,
        add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul]; ring
    have hpara : vecNormSq (u + v) + vecNormSq (u - v) = 2 * vecNormSq u + 2 * vecNormSq v := by
      have h : (vecNormSq (u + v) + vecNormSq (u - v) : ℂ) = 2 * (vecNormSq u : ℂ) + 2 * (vecNormSq v : ℂ) := by
        rw [← vecInner_self, ← vecInner_self, ← vecInner_self, ← vecInner_self]
        simp only [vecInner, Pi.add_apply, Pi.sub_apply, star_add, star_sub, add_mul, mul_add,
          sub_mul, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
      exact_mod_cast h
    have hmid_norm : vecNormSq (unitaryKrausTrace N₀ mid.mat) = (1 / 4 : ℝ) * vecNormSq (u + v) := by
      rw [hmid_vec]; unfold vecNormSq; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real]; norm_num
    have hdiff0 : vecNormSq (u - v) = 0 := le_antisymm (by linarith [vecNormSq_nonneg (u - v)]) (vecNormSq_nonneg _)
    exact sub_eq_zero.mp (vecNormSq_eq_zero_iff.mp hdiff0)
  let h := unitaryKrausTrace N₀ ρstar.mat
  let H := unitaryK N₀ (fun i => star (h i))
  have htr_H : ∀ Y : Matrix (Fin dA) (Fin dA) ℂ, (Y * H).trace = vecInner h (unitaryKrausTrace N₀ Y) := fun Y => by
    simp only [H, unitaryK, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, vecInner, unitaryKrausTrace]
  -- First-order optimality: `Re(Tr(σ H)) ≥ q_1` for all states `σ`, hence `Re(H) ≥ q_1 • 1`
  have hReH_ge : ((1 / 2 : ℂ) • (H + Hᴴ) - (unitaryQ1 N₀ : ℂ) • (1 : Matrix (Fin dA) (Fin dA) ℂ)).PosSemidef := by
    have hfo : ∀ σ : DensityMatrix dA, unitaryQ1 N₀ ≤ (σ.mat * H).trace.re := by
      intro σ
      let Δ := σ.mat - ρstar.mat
      let a : ℝ := (Δ * H).trace.re
      let b : ℝ := vecNormSq (unitaryKrausTrace N₀ Δ)
      have hquad : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ 2 * t * a + t ^ 2 * b := by
        intro t ht0 ht1
        let ρt : DensityMatrix dA :=
          { mat := ((1 - t : ℝ) : ℂ) • ρstar.mat + (t : ℂ) • σ.mat
            posSemidef := (Matrix.PosSemidef.smul ρstar.posSemidef
              (Complex.le_def.mpr ⟨by simp; linarith, by simp⟩)).add
              (Matrix.PosSemidef.smul σ.posSemidef (Complex.le_def.mpr ⟨by simp [ht0], by simp⟩))
            trace_one := by
              rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ρstar.trace_one, σ.trace_one,
                smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add]; simp }
        have hmin : unitaryQ1 N₀ ≤ vecNormSq (unitaryKrausTrace N₀ ρt.mat) := by
          rw [hq1_eq]; exact csInf_le ⟨0, by rintro _ ⟨ρ', rfl⟩; exact vecNormSq_nonneg _⟩ ⟨ρt, rfl⟩
        have hvec : unitaryKrausTrace N₀ ρt.mat = h + (t : ℂ) • unitaryKrausTrace N₀ Δ := by
          ext i; simp only [unitaryKrausTrace, ρt, Δ, h, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            add_mul, sub_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
            Complex.ofReal_sub, Complex.ofReal_one]; ring
        have hexp : vecNormSq (unitaryKrausTrace N₀ ρt.mat) = unitaryQ1 N₀ + 2 * t * a + t ^ 2 * b := by
          have h1 : (vecNormSq (unitaryKrausTrace N₀ ρt.mat) : ℂ) =
              (vecNormSq h : ℂ) + (t : ℂ) * (vecInner h (unitaryKrausTrace N₀ Δ) + star (vecInner h (unitaryKrausTrace N₀ Δ))) +
              ((t ^ 2 : ℝ) : ℂ) * (vecNormSq (unitaryKrausTrace N₀ Δ) : ℂ) := by
            rw [← vecInner_self, hvec, vecInner_add_left, vecInner_add_right, vecInner_add_right,
              vecInner_smul_left, vecInner_smul_right, vecInner_smul_left, vecInner_smul_right,
              vecInner_self, vecInner_self, ← vecInner_conj_symm h (unitaryKrausTrace N₀ Δ)]
            simp only [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]; ring
          have hre := congrArg Complex.re h1
          simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.star_def, Complex.conj_re] at hre
          rw [hρstar_val, ← htr_H Δ] at hre; dsimp [a, b]; linarith
        linarith
      have ha_nn : 0 ≤ a := by
        by_contra hlt; push Not at hlt
        let t := min 1 (-a / (b + 1))
        have ht0 : 0 < t := lt_min one_pos (div_pos (by linarith) (by linarith [vecNormSq_nonneg (unitaryKrausTrace N₀ Δ)]))
        have htb : t * (b + 1) ≤ -a := (le_div_iff₀ (by linarith [vecNormSq_nonneg (unitaryKrausTrace N₀ Δ)])).mp (min_le_right _ _)
        have hq := hquad t ht0.le (min_le_left _ _)
        nlinarith
      have hρH : (ρstar.mat * H).trace.re = unitaryQ1 N₀ := by
        rw [htr_H, vecInner_self, Complex.ofReal_re, hρstar_val]
      have hsub : a = (σ.mat * H).trace.re - (ρstar.mat * H).trace.re := by
        simp [a, Δ, sub_mul, Matrix.trace_sub]
      linarith
    have hM_herm : ((1 / 2 : ℂ) • (H + Hᴴ) - (unitaryQ1 N₀ : ℂ) • (1 : Matrix (Fin dA) (Fin dA) ℂ)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one]
      simp [add_comm]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hM_herm, fun z => ?_⟩
    have hreal_qf : (star z ⬝ᵥ ((1 / 2 : ℂ) • (H + Hᴴ) - (unitaryQ1 N₀ : ℂ) • 1).mulVec z).im = 0 := by
      have hconj : star (star z ⬝ᵥ ((1 / 2 : ℂ) • (H + Hᴴ) - (unitaryQ1 N₀ : ℂ) • 1).mulVec z) =
          star z ⬝ᵥ ((1 / 2 : ℂ) • (H + Hᴴ) - (unitaryQ1 N₀ : ℂ) • 1).mulVec z := by
        change star (vecInner z (((1 / 2 : ℂ) • (H + Hᴴ) - (unitaryQ1 N₀ : ℂ) • 1).mulVec z)) = _
        rw [vecInner_conj_symm, vecInner_mulVec_left, hM_herm.eq]; rfl
      have him := congrArg Complex.im hconj; simp only [Complex.star_def, Complex.conj_im] at him; linarith
    rw [RCLike.nonneg_iff]
    refine ⟨?_, by simpa [RCLike.im_to_complex] using hreal_qf⟩
    rw [RCLike.re_to_complex]
    by_cases hz : vecNormSq z = 0
    · rw [vecNormSq_eq_zero_iff.mp hz]; simp
    · have hz_pos : 0 < vecNormSq z := lt_of_le_of_ne (vecNormSq_nonneg z) (Ne.symm hz)
      let u : Fin dA → ℂ := fun i => ((1 / Real.sqrt (vecNormSq z) : ℝ) : ℂ) * z i
      have hu : vecNormSq u = 1 := by
        have hterm : ∀ i, ‖u i‖ ^ 2 = (vecNormSq z)⁻¹ * ‖z i‖ ^ 2 := fun i => by
          simp only [u, norm_mul, mul_pow, Complex.norm_real, one_div]
          rw [Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hz_pos.le]
        have hsum : vecNormSq u = (vecNormSq z)⁻¹ * vecNormSq z := by
          change ∑ i, ‖u i‖ ^ 2 = (vecNormSq z)⁻¹ * ∑ i, ‖z i‖ ^ 2; simp_rw [hterm, ← Finset.mul_sum]
        rw [hsum, inv_mul_cancel₀ hz_pos.ne']
      have hge_u := hfo (pureState u hu)
      have htr_u : ((pureState u hu).mat * H).trace = vecInner u (H.mulVec u) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState, vecOuter, Matrix.of_apply,
          vecInner, Matrix.mulVec, dotProduct, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hre_half : (vecInner u (((1 / 2 : ℂ) • (H + Hᴴ)).mulVec u)).re = (vecInner u (H.mulVec u)).re := by
        have h2 : vecInner u (Hᴴ.mulVec u) = star (vecInner u (H.mulVec u)) := by
          rw [← vecInner_conj_symm, vecInner_mulVec_left, Matrix.conjTranspose_conjTranspose]
        rw [Matrix.smul_mulVec, Matrix.add_mulVec, vecInner_smul_right, vecInner_add_right, h2]
        simp only [one_div, Complex.mul_re, Complex.inv_re, Complex.re_ofNat, Complex.im_ofNat,
          Complex.normSq_ofNat, Complex.add_re, Complex.star_def, Complex.conj_re, Complex.inv_im]
        ring
      have hqf_u : (star z ⬝ᵥ ((1 / 2 : ℂ) • (H + Hᴴ) - (unitaryQ1 N₀ : ℂ) • 1).mulVec z).re =
          vecNormSq z * ((vecInner u (H.mulVec u)).re - unitaryQ1 N₀) := by
        have hz_eq : z = (Real.sqrt (vecNormSq z) : ℂ) • u := by
          ext i; simp only [Pi.smul_apply, smul_eq_mul, u, ← mul_assoc, ← Complex.ofReal_mul,
            mul_one_div_cancel (Real.sqrt_ne_zero'.mpr hz_pos), Complex.ofReal_one, one_mul]
        have hsub_in : ∀ a b : Fin dA → ℂ, vecInner u (a - b) = vecInner u a - vecInner u b := fun a b => by
          simp [vecInner, mul_sub, Finset.sum_sub_distrib]
        change (vecInner z (((1 / 2 : ℂ) • (H + Hᴴ) - (unitaryQ1 N₀ : ℂ) • 1).mulVec z)).re = _
        conv_lhs => rw [hz_eq]
        rw [Matrix.mulVec_smul, vecInner_smul_left, vecInner_smul_right,
          Matrix.sub_mulVec, hsub_in, Matrix.smul_mulVec ((unitaryQ1 N₀ : ℂ)),
          Matrix.one_mulVec, vecInner_smul_right, vecInner_self, hu, Complex.ofReal_one, mul_one]
        have hsq : star (Real.sqrt (vecNormSq z) : ℂ) * (Real.sqrt (vecNormSq z) : ℂ) = (vecNormSq z : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hz_pos.le]
        rw [← mul_assoc, hsq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.sub_re, hre_half, Complex.ofReal_re]
      rw [hqf_u, ← htr_u]; exact mul_nonneg hz_pos.le (by linarith)
  -- Equivalence `H = q_1 • 1 ↔ q_1 = q_A`
  have hH_iff : H = (unitaryQ1 N₀ : ℂ) • 1 ↔ unitaryQ1 N₀ = unitaryQA N₀ := by
    constructor
    · intro hH
      apply le_antisymm _ hqA_le_q1
      rw [hqA_eq]
      refine le_csInf ⟨vecNormSq h, ρstar.mat, ρstar.trace_one, rfl⟩ ?_
      rintro _ ⟨Y, hY, rfl⟩
      have hinner : vecInner h (unitaryKrausTrace N₀ Y) = (unitaryQ1 N₀ : ℂ) := by
        rw [← htr_H Y, hH, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hY, smul_eq_mul, mul_one]
      have hcs := vecInner_cauchy_schwarz h (unitaryKrausTrace N₀ Y)
      rw [hinner, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ unitaryQ1 N₀ by exact sq_nonneg _), hρstar_val] at hcs
      by_cases h0 : unitaryQ1 N₀ = 0
      · rw [h0]; exact vecNormSq_nonneg _
      · have hpos : 0 < unitaryQ1 N₀ := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)
        nlinarith
    · intro heq
      -- For every traceless `Z`, `t ↦ vecNormSq (h(ρstar + t Z))` has minimum at `t = 0`, so `(Z * H).trace = 0`
      have htr0 : ∀ Z : Matrix (Fin dA) (Fin dA) ℂ, Z.trace = 0 → (Z * H).trace = 0 := by
        intro Z hZ
        have hlin_re : ∀ W : Matrix (Fin dA) (Fin dA) ℂ, W.trace = 0 → (W * H).trace.re = 0 := by
          intro W hW
          let a := (W * H).trace.re
          let b := vecNormSq (unitaryKrausTrace N₀ W)
          have hquad : ∀ t : ℝ, 0 ≤ 2 * t * a + t ^ 2 * b := fun t => by
            let Y := ρstar.mat + (t : ℂ) • W
            have hY_tr : Y.trace = 1 := by simp [Y, ρstar.trace_one, hW]
            have hmin : unitaryQ1 N₀ ≤ vecNormSq (unitaryKrausTrace N₀ Y) := by
              rw [heq, hqA_eq]; exact csInf_le ⟨0, by rintro _ ⟨Y', _, rfl⟩; exact vecNormSq_nonneg _⟩ ⟨Y, hY_tr, rfl⟩
            have hvec : unitaryKrausTrace N₀ Y = h + (t : ℂ) • unitaryKrausTrace N₀ W := by
              ext i; simp only [unitaryKrausTrace, Y, h, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul]
            have hexp : vecNormSq (unitaryKrausTrace N₀ Y) = unitaryQ1 N₀ + 2 * t * a + t ^ 2 * b := by
              have h1 : (vecNormSq (unitaryKrausTrace N₀ Y) : ℂ) =
                  (vecNormSq h : ℂ) + (t : ℂ) * (vecInner h (unitaryKrausTrace N₀ W) + star (vecInner h (unitaryKrausTrace N₀ W))) +
                  ((t ^ 2 : ℝ) : ℂ) * (vecNormSq (unitaryKrausTrace N₀ W) : ℂ) := by
                rw [← vecInner_self, hvec, vecInner_add_left, vecInner_add_right, vecInner_add_right,
                  vecInner_smul_left, vecInner_smul_right, vecInner_smul_left, vecInner_smul_right,
                  vecInner_self, vecInner_self, ← vecInner_conj_symm h (unitaryKrausTrace N₀ W)]
                simp only [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]; ring
              have hre := congrArg Complex.re h1
              simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
                Complex.star_def, Complex.conj_re] at hre
              rw [hρstar_val, ← htr_H W] at hre; dsimp [a, b]; linarith
            linarith
          by_contra hne
          let t := -a / (b + 1)
          have hq := hquad t
          have hb_nn : 0 ≤ b := vecNormSq_nonneg _
          have hval : 2 * t * a + t ^ 2 * b = -(a ^ 2) * (b + 2) / (b + 1) ^ 2 := by
            dsimp [t]; field_simp [show b + 1 ≠ 0 by linarith]; ring
          rw [hval] at hq
          have hneg : -(a ^ 2) * (b + 2) / (b + 1) ^ 2 < 0 :=
            div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_ne_zero hne]) (by positivity)
          linarith
        have hre := hlin_re Z hZ
        have him := hlin_re (Complex.I • Z) (by rw [Matrix.trace_smul, hZ, smul_zero])
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.I_re, Complex.I_im] at him
        apply Complex.ext
        · exact hre
        · simp only [Complex.zero_im]; linarith
      -- `∀ Z, Tr Z = 0 → Tr(Z H) = 0` forces `H = lam • 1`; taking `Tr(ρstar •)` gives `lam = q_1`
      let A := H - (unitaryQ1 N₀ : ℂ) • 1
      have hA_tr0 : ∀ Z : Matrix (Fin dA) (Fin dA) ℂ, Z.trace = 0 → (Z * A).trace = 0 := fun Z hZ => by
        simp [A, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, htr0 Z hZ, hZ]
      have hA_ρ : (ρstar.mat * A).trace = 0 := by
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
          ρstar.trace_one, smul_eq_mul, mul_one, htr_H, vecInner_self, hρstar_val, sub_self]
      have hA_all : ∀ Y : Matrix (Fin dA) (Fin dA) ℂ, (Y * A).trace = 0 := fun Y => by
        have hdecomp : Y = (Y - Y.trace • ρstar.mat) + Y.trace • ρstar.mat := by ext i j; simp
        have htr_sub : (Y - Y.trace • ρstar.mat).trace = 0 := by
          rw [Matrix.trace_sub, Matrix.trace_smul, ρstar.trace_one, smul_eq_mul, mul_one, sub_self]
        rw [hdecomp, add_mul, Matrix.trace_add, hA_tr0 _ htr_sub, Matrix.smul_mul, Matrix.trace_smul,
          hA_ρ, smul_zero, add_zero]
      have hA0 : A = 0 := by
        have hAA : (Aᴴ * A).trace = 0 := hA_all Aᴴ
        ext i j
        have hsum : (Aᴴ * A).trace.re = ∑ a : Fin dA, ∑ b : Fin dA, ‖A b a‖ ^ 2 := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        have h0 : ∑ a : Fin dA, ∑ b : Fin dA, ‖A b a‖ ^ 2 = 0 := by rw [← hsum, hAA, Complex.zero_re]
        have hle1 := Finset.single_le_sum (f := fun a : Fin dA => ∑ b : Fin dA, ‖A b a‖ ^ 2)
          (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _) (Finset.mem_univ j)
        have hle2 := Finset.single_le_sum (f := fun b : Fin dA => ‖A b j‖ ^ 2)
          (fun b _ => sq_nonneg _) (Finset.mem_univ i)
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg (A i j)])
      exact sub_eq_zero.mp hA0
  exact ⟨hq1_eq, hqA_eq, ⟨sq_nonneg _, hqA_le_q1, hq1_le_1⟩, ⟨ρstar, hρstar_val, huniq, hReH_ge, hH_iff⟩⟩

/-! ## Section 2: Stinespring Purification, Kraus Polynomials, and Theorem 3(a) -/

/-- Stinespring isometry of a quantum channel `Φ : d₁ → d₂`, stacking its Kraus operators vertically
    into a `(Φ.numKraus * d₂) × d₁` isometry. -/
def stinespringIsometry {d₁ d₂ : ℕ} (Φ : QuantumChannel d₁ d₂) :
    Matrix (Fin (Φ.numKraus * d₂)) (Fin d₁) ℂ :=
  Matrix.of fun x a =>
    let p := finProdFinEquiv.symm x
    Φ.kraus p.1 p.2 a

lemma stinespringIsometry_iso {d₁ d₂ : ℕ} (Φ : QuantumChannel d₁ d₂) :
    (stinespringIsometry Φ)ᴴ * stinespringIsometry Φ = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, stinespringIsometry, Matrix.of_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  have h := congrFun (congrFun Φ.tracePreserving a) b
  simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using h

lemma stinespringIsometry_partialTraceA {d₁ d₂ : ℕ} (Φ : QuantumChannel d₁ d₂)
    (M : Matrix (Fin d₁) (Fin d₁) ℂ) :
    partialTraceA (stinespringIsometry Φ * M * (stinespringIsometry Φ)ᴴ) = Φ.applyMat M := by
  ext i j
  simp only [partialTraceA, QuantumChannel.applyMat, Matrix.of_apply, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, stinespringIsometry]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [finProdFinEquiv_eq_mk k i, finProdFinEquiv_eq_mk k j]
  simp only [Equiv.symm_apply_apply]

/-- A purified `n`-use adaptive circuit on `dA`: initial unit vector `u₀`, followed by `n` steps
    each applying an isometry `V_k : dPrev → dR_k * dA` and then `I_{dR_k} ⊗ M`. -/
inductive PurifiedAdaptive (dA : ℕ) : ℕ → ℕ → Type
  | base (dOut : ℕ) (hdOut : 0 < dOut) (u : Fin dOut → ℂ) (hu : vecNormSq u = 1) :
      PurifiedAdaptive dA 0 dOut
  | step {n dPrev : ℕ} (prev : PurifiedAdaptive dA n dPrev) (dR : ℕ) (hdR : 0 < dR)
      (V : Matrix (Fin (dR * dA)) (Fin dPrev) ℂ) (hV : Vᴴ * V = 1) :
      PurifiedAdaptive dA (n + 1) (dR * dA)

/-- Output vector of a `PurifiedAdaptive` circuit when each of the `n` queries is replaced by
    a linear operator `M : Matrix (Fin dA) (Fin dA) ℂ`. -/
def PurifiedAdaptive.evalOp {dA : ℕ} :
    ∀ {n dOut : ℕ}, PurifiedAdaptive dA n dOut → Matrix (Fin dA) (Fin dA) ℂ → (Fin dOut → ℂ)
  | _, _, .base _ _ u _, _ => u
  | _, _, .step prev dR _ V _, M =>
    (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) M).mulVec (V.mulVec (prev.evalOp M))

/-- Output vector along a specific Kraus string `ω : Fin n → Fin r` for a family `K : Fin r → M_{dA}(ℂ)`. -/
def PurifiedAdaptive.evalString {dA r : ℕ} (K : Fin r → Matrix (Fin dA) (Fin dA) ℂ) :
    ∀ {n dOut : ℕ}, PurifiedAdaptive dA n dOut → (Fin n → Fin r) → (Fin dOut → ℂ)
  | _, _, .base _ _ u _, _ => u
  | _, _, .step prev dR _ V _, ω =>
    (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (K (ω (Fin.last _)))).mulVec
      (V.mulVec (prev.evalString K (fun i => ω i.castSucc)))

/-- Convert a `PurifiedAdaptive` circuit into an `AdaptiveStrategy dA dA n dOut`. -/
def PurifiedAdaptive.toStrategy {dA : ℕ} :
    ∀ {n dOut : ℕ}, PurifiedAdaptive dA n dOut → AdaptiveStrategy dA dA n dOut
  | _, _, .base dOut hdOut u hu => AdaptiveStrategy.base dOut hdOut (pureState u hu)
  | _, _, .step prev dR hdR V hV =>
    AdaptiveStrategy.step prev.toStrategy dR hdR
      { numKraus := 1, kraus := fun _ => V, tracePreserving := by rw [Fin.sum_univ_one]; exact hV }

lemma PurifiedAdaptive.evalOp_one_normSq {dA : ℕ} :
    ∀ {n dOut : ℕ} (P : PurifiedAdaptive dA n dOut), vecNormSq (P.evalOp 1) = 1
  | _, _, .base _ _ _ hu => hu
  | _, _, .step prev dR _ V hV => by
    have ih := prev.evalOp_one_normSq
    simp only [PurifiedAdaptive.evalOp, kronMat_one, Matrix.one_mulVec]
    have h1 : (vecNormSq (V.mulVec (prev.evalOp 1)) : ℂ) = (vecNormSq (prev.evalOp 1) : ℂ) := by
      rw [← vecInner_self, ← vecInner_self, vecInner_mulVec_left, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
    exact (by exact_mod_cast h1 : vecNormSq (V.mulVec (prev.evalOp 1)) = vecNormSq (prev.evalOp 1)).trans ih

lemma PurifiedAdaptive.evalOp_normSq_le {dA : ℕ} :
    ∀ {n dOut : ℕ} (P : PurifiedAdaptive dA n dOut) (M : Matrix (Fin dA) (Fin dA) ℂ),
      vecNormSq (P.evalOp M) ≤ (opNorm M) ^ (2 * n)
  | _, _, .base _ _ _ hu, _ => by simp [PurifiedAdaptive.evalOp, hu]
  | n + 1, _, .step prev dR _ V hV, M => by
    have ih := prev.evalOp_normSq_le M
    simp only [PurifiedAdaptive.evalOp]
    have hV_norm : vecNormSq (V.mulVec (prev.evalOp M)) = vecNormSq (prev.evalOp M) := by
      have h1 : (vecNormSq (V.mulVec (prev.evalOp M)) : ℂ) = (vecNormSq (prev.evalOp M) : ℂ) := by
        rw [← vecInner_self, ← vecInner_self, vecInner_mulVec_left, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
      exact_mod_cast h1
    have hop_kron : opNorm (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) M) ≤ opNorm M := by
      rw [opNorm_le_iff (opNorm_nonneg M)]
      intro z
      unfold vecNormSq
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      have hrow : ∀ r : Fin dR,
          ∑ a : Fin dA, ‖((kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) M).mulVec z) (finProdFinEquiv (r, a))‖ ^ 2 ≤
          opNorm M ^ 2 * ∑ a : Fin dA, ‖z (finProdFinEquiv (r, a))‖ ^ 2 := fun r => by
        let zr : Fin dA → ℂ := fun a => z (finProdFinEquiv (r, a))
        have hmv : ∀ a : Fin dA,
            ((kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) M).mulVec z) (finProdFinEquiv (r, a)) = (M.mulVec zr) a := fun a => by
          simp only [Matrix.mulVec, dotProduct]
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single r]
          · refine Finset.sum_congr rfl fun b _ => by rw [kronMat_finProdFinEquiv, Matrix.one_apply_eq, one_mul]
          · intro r' _ hr'; apply Finset.sum_eq_zero; intro b _
            rw [kronMat_finProdFinEquiv, Matrix.one_apply_ne (Ne.symm hr'), zero_mul, zero_mul]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        simp_rw [hmv]
        exact vecNormSq_mulVec_le_opNorm M zr
      calc ∑ r : Fin dR, ∑ a : Fin dA, ‖((kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) M).mulVec z) (finProdFinEquiv (r, a))‖ ^ 2
          ≤ ∑ r : Fin dR, opNorm M ^ 2 * ∑ a : Fin dA, ‖z (finProdFinEquiv (r, a))‖ ^ 2 := Finset.sum_le_sum fun r _ => hrow r
        _ = opNorm M ^ 2 * ∑ idx : Fin (dR * dA), ‖z idx‖ ^ 2 := by
            rw [← Finset.mul_sum]; congr 1
            rw [← Fintype.sum_prod_type']; exact Equiv.sum_comp finProdFinEquiv (fun idx => ‖z idx‖ ^ 2)
    calc vecNormSq ((kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) M).mulVec (V.mulVec (prev.evalOp M)))
        ≤ opNorm (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) M) ^ 2 * vecNormSq (V.mulVec (prev.evalOp M)) :=
          vecNormSq_mulVec_le_opNorm _ _
      _ ≤ opNorm M ^ 2 * opNorm M ^ (2 * n) := by
          rw [hV_norm]
          exact mul_le_mul (pow_le_pow_left₀ (opNorm_nonneg _) hop_kron 2) ih (vecNormSq_nonneg _) (sq_nonneg _)
      _ = opNorm M ^ (2 * (n + 1)) := by rw [← pow_add]; congr 1; ring

lemma PurifiedAdaptive.evalOp_unitaryK {dA : ℕ} (N₀ : QuantumChannel dA dA) (x : Fin N₀.numKraus → ℂ) :
    ∀ {n dOut : ℕ} (P : PurifiedAdaptive dA n dOut),
      P.evalOp (unitaryK N₀ x) = ∑ ω : Fin n → Fin N₀.numKraus, (∏ j : Fin n, x (ω j)) • P.evalString N₀.kraus ω
  | 0, _, .base _ _ u _ => by
    rw [Finset.sum_eq_single Fin.elim0]
    · simp [PurifiedAdaptive.evalOp, PurifiedAdaptive.evalString]
    · intro ω _ hω; exfalso; apply hω; ext i; exact Fin.elim0 i
    · intro h0; exact absurd (Finset.mem_univ _) h0
  | n + 1, _, .step prev dR _ V _ => by
    have ih := prev.evalOp_unitaryK N₀ x
    simp only [PurifiedAdaptive.evalOp, ih, Matrix.mulVec_sum, Matrix.mulVec_smul]
    -- Split `ω : Fin (n + 1) → Fin r` into `(ω_init, last)` via `Fin.snocEquiv`
    have hsplit : ∀ (f : (Fin (n + 1) → Fin N₀.numKraus) → (Fin (dR * dA) → ℂ)),
        ∑ ω : Fin (n + 1) → Fin N₀.numKraus, f ω =
        ∑ k : Fin N₀.numKraus, ∑ ω' : Fin n → Fin N₀.numKraus, f (Fin.snoc ω' k) := by
      intro f
      let e : (Fin N₀.numKraus × (Fin n → Fin N₀.numKraus)) ≃ (Fin (n + 1) → Fin N₀.numKraus) :=
        { toFun := fun p => Fin.snoc p.2 p.1
          invFun := fun ω => (ω (Fin.last n), fun i => ω i.castSucc)
          left_inv := fun p => by ext <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
          right_inv := fun ω => by
            ext i; refine Fin.lastCases ?_ ?_ i
            · simp [Fin.snoc_last]
            · intro j; simp [Fin.snoc_castSucc] }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]; rfl
    rw [hsplit]
    have hK_sum : kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (unitaryK N₀ x) =
        ∑ k : Fin N₀.numKraus, x k • kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (N₀.kraus k) := by
      unfold unitaryK; rw [kronMat_sum_right]
      refine Finset.sum_congr rfl fun k _ => ?_
      ext a b; simp [kronMat]; ring
    rw [hK_sum]
    have hstep_sum : ∀ ω' : Fin n → Fin N₀.numKraus,
        (∑ k : Fin N₀.numKraus, x k • kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (N₀.kraus k)).mulVec (V.mulVec (prev.evalString N₀.kraus ω')) =
        ∑ k : Fin N₀.numKraus, x k • (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (N₀.kraus k)).mulVec (V.mulVec (prev.evalString N₀.kraus ω')) := fun ω' => by
      rw [Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun k _ => Matrix.smul_mulVec _ _ _
    simp_rw [hstep_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ω' _ => ?_
    rw [smul_smul, Fin.prod_univ_castSucc]
    simp only [PurifiedAdaptive.evalString, Fin.snoc_last, Fin.snoc_castSucc, mul_comm]

lemma PurifiedAdaptive.toStrategy_output_id {dA : ℕ} :
    ∀ {n dOut : ℕ} (P : PurifiedAdaptive dA n dOut),
      (P.toStrategy.output (idChannel dA)).mat = vecOuter (P.evalOp 1) (P.evalOp 1)
  | _, _, .base _ _ _ _ => rfl
  | _, _, .step prev dR _ V _ => by
    have ih := prev.toStrategy_output_id
    change (applyDensity (idTensorChannel dR (idChannel dA))
      (applyDensity { numKraus := 1, kraus := fun _ => V, tracePreserving := _ }
        (prev.toStrategy.output (idChannel dA)))).mat =
      vecOuter ((kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (1 : Matrix (Fin dA) (Fin dA) ℂ)).mulVec (V.mulVec (prev.evalOp 1)))
        ((kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (1 : Matrix (Fin dA) (Fin dA) ℂ)).mulVec (V.mulVec (prev.evalOp 1)))
    rw [kronMat_one, Matrix.one_mulVec]
    simp only [applyDensity, QuantumChannel.applyMat, idTensorChannel, idChannel]
    erw [Fin.sum_univ_one, Fin.sum_univ_one]
    rw [kronMat_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    erw [ih]
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vecOuter, Matrix.of_apply,
      Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma PurifiedAdaptive.toStrategy_output_channel {dA : ℕ} (N₀ : QuantumChannel dA dA) :
    ∀ {n dOut : ℕ} (P : PurifiedAdaptive dA n dOut),
      (P.toStrategy.output N₀).mat = ∑ ω : Fin n → Fin N₀.numKraus, vecOuter (P.evalString N₀.kraus ω) (P.evalString N₀.kraus ω)
  | 0, _, .base _ _ u _ => by
    rw [Finset.sum_eq_single Fin.elim0]
    · rfl
    · intro ω _ hω; exfalso; apply hω; ext i; exact Fin.elim0 i
    · intro h0; exact absurd (Finset.mem_univ _) h0
  | n + 1, _, .step prev dR _ V _ => by
    have ih := prev.toStrategy_output_channel N₀
    have hsplit : ∀ (f : (Fin (n + 1) → Fin N₀.numKraus) → Matrix (Fin (dR * dA)) (Fin (dR * dA)) ℂ),
        ∑ ω : Fin (n + 1) → Fin N₀.numKraus, f ω =
        ∑ k : Fin N₀.numKraus, ∑ ω' : Fin n → Fin N₀.numKraus, f (Fin.snoc ω' k) := by
      intro f
      let e : (Fin N₀.numKraus × (Fin n → Fin N₀.numKraus)) ≃ (Fin (n + 1) → Fin N₀.numKraus) :=
        { toFun := fun p => Fin.snoc p.2 p.1
          invFun := fun ω => (ω (Fin.last n), fun i => ω i.castSucc)
          left_inv := fun p => by ext <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
          right_inv := fun ω => by
            ext i; refine Fin.lastCases ?_ ?_ i
            · simp [Fin.snoc_last]
            · intro j; simp [Fin.snoc_castSucc] }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]; rfl
    rw [hsplit]
    simp only [PurifiedAdaptive.toStrategy, AdaptiveStrategy.output, applyDensity, QuantumChannel.applyMat,
      idTensorChannel, ih, Fin.sum_univ_one]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    simp only [PurifiedAdaptive.evalString, Fin.snoc_last, Fin.snoc_castSucc]
    ext i j
    have hmul : ∀ {m₁ m₂ : ℕ} (A : Matrix (Fin m₁) (Fin m₂) ℂ) (w : Fin m₂ → ℂ),
        A * vecOuter w w * Aᴴ = vecOuter (A.mulVec w) (A.mulVec w) := fun A w => by
      ext a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vecOuter, Matrix.of_apply,
        Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [hmul V, hmul (kronMat 1 (N₀.kraus k))]

/-- Every `AdaptiveStrategy dA dA n dOut` can be purified into a `PurifiedAdaptive dA n dOut'`
    whose partial trace over `dE` (after reindexing `e : Fin (dE * dOut) ≃ Fin dOut'`)
    reproduces `S.output N` for every channel `N : dA → dA`. -/
lemma exists_purifiedAdaptive {dA : ℕ} :
    ∀ {n dOut : ℕ} (S : AdaptiveStrategy dA dA n dOut),
      ∃ (dE dOut' : ℕ) (P : PurifiedAdaptive dA n dOut') (e : Fin (dE * dOut) ≃ Fin dOut'),
        ∀ N : QuantumChannel dA dA,
          partialTraceA (Matrix.submatrix (P.toStrategy.output N).mat e e) = (S.output N).mat := by
  intro n dOut S
  induction S with
  | base dR hdR init =>
    let S_rt := CFC.sqrt init.mat
    have hS_sq : S_rt * S_rtᴴ = init.mat := by
      rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq,
        CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr init.posSemidef)]
    let u : Fin (dR * dR) → ℂ := fun idx => let p := finProdFinEquiv.symm idx; S_rt p.2 p.1
    have hpt : partialTraceA (vecOuter u u) = init.mat := by
      ext a b; rw [← hS_sq]
      simp only [partialTraceA, vecOuter, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun r _ => by
        rw [finProdFinEquiv_eq_mk, finProdFinEquiv_eq_mk]; simp only [u, Equiv.symm_apply_apply]
    have hu : vecNormSq u = 1 := by
      have htr : (partialTraceA (vecOuter u u)).trace = (vecNormSq u : ℂ) := by rw [partialTraceA_vecOuter_trace, vecInner_self]
      rw [hpt, init.trace_one] at htr; exact_mod_cast htr.symm
    exact ⟨dR, dR * dR, PurifiedAdaptive.base (dR * dR) (Nat.mul_pos hdR hdR) u hu, Equiv.refl _,
      fun _ => by change partialTraceA ((vecOuter u u).submatrix id id) = init.mat; exact hpt⟩
  | step prev dR hdR prep ih =>
    rename_i n dPrev
    obtain ⟨dE, dPrev', Pprev, ePrev, hprev⟩ := ih
    have hprep_k_pos : 0 < prep.numKraus := by
      by_contra h0; push Not at h0
      have hk0 : prep.numKraus = 0 := Nat.le_zero.mp h0
      have hdPrev : 0 < dPrev := by
        by_contra h1; push Not at h1
        have hp0 : dPrev = 0 := Nat.le_zero.mp h1
        have htr := (prev.output (idChannel dA)).trace_one
        rw [Matrix.trace] at htr
        have : ∑ i : Fin dPrev, (prev.output (idChannel dA)).mat.diag i = 0 := by
          apply Finset.sum_eq_zero; intro i; exact absurd (lt_of_lt_of_eq i.2 hp0) (Nat.not_lt_zero _)
        rw [this] at htr; exact zero_ne_one htr
      have htp := congrFun (congrFun prep.tracePreserving ⟨0, hdPrev⟩) ⟨0, hdPrev⟩
      simp only [Matrix.sum_apply, Matrix.one_apply_eq] at htp
      have : ∑ k : Fin prep.numKraus, ((prep.kraus k)ᴴ * prep.kraus k) ⟨0, hdPrev⟩ ⟨0, hdPrev⟩ = 0 := by
        apply Finset.sum_eq_zero; intro k; exact absurd (lt_of_lt_of_eq k.2 hk0) (Nat.not_lt_zero _)
      rw [this] at htp; exact zero_ne_one htp
    have hdE_pos : 0 < dE := by
      by_contra h0; push Not at h0
      have hde0 : dE = 0 := Nat.le_zero.mp h0
      have htr := (Pprev.toStrategy.output (idChannel dA)).trace_one
      rw [Matrix.trace] at htr
      have : ∑ i : Fin dPrev', (Pprev.toStrategy.output (idChannel dA)).mat.diag i = 0 := by
        apply Finset.sum_eq_zero; intro i
        have hi : (ePrev.symm i).1 < 0 := by
          have := (ePrev.symm i).2
          have h0' : dE * dPrev = 0 := by rw [hde0, zero_mul]
          omega
        exact absurd hi (Nat.not_lt_zero _)
      rw [this] at htr; exact zero_ne_one htr
    let ePerm : Fin ((dE * prep.numKraus * dR) * dA) ≃ Fin (dE * (prep.numKraus * (dR * dA))) :=
      (finProdFinEquiv.symm.trans
        ((finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans
          (((finProdFinEquiv.symm.prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _)).trans
            (((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr finProdFinEquiv)).trans
              (((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr finProdFinEquiv))))))).trans finProdFinEquiv
    let Uperm : Matrix (Fin ((dE * prep.numKraus * dR) * dA)) (Fin (dE * (prep.numKraus * (dR * dA)))) ℂ :=
      Matrix.of fun i j => if ePerm i = j then 1 else 0
    let Uprev : Matrix (Fin (dE * dPrev)) (Fin dPrev') ℂ :=
      Matrix.of fun i j => if ePrev i = j then 1 else 0
    let V : Matrix (Fin ((dE * prep.numKraus * dR) * dA)) (Fin dPrev') ℂ :=
      Uperm * kronMat (1 : Matrix (Fin dE) (Fin dE) ℂ) (stinespringIsometry prep) * Uprev
    have hUperm : Upermᴴ * Uperm = 1 := by
      ext i j; simp only [Uperm, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (ePerm.symm i)]
      · by_cases h : i = j <;> simp [h, Ne.symm]
      · intro k _ hk; have : ePerm k ≠ i := fun h => hk (by rw [← h, Equiv.symm_apply_apply]); simp [this]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hUprev : Uprevᴴ * Uprev = 1 := by
      ext i j; simp only [Uprev, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (ePrev.symm i)]
      · by_cases h : i = j <;> simp [h, Ne.symm]
      · intro k _ hk; have : ePrev k ≠ i := fun h => hk (by rw [← h, Equiv.symm_apply_apply]); simp [this]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hV : Vᴴ * V = 1 := by
      dsimp [V]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      calc Uprevᴴ * ((kronMat (1 : Matrix (Fin dE) (Fin dE) ℂ) (stinespringIsometry prep))ᴴ * Upermᴴ) *
            (Uperm * kronMat (1 : Matrix (Fin dE) (Fin dE) ℂ) (stinespringIsometry prep) * Uprev)
          = Uprevᴴ * (((kronMat (1 : Matrix (Fin dE) (Fin dE) ℂ) (stinespringIsometry prep))ᴴ *
              (Upermᴴ * Uperm * kronMat (1 : Matrix (Fin dE) (Fin dE) ℂ) (stinespringIsometry prep))) * Uprev) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [hUperm, Matrix.one_mul, kronMat_conjTranspose, Matrix.conjTranspose_one,
              kronMat_mul, Matrix.one_mul, stinespringIsometry_iso, kronMat_one, Matrix.one_mul, hUprev]
    let eOut : Fin ((dE * prep.numKraus) * (dR * dA)) ≃ Fin ((dE * prep.numKraus * dR) * dA) :=
      (finProdFinEquiv.symm.trans
        (((Equiv.refl _).prodCongr finProdFinEquiv.symm).trans
          ((Equiv.prodAssoc _ _ _).symm.trans
            (finProdFinEquiv.prodCongr (Equiv.refl _))))).trans finProdFinEquiv
    have heOut_apply : ∀ (e : Fin dE) (k : Fin prep.numKraus) (r : Fin dR) (a : Fin dA),
        eOut (finProdFinEquiv (finProdFinEquiv (e, k), finProdFinEquiv (r, a))) =
          finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (e, k), r), a) := by
      intro e k r a; simp [eOut]
    have hePerm_apply : ∀ (e : Fin dE) (k : Fin prep.numKraus) (r : Fin dR) (a : Fin dA),
        ePerm (finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (e, k), r), a)) =
          finProdFinEquiv (e, finProdFinEquiv (k, finProdFinEquiv (r, a))) := by
      intro e k r a; simp [ePerm]
    refine ⟨dE * prep.numKraus, (dE * prep.numKraus * dR) * dA,
      PurifiedAdaptive.step Pprev (dE * prep.numKraus * dR) (Nat.mul_pos (Nat.mul_pos hdE_pos hprep_k_pos) hdR) V hV,
      eOut, fun N => ?_⟩
    -- Compute `partialTraceA` entrywise
    have hV_mul : ∀ (M : Matrix (Fin dPrev') (Fin dPrev') ℂ)
        (e₁ e₂ : Fin dE) (k₁ k₂ : Fin prep.numKraus) (r₁ r₂ : Fin dR) (a₁ a₂ : Fin dA),
        (V * M * Vᴴ)
          (finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (e₁, k₁), r₁), a₁))
          (finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (e₂, k₂), r₂), a₂)) =
        ∑ p₁ : Fin dPrev, ∑ p₂ : Fin dPrev,
          prep.kraus k₁ (finProdFinEquiv (r₁, a₁)) p₁ *
          M (ePrev (finProdFinEquiv (e₁, p₁))) (ePrev (finProdFinEquiv (e₂, p₂))) *
          star (prep.kraus k₂ (finProdFinEquiv (r₂, a₂)) p₂) := by
      intro M e₁ e₂ k₁ k₂ r₁ r₂ a₁ a₂
      let i₁ := finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (e₁, k₁), r₁), a₁)
      let i₂ := finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (e₂, k₂), r₂), a₂)
      have hVrow : ∀ (e : Fin dE) (k : Fin prep.numKraus) (r : Fin dR) (a : Fin dA) (j : Fin dPrev'),
          V (finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (e, k), r), a)) j =
            if (finProdFinEquiv.symm (ePrev.symm j)).1 = e then
              prep.kraus k (finProdFinEquiv (r, a)) (finProdFinEquiv.symm (ePrev.symm j)).2
            else 0 := by
        intro e k r a j
        dsimp only [V]
        rw [Matrix.mul_apply]
        rw [Finset.sum_eq_single (ePrev.symm j)]
        · simp only [Uprev, Matrix.of_apply, Equiv.apply_symm_apply, ↓reduceIte, mul_one]
          rw [Matrix.mul_apply, Finset.sum_eq_single (ePerm (finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (e, k), r), a)))]
          · simp only [Uperm, Matrix.of_apply, ↓reduceIte, one_mul, hePerm_apply]
            have hkron := kronMat_finProdFinEquiv (1 : Matrix (Fin dE) (Fin dE) ℂ) (stinespringIsometry prep)
              e (finProdFinEquiv (k, finProdFinEquiv (r, a)))
              (finProdFinEquiv.symm (ePrev.symm j)).1 (finProdFinEquiv.symm (ePrev.symm j)).2
            have hsym : finProdFinEquiv ((finProdFinEquiv.symm (ePrev.symm j)).1, (finProdFinEquiv.symm (ePrev.symm j)).2) = ePrev.symm j :=
              finProdFinEquiv.apply_symm_apply _
            rw [hsym] at hkron
            rw [hkron, Matrix.one_apply]
            by_cases h : (finProdFinEquiv.symm (ePrev.symm j)).1 = e
            · rw [h, if_pos rfl, if_pos rfl, one_mul]
              simp only [stinespringIsometry, Matrix.of_apply, Equiv.symm_apply_apply]
            · rw [if_neg (Ne.symm h), if_neg h, zero_mul]
          · intro x _ hx; simp [Uperm, Ne.symm hx]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro x _ hx
          have : ePrev x ≠ j := fun h => hx (by rw [← h, Equiv.symm_apply_apply])
          simp [Uprev, this]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [← Equiv.sum_comp ePrev, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      have hinner : ∀ x : Fin dE, ∀ p₂ : Fin dPrev,
          (∑ y : Fin dPrev', V i₁ y * M y (ePrev (finProdFinEquiv (x, p₂)))) *
            star (V i₂ (ePrev (finProdFinEquiv (x, p₂)))) =
          if x = e₂ then
            (∑ p₁ : Fin dPrev, prep.kraus k₁ (finProdFinEquiv (r₁, a₁)) p₁ *
              M (ePrev (finProdFinEquiv (e₁, p₁))) (ePrev (finProdFinEquiv (e₂, p₂)))) *
              star (prep.kraus k₂ (finProdFinEquiv (r₂, a₂)) p₂)
          else 0 := by
        intro x p₂
        have h2 := hVrow e₂ k₂ r₂ a₂ (ePrev (finProdFinEquiv (x, p₂)))
        simp only [Equiv.symm_apply_apply] at h2
        by_cases hx : x = e₂
        · subst hx; simp only [↓reduceIte]; dsimp only [i₂] at *; rw [h2]; simp only [↓reduceIte]
          congr 1
          rw [← Equiv.sum_comp ePrev, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
            Finset.sum_eq_single e₁]
          · refine Finset.sum_congr rfl fun p₁ _ => ?_
            have h1 := hVrow e₁ k₁ r₁ a₁ (ePrev (finProdFinEquiv (e₁, p₁)))
            simp only [Equiv.symm_apply_apply, ↓reduceIte] at h1
            dsimp only [i₁]; rw [h1]
          · intro x₁ _ hx₁; apply Finset.sum_eq_zero; intro p₁ _
            have h1 := hVrow e₁ k₁ r₁ a₁ (ePrev (finProdFinEquiv (x₁, p₁)))
            simp only [Equiv.symm_apply_apply, hx₁, ↓reduceIte] at h1
            dsimp only [i₁]; rw [h1, zero_mul]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        · simp only [hx, ↓reduceIte]; dsimp only [i₂]; rw [h2]; simp only [hx, ↓reduceIte, star_zero, mul_zero]
      rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p₂ _ => hinner x p₂]
      rw [Finset.sum_eq_single e₂]
      · simp only [↓reduceIte, Finset.sum_mul]
        rw [Finset.sum_comm]
      · intro x _ hx; apply Finset.sum_eq_zero; intro p₂ _; simp [hx]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    -- Now verify the partial trace over `dE * prep.numKraus` entrywise!
    ext idx₁ idx₂
    obtain ⟨r₁, b₁, rfl⟩ : ∃ r₁ b₁, idx₁ = finProdFinEquiv (r₁, b₁) :=
      ⟨(finProdFinEquiv.symm idx₁).1, (finProdFinEquiv.symm idx₁).2, (finProdFinEquiv.apply_symm_apply idx₁).symm⟩
    obtain ⟨r₂, b₂, rfl⟩ : ∃ r₂ b₂, idx₂ = finProdFinEquiv (r₂, b₂) :=
      ⟨(finProdFinEquiv.symm idx₂).1, (finProdFinEquiv.symm idx₂).2, (finProdFinEquiv.apply_symm_apply idx₂).symm⟩
    change ∑ ek : Fin (dE * prep.numKraus),
        (∑ m : Fin N.numKraus,
          kronMat (1 : Matrix (Fin (dE * prep.numKraus * dR)) (Fin (dE * prep.numKraus * dR)) ℂ) (N.kraus m) *
          (∑ j : Fin 1, V * (Pprev.toStrategy.output N).mat * Vᴴ) *
          (kronMat (1 : Matrix (Fin (dE * prep.numKraus * dR)) (Fin (dE * prep.numKraus * dR)) ℂ) (N.kraus m))ᴴ)
          (eOut ⟨ek.1 * (dR * dA) + (finProdFinEquiv (r₁, b₁)).1, _⟩)
          (eOut ⟨ek.1 * (dR * dA) + (finProdFinEquiv (r₂, b₂)).1, _⟩) =
      (∑ m : Fin N.numKraus,
        kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (N.kraus m) *
          (∑ k : Fin prep.numKraus, prep.kraus k * (prev.output N).mat * (prep.kraus k)ᴴ) *
          (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (N.kraus m))ᴴ)
          (finProdFinEquiv (r₁, b₁)) (finProdFinEquiv (r₂, b₂))
    simp only [Matrix.sum_apply]
    simp_rw [finProdFinEquiv_eq_mk]
    -- Collapse `idTensorChannel` on both LHS and RHS
    have hcollapse : ∀ {d₁ d₂ d₃ : ℕ} (K : Matrix (Fin d₃) (Fin d₂) ℂ)
        (M : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ) (p₁ p₂ : Fin d₁) (q₁ q₂ : Fin d₃),
        (kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) K * M * (kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) K)ᴴ)
          (finProdFinEquiv (p₁, q₁)) (finProdFinEquiv (p₂, q₂)) =
        ∑ a₂ : Fin d₂, ∑ a₁ : Fin d₂,
          K q₁ a₁ * M (finProdFinEquiv (p₁, a₁)) (finProdFinEquiv (p₂, a₂)) * star (K q₂ a₂) := by
      intro d₁ d₂ d₃ K M p₁ p₂ q₁ q₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single p₂]
      · refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [kronMat_finProdFinEquiv, Matrix.one_apply_eq, one_mul, ← Equiv.sum_comp finProdFinEquiv,
          Fintype.sum_prod_type, Finset.sum_eq_single p₁]
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a₁ _ => by rw [kronMat_finProdFinEquiv, Matrix.one_apply_eq, one_mul]
        · intro x _ hx; apply Finset.sum_eq_zero; intro a₁ _
          rw [kronMat_finProdFinEquiv, Matrix.one_apply_ne (Ne.symm hx), zero_mul, zero_mul]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro x _ hx; apply Finset.sum_eq_zero; intro a₂ _
        rw [kronMat_finProdFinEquiv, Matrix.one_apply_ne (Ne.symm hx), zero_mul, star_zero, mul_zero]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp_rw [heOut_apply, hcollapse]
    -- On LHS, simplify the inner sum over `Fin 1` (from `isometryChannel V`)
    have hV_simp : ∀ (e : Fin dE) (k : Fin prep.numKraus) (a₁ a₂ : Fin dA),
        (∑ j : Fin 1, V * (Pprev.toStrategy.output N).mat * Vᴴ)
          (finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (e, k), r₁), a₁))
          (finProdFinEquiv (finProdFinEquiv (finProdFinEquiv (e, k), r₂), a₂)) =
        ∑ p₁ : Fin dPrev, ∑ p₂ : Fin dPrev,
          prep.kraus k (finProdFinEquiv (r₁, a₁)) p₁ *
          (Pprev.toStrategy.output N).mat (ePrev (finProdFinEquiv (e, p₁))) (ePrev (finProdFinEquiv (e, p₂))) *
          star (prep.kraus k (finProdFinEquiv (r₂, a₂)) p₂) := by
      intro e k a₁ a₂
      rw [Fin.sum_univ_one]
      exact hV_mul _ e e k k r₁ r₂ a₁ a₂
    simp_rw [hV_simp]
    -- On RHS, substitute `hprev N` into `prep.applyMat`
    have hrhs_inner : ∀ (a₁ a₂ : Fin dA),
        (∑ k : Fin prep.numKraus, prep.kraus k * (prev.output N).mat * (prep.kraus k)ᴴ)
          (finProdFinEquiv (r₁, a₁)) (finProdFinEquiv (r₂, a₂)) =
        ∑ k : Fin prep.numKraus, ∑ e : Fin dE, ∑ p₁ : Fin dPrev, ∑ p₂ : Fin dPrev,
          prep.kraus k (finProdFinEquiv (r₁, a₁)) p₁ *
          (Pprev.toStrategy.output N).mat (ePrev (finProdFinEquiv (e, p₁))) (ePrev (finProdFinEquiv (e, p₂))) *
          star (prep.kraus k (finProdFinEquiv (r₂, a₂)) p₂) := by
      intro a₁ a₂
      rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hprev N]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, partialTraceA, Matrix.of_apply,
        Matrix.submatrix_apply]
      simp_rw [finProdFinEquiv_eq_mk]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext p₂; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    simp_rw [hrhs_inner]
    -- Now both sides are the exact same 6-fold sum over `(e, k, l, a₂, a₁, p₁, p₂)`!
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_rhs =>
      arg 2; ext l; arg 2; ext a₂; arg 2; ext a₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext e; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    conv_lhs =>
      arg 2; ext e; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    conv_lhs =>
      arg 2; ext e; rw [Finset.sum_comm]
    rw [Finset.sum_comm]

/-! ## Section 3: Pure-Mixed Error Bounds and Theorem 3(a) (Fekete Limit Existence) -/

/-- For any state `ρ` and pure state `|v⟩⟨v|`, the squared overlap `L = ⟨v|ρ|v⟩` satisfies
    `(1/4) L ≤ P_e(ρ, |v⟩⟨v|) ≤ (1/2) L` (Eq. 8 / Eq. 27). -/
lemma pure_mixed_helstrom_bounds {d : ℕ} (ρ : DensityMatrix d) (v : Fin d → ℂ) (hv : vecNormSq v = 1) :
    let L := (vecInner v (ρ.mat.mulVec v)).re
    0 ≤ L ∧ L ≤ 1 ∧ (1 / 4 : ℝ) * L ≤ helstromError ρ (pureState v hv) ∧
      helstromError ρ (pureState v hv) ≤ (1 / 2 : ℝ) * L := by
  intro L
  have hL_nonneg : 0 ≤ L := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.posSemidef).2 v
    exact (Complex.le_def.mp h).1
  have hfid_sq : rootFidelity ρ (pureState v hv) ^ 2 = L := by
    rw [rootFidelity_symm, rootFidelity_pure_mixed v hv ρ, Real.sq_sqrt hL_nonneg]
  have hL_le1 : L ≤ 1 := by
    rw [← hfid_sq]
    have h1 := rootFidelity_le_one ρ (pureState v hv)
    nlinarith [rootFidelity_nonneg ρ (pureState v hv)]
  have hlb : (1 / 4 : ℝ) * L ≤ helstromError ρ (pureState v hv) := by
    rw [← hfid_sq]; exact (fuchs_van_de_graaf ρ (pureState v hv)).1.trans (fuchs_van_de_graaf ρ (pureState v hv)).2.1
  -- Upper bound via the unitary reflection `M = 2 |v⟩⟨v| - I`
  let M : Matrix (Fin d) (Fin d) ℂ := (2 : ℂ) • vecOuter v v - 1
  have hM_unitary : Mᴴ * M = 1 := by
    have hvv : vecOuter v v * vecOuter v v = vecOuter v v := by
      ext i j; simp only [Matrix.mul_apply, vecOuter, Matrix.of_apply]
      have : ∑ k : Fin d, v i * star (v k) * (v k * star (v j)) =
          (v i * star (v j)) * vecInner v v := by
        simp only [vecInner, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [this, vecInner_self, hv, Complex.ofReal_one, mul_one]
    have hvv_h : (vecOuter v v)ᴴ = vecOuter v v := by
      ext i j; simp [vecOuter, mul_comm]
    dsimp [M]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hvv_h]
    simp only [star_ofNat, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul, hvv]
    ext i j; simp; ring
  have hM_op : opNorm M ≤ 1 := by
    rw [opNorm_le_iff zero_le_one]; intro x; rw [one_pow, one_mul]
    have h : (vecNormSq (M.mulVec x) : ℂ) = (vecNormSq x : ℂ) := by
      rw [← vecInner_self, ← vecInner_self, vecInner_mulVec_left, Matrix.mulVec_mulVec, hM_unitary, Matrix.one_mulVec]
    exact (by exact_mod_cast h : vecNormSq (M.mulVec x) = vecNormSq x).le
  have htr_M : ((vecOuter v v - ρ.mat) * M).trace = ((2 * (1 - L) : ℝ) : ℂ) := by
    have h1 : (vecOuter v v * vecOuter v v).trace = 1 := by
      have : vecOuter v v * vecOuter v v = vecOuter v v := by
        ext i j; simp only [Matrix.mul_apply, vecOuter, Matrix.of_apply]
        have h' : ∑ k : Fin d, v i * star (v k) * (v k * star (v j)) = (v i * star (v j)) * vecInner v v := by
          simp only [vecInner, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [h', vecInner_self, hv, Complex.ofReal_one, mul_one]
      rw [this]
      have htr_v : (vecOuter v v).trace = (vecNormSq v : ℂ) := by
        rw [← vecInner_self]; simp only [Matrix.trace, Matrix.diag, vecOuter, Matrix.of_apply, vecInner]
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [htr_v, hv, Complex.ofReal_one]
    have h2 : (vecOuter v v).trace = 1 := by
      have htr_v : (vecOuter v v).trace = (vecNormSq v : ℂ) := by
        rw [← vecInner_self]; simp only [Matrix.trace, Matrix.diag, vecOuter, Matrix.of_apply, vecInner]
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [htr_v, hv, Complex.ofReal_one]
    have h3 : (ρ.mat * vecOuter v v).trace = (L : ℂ) := by
      have htr_eq : (ρ.mat * vecOuter v v).trace = vecInner v (ρ.mat.mulVec v) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecOuter, Matrix.of_apply,
          vecInner, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [htr_eq]
      have him : (vecInner v (ρ.mat.mulVec v)).im = 0 :=
        (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.posSemidef).2 v)).2.symm
      apply Complex.ext <;> simp [L, him]
    dsimp [M]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_one, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, h1, h2, h3, ρ.trace_one]
    push_cast; ring
  have htn_ge : 2 * (1 - L) ≤ traceNorm (ρ.mat - vecOuter v v) := by
    have h1 := norm_trace_mul_le_opNorm_mul_traceNorm M (vecOuter v v - ρ.mat)
    rw [Matrix.trace_mul_comm, htr_M, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h1
    have hneg : traceNorm (vecOuter v v - ρ.mat) = traceNorm (ρ.mat - vecOuter v v) := by
      have : vecOuter v v - ρ.mat = (-1 : ℂ) • (ρ.mat - vecOuter v v) := by ext i j; simp
      rw [this, traceNorm_smul, norm_neg, norm_one, one_mul]
    rw [hneg] at h1
    exact h1.trans (mul_le_of_le_one_left (traceNorm_nonneg _) hM_op)
  have hub : helstromError ρ (pureState v hv) ≤ (1 / 2 : ℝ) * L := by
    unfold helstromError
    rw [traceDistance_eq_half_traceNorm]
    change (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ) * traceNorm (ρ.mat - vecOuter v v)) ≤ (1 / 2 : ℝ) * L
    linarith
  exact ⟨hL_nonneg, hL_le1, hlb, hub⟩

/-- Squared overlap `L(P) = ⟨v | ρ_0 | v⟩` of a purified adaptive strategy `P` against `id_A`. -/
noncomputable def purifiedOverlap {dA n dOut : ℕ} (N₀ : QuantumChannel dA dA)
    (P : PurifiedAdaptive dA n dOut) : ℝ :=
  ∑ ω : Fin n → Fin N₀.numKraus, ‖vecInner (P.evalOp 1) (P.evalString N₀.kraus ω)‖ ^ 2

lemma purifiedOverlap_eq_inner {dA n dOut : ℕ} (N₀ : QuantumChannel dA dA)
    (P : PurifiedAdaptive dA n dOut) :
    purifiedOverlap N₀ P =
      (vecInner (P.evalOp 1) ((P.toStrategy.output N₀).mat.mulVec (P.evalOp 1))).re := by
  rw [P.toStrategy_output_channel N₀]
  unfold purifiedOverlap
  have h : vecInner (P.evalOp 1) ((∑ ω : Fin n → Fin N₀.numKraus,
      vecOuter (P.evalString N₀.kraus ω) (P.evalString N₀.kraus ω)).mulVec (P.evalOp 1)) =
      ∑ ω : Fin n → Fin N₀.numKraus, ((‖vecInner (P.evalOp 1) (P.evalString N₀.kraus ω)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.sum_mulVec, vecInner, Finset.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have h1 : ∑ i : Fin dOut, star (P.evalOp 1 i) *
        ((vecOuter (P.evalString N₀.kraus ω) (P.evalString N₀.kraus ω)).mulVec (P.evalOp 1) i) =
        vecInner (P.evalOp 1) (P.evalString N₀.kraus ω) * star (vecInner (P.evalOp 1) (P.evalString N₀.kraus ω)) := by
      simp only [vecOuter, Matrix.mulVec, dotProduct, Matrix.of_apply, vecInner, star_sum, star_mul',
        star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rw [h1, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; rfl
  rw [h, Complex.re_sum]
  refine Finset.sum_congr rfl fun ω _ => Complex.ofReal_re _

/-- Infimum of squared overlap `L_adap(n)` over all `n`-use purified adaptive strategies. -/
noncomputable def adaptiveOverlapInf {dA : ℕ} (N₀ : QuantumChannel dA dA) (n : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ (dOut : ℕ) (P : PurifiedAdaptive dA n dOut), r = purifiedOverlap N₀ P }

/-- Infimum of squared overlap `L_par(n)` over all `n`-use parallel probes (marginals `τ ∈ D(A^n)`). -/
noncomputable def parallelOverlapInf {dA : ℕ} (N₀ : QuantumChannel dA dA) (n : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ (τ : DensityMatrix (dA ^ n)),
    r = ∑ ω : Fin (channelPower N₀ n).numKraus, ‖(τ.mat * (channelPower N₀ n).kraus ω).trace‖ ^ 2 }

/-- Generic Fekete limit lemma for any submultiplicative sequence `L : ℕ → ℝ` in `[0, 1]`
    sandwiched with `P : ℕ → ℝ` via `(1/4) L n ≤ P n ≤ (1/2) L n`:
    the normalized rate `-(1/n) ln P(n)` converges in `EReal` to `sup_{k ≥ 1} -(1/k) ln L(k)`,
    hence `liminf = limsup = sup_{k ≥ 1} -(1/k) ln L(k)`. -/
lemma fekete_submultiplicative_exponent (L P : ℕ → ℝ)
    (hL0 : ∀ n, 0 ≤ L n) (hL1 : ∀ n, L n ≤ 1)
    (hP_lo : ∀ n, (1 / 4 : ℝ) * L n ≤ P n) (hP_hi : ∀ n, P n ≤ (1 / 2 : ℝ) * L n)
    (hsub : ∀ m n, L (m + n) ≤ L m * L n) :
    let ξ : EReal := sSup { v : EReal | ∃ k : ℕ, 0 < k ∧ v = negLogEReal (L k) / (k : EReal) }
    Filter.Tendsto (fun n : ℕ => negLogEReal (P n) / (n : EReal)) Filter.atTop (nhds ξ) ∧
    Filter.liminf (fun n : ℕ => negLogEReal (P n) / (n : EReal)) Filter.atTop = ξ ∧
    Filter.limsup (fun n : ℕ => negLogEReal (P n) / (n : EReal)) Filter.atTop = ξ := by
  intro ξ
  have hmain : Filter.Tendsto (fun n : ℕ => negLogEReal (P n) / (n : EReal)) Filter.atTop (nhds ξ) := by
    by_cases hex0 : ∃ n₀ : ℕ, 0 < n₀ ∧ L n₀ = 0
    · obtain ⟨n₀, hn₀_pos, hLn₀⟩ := hex0
      have hξ_top : ξ = ⊤ := by
        apply le_antisymm le_top
        have hmem : negLogEReal (L n₀) / (n₀ : EReal) ∈
            { v : EReal | ∃ k : ℕ, 0 < k ∧ v = negLogEReal (L k) / (k : EReal) } := ⟨n₀, hn₀_pos, rfl⟩
        have htop : negLogEReal (L n₀) / (n₀ : EReal) = ⊤ := by
          rw [hLn₀, negLogEReal, if_pos le_rfl, div_eq_mul_inv]
          have hinv : (0 : EReal) < (n₀ : EReal)⁻¹ := by
            rw [show (n₀ : EReal) = ((n₀ : ℝ) : EReal) from rfl, ← EReal.coe_inv]
            exact EReal.coe_pos.mpr (inv_pos.mpr (Nat.cast_pos.mpr hn₀_pos))
          exact EReal.top_mul_of_pos hinv
        rw [← htop]; exact le_sSup hmem
      rw [hξ_top]
      have hev : ∀ᶠ n : ℕ in Filter.atTop, negLogEReal (P n) / (n : EReal) = ⊤ := by
        filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
        have hn_pos : 0 < n := lt_of_lt_of_le hn₀_pos hn
        have hLn0 : L n = 0 := by
          apply le_antisymm _ (hL0 n)
          have h := hsub n₀ (n - n₀)
          rw [Nat.add_sub_of_le hn, hLn₀, zero_mul] at h
          exact h
        have hPn0 : P n ≤ 0 := by linarith [hP_hi n, hLn0]
        rw [negLogEReal, if_pos hPn0, div_eq_mul_inv]
        have hinv : (0 : EReal) < (n : EReal)⁻¹ := by
          rw [show (n : EReal) = ((n : ℝ) : EReal) from rfl, ← EReal.coe_inv]
          exact EReal.coe_pos.mpr (inv_pos.mpr (Nat.cast_pos.mpr hn_pos))
        exact EReal.top_mul_of_pos hinv
      exact tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
    · push Not at hex0
      have hL_pos : ∀ n : ℕ, 0 < n → 0 < L n := fun n hn =>
        lt_of_le_of_ne (hL0 n) (Ne.symm (hex0 n hn))
      -- Apply `fekete_subadditive_tendsto` to `a n = Real.log (L n)`? Wait: `a n ≤ 0`, might not be linearly bounded below!
      -- Either `inf_{k > 0} log(L k)/k` is finite (so `∃ c, ∀ n > 0, c * n ≤ log(L n)`), OR it is `-∞`!
      by_cases hbdd : ∃ c : ℝ, ∀ n : ℕ, 0 < n → c * (n : ℝ) ≤ Real.log (L n)
      · have hsub_log : ∀ m n : ℕ, 0 < m → 0 < n → Real.log (L (m + n)) ≤ Real.log (L m) + Real.log (L n) := by
          intro m n hm hn
          rw [← Real.log_mul (hL_pos m hm).ne' (hL_pos n hn).ne']
          exact Real.log_le_log (hL_pos (m + n) (by omega)) (hsub m n)
        have hfek := fekete_subadditive_tendsto hsub_log hbdd
        set α : ℝ := sInf { r : ℝ | ∃ k : ℕ, 0 < k ∧ r = Real.log (L k) / (k : ℝ) }
        have hξ_eq : ξ = ((-α : ℝ) : EReal) := by
          apply le_antisymm
          · apply sSup_le
            rintro _ ⟨k, hk, rfl⟩
            have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
            rw [negLogEReal, if_neg (not_le.mpr (hL_pos k hk)),
              show (k : EReal) = ((k : ℝ) : EReal) from rfl, ← EReal.coe_div, EReal.coe_le_coe_iff]
            have hle : α ≤ Real.log (L k) / (k : ℝ) := by
              obtain ⟨c, hc⟩ := hbdd
              apply csInf_le ⟨c, by rintro _ ⟨j, hj, rfl⟩; exact (le_div_iff₀ (Nat.cast_pos.mpr hj)).mpr (hc j hj)⟩
              exact ⟨k, hk, rfl⟩
            rw [neg_div]; linarith
          · by_contra hlt
            push Not at hlt
            have hne_top : ξ ≠ ⊤ := fun h => by rw [h] at hlt; exact not_top_lt hlt
            have hne_bot : ξ ≠ ⊥ := by
              intro h
              have h1 : negLogEReal (L 1) / (1 : EReal) ≤ ξ := le_sSup ⟨1, one_pos, rfl⟩
              rw [h, negLogEReal, if_neg (not_le.mpr (hL_pos 1 one_pos))] at h1
              simp at h1
            set ξr := ξ.toReal
            have hξr : ξ = (ξr : EReal) := (EReal.coe_toReal hne_top hne_bot).symm
            rw [hξr, EReal.coe_lt_coe_iff] at hlt
            have hα_lt : α < -ξr := by linarith
            have hne_S : { r : ℝ | ∃ k : ℕ, 0 < k ∧ r = Real.log (L k) / (k : ℝ) }.Nonempty :=
              ⟨Real.log (L 1) / 1, 1, one_pos, rfl⟩
            have hbdd_S : BddBelow { r : ℝ | ∃ k : ℕ, 0 < k ∧ r = Real.log (L k) / (k : ℝ) } := by
              obtain ⟨c, hc⟩ := hbdd
              exact ⟨c, by rintro _ ⟨j, hj, rfl⟩; exact (le_div_iff₀ (Nat.cast_pos.mpr hj)).mpr (hc j hj)⟩
            obtain ⟨r, ⟨k, hk, rfl⟩, hr⟩ := (csInf_lt_iff hbdd_S hne_S).mp hα_lt
            have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
            have hle_ξ : negLogEReal (L k) / (k : EReal) ≤ ξ := le_sSup ⟨k, hk, rfl⟩
            rw [hξr, negLogEReal, if_neg (not_le.mpr (hL_pos k hk)),
              show (k : EReal) = ((k : ℝ) : EReal) from rfl, ← EReal.coe_div, EReal.coe_le_coe_iff,
              neg_div] at hle_ξ
            linarith
        rw [hξ_eq]
        -- Show `-(1/n) ln P(n) → -α` by squeezing between `-(1/n) ln L(n) + ln 2 / n` and `-(1/n) ln L(n) + ln 4 / n`
        have hreal : Filter.Tendsto (fun n : ℕ => -Real.log (P n) / (n : ℝ)) Filter.atTop (nhds (-α)) := by
          have hlo : Filter.Tendsto (fun n : ℕ => -Real.log (L n) / (n : ℝ) + Real.log 2 / (n : ℝ))
              Filter.atTop (nhds (-α + 0)) := by
            have hneg : Filter.Tendsto (fun n : ℕ => -(Real.log (L n) / (n : ℝ))) Filter.atTop (nhds (-α)) :=
              hfek.neg
            simp_rw [neg_div]
            exact hneg.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
          have hhi : Filter.Tendsto (fun n : ℕ => -Real.log (L n) / (n : ℝ) + Real.log 4 / (n : ℝ))
              Filter.atTop (nhds (-α + 0)) := by
            have hneg : Filter.Tendsto (fun n : ℕ => -(Real.log (L n) / (n : ℝ))) Filter.atTop (nhds (-α)) :=
              hfek.neg
            simp_rw [neg_div]
            exact hneg.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
          rw [add_zero] at hlo hhi
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
          · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
            have hLn : 0 < L n := hL_pos n (by omega)
            have hPn : 0 < P n := lt_of_lt_of_le (by positivity) (hP_lo n)
            have hlog := Real.log_le_log hPn (hP_hi n)
            rw [Real.log_mul (by norm_num) hLn.ne', one_div, Real.log_inv] at hlog
            rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
          · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
            have hLn : 0 < L n := hL_pos n (by omega)
            have hlog := Real.log_le_log (by positivity : 0 < (1 / 4 : ℝ) * L n) (hP_lo n)
            rw [Real.log_mul (by norm_num) hLn.ne', one_div, Real.log_inv] at hlog
            rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hn_pos.le
        have hcoe := (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hreal
        refine hcoe.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hPn : 0 < P n := lt_of_lt_of_le (mul_pos (by norm_num) (hL_pos n (by omega))) (hP_lo n)
        simp only [Function.comp_apply, id_eq, negLogEReal, if_neg (not_le.mpr hPn),
          show (n : EReal) = ((n : ℝ) : EReal) from rfl, ← EReal.coe_div]
      · -- Unbounded below: `∀ M : ℝ, ∃ k > 0, log(L k) / k < -M`, so `ξ = ⊤` and `-(1/n) ln P(n) → ⊤`!
        push Not at hbdd
        have hξ_top : ξ = ⊤ := by
          apply le_antisymm le_top
          by_contra hlt
          have hne_top : ξ ≠ ⊤ := fun h => hlt (by rw [h])
          have hne_bot : ξ ≠ ⊥ := by
            intro h
            have h1 : negLogEReal (L 1) / (1 : EReal) ≤ ξ := le_sSup ⟨1, one_pos, rfl⟩
            rw [h, negLogEReal, if_neg (not_le.mpr (hL_pos 1 one_pos))] at h1
            simp at h1
          set ξr := ξ.toReal
          have hξr : ξ = (ξr : EReal) := (EReal.coe_toReal hne_top hne_bot).symm
          obtain ⟨k, hk, hkl⟩ := hbdd (-ξr - 1)
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
          have hle_ξ : negLogEReal (L k) / (k : EReal) ≤ ξ := le_sSup ⟨k, hk, rfl⟩
          rw [hξr, negLogEReal, if_neg (not_le.mpr (hL_pos k hk)),
            show (k : EReal) = ((k : ℝ) : EReal) from rfl, ← EReal.coe_div, EReal.coe_le_coe_iff,
            div_le_iff₀ hk_pos] at hle_ξ
          linarith
        rw [hξ_top, EReal.tendsto_nhds_top_iff_real]
        intro M
        let M' := max M 0
        have hM'_ge : M ≤ M' := le_max_left M 0
        have hM'_nn : 0 ≤ M' := le_max_right M 0
        obtain ⟨k, hk, hkl⟩ := hbdd (-(M' + 2))
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        -- For `n = q * k + r` (`0 ≤ r < k`), `L n ≤ L k ^ q * L r ≤ L k ^ q` (since `L r ≤ 1`),
        -- so `-log(P n) / n ≥ -log(L n) / n ≥ (q / n) * (-log(L k)) → -log(L k) / k > M + 2`!
        have hLq : ∀ q : ℕ, L (q * k) ≤ (L k) ^ q := by
          intro q; induction q with
          | zero => simpa using hL1 0
          | succ q ih =>
            rw [Nat.succ_mul, pow_succ]
            exact (hsub (q * k) k).trans (mul_le_mul_of_nonneg_right ih (hL0 k))
        have hLn_le : ∀ n : ℕ, L n ≤ (L k) ^ (n / k) := fun n => by
          have hdiv : n = (n / k) * k + n % k := by rw [mul_comm]; exact (Nat.div_add_mod n k).symm
          conv_lhs => rw [hdiv]
          exact (hsub ((n / k) * k) (n % k)).trans
            ((mul_le_of_le_one_right (hL0 _) (hL1 _)).trans (hLq (n / k)))
        -- Choose `N` large enough that `(n / k : ℝ) / n ≥ (M + 1) / (k * (M + 2))` (i.e. `n ≥ k * (M + 2)`)
        have hM_pos : 0 < max M 0 + 2 := by positivity
        obtain ⟨N, hN⟩ := exists_nat_gt ((k : ℝ) * (max M 0 + 2))
        filter_upwards [Filter.eventually_ge_atTop (max N k)] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hk (le_trans (le_max_right _ _) hn))
        have hPn_pos : 0 < P n := lt_of_lt_of_le (mul_pos (by norm_num) (hL_pos n (by omega))) (hP_lo n)
        rw [negLogEReal, if_neg (not_le.mpr hPn_pos),
          show (n : EReal) = ((n : ℝ) : EReal) from rfl, ← EReal.coe_div, EReal.coe_lt_coe_iff,
          lt_div_iff₀ hn_pos]
        have hlogP : Real.log (P n) ≤ Real.log (L n) :=
          (Real.log_le_log hPn_pos (hP_hi n)).trans (by
            rw [Real.log_mul (by norm_num) (hL_pos n (by omega)).ne']
            linarith [Real.log_nonpos (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)])
        have hlogL : Real.log (L n) ≤ ((n / k : ℕ) : ℝ) * Real.log (L k) := by
          have h := Real.log_le_log (hL_pos n (by omega)) (hLn_le n)
          rwa [Real.log_pow] at h
        have hq_lb : (n : ℝ) - (k : ℝ) < ((n / k : ℕ) : ℝ) * (k : ℝ) := by
          have hmod : n % k < k := Nat.mod_lt n hk
          have hdiv : n = (n / k) * k + n % k := by rw [mul_comm]; exact (Nat.div_add_mod n k).symm
          have hcast : (n : ℝ) = ((n / k : ℕ) : ℝ) * (k : ℝ) + ((n % k : ℕ) : ℝ) := by exact_mod_cast hdiv
          have hmod_r : ((n % k : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast hmod
          linarith
        have hq_nonneg : (0 : ℝ) ≤ ((n / k : ℕ) : ℝ) := Nat.cast_nonneg _
        have hn_gt : (k : ℝ) * (max M 0 + 2) < (n : ℝ) :=
          lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left _ _) hn)
        have hneg_logk : (M' + 2) * (k : ℝ) < -Real.log (L k) := by linarith
        have h1 : (M' + 2) * ((n : ℝ) - (k : ℝ)) < ((n / k : ℕ) : ℝ) * (-Real.log (L k)) := by
          calc (M' + 2) * ((n : ℝ) - (k : ℝ))
              < (M' + 2) * (((n / k : ℕ) : ℝ) * (k : ℝ)) := mul_lt_mul_of_pos_left hq_lb (by linarith)
            _ = ((n / k : ℕ) : ℝ) * ((M' + 2) * (k : ℝ)) := by ring
            _ ≤ ((n / k : ℕ) : ℝ) * (-Real.log (L k)) := mul_le_mul_of_nonneg_left hneg_logk.le hq_nonneg
        nlinarith
  exact ⟨hmain, hmain.liminf_eq, hmain.limsup_eq⟩

/-- Parallel error bounds in terms of `parallelOverlapInf`: `(1/4) L_par(n) ≤ P_e^{par}(n) ≤ (1/2) L_par(n)`. -/
lemma parallelError_bounds_parallelOverlapInf {dA : ℕ} (hdA : 0 < dA)
    (N₀ : QuantumChannel dA dA) (n : ℕ) :
    0 ≤ parallelOverlapInf N₀ n ∧ parallelOverlapInf N₀ n ≤ 1 ∧
    (1 / 4 : ℝ) * parallelOverlapInf N₀ n ≤ parallelError N₀ (idChannel dA) n ∧
    parallelError N₀ (idChannel dA) n ≤ (1 / 2 : ℝ) * parallelOverlapInf N₀ n := by
  have hid_both : ∀ k : ℕ, (channelPower (idChannel dA) k).numKraus = 1 ∧
      ∀ a : Fin (channelPower (idChannel dA) k).numKraus, (channelPower (idChannel dA) k).kraus a = 1 := by
    intro k; induction k with
    | zero => exact ⟨rfl, fun _ => rfl⟩
    | succ m ihm =>
      refine ⟨by simp only [channelPower, tensorChannel, ihm.1]; rfl, fun a => ?_⟩
      change kronMat ((channelPower (idChannel dA) m).kraus _) 1 = 1
      rw [ihm.2 _, kronMat_one]; rfl
  have hid_num : (channelPower (idChannel dA) n).numKraus = 1 := (hid_both n).1
  have hid_kr : ∀ a : Fin (channelPower (idChannel dA) n).numKraus,
      (channelPower (idChannel dA) n).kraus a = 1 := (hid_both n).2
  -- For any `τ : DensityMatrix (dA ^ n)`, its overlap sum is in `[0, 1]`
  have hτ_le1 : ∀ τ : DensityMatrix (dA ^ n),
      ∑ ω : Fin (channelPower N₀ n).numKraus, ‖(τ.mat * (channelPower N₀ n).kraus ω).trace‖ ^ 2 ≤ 1 := by
    intro τ
    have hcs := transferMap_id_traceNorm_sq (channelPower N₀ n) τ.mat
    -- Wait: `∑ ω, |Tr(τ K_ω)|^2 ≤ 1` directly by Cauchy-Schwarz with `τ^{1/2}`!
    let S := CFC.sqrt τ.mat
    have hS_h : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
    have hS_sq : S * S = τ.mat := CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr τ.posSemidef)
    have hterm : ∀ ω : Fin (channelPower N₀ n).numKraus,
        ‖(τ.mat * (channelPower N₀ n).kraus ω).trace‖ ^ 2 ≤
        (((channelPower N₀ n).kraus ω)ᴴ * (channelPower N₀ n).kraus ω * τ.mat).trace.re := by
      intro ω
      let K := (channelPower N₀ n).kraus ω
      let u := matToVec S
      let v := matToVec (K * S)
      have huv : vecInner u v = (τ.mat * K).trace := by
        rw [vecInner_matToVec, hS_h.eq, Matrix.mul_assoc, hS_sq, Matrix.trace_mul_comm]
      have hu : vecNormSq u = 1 := by
        have h1 : (vecNormSq u : ℂ) = 1 := by
          rw [← vecInner_self, vecInner_matToVec, hS_h.eq, hS_sq, τ.trace_one]
        exact_mod_cast h1
      have hv : vecNormSq v = (Kᴴ * K * τ.mat).trace.re := by
        have h1 : (vecNormSq v : ℂ) = (Kᴴ * K * τ.mat).trace := by
          rw [← vecInner_self, vecInner_matToVec, Matrix.conjTranspose_mul, hS_h.eq,
            Matrix.mul_assoc, ← Matrix.mul_assoc S, hS_sq, ← Matrix.mul_assoc,
            Matrix.trace_mul_comm, ← Matrix.mul_assoc]
        have := congrArg Complex.re h1; simpa using this
      have hcs' := vecInner_cauchy_schwarz u v
      rw [huv, hu, hv, one_mul] at hcs'; exact hcs'
    calc ∑ ω, ‖(τ.mat * (channelPower N₀ n).kraus ω).trace‖ ^ 2
        ≤ ∑ ω, (((channelPower N₀ n).kraus ω)ᴴ * (channelPower N₀ n).kraus ω * τ.mat).trace.re :=
          Finset.sum_le_sum fun ω _ => hterm ω
      _ = ((∑ ω, ((channelPower N₀ n).kraus ω)ᴴ * (channelPower N₀ n).kraus ω) * τ.mat).trace.re := by
          rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      _ = 1 := by rw [(channelPower N₀ n).tracePreserving, Matrix.one_mul, τ.trace_one, Complex.one_re]
  have hdAn_pos : 0 < dA ^ n := pow_pos hdA n
  let τ0 : DensityMatrix (dA ^ n) :=
    ⟨((1 / (dA ^ n : ℝ) : ℝ) : ℂ) • 1,
     Matrix.PosSemidef.smul Matrix.PosSemidef.one
       (Complex.le_def.mpr ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; positivity,
         by simp only [Complex.zero_im, Complex.ofReal_im]⟩),
     by simp [Matrix.trace_smul]; field_simp [show ((dA : ℂ) ^ n) ≠ 0 from pow_ne_zero _ (Nat.cast_ne_zero.mpr hdA.ne')]⟩
  have hbdd_L : BddBelow { r : ℝ | ∃ τ : DensityMatrix (dA ^ n),
      r = ∑ ω : Fin (channelPower N₀ n).numKraus, ‖(τ.mat * (channelPower N₀ n).kraus ω).trace‖ ^ 2 } := by
    refine ⟨0, ?_⟩; rintro _ ⟨τ, rfl⟩; exact Finset.sum_nonneg fun ω _ => sq_nonneg _
  have hL0 : 0 ≤ parallelOverlapInf N₀ n :=
    Real.sInf_nonneg fun _ ⟨_, h⟩ => h ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hL1 : parallelOverlapInf N₀ n ≤ 1 :=
    (csInf_le hbdd_L ⟨τ0, rfl⟩).trans (hτ_le1 τ0)
  -- Upper bound: `parallelError ≤ (1/2) * parallelOverlapInf`
  have hub : parallelError N₀ (idChannel dA) n ≤ (1 / 2 : ℝ) * parallelOverlapInf N₀ n := by
    have hbdd_P : BddBelow { r : ℝ | ∃ S : ParallelStrategy dA dA n,
        r = helstromError (S.output N₀) (S.output (idChannel dA)) } := by
      refine ⟨0, ?_⟩; rintro _ ⟨S, rfl⟩; exact helstromError_nonneg _ _
    have hdiv : parallelError N₀ (idChannel dA) n * 2 ≤ parallelOverlapInf N₀ n := by
      unfold parallelOverlapInf
      refine le_csInf ⟨_, τ0, rfl⟩ ?_
      rintro _ ⟨τ, rfl⟩
      -- Purify `τ` to `v : Fin (dA^n * dA^n) → ℂ`
      let S := CFC.sqrt τ.mat
      have hS_sq : S * Sᴴ = τ.mat := by
        rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq,
          CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr τ.posSemidef)]
      let v : Fin (dA ^ n * dA ^ n) → ℂ := fun idx => let p := finProdFinEquiv.symm idx; S p.2 p.1
      have hpt : partialTraceA (vecOuter v v) = τ.mat := by
        ext a b; rw [← hS_sq]
        simp only [partialTraceA, vecOuter, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun r _ => by
          rw [finProdFinEquiv_eq_mk, finProdFinEquiv_eq_mk]; simp only [v, Equiv.symm_apply_apply]
      have hv : vecNormSq v = 1 := by
        have htr : (partialTraceA (vecOuter v v)).trace = (vecNormSq v : ℂ) := by rw [partialTraceA_vecOuter_trace, vecInner_self]
        rw [hpt, τ.trace_one] at htr; exact_mod_cast htr.symm
      let Strat : ParallelStrategy dA dA n := ⟨dA ^ n, hdAn_pos, pureState v hv⟩
      have hStrat_id : Strat.output (idChannel dA) = pureState v hv := by
        have hmat : (Strat.output (idChannel dA)).mat = (pureState v hv).mat := by
          simp only [ParallelStrategy.output, applyDensity, QuantumChannel.applyMat, idTensorChannel]
          rw [Finset.sum_eq_single ⟨0, by rw [hid_num]; exact one_pos⟩]
          · rw [hid_kr _, kronMat_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
          · intro a _ ha; exfalso; apply ha; apply Fin.ext; have h : a.1 < 1 := by have := a.2; omega
            omega
          · intro h0; exact absurd (Finset.mem_univ _) h0
        cases h : Strat.output (idChannel dA); congr; exact (congrArg DensityMatrix.mat h).symm.trans hmat
      have hStrat_ov : (vecInner v ((Strat.output N₀).mat.mulVec v)).re =
          ∑ ω : Fin (channelPower N₀ n).numKraus, ‖(τ.mat * (channelPower N₀ n).kraus ω).trace‖ ^ 2 := by
        have hcomplex : vecInner v ((Strat.output N₀).mat.mulVec v) =
            ∑ ω : Fin (channelPower N₀ n).numKraus, ((‖(τ.mat * (channelPower N₀ n).kraus ω).trace‖ ^ 2 : ℝ) : ℂ) := by
          change ∑ i : Fin (dA ^ n * dA ^ n), star (v i) *
            ((∑ ω : Fin (channelPower N₀ n).numKraus,
              kronMat (1 : Matrix (Fin (dA ^ n)) (Fin (dA ^ n)) ℂ) ((channelPower N₀ n).kraus ω) *
                vecOuter v v *
              (kronMat (1 : Matrix (Fin (dA ^ n)) (Fin (dA ^ n)) ℂ) ((channelPower N₀ n).kraus ω))ᴴ).mulVec v i) = _
          simp only [Matrix.sum_mulVec, Finset.sum_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ω _ => ?_
          have h1 : ∑ i : Fin (dA ^ n * dA ^ n), star (v i) *
              ((kronMat 1 ((channelPower N₀ n).kraus ω) * vecOuter v v *
                (kronMat 1 ((channelPower N₀ n).kraus ω))ᴴ).mulVec v i) =
              vecInner v ((kronMat 1 ((channelPower N₀ n).kraus ω)).mulVec v) *
              star (vecInner v ((kronMat 1 ((channelPower N₀ n).kraus ω)).mulVec v)) := by
            have hconj : ∀ (A : Matrix (Fin (dA ^ n * dA ^ n)) (Fin (dA ^ n * dA ^ n)) ℂ),
                A * vecOuter v v * Aᴴ = vecOuter (A.mulVec v) (A.mulVec v) := fun A => by
              ext a b
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vecOuter, Matrix.of_apply,
                Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
            have houter : ∀ (w : Fin (dA ^ n * dA ^ n) → ℂ),
                (vecOuter w w).mulVec v = (vecInner w v) • w := fun w => by
              ext a; simp only [Matrix.mulVec, dotProduct, vecOuter, Matrix.of_apply, Pi.smul_apply,
                smul_eq_mul, vecInner, Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ => by ring
            rw [hconj, houter]
            change vecInner v ((vecInner ((kronMat 1 ((channelPower N₀ n).kraus ω)).mulVec v) v) •
              ((kronMat 1 ((channelPower N₀ n).kraus ω)).mulVec v)) = _
            rw [vecInner_smul_right, ← vecInner_conj_symm v, mul_comm]
          have h2 : vecInner v ((kronMat (1 : Matrix (Fin (dA ^ n)) (Fin (dA ^ n)) ℂ) ((channelPower N₀ n).kraus ω)).mulVec v) =
              (τ.mat * (channelPower N₀ n).kraus ω).trace := by
            rw [← hpt]
            simp only [vecInner, Matrix.mulVec, dotProduct, Matrix.trace, Matrix.diag, Matrix.mul_apply,
              partialTraceA, vecOuter, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
            rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
            have hinner_r : ∀ (r₁ a₁ : Fin (dA ^ n)),
                ∑ y : Fin (dA ^ n * dA ^ n),
                  star (v (finProdFinEquiv (r₁, a₁))) *
                    (kronMat (1 : Matrix (Fin (dA ^ n)) (Fin (dA ^ n)) ℂ) ((channelPower N₀ n).kraus ω)
                      (finProdFinEquiv (r₁, a₁)) y * v y) =
                ∑ a₂ : Fin (dA ^ n),
                  star (v (finProdFinEquiv (r₁, a₁))) *
                    ((channelPower N₀ n).kraus ω a₁ a₂ * v (finProdFinEquiv (r₁, a₂))) := fun r₁ a₁ => by
              rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single r₁]
              · refine Finset.sum_congr rfl fun a₂ _ => by
                  rw [kronMat_finProdFinEquiv, Matrix.one_apply_eq, one_mul]
              · intro r₂ _ hr₂; apply Finset.sum_eq_zero; intro a₂ _
                rw [kronMat_finProdFinEquiv, Matrix.one_apply_ne (Ne.symm hr₂), zero_mul, zero_mul, mul_zero]
              · intro h0; exact absurd (Finset.mem_univ _) h0
            simp_rw [hinner_r]
            rw [Finset.sum_comm]
            conv_rhs => rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₂ _ => ?_
            refine Finset.sum_congr rfl fun r₁ _ => ?_
            rw [finProdFinEquiv_eq_mk, finProdFinEquiv_eq_mk]; ring
          rw [h1, h2, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hcomplex, Complex.re_sum]; exact Finset.sum_congr rfl fun _ _ => Complex.ofReal_re _
      have hpe_le : parallelError N₀ (idChannel dA) n ≤ helstromError (Strat.output N₀) (Strat.output (idChannel dA)) :=
        csInf_le hbdd_P ⟨Strat, rfl⟩
      have hpm := (pure_mixed_helstrom_bounds (Strat.output N₀) v hv).2.2.2
      rw [hStrat_id] at hpe_le; rw [← hStrat_ov]; linarith
    linarith
  -- Lower bound: `(1/4) * parallelOverlapInf ≤ parallelError`
  have hlb : (1 / 4 : ℝ) * parallelOverlapInf N₀ n ≤ parallelError N₀ (idChannel dA) n := by
    have hne_P : { r : ℝ | ∃ S : ParallelStrategy dA dA n,
        r = helstromError (S.output N₀) (S.output (idChannel dA)) }.Nonempty := by
      let ρ1 : DensityMatrix (1 * dA ^ n) :=
        ⟨((1 / (dA ^ n : ℝ) : ℝ) : ℂ) • 1,
         Matrix.PosSemidef.smul Matrix.PosSemidef.one
           (Complex.le_def.mpr ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; positivity,
             by simp only [Complex.zero_im, Complex.ofReal_im]⟩),
         by simp [Matrix.trace_smul]; field_simp [show ((dA : ℂ) ^ n) ≠ 0 from pow_ne_zero _ (Nat.cast_ne_zero.mpr hdA.ne')]⟩
      exact ⟨_, ⟨1, one_pos, ρ1⟩, rfl⟩
    unfold parallelError
    apply le_csInf hne_P
    rintro _ ⟨⟨dR, hdR, ρ⟩, rfl⟩
    have hfid_ge : channelRootFidelity (channelPower N₀ n) (channelPower (idChannel dA) n) ≤
        rootFidelity (applyDensity (idTensorChannel dR (channelPower N₀ n)) ρ)
                     (applyDensity (idTensorChannel dR (channelPower (idChannel dA) n)) ρ) := by
      -- Purify `ρ` to `u` on `(dR * dA^n) * (dR * dA^n)` and use `rootFidelity` data processing
      let S := CFC.sqrt ρ.mat
      have hS_sq : S * Sᴴ = ρ.mat := by
        rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq,
          CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr ρ.posSemidef)]
      let dE := dR * dA ^ n
      let eB : Fin (dE * (dR * dA ^ n)) ≃ Fin ((dE * dR) * dA ^ n) :=
        (finProdFinEquiv.symm.trans
          (((Equiv.refl _).prodCongr finProdFinEquiv.symm).trans
            ((Equiv.prodAssoc _ _ _).symm.trans
              (finProdFinEquiv.prodCongr (Equiv.refl _))))).trans finProdFinEquiv
      let u0 : Fin (dE * (dR * dA ^ n)) → ℂ := fun idx =>
        let p := finProdFinEquiv.symm idx; S p.2 p.1
      have hpt_u0 : partialTraceA (vecOuter u0 u0) = ρ.mat := by
        ext a b; rw [← hS_sq]
        simp only [partialTraceA, vecOuter, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun e _ => by
          rw [finProdFinEquiv_eq_mk, finProdFinEquiv_eq_mk]; simp only [u0, Equiv.symm_apply_apply]
      have hu0 : vecNormSq u0 = 1 := by
        have htr : (partialTraceA (vecOuter u0 u0)).trace = (vecNormSq u0 : ℂ) := by
          rw [partialTraceA_vecOuter_trace, vecInner_self]
        rw [hpt_u0, ρ.trace_one] at htr; exact_mod_cast htr.symm
      let u : Fin ((dE * dR) * dA ^ n) → ℂ := fun idx => u0 (eB.symm idx)
      have hu : vecNormSq u = 1 := by
        rw [← hu0]; unfold vecNormSq; exact Equiv.sum_comp eB.symm (fun idx => ‖u0 idx‖ ^ 2)
      have hcf_le : channelRootFidelity (channelPower N₀ n) (channelPower (idChannel dA) n) ≤
          rootFidelity (applyDensity (idTensorChannel (dE * dR) (channelPower N₀ n)) (pureState u hu))
                       (applyDensity (idTensorChannel (dE * dR) (channelPower (idChannel dA) n)) (pureState u hu)) := by
        have hbdd_F : BddBelow { f : ℝ | ∃ (dR' : ℕ) (_ : 0 < dR') (v : Fin (dR' * dA ^ n) → ℂ) (hv : vecNormSq v = 1),
            f = rootFidelity (applyDensity (idTensorChannel dR' (channelPower N₀ n)) (pureState v hv))
                             (applyDensity (idTensorChannel dR' (channelPower (idChannel dA) n)) (pureState v hv)) } := by
          refine ⟨0, ?_⟩; rintro _ ⟨_, _, _, _, rfl⟩; exact rootFidelity_nonneg _ _
        exact csInf_le hbdd_F ⟨dE * dR, Nat.mul_pos (Nat.mul_pos hdR hdAn_pos) hdR, u, hu, rfl⟩
      have hdp_u : rootFidelity (applyDensity (idTensorChannel (dE * dR) (channelPower N₀ n)) (pureState u hu))
                                (applyDensity (idTensorChannel (dE * dR) (channelPower (idChannel dA) n)) (pureState u hu)) ≤
          rootFidelity (applyDensity (idTensorChannel dR (channelPower N₀ n)) ρ)
                       (applyDensity (idTensorChannel dR (channelPower (idChannel dA) n)) ρ) := by
        let mkOut (Φ : QuantumChannel (dA ^ n) (dA ^ n)) : DensityMatrix (dE * (dR * dA ^ n)) :=
          ⟨Matrix.submatrix (applyDensity (idTensorChannel (dE * dR) Φ) (pureState u hu)).mat eB eB,
           (applyDensity (idTensorChannel (dE * dR) Φ) (pureState u hu)).posSemidef.submatrix _,
           by
             change ∑ i : Fin (dE * (dR * dA ^ n)),
               (applyDensity (idTensorChannel (dE * dR) Φ) (pureState u hu)).mat (eB i) (eB i) = 1
             rw [Equiv.sum_comp eB (fun x => (applyDensity (idTensorChannel (dE * dR) Φ) (pureState u hu)).mat x x)]
             exact (applyDensity (idTensorChannel (dE * dR) Φ) (pureState u hu)).trace_one⟩
        have hfid_eq : rootFidelity (applyDensity (idTensorChannel (dE * dR) (channelPower N₀ n)) (pureState u hu))
            (applyDensity (idTensorChannel (dE * dR) (channelPower (idChannel dA) n)) (pureState u hu)) =
            rootFidelity (mkOut (channelPower N₀ n)) (mkOut (channelPower (idChannel dA) n)) := by
          let U : Matrix (Fin (dE * (dR * dA ^ n))) (Fin ((dE * dR) * dA ^ n)) ℂ :=
            Matrix.of fun i j => if eB i = j then 1 else 0
          have hUL : Uᴴ * U = 1 := by
            ext i j; simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
            rw [Finset.sum_eq_single (eB.symm i)]
            · by_cases h : i = j <;> simp [h]
            · intro k _ hk; have : eB k ≠ i := fun h => hk (by rw [← h, Equiv.symm_apply_apply]); simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hsub : ∀ (M : Matrix (Fin ((dE * dR) * dA ^ n)) (Fin ((dE * dR) * dA ^ n)) ℂ),
              Matrix.submatrix M eB eB = U * M * Uᴴ := fun M => by
            ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply, U, Matrix.conjTranspose_apply, Matrix.of_apply]
            rw [Finset.sum_eq_single (eB j)]
            · rw [Finset.sum_eq_single (eB i)]
              · simp
              · intro a _ ha; simp [Ne.symm ha]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro b _ hb; simp [Ne.symm hb]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hsq : ∀ Φ : QuantumChannel (dA ^ n) (dA ^ n),
              CFC.sqrt (applyDensity (idTensorChannel (dE * dR) Φ) (pureState u hu)).mat *
              (CFC.sqrt (applyDensity (idTensorChannel (dE * dR) Φ) (pureState u hu)).mat)ᴴ =
              (applyDensity (idTensorChannel (dE * dR) Φ) (pureState u hu)).mat := fun Φ => by
            rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq,
              CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr (applyDensity _ _).posSemidef)]
          have hout : ∀ Φ : QuantumChannel (dA ^ n) (dA ^ n),
              (U * CFC.sqrt (applyDensity (idTensorChannel (dE * dR) Φ) (pureState u hu)).mat) *
              (U * CFC.sqrt (applyDensity (idTensorChannel (dE * dR) Φ) (pureState u hu)).mat)ᴴ =
              (mkOut Φ).mat := fun Φ => by
            rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt _), hsq Φ, ← Matrix.mul_assoc]
            exact (hsub _).symm
          rw [rootFidelity_eq_traceNorm_purification (mkOut _) (mkOut _) _ _ (hout _) (hout _),
              rootFidelity_eq_traceNorm_purification _ _ _ _ (hsq _) (hsq _)]
          congr 1; rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hUL, Matrix.one_mul]
        have hpt_out : ∀ Φ : QuantumChannel (dA ^ n) (dA ^ n),
            partialTraceA (mkOut Φ).mat = (applyDensity (idTensorChannel dR Φ) ρ).mat := fun Φ => by
          ext x y
          obtain ⟨r₁, b₁, rfl⟩ : ∃ r₁ b₁, x = finProdFinEquiv (r₁, b₁) :=
            ⟨(finProdFinEquiv.symm x).1, (finProdFinEquiv.symm x).2, (finProdFinEquiv.apply_symm_apply x).symm⟩
          obtain ⟨r₂, b₂, rfl⟩ : ∃ r₂ b₂, y = finProdFinEquiv (r₂, b₂) :=
            ⟨(finProdFinEquiv.symm y).1, (finProdFinEquiv.symm y).2, (finProdFinEquiv.apply_symm_apply y).symm⟩
          have hterm : ∀ k : Fin Φ.numKraus,
              ∑ q : Fin dE,
                (kronMat (1 : Matrix (Fin (dE * dR)) (Fin (dE * dR)) ℂ) (Φ.kraus k) * vecOuter u u *
                  (kronMat (1 : Matrix (Fin (dE * dR)) (Fin (dE * dR)) ℂ) (Φ.kraus k))ᴴ)
                  (eB (finProdFinEquiv (q, finProdFinEquiv (r₁, b₁))))
                  (eB (finProdFinEquiv (q, finProdFinEquiv (r₂, b₂)))) =
              (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (Φ.kraus k) * ρ.mat *
                (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (Φ.kraus k))ᴴ)
                  (finProdFinEquiv (r₁, b₁)) (finProdFinEquiv (r₂, b₂)) := fun k => by
            have heB_app : ∀ (q : Fin dE) (r : Fin dR) (b : Fin (dA ^ n)),
                eB (finProdFinEquiv (q, finProdFinEquiv (r, b))) = finProdFinEquiv (finProdFinEquiv (q, r), b) := by
              intro q r b; simp [eB]
            have hcollapse : ∀ {d₁ d₂ : ℕ} (K : Matrix (Fin d₂) (Fin d₂) ℂ) (M : Matrix (Fin (d₁ * d₂)) (Fin (d₁ * d₂)) ℂ)
                (p₁ p₂ : Fin d₁) (q₁ q₂ : Fin d₂),
                (kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) K * M * (kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) K)ᴴ)
                  (finProdFinEquiv (p₁, q₁)) (finProdFinEquiv (p₂, q₂)) =
                ∑ a₂ : Fin d₂, ∑ a₁ : Fin d₂,
                  K q₁ a₁ * M (finProdFinEquiv (p₁, a₁)) (finProdFinEquiv (p₂, a₂)) * star (K q₂ a₂) := by
              intro d₁ d₂ K M p₁ p₂ q₁ q₂
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
              rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single p₂]
              · refine Finset.sum_congr rfl fun a₂ _ => ?_
                rw [kronMat_finProdFinEquiv, Matrix.one_apply_eq, one_mul, ← Equiv.sum_comp finProdFinEquiv,
                  Fintype.sum_prod_type, Finset.sum_eq_single p₁]
                · rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun a₁ _ => by rw [kronMat_finProdFinEquiv, Matrix.one_apply_eq, one_mul]
                · intro z _ hz; apply Finset.sum_eq_zero; intro a₁ _
                  rw [kronMat_finProdFinEquiv, Matrix.one_apply_ne (Ne.symm hz), zero_mul, zero_mul]
                · intro h0; exact absurd (Finset.mem_univ _) h0
              · intro z _ hz; apply Finset.sum_eq_zero; intro a₂ _
                rw [kronMat_finProdFinEquiv, Matrix.one_apply_ne (Ne.symm hz), zero_mul, star_zero, mul_zero]
              · intro h0; exact absurd (Finset.mem_univ _) h0
            simp_rw [heB_app, hcollapse]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₂ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₁ _ => ?_
            rw [← hpt_u0]
            simp only [partialTraceA, vecOuter, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [finProdFinEquiv_eq_mk, finProdFinEquiv_eq_mk]
            have he1 : eB.symm (finProdFinEquiv (finProdFinEquiv (q, r₁), a₁)) = finProdFinEquiv (q, finProdFinEquiv (r₁, a₁)) := by
              rw [← heB_app, Equiv.symm_apply_apply]
            have he2 : eB.symm (finProdFinEquiv (finProdFinEquiv (q, r₂), a₂)) = finProdFinEquiv (q, finProdFinEquiv (r₂, a₂)) := by
              rw [← heB_app, Equiv.symm_apply_apply]
            simp only [u, he1, he2]
          change ∑ q : Fin dE, (∑ k : Fin Φ.numKraus,
            (kronMat (1 : Matrix (Fin (dE * dR)) (Fin (dE * dR)) ℂ) (Φ.kraus k) * vecOuter u u *
              (kronMat (1 : Matrix (Fin (dE * dR)) (Fin (dE * dR)) ℂ) (Φ.kraus k))ᴴ))
              (eB ⟨q.1 * (dR * dA ^ n) + (finProdFinEquiv (r₁, b₁)).1, _⟩)
              (eB ⟨q.1 * (dR * dA ^ n) + (finProdFinEquiv (r₂, b₂)).1, _⟩) =
            (∑ k : Fin Φ.numKraus,
              (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (Φ.kraus k) * ρ.mat *
                (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (Φ.kraus k))ᴴ))
                (finProdFinEquiv (r₁, b₁)) (finProdFinEquiv (r₂, b₂))
          simp only [Matrix.sum_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp_rw [finProdFinEquiv_eq_mk]
          exact hterm k
        rw [hfid_eq]
        have hdp := rootFidelity_data_processing_partialTraceA (mkOut (channelPower N₀ n)) (mkOut (channelPower (idChannel dA) n))
        have h0 : (⟨partialTraceA (mkOut (channelPower N₀ n)).mat, partialTraceA_posSemidef (mkOut _).posSemidef,
            by rw [partialTraceA_trace, (mkOut _).trace_one]⟩ : DensityMatrix (dR * dA ^ n)) =
            applyDensity (idTensorChannel dR (channelPower N₀ n)) ρ := by
          cases h : applyDensity (idTensorChannel dR (channelPower N₀ n)) ρ
          congr 1; simpa [h] using hpt_out (channelPower N₀ n)
        have h1 : (⟨partialTraceA (mkOut (channelPower (idChannel dA) n)).mat, partialTraceA_posSemidef (mkOut _).posSemidef,
            by rw [partialTraceA_trace, (mkOut _).trace_one]⟩ : DensityMatrix (dR * dA ^ n)) =
            applyDensity (idTensorChannel dR (channelPower (idChannel dA) n)) ρ := by
          cases h : applyDensity (idTensorChannel dR (channelPower (idChannel dA) n)) ρ
          congr 1; simpa [h] using hpt_out (channelPower (idChannel dA) n)
        rw [h0, h1] at hdp; exact hdp
      exact hcf_le.trans hdp_u
    have hcf_sq : channelRootFidelity (channelPower N₀ n) (channelPower (idChannel dA) n) ^ 2 = parallelOverlapInf N₀ n := by
      rw [(theorem1_channelFidelity hdAn_pos (channelPower N₀ n) (channelPower (idChannel dA) n)).1]
      -- Each `traceNorm (transferMap (N₀^⊗n) (id^⊗n) τ.mat) ^ 2 = ∑ ω |Tr(τ K_ω)|^2`
      have htn_sq : ∀ σ : DensityMatrix (dA ^ n),
          traceNorm (transferMap (channelPower N₀ n) (channelPower (idChannel dA) n) σ.mat) =
          Real.sqrt (∑ ω : Fin (channelPower N₀ n).numKraus, ‖(σ.mat * (channelPower N₀ n).kraus ω).trace‖ ^ 2) := by
        intro σ
        -- `transferMap (channelPower N₀ n) (channelPower (idChannel dA) n) σ.mat` is a `1 × r` matrix
        -- whose entries are `(K_ωᴴ * 1 * σ).trace = star (σ * K_ω).trace`
        have h1 := transferMap_id_traceNorm_sq (channelPower N₀ n) σ.mat
        have hmat_eq : traceNorm (transferMap (channelPower N₀ n) (channelPower (idChannel dA) n) σ.mat) =
            traceNorm (transferMap (channelPower N₀ n) (idChannel (dA ^ n)) σ.mat) := by
          let e : Fin (channelPower (idChannel dA) n).numKraus ≃ Fin (idChannel (dA ^ n)).numKraus :=
            finCongr hid_num
          have hsq : (transferMap (channelPower N₀ n) (channelPower (idChannel dA) n) σ.mat)ᴴ *
              transferMap (channelPower N₀ n) (channelPower (idChannel dA) n) σ.mat =
              (transferMap (channelPower N₀ n) (idChannel (dA ^ n)) σ.mat)ᴴ *
              transferMap (channelPower N₀ n) (idChannel (dA ^ n)) σ.mat := by
            ext k₁ k₂
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, transferMap, Matrix.of_apply]
            rw [← Equiv.sum_comp e]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hid_kr j]; simp [idChannel]
          unfold traceNorm; rw [hsq]
        rw [hmat_eq]
        have hsq' : traceNorm (transferMap (channelPower N₀ n) (idChannel (dA ^ n)) σ.mat) ^ 2 =
            ∑ ω : Fin (channelPower N₀ n).numKraus, ‖(σ.mat * (channelPower N₀ n).kraus ω).trace‖ ^ 2 := by
          rw [h1, σ.posSemidef.isHermitian.eq]; rfl
        rw [← hsq', Real.sqrt_sq (traceNorm_nonneg _)]
      -- `sInf { √v | v ∈ S } ^ 2 = sInf S` for `S ⊆ [0, ∞)`
      set S : Set ℝ := { r : ℝ | ∃ σ : DensityMatrix (dA ^ n),
        r = ∑ ω : Fin (channelPower N₀ n).numKraus, ‖(σ.mat * (channelPower N₀ n).kraus ω).trace‖ ^ 2 }
      have hS_ne : S.Nonempty := ⟨_, τ0, rfl⟩
      have hS_nn : ∀ v ∈ S, 0 ≤ v := by rintro _ ⟨σ, rfl⟩; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hset : { f : ℝ | ∃ σ : DensityMatrix (dA ^ n),
          f = traceNorm (transferMap (channelPower N₀ n) (channelPower (idChannel dA) n) σ.mat) } =
          Real.sqrt '' S := by
        ext f; constructor
        · rintro ⟨σ, rfl⟩; exact ⟨_, ⟨σ, rfl⟩, (htn_sq σ).symm⟩
        · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩; exact ⟨σ, (htn_sq σ).symm⟩
      rw [hset]
      have hinf_eq : sInf (Real.sqrt '' S) = Real.sqrt (sInf S) := by
        apply le_antisymm
        · have hbdd_sq : BddBelow (Real.sqrt '' S) := ⟨0, by rintro _ ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _⟩
          have hnn_lhs : 0 ≤ sInf (Real.sqrt '' S) := Real.sInf_nonneg (by rintro _ ⟨_, _, rfl⟩; exact Real.sqrt_nonneg _)
          rw [← Real.sqrt_sq hnn_lhs]
          exact Real.sqrt_le_sqrt (le_csInf hS_ne fun v hv => by
            have hle := csInf_le hbdd_sq ⟨v, hv, rfl⟩
            have := pow_le_pow_left₀ hnn_lhs hle 2
            rwa [Real.sq_sqrt (hS_nn v hv)] at this)
        · apply le_csInf (hS_ne.image _)
          rintro _ ⟨v, hv, rfl⟩
          exact Real.sqrt_le_sqrt (csInf_le ⟨0, hS_nn⟩ hv)
      rw [hinf_eq, Real.sq_sqrt (Real.sInf_nonneg hS_nn)]; rfl
    have hfg := (fuchs_van_de_graaf (applyDensity (idTensorChannel dR (channelPower N₀ n)) ρ)
                                    (applyDensity (idTensorChannel dR (channelPower (idChannel dA) n)) ρ))
    have hfid_nn : 0 ≤ channelRootFidelity (channelPower N₀ n) (channelPower (idChannel dA) n) :=
      Real.sInf_nonneg fun _ ⟨_, _, _, _, h⟩ => h ▸ rootFidelity_nonneg _ _
    have hsq_le : parallelOverlapInf N₀ n ≤
        rootFidelity (applyDensity (idTensorChannel dR (channelPower N₀ n)) ρ)
                     (applyDensity (idTensorChannel dR (channelPower (idChannel dA) n)) ρ) ^ 2 := by
      rw [← hcf_sq]; exact pow_le_pow_left₀ hfid_nn hfid_ge 2
    have hlb' := hfg.1.trans hfg.2.1
    change (1 / 4 : ℝ) * parallelOverlapInf N₀ n ≤
      helstromError (applyDensity (idTensorChannel dR (channelPower N₀ n)) ρ)
                    (applyDensity (idTensorChannel dR (channelPower (idChannel dA) n)) ρ)
    linarith
  exact ⟨hL0, hL1, hlb, hub⟩

/-- Submultiplicativity of `parallelOverlapInf`: `L_par(m + n) ≤ L_par(m) * L_par(n)`. -/
lemma parallelOverlapInf_submul {dA : ℕ} (hdA : 0 < dA) (N₀ : QuantumChannel dA dA) (m n : ℕ) :
    parallelOverlapInf N₀ (m + n) ≤ parallelOverlapInf N₀ m * parallelOverlapInf N₀ n := by
  have hdAm : 0 < dA ^ m := pow_pos hdA m
  have hdAn : 0 < dA ^ n := pow_pos hdA n
  -- First show `∀ τ₁ τ₂, parallelOverlapInf N₀ (m + n) ≤ L(τ₁) * L(τ₂)` via `τ = τ₁ ⊗ τ₂`
  have hprod : ∀ (τ₁ : DensityMatrix (dA ^ m)) (τ₂ : DensityMatrix (dA ^ n)),
      parallelOverlapInf N₀ (m + n) ≤
        (∑ ω₁ : Fin (channelPower N₀ m).numKraus, ‖(τ₁.mat * (channelPower N₀ m).kraus ω₁).trace‖ ^ 2) *
        (∑ ω₂ : Fin (channelPower N₀ n).numKraus, ‖(τ₂.mat * (channelPower N₀ n).kraus ω₂).trace‖ ^ 2) := by
    intro τ₁ τ₂
    -- Reindex `dA ^ m * dA ^ n ≃ dA ^ (m + n)` and `channelPower N₀ (m + n)` Kraus operators
    -- Prove by induction on `n` that `channelPower N₀ (m + n)` Kraus operators are `kronMat K₁ K₂` up to `e : Fin (dA ^ m * dA ^ n) ≃ Fin (dA ^ (m + n))`!
    have hpow_split : ∀ k : ℕ, ∃ (eK : Fin ((channelPower N₀ m).numKraus * (channelPower N₀ k).numKraus) ≃
        Fin (channelPower N₀ (m + k)).numKraus)
        (eD : Fin (dA ^ m * dA ^ k) ≃ Fin (dA ^ (m + k))),
        ∀ (ω₁ : Fin (channelPower N₀ m).numKraus) (ω₂ : Fin (channelPower N₀ k).numKraus),
          Matrix.submatrix ((channelPower N₀ (m + k)).kraus (eK (finProdFinEquiv (ω₁, ω₂)))) eD eD =
            kronMat ((channelPower N₀ m).kraus ω₁) ((channelPower N₀ k).kraus ω₂) := by
      intro k; induction k with
      | zero =>
        refine ⟨finCongr (by simp [channelPower, idChannel]), finCongr (by simp), fun ω₁ ω₂ => ?_⟩
        ext i j
        obtain ⟨i₁, i₂, rfl⟩ : ∃ i₁ i₂, i = finProdFinEquiv (i₁, i₂) :=
          ⟨(finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2, (finProdFinEquiv.apply_symm_apply i).symm⟩
        obtain ⟨j₁, j₂, rfl⟩ : ∃ j₁ j₂, j = finProdFinEquiv (j₁, j₂) :=
          ⟨(finProdFinEquiv.symm j).1, (finProdFinEquiv.symm j).2, (finProdFinEquiv.apply_symm_apply j).symm⟩
        have hi2 : i₂ = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp (by simpa using i₂.2))
        have hj2 : j₂ = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp (by simpa using j₂.2))
        have hω₂ : ω₂ = ⟨0, by simp [channelPower, idChannel]⟩ := Fin.ext (Nat.lt_one_iff.mp (by simpa [channelPower, idChannel] using ω₂.2))
        subst hi2 hj2 hω₂
        have heD : ∀ x : Fin (dA ^ m),
            (finCongr (by simp) : Fin (dA ^ m * dA ^ 0) ≃ Fin (dA ^ (m + 0))) (finProdFinEquiv (x, ⟨0, by simp⟩)) = x := fun x => by
          apply Fin.ext
          simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, Fin.val_zero, add_zero, pow_zero, mul_one]; omega
        have heK : (finCongr (by simp [channelPower, idChannel]) :
            Fin ((channelPower N₀ m).numKraus * (channelPower N₀ 0).numKraus) ≃ Fin (channelPower N₀ (m + 0)).numKraus)
            (finProdFinEquiv (ω₁, ⟨0, by simp [channelPower, idChannel]⟩)) = ω₁ := by
          apply Fin.ext
          simp only [finCongr_apply, Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, Fin.val_zero, add_zero]
          simp [channelPower, idChannel]
        rw [Matrix.submatrix_apply, heD, heD, heK, kronMat_finProdFinEquiv]
        change (channelPower N₀ m).kraus ω₁ i₁ j₁ = (channelPower N₀ m).kraus ω₁ i₁ j₁ * (1 : Matrix (Fin (dA ^ 0)) (Fin (dA ^ 0)) ℂ) ⟨0, by simp⟩ ⟨0, by simp⟩
        rw [Matrix.one_apply_eq, mul_one]
      | succ k ih =>
        obtain ⟨eK, eD, hih⟩ := ih
        let eK' : Fin ((channelPower N₀ m).numKraus * ((channelPower N₀ k).numKraus * N₀.numKraus)) ≃
            Fin ((channelPower N₀ (m + k)).numKraus * N₀.numKraus) :=
          (finProdFinEquiv.symm.trans
            (((Equiv.refl _).prodCongr finProdFinEquiv.symm).trans
              ((Equiv.prodAssoc _ _ _).symm.trans
                ((finProdFinEquiv.trans eK).prodCongr (Equiv.refl _))))).trans finProdFinEquiv
        let eD' : Fin (dA ^ m * (dA ^ k * dA)) ≃ Fin (dA ^ (m + k) * dA) :=
          (finProdFinEquiv.symm.trans
            (((Equiv.refl _).prodCongr finProdFinEquiv.symm).trans
              ((Equiv.prodAssoc _ _ _).symm.trans
                ((finProdFinEquiv.trans eD).prodCongr (Equiv.refl _))))).trans finProdFinEquiv
        refine ⟨eK', eD', fun ω₁ ω₂ => ?_⟩
        obtain ⟨ω₂a, ω₂b, rfl⟩ : ∃ a b, ω₂ = finProdFinEquiv (a, b) :=
          ⟨(finProdFinEquiv.symm ω₂).1, (finProdFinEquiv.symm ω₂).2, (finProdFinEquiv.apply_symm_apply ω₂).symm⟩
        ext i j
        obtain ⟨i₁, i₂, rfl⟩ : ∃ i₁ i₂, i = finProdFinEquiv (i₁, i₂) :=
          ⟨(finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2, (finProdFinEquiv.apply_symm_apply i).symm⟩
        obtain ⟨i₂a, i₂b, rfl⟩ : ∃ a b, i₂ = finProdFinEquiv (a, b) :=
          ⟨(finProdFinEquiv.symm i₂).1, (finProdFinEquiv.symm i₂).2, (finProdFinEquiv.apply_symm_apply i₂).symm⟩
        obtain ⟨j₁, j₂, rfl⟩ : ∃ j₁ j₂, j = finProdFinEquiv (j₁, j₂) :=
          ⟨(finProdFinEquiv.symm j).1, (finProdFinEquiv.symm j).2, (finProdFinEquiv.apply_symm_apply j).symm⟩
        obtain ⟨j₂a, j₂b, rfl⟩ : ∃ a b, j₂ = finProdFinEquiv (a, b) :=
          ⟨(finProdFinEquiv.symm j₂).1, (finProdFinEquiv.symm j₂).2, (finProdFinEquiv.apply_symm_apply j₂).symm⟩
        have heK'_app : eK' (finProdFinEquiv (ω₁, finProdFinEquiv (ω₂a, ω₂b))) =
            finProdFinEquiv (eK (finProdFinEquiv (ω₁, ω₂a)), ω₂b) := by simp [eK']
        have heD'_i : eD' (finProdFinEquiv (i₁, finProdFinEquiv (i₂a, i₂b))) =
            finProdFinEquiv (eD (finProdFinEquiv (i₁, i₂a)), i₂b) := by simp [eD']
        have heD'_j : eD' (finProdFinEquiv (j₁, finProdFinEquiv (j₂a, j₂b))) =
            finProdFinEquiv (eD (finProdFinEquiv (j₁, j₂a)), j₂b) := by simp [eD']
        have hih_ij := congrFun (congrFun (hih ω₁ ω₂a) (finProdFinEquiv (i₁, i₂a))) (finProdFinEquiv (j₁, j₂a))
        rw [Matrix.submatrix_apply, kronMat_finProdFinEquiv] at hih_ij
        rw [Matrix.submatrix_apply]
        have h1 : (channelPower N₀ (m + (k + 1))).kraus (eK' (finProdFinEquiv (ω₁, finProdFinEquiv (ω₂a, ω₂b))))
            (eD' (finProdFinEquiv (i₁, finProdFinEquiv (i₂a, i₂b))))
            (eD' (finProdFinEquiv (j₁, finProdFinEquiv (j₂a, j₂b)))) =
          kronMat ((channelPower N₀ (m + k)).kraus (eK (finProdFinEquiv (ω₁, ω₂a)))) (N₀.kraus ω₂b)
            (finProdFinEquiv (eD (finProdFinEquiv (i₁, i₂a)), i₂b))
            (finProdFinEquiv (eD (finProdFinEquiv (j₁, j₂a)), j₂b)) := by
          change kronMat ((channelPower N₀ (m + k)).kraus (finProdFinEquiv.symm (eK' (finProdFinEquiv (ω₁, finProdFinEquiv (ω₂a, ω₂b))))).1)
            (N₀.kraus (finProdFinEquiv.symm (eK' (finProdFinEquiv (ω₁, finProdFinEquiv (ω₂a, ω₂b))))).2)
            (eD' (finProdFinEquiv (i₁, finProdFinEquiv (i₂a, i₂b))))
            (eD' (finProdFinEquiv (j₁, finProdFinEquiv (j₂a, j₂b)))) = _
          rw [heK'_app, Equiv.symm_apply_apply, heD'_i, heD'_j]
        have h2 : kronMat ((channelPower N₀ m).kraus ω₁)
            ((channelPower N₀ (k + 1)).kraus (finProdFinEquiv (ω₂a, ω₂b)))
            (finProdFinEquiv (i₁, finProdFinEquiv (i₂a, i₂b)))
            (finProdFinEquiv (j₁, finProdFinEquiv (j₂a, j₂b))) =
          (channelPower N₀ m).kraus ω₁ i₁ j₁ *
            kronMat ((channelPower N₀ k).kraus ω₂a) (N₀.kraus ω₂b)
              (finProdFinEquiv (i₂a, i₂b)) (finProdFinEquiv (j₂a, j₂b)) := by
          rw [kronMat_finProdFinEquiv]
          change _ = (channelPower N₀ m).kraus ω₁ i₁ j₁ * _
          congr 1
          simp only [channelPower, tensorChannel, Equiv.symm_apply_apply]
          erw [kronMat_finProdFinEquiv, kronMat_finProdFinEquiv]
        erw [h1, h2]
        rw [kronMat_finProdFinEquiv, kronMat_finProdFinEquiv, hih_ij, mul_assoc]
    obtain ⟨eK, eD, heK_eq⟩ := hpow_split n
    let τ : DensityMatrix (dA ^ (m + n)) :=
      ⟨Matrix.submatrix (kronMat τ₁.mat τ₂.mat) eD.symm eD.symm,
       (kronMat_posSemidef τ₁.posSemidef τ₂.posSemidef).submatrix _,
       by
         simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
         rw [← Equiv.sum_comp eD, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
         simp only [Equiv.symm_apply_apply, kronMat_finProdFinEquiv]
         rw [← Finset.sum_mul_sum]
         exact by rw [show ∑ i, τ₁.mat i i = τ₁.mat.trace from rfl,
                      show ∑ j, τ₂.mat j j = τ₂.mat.trace from rfl, τ₁.trace_one, τ₂.trace_one, mul_one]⟩
    have hbdd_L : BddBelow { r : ℝ | ∃ σ : DensityMatrix (dA ^ (m + n)),
        r = ∑ ω : Fin (channelPower N₀ (m + n)).numKraus, ‖(σ.mat * (channelPower N₀ (m + n)).kraus ω).trace‖ ^ 2 } := by
      refine ⟨0, ?_⟩; rintro _ ⟨σ, rfl⟩; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hle : parallelOverlapInf N₀ (m + n) ≤
        ∑ ω : Fin (channelPower N₀ (m + n)).numKraus, ‖(τ.mat * (channelPower N₀ (m + n)).kraus ω).trace‖ ^ 2 :=
      csInf_le hbdd_L ⟨τ, rfl⟩
    refine hle.trans (le_of_eq ?_)
    rw [← Equiv.sum_comp eK, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun ω₁ _ => Finset.sum_congr rfl fun ω₂ _ => ?_
    have htr_eq : (τ.mat * (channelPower N₀ (m + n)).kraus (eK (finProdFinEquiv (ω₁, ω₂)))).trace =
        (τ₁.mat * (channelPower N₀ m).kraus ω₁).trace * (τ₂.mat * (channelPower N₀ n).kraus ω₂).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, τ, Matrix.submatrix_apply]
      rw [← Equiv.sum_comp eD]
      have hinner : ∀ x : Fin (dA ^ m * dA ^ n),
          ∑ y : Fin (dA ^ (m + n)), kronMat τ₁.mat τ₂.mat (eD.symm (eD x)) (eD.symm y) *
            (channelPower N₀ (m + n)).kraus (eK (finProdFinEquiv (ω₁, ω₂))) y (eD x) =
          ∑ y : Fin (dA ^ m * dA ^ n), kronMat τ₁.mat τ₂.mat x y *
            kronMat ((channelPower N₀ m).kraus ω₁) ((channelPower N₀ n).kraus ω₂) y x := fun x => by
        rw [← Equiv.sum_comp eD]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [Equiv.symm_apply_apply]
        congr 1
        exact congrFun (congrFun (heK_eq ω₁ ω₂) y) x
      simp_rw [hinner]
      have hmat : ∑ x : Fin (dA ^ m * dA ^ n), ∑ y : Fin (dA ^ m * dA ^ n),
          kronMat τ₁.mat τ₂.mat x y * kronMat ((channelPower N₀ m).kraus ω₁) ((channelPower N₀ n).kraus ω₂) y x =
          (kronMat τ₁.mat τ₂.mat * kronMat ((channelPower N₀ m).kraus ω₁) ((channelPower N₀ n).kraus ω₂)).trace := rfl
      rw [hmat, kronMat_mul]
      simp only [Matrix.trace, Matrix.diag]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp only [kronMat_finProdFinEquiv]
      rw [← Finset.sum_mul_sum]; rfl
    rw [htr_eq, norm_mul, mul_pow]
  -- Take infimum over `τ₁` and `τ₂`
  let τ0m : DensityMatrix (dA ^ m) :=
    ⟨((1 / (dA ^ m : ℝ) : ℝ) : ℂ) • 1,
     Matrix.PosSemidef.smul Matrix.PosSemidef.one
       (Complex.le_def.mpr ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; positivity,
         by simp only [Complex.zero_im, Complex.ofReal_im]⟩),
     by simp [Matrix.trace_smul]; field_simp [show ((dA : ℂ) ^ m) ≠ 0 from pow_ne_zero _ (Nat.cast_ne_zero.mpr hdA.ne')]⟩
  let τ0n : DensityMatrix (dA ^ n) :=
    ⟨((1 / (dA ^ n : ℝ) : ℝ) : ℂ) • 1,
     Matrix.PosSemidef.smul Matrix.PosSemidef.one
       (Complex.le_def.mpr ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; positivity,
         by simp only [Complex.zero_im, Complex.ofReal_im]⟩),
     by simp [Matrix.trace_smul]; field_simp [show ((dA : ℂ) ^ n) ≠ 0 from pow_ne_zero _ (Nat.cast_ne_zero.mpr hdA.ne')]⟩
  have h1 : ∀ τ₁ : DensityMatrix (dA ^ m),
      parallelOverlapInf N₀ (m + n) ≤
        (∑ ω₁, ‖(τ₁.mat * (channelPower N₀ m).kraus ω₁).trace‖ ^ 2) * parallelOverlapInf N₀ n := by
    intro τ₁
    set c₁ := ∑ ω₁ : Fin (channelPower N₀ m).numKraus, ‖(τ₁.mat * (channelPower N₀ m).kraus ω₁).trace‖ ^ 2
    by_cases hc₁ : c₁ = 0
    · have h0 : parallelOverlapInf N₀ (m + n) ≤ c₁ * _ := hprod τ₁ τ0n
      rw [hc₁, zero_mul] at h0; rw [hc₁, zero_mul]; exact h0
    · have hc₁_pos : 0 < c₁ := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm hc₁)
      rw [← div_le_iff₀' hc₁_pos]
      unfold parallelOverlapInf
      refine le_csInf ⟨_, τ0n, rfl⟩ ?_
      rintro _ ⟨τ₂, rfl⟩
      exact (div_le_iff₀' hc₁_pos).mpr (hprod τ₁ τ₂)
  by_cases hLn : parallelOverlapInf N₀ n = 0
  · have h0 := h1 τ0m; rw [hLn, mul_zero] at h0; rw [hLn, mul_zero]; exact h0
  · have hLn_pos : 0 < parallelOverlapInf N₀ n :=
      lt_of_le_of_ne (parallelError_bounds_parallelOverlapInf hdA N₀ n).1 (Ne.symm hLn)
    rw [← div_le_iff₀ hLn_pos]
    unfold parallelOverlapInf
    refine le_csInf ⟨_, τ0m, rfl⟩ ?_
    rintro _ ⟨τ₁, rfl⟩
    exact (div_le_iff₀ hLn_pos).mpr (h1 τ₁)

-- Helper: `kronMat A B` applied to `finProdFinEquiv` indices
private lemma kronMat_finProd' {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ)
    (r₁ : Fin m₁) (a₁ : Fin m₂) (r₂ : Fin n₁) (a₂ : Fin n₂) :
    kronMat A B (finProdFinEquiv (r₁, a₁)) (finProdFinEquiv (r₂, a₂)) = A r₁ r₂ * B a₁ a₂ := by
  have h1 : r₁.1 * m₂ + a₁.1 < m₁ * m₂ := by nlinarith [r₁.2, a₁.2]
  have h2 : r₂.1 * n₂ + a₂.1 < n₁ * n₂ := by nlinarith [r₂.2, a₂.2]
  rw [← finProdFinEquiv_eq_mk r₁ a₁ h1, ← finProdFinEquiv_eq_mk r₂ a₂ h2]
  exact kronMat_entry A B r₁ a₁ r₂ a₂ h1 h2

/-- Helper: permutation matrix `U_e i j = if e i = j then 1 else 0` is unitary (`U_eᴴ * U_e = 1`)
    and acts by `(U_e.mulVec v) i = v (e i)`. -/
private lemma permMat_unitary {m n : ℕ} (e : Fin m ≃ Fin n) :
    let U : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i j => if e i = j then 1 else 0
    Uᴴ * U = 1 ∧ ∀ (v : Fin n → ℂ) (i : Fin m), U.mulVec v i = v (e i) := by
  intro U
  refine ⟨?_, fun v i => ?_⟩
  · ext a b
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm a)]
    · by_cases h : a = b <;> simp [h, Ne.symm]
    · intro k _ hk; have : e k ≠ a := fun h => hk (by rw [← h, Equiv.symm_apply_apply]); simp [this]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  · simp only [U, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_eq_single (e i)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro h0; exact absurd (Finset.mem_univ _) h0

/-- Helper: `(kronMat A B).mulVec` on a product vector `v (finProdFinEquiv (i, j)) = u i * w j`. -/
private lemma kronMat_mulVec_prod {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℂ) (B : Matrix (Fin m₂) (Fin n₂) ℂ)
    (u : Fin n₁ → ℂ) (w : Fin n₂ → ℂ) (v : Fin (n₁ * n₂) → ℂ)
    (hv : ∀ i j, v (finProdFinEquiv (i, j)) = u i * w j) (i : Fin m₁) (j : Fin m₂) :
    (kronMat A B).mulVec v (finProdFinEquiv (i, j)) = A.mulVec u i * B.mulVec w j := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [kronMat_finProd', hv a b]; ring

/-- Tensoring a `PurifiedAdaptive` strategy on the right with a fixed unit spectator `w : Fin dW → ℂ`. -/
lemma exists_tensorRight_purifiedAdaptive {dA dW : ℕ} (hdW : 0 < dW) (w : Fin dW → ℂ) (hw : vecNormSq w = 1) :
    ∀ {k dOut : ℕ} (Q : PurifiedAdaptive dA k dOut),
      ∃ (dOut' : ℕ) (Q' : PurifiedAdaptive dA k dOut') (e : Fin (dOut * dW) ≃ Fin dOut'),
        (∀ (A : Matrix (Fin dA) (Fin dA) ℂ) (i : Fin dOut) (j : Fin dW),
          Q'.evalOp A (e (finProdFinEquiv (i, j))) = Q.evalOp A i * w j) ∧
        (∀ (N₀ : QuantumChannel dA dA) (ω : Fin k → Fin N₀.numKraus) (i : Fin dOut) (j : Fin dW),
          Q'.evalString N₀.kraus ω (e (finProdFinEquiv (i, j))) = Q.evalString N₀.kraus ω i * w j) := by
  intro k dOut Q
  induction Q with
  | base dR hdR u hu =>
    let u' : Fin (dR * dW) → ℂ := fun idx => let p := finProdFinEquiv.symm idx; u p.1 * w p.2
    have hu' : vecNormSq u' = 1 := by
      unfold vecNormSq
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      simp_rw [u', Equiv.symm_apply_apply, norm_mul, mul_pow, ← Finset.mul_sum]
      have hw' : ∑ j : Fin dW, ‖w j‖ ^ 2 = 1 := hw
      have hu'' : ∑ i : Fin dR, ‖u i‖ ^ 2 = 1 := hu
      simp_rw [hw', mul_one, hu'']
    exact ⟨dR * dW, PurifiedAdaptive.base (dR * dW) (Nat.mul_pos hdR hdW) u' hu', Equiv.refl _,
      fun _ i j => by dsimp only [PurifiedAdaptive.evalOp, Equiv.refl_apply, u']; rw [Equiv.symm_apply_apply],
      fun _ _ i j => by dsimp only [PurifiedAdaptive.evalString, Equiv.refl_apply, u']; rw [Equiv.symm_apply_apply]⟩
  | step prev dR hdR V hV ih =>
    rename_i k dPrev
    obtain ⟨dPrev', Qprev', ePrev, hOp_prev, hStr_prev⟩ := ih
    let eL : Fin ((dR * dW) * dA) ≃ Fin ((dR * dA) * dW) :=
      (finProdFinEquiv.symm.trans
        ((finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans
          (((Equiv.prodAssoc _ _ _).trans
            ((Equiv.refl _).prodCongr (Equiv.prodComm _ _))).trans
            ((Equiv.prodAssoc _ _ _).symm.trans (finProdFinEquiv.prodCongr (Equiv.refl _)))))).trans finProdFinEquiv
    let UL : Matrix (Fin ((dR * dW) * dA)) (Fin ((dR * dA) * dW)) ℂ := Matrix.of fun i j => if eL i = j then 1 else 0
    let Uprev : Matrix (Fin (dPrev * dW)) (Fin dPrev') ℂ := Matrix.of fun i j => if ePrev i = j then 1 else 0
    let V' : Matrix (Fin ((dR * dW) * dA)) (Fin dPrev') ℂ := UL * kronMat V (1 : Matrix (Fin dW) (Fin dW) ℂ) * Uprev
    have hV' : V'ᴴ * V' = 1 := by
      dsimp [V']
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      calc Uprevᴴ * ((kronMat V (1 : Matrix (Fin dW) (Fin dW) ℂ))ᴴ * ULᴴ) *
            (UL * kronMat V (1 : Matrix (Fin dW) (Fin dW) ℂ) * Uprev)
          = Uprevᴴ * (((kronMat V (1 : Matrix (Fin dW) (Fin dW) ℂ))ᴴ *
              (ULᴴ * UL * kronMat V (1 : Matrix (Fin dW) (Fin dW) ℂ))) * Uprev) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [(permMat_unitary eL).1, Matrix.one_mul, kronMat_conjTranspose, Matrix.conjTranspose_one,
              kronMat_mul, hV, Matrix.one_mul, kronMat_one, Matrix.one_mul, (permMat_unitary ePrev).1]
    have heL_apply : ∀ (r : Fin dR) (a : Fin dA) (j : Fin dW),
        eL.symm (finProdFinEquiv (finProdFinEquiv (r, a), j)) = finProdFinEquiv (finProdFinEquiv (r, j), a) := by
      intro r a j; simp [eL]
    have hstep_mv : ∀ (A : Matrix (Fin dA) (Fin dA) ℂ) (v_p : Fin dPrev → ℂ) (v_p' : Fin dPrev' → ℂ),
        (∀ i j, v_p' (ePrev (finProdFinEquiv (i, j))) = v_p i * w j) →
        ∀ (i : Fin (dR * dA)) (j : Fin dW),
          ((kronMat (1 : Matrix (Fin (dR * dW)) (Fin (dR * dW)) ℂ) A).mulVec (V'.mulVec v_p'))
            (eL.symm (finProdFinEquiv (i, j))) =
          ((kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) A).mulVec (V.mulVec v_p)) i * w j := by
      intro A v_p v_p' hvp i j
      obtain ⟨r, a, rfl⟩ : ∃ r a, i = finProdFinEquiv (r, a) :=
        ⟨(finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2, (finProdFinEquiv.apply_symm_apply i).symm⟩
      rw [heL_apply]
      have hV'mv : ∀ (r' : Fin dR) (j' : Fin dW) (a' : Fin dA),
          V'.mulVec v_p' (finProdFinEquiv (finProdFinEquiv (r', j'), a')) =
          V.mulVec v_p (finProdFinEquiv (r', a')) * w j' := fun r' j' a' => by
        dsimp only [V']
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, (permMat_unitary eL).2]
        have heL_r : eL (finProdFinEquiv (finProdFinEquiv (r', j'), a')) =
            finProdFinEquiv (finProdFinEquiv (r', a'), j') := by simp [eL]
        rw [heL_r]
        have h1 := kronMat_mulVec_prod V (1 : Matrix (Fin dW) (Fin dW) ℂ) v_p w (Uprev.mulVec v_p')
          (fun p q => by rw [(permMat_unitary ePrev).2, hvp p q]) (finProdFinEquiv (r', a')) j'
        rwa [Matrix.one_mulVec] at h1
      simp only [Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single (finProdFinEquiv (r, j))]
      · rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single r]
        · rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [kronMat_finProd', kronMat_finProd', Matrix.one_apply_eq, Matrix.one_apply_eq, one_mul]
          change A a a' * (V'.mulVec v_p' (finProdFinEquiv (finProdFinEquiv (r, j), a'))) =
            A a a' * (V.mulVec v_p (finProdFinEquiv (r, a'))) * w j
          rw [hV'mv]; ring
        · intro r' _ hr'; apply Finset.sum_eq_zero; intro a' _
          rw [kronMat_finProd', Matrix.one_apply_ne (Ne.symm hr'), zero_mul, zero_mul]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro rj _ hrj; apply Finset.sum_eq_zero; intro a' _
        rw [kronMat_finProd', Matrix.one_apply_ne (Ne.symm hrj), zero_mul, zero_mul]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    refine ⟨(dR * dW) * dA, PurifiedAdaptive.step Qprev' (dR * dW) (Nat.mul_pos hdR hdW) V' hV', eL.symm, ?_, ?_⟩
    · intro A i j
      exact hstep_mv A (prev.evalOp A) (Qprev'.evalOp A) (hOp_prev A) i j
    · intro N₀ ω i j
      exact hstep_mv (N₀.kraus (ω (Fin.last k))) (prev.evalString N₀.kraus (fun t => ω t.castSucc))
        (Qprev'.evalString N₀.kraus (fun t => ω t.castSucc)) (hStr_prev N₀ (fun t => ω t.castSucc)) i j

/-- Concatenation of two purified adaptive strategies `P₁` (`m` queries) and `P₂` (`n` queries)
    into an `(m + n)`-query purified adaptive strategy with multiplicative overlap `L(P) = L(P₁) * L(P₂)`. -/
lemma exists_concat_purifiedAdaptive {dA m d₁ : ℕ} (P₁ : PurifiedAdaptive dA m d₁) :
    ∀ {n d₂ : ℕ} (P₂ : PurifiedAdaptive dA n d₂),
      ∃ (dOut : ℕ) (P : PurifiedAdaptive dA (m + n) dOut) (e : Fin (d₁ * d₂) ≃ Fin dOut),
        (∀ (A : Matrix (Fin dA) (Fin dA) ℂ) (i₁ : Fin d₁) (i₂ : Fin d₂),
          P.evalOp A (e (finProdFinEquiv (i₁, i₂))) = P₁.evalOp A i₁ * P₂.evalOp A i₂) ∧
        (∀ (N₀ : QuantumChannel dA dA) (ω : Fin (m + n) → Fin N₀.numKraus) (i₁ : Fin d₁) (i₂ : Fin d₂),
          P.evalString N₀.kraus ω (e (finProdFinEquiv (i₁, i₂))) =
            P₁.evalString N₀.kraus (fun k => ω (Fin.castAdd n k)) i₁ *
            P₂.evalString N₀.kraus (fun k => ω (Fin.natAdd m k)) i₂) := by
  intro n d₂ P₂
  induction P₂ with
  | base dR₂ hdR₂ u₂ hu₂ =>
    obtain ⟨dOut, P, e, hOp, hStr⟩ := exists_tensorRight_purifiedAdaptive hdR₂ u₂ hu₂ P₁
    refine ⟨dOut, P, e, hOp, fun N₀ ω i₁ i₂ => ?_⟩
    exact hStr N₀ ω i₁ i₂
  | step prev₂ dR₂ hdR₂ V₂ hV₂ ih =>
    rename_i n dPrev₂
    obtain ⟨dPrev', Pprev, ePrev, hOp_prev, hStr_prev⟩ := ih
    have hd₁_pos : 0 < d₁ := by
      by_contra h0; push Not at h0
      have h1 : d₁ = 0 := Nat.le_zero.mp h0
      have hn := P₁.evalOp_one_normSq
      unfold vecNormSq at hn
      have : ∑ i : Fin d₁, ‖P₁.evalOp 1 i‖ ^ 2 = 0 := by
        apply Finset.sum_eq_zero; intro i; exact absurd (lt_of_lt_of_eq i.2 h1) (Nat.not_lt_zero _)
      rw [this] at hn; norm_num at hn
    let eAssoc : Fin ((d₁ * dR₂) * dA) ≃ Fin (d₁ * (dR₂ * dA)) :=
      (finProdFinEquiv.symm.trans
        ((finProdFinEquiv.symm.prodCongr (Equiv.refl _)).trans
          ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr finProdFinEquiv)))).trans finProdFinEquiv
    let Uassoc : Matrix (Fin ((d₁ * dR₂) * dA)) (Fin (d₁ * (dR₂ * dA))) ℂ :=
      Matrix.of fun i j => if eAssoc i = j then 1 else 0
    let Uprev : Matrix (Fin (d₁ * dPrev₂)) (Fin dPrev') ℂ :=
      Matrix.of fun i j => if ePrev i = j then 1 else 0
    let V' : Matrix (Fin ((d₁ * dR₂) * dA)) (Fin dPrev') ℂ :=
      Uassoc * kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) V₂ * Uprev
    have hV' : V'ᴴ * V' = 1 := by
      dsimp [V']
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      calc Uprevᴴ * ((kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) V₂)ᴴ * Uassocᴴ) *
            (Uassoc * kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) V₂ * Uprev)
          = Uprevᴴ * (((kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) V₂)ᴴ *
              (Uassocᴴ * Uassoc * kronMat (1 : Matrix (Fin d₁) (Fin d₁) ℂ) V₂)) * Uprev) := by
            simp only [Matrix.mul_assoc]
        _ = 1 := by
            rw [(permMat_unitary eAssoc).1, Matrix.one_mul, kronMat_conjTranspose, Matrix.conjTranspose_one,
              kronMat_mul, Matrix.one_mul, hV₂, kronMat_one, Matrix.one_mul, (permMat_unitary ePrev).1]
    have heAssoc_symm : ∀ (i₁ : Fin d₁) (r₂ : Fin dR₂) (a : Fin dA),
        eAssoc.symm (finProdFinEquiv (i₁, finProdFinEquiv (r₂, a))) =
        finProdFinEquiv (finProdFinEquiv (i₁, r₂), a) := fun i₁ r₂ a => by simp [eAssoc]
    have hstep_mv : ∀ (A : Matrix (Fin dA) (Fin dA) ℂ) (u₁ : Fin d₁ → ℂ) (v_p : Fin dPrev₂ → ℂ) (v_p' : Fin dPrev' → ℂ),
        (∀ i₁ j, v_p' (ePrev (finProdFinEquiv (i₁, j))) = u₁ i₁ * v_p j) →
        ∀ (i₁ : Fin d₁) (i₂ : Fin (dR₂ * dA)),
          ((kronMat (1 : Matrix (Fin (d₁ * dR₂)) (Fin (d₁ * dR₂)) ℂ) A).mulVec (V'.mulVec v_p'))
            (eAssoc.symm (finProdFinEquiv (i₁, i₂))) =
          u₁ i₁ * ((kronMat (1 : Matrix (Fin dR₂) (Fin dR₂) ℂ) A).mulVec (V₂.mulVec v_p)) i₂ := by
      intro A u₁ v_p v_p' hvp i₁ i₂
      obtain ⟨r₂, a, rfl⟩ : ∃ r₂ a, i₂ = finProdFinEquiv (r₂, a) :=
        ⟨(finProdFinEquiv.symm i₂).1, (finProdFinEquiv.symm i₂).2, (finProdFinEquiv.apply_symm_apply i₂).symm⟩
      rw [heAssoc_symm]
      have hV'mv : ∀ (j₁ : Fin d₁) (r' : Fin dR₂) (a' : Fin dA),
          V'.mulVec v_p' (finProdFinEquiv (finProdFinEquiv (j₁, r'), a')) =
          u₁ j₁ * V₂.mulVec v_p (finProdFinEquiv (r', a')) := fun j₁ r' a' => by
        dsimp only [V']
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, (permMat_unitary eAssoc).2]
        have h1 : eAssoc (finProdFinEquiv (finProdFinEquiv (j₁, r'), a')) =
            finProdFinEquiv (j₁, finProdFinEquiv (r', a')) := by simp [eAssoc]
        rw [h1]
        have h2 := kronMat_mulVec_prod (1 : Matrix (Fin d₁) (Fin d₁) ℂ) V₂ u₁ v_p (Uprev.mulVec v_p')
          (fun p q => by rw [(permMat_unitary ePrev).2, hvp p q]) j₁ (finProdFinEquiv (r', a'))
        rwa [Matrix.one_mulVec] at h2
      simp only [Matrix.mulVec, dotProduct]
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single (finProdFinEquiv (i₁, r₂))]
      · rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single r₂]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [kronMat_finProd', kronMat_finProd', Matrix.one_apply_eq, Matrix.one_apply_eq, one_mul]
          change A a a' * (V'.mulVec v_p' (finProdFinEquiv (finProdFinEquiv (i₁, r₂), a'))) =
            u₁ i₁ * (A a a' * (V₂.mulVec v_p (finProdFinEquiv (r₂, a'))))
          rw [hV'mv]; ring
        · intro r' _ hr'; apply Finset.sum_eq_zero; intro a' _
          rw [kronMat_finProd', Matrix.one_apply_ne (Ne.symm hr'), zero_mul, zero_mul]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro ir _ hir; apply Finset.sum_eq_zero; intro a' _
        rw [kronMat_finProd', Matrix.one_apply_ne (Ne.symm hir), zero_mul, zero_mul]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    refine ⟨(d₁ * dR₂) * dA, PurifiedAdaptive.step Pprev (d₁ * dR₂) (Nat.mul_pos hd₁_pos hdR₂) V' hV', eAssoc.symm, ?_, ?_⟩
    · intro A i₁ i₂
      exact hstep_mv A (P₁.evalOp A) (prev₂.evalOp A) (Pprev.evalOp A) (hOp_prev A) i₁ i₂
    · intro N₀ ω i₁ i₂
      have hlast : ω (Fin.last (m + n)) = ω (Fin.natAdd m (Fin.last n)) := by congr 1
      have hcast : (fun k : Fin m => (fun t : Fin (m + n) => ω t.castSucc) (Fin.castAdd n k)) =
          fun k : Fin m => ω (Fin.castAdd (n + 1) k) := by funext k; congr 1
      have hnat : (fun k : Fin n => (fun t : Fin (m + n) => ω t.castSucc) (Fin.natAdd m k)) =
          fun k : Fin n => ω (Fin.natAdd m k.castSucc) := by funext k; congr 1
      change ((kronMat _ (N₀.kraus (ω (Fin.last (m + n))))).mulVec (V'.mulVec (Pprev.evalString N₀.kraus (fun t => ω t.castSucc)))) _ = _
      rw [hlast]
      have h := hstep_mv (N₀.kraus (ω (Fin.natAdd m (Fin.last n))))
        (P₁.evalString N₀.kraus (fun k => ω (Fin.castAdd (n + 1) k)))
        (prev₂.evalString N₀.kraus (fun k => ω (Fin.natAdd m k.castSucc)))
        (Pprev.evalString N₀.kraus (fun t => ω t.castSucc))
        (fun a b => by rw [hStr_prev N₀ (fun t => ω t.castSucc) a b, hcast, hnat]) i₁ i₂
      exact h

/-- For every `n ≥ 1`, `(1/4) L_adap(n) ≤ P_e^{adap}(n) ≤ (1/2) L_adap(n)`. -/
lemma adaptiveError_bounds_adaptiveOverlapInf {dA : ℕ} (hdA : 0 < dA)
    (N₀ : QuantumChannel dA dA) (n : ℕ) :
    (1 / 4 : ℝ) * adaptiveOverlapInf N₀ n ≤ adaptiveError N₀ (idChannel dA) n ∧
    adaptiveError N₀ (idChannel dA) n ≤ (1 / 2 : ℝ) * adaptiveOverlapInf N₀ n := by
  have hne_P : { v : ℝ | ∃ (dOut : ℕ) (P : PurifiedAdaptive dA n dOut), v = purifiedOverlap N₀ P }.Nonempty := by
    -- Build a trivial `n`-query purified strategy using `|0⟩` and `I`
    have htriv : ∀ k : ℕ, ∃ (dOut : ℕ) (P : PurifiedAdaptive dA k dOut), True := by
      intro k
      induction k with
      | zero =>
        let u0 : Fin 1 → ℂ := fun _ => 1
        exact ⟨1, PurifiedAdaptive.base 1 one_pos u0 (by simp [vecNormSq, u0]), trivial⟩
      | succ k ih =>
        obtain ⟨dP, P, _⟩ := ih
        have hdP_pos : 0 < dP := by
          by_contra h0; push Not at h0
          have hn := P.evalOp_one_normSq
          have : vecNormSq (P.evalOp 1) = 0 := Finset.sum_eq_zero fun i _ => absurd (lt_of_lt_of_eq i.2 (Nat.le_zero.mp h0)) (Nat.not_lt_zero _)
          rw [this] at hn; norm_num at hn
        let V : Matrix (Fin (dP * dA)) (Fin dP) ℂ := Matrix.of fun x j =>
          let px := finProdFinEquiv.symm x
          if px.1 = j ∧ px.2 = ⟨0, hdA⟩ then 1 else 0
        have hV : Vᴴ * V = 1 := by
          ext i j
          simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single ⟨0, hdA⟩]
            · simp [eq_comm]
            · intro a _ ha; rw [Equiv.symm_apply_apply]; simp [ha]
            · intro h0; exact absurd (Finset.mem_univ _) h0
          · intro r _ hr; apply Finset.sum_eq_zero; intro a _; rw [Equiv.symm_apply_apply]; simp [hr]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        exact ⟨dP * dA, PurifiedAdaptive.step P dP hdP_pos V hV, trivial⟩
    obtain ⟨dOut, P, _⟩ := htriv n
    exact ⟨_, dOut, P, rfl⟩
  have hbdd_P : BddBelow { v : ℝ | ∃ (dOut : ℕ) (P : PurifiedAdaptive dA n dOut), v = purifiedOverlap N₀ P } := by
    refine ⟨0, ?_⟩; rintro _ ⟨dOut, P, rfl⟩
    unfold purifiedOverlap
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hbdd_E : BddBelow { r : ℝ | ∃ (dOut : ℕ) (S : AdaptiveStrategy dA dA n dOut), r = helstromError (S.output N₀) (S.output (idChannel dA)) } := by
    refine ⟨0, ?_⟩; rintro _ ⟨_, _, rfl⟩; exact helstromError_nonneg _ _
  have hne_E : { r : ℝ | ∃ (dOut : ℕ) (S : AdaptiveStrategy dA dA n dOut), r = helstromError (S.output N₀) (S.output (idChannel dA)) }.Nonempty := by
    obtain ⟨_, dOut, P, rfl⟩ := hne_P
    exact ⟨_, dOut, P.toStrategy, rfl⟩
  constructor
  · -- Lower bound: for every `S`, purify it to `(dE, P)` with `partialTraceA (P.toStrategy.output Φ) = S.output Φ`,
    -- then data processing for `helstromError` + `pure_mixed_helstrom_bounds`.
    apply le_csInf hne_E
    rintro _ ⟨dOut, S, rfl⟩
    obtain ⟨dE, dOut', P, e, hpt⟩ := exists_purifiedAdaptive S
    have hdp : helstromError (P.toStrategy.output N₀) (P.toStrategy.output (idChannel dA)) ≤
        helstromError (S.output N₀) (S.output (idChannel dA)) := by
      unfold helstromError
      let Mdiff := (P.toStrategy.output N₀).mat - (P.toStrategy.output (idChannel dA)).mat
      have hdiff : (S.output N₀).mat - (S.output (idChannel dA)).mat =
          partialTraceA (Mdiff.submatrix e e) := by
        rw [← hpt N₀, ← hpt (idChannel dA)]
        ext i j; simp [partialTraceA, Mdiff, Finset.sum_sub_distrib]
      have htn1 := traceNorm_partialTraceA_le (Mdiff.submatrix e e)
      have htn_sub : traceNorm (Mdiff.submatrix e e) = traceNorm Mdiff := by
        let Ue : Matrix (Fin dOut') (Fin (dE * dOut)) ℂ := Matrix.of fun i j => if i = e j then 1 else 0
        have hUe_iso : Ueᴴ * Ue = 1 := by
          ext i j; simp only [Ue, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
          rw [Finset.sum_eq_single (e i)]
          · by_cases h : i = j <;> simp [h]
          · intro k _ hk; simp [hk]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        have hUe_iso2 : Ue * Ueᴴ = 1 := by
          ext i j; simp only [Ue, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
          rw [Finset.sum_eq_single (e.symm i)]
          · by_cases h : i = j <;> simp [h, Ne.symm]
          · intro k _ hk; have : i ≠ e k := fun h => hk (by rw [h, Equiv.symm_apply_apply]); simp [this]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        have hsub_eq : Mdiff.submatrix e e = Ueᴴ * Mdiff * Ue := by
          ext i j; simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Ue, Matrix.of_apply]
          rw [Finset.sum_eq_single (e j)]
          · simp only [↓reduceIte, mul_one]
            rw [Finset.sum_eq_single (e i)]
            · simp
            · intro k _ hk; simp [hk]
            · intro h0; exact absurd (Finset.mem_univ _) h0
          · intro k _ hk; simp [hk]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        rw [hsub_eq]
        have hop1 : opNorm Ue ≤ 1 := by
          rw [opNorm_le_iff zero_le_one]; intro x; rw [one_pow, one_mul]
          have h : (vecNormSq (Ue.mulVec x) : ℂ) = (vecNormSq x : ℂ) := by
            rw [← vecInner_self, ← vecInner_self, vecInner_mulVec_left, Matrix.mulVec_mulVec, hUe_iso, Matrix.one_mulVec]
          exact (by exact_mod_cast h : vecNormSq (Ue.mulVec x) = vecNormSq x).le
        have hop2 : opNorm Ueᴴ ≤ 1 := by
          rw [opNorm_le_iff zero_le_one]; intro x; rw [one_pow, one_mul]
          have h : (vecNormSq (Ueᴴ.mulVec x) : ℂ) = (vecNormSq x : ℂ) := by
            rw [← vecInner_self, ← vecInner_self, vecInner_mulVec_left, Matrix.mulVec_mulVec,
              Matrix.conjTranspose_conjTranspose, hUe_iso2, Matrix.one_mulVec]
          exact (by exact_mod_cast h : vecNormSq (Ueᴴ.mulVec x) = vecNormSq x).le
        have hle1 : traceNorm (Ueᴴ * Mdiff * Ue) ≤ traceNorm Mdiff := by
          have h2 := traceNorm_mul_le_opNorm_mul_traceNorm Ueᴴ Mdiff
          calc traceNorm (Ueᴴ * Mdiff * Ue)
              ≤ opNorm Ue * traceNorm (Ueᴴ * Mdiff) := by
                rw [← traceNorm_conjTranspose (Ueᴴ * Mdiff * Ue), Matrix.conjTranspose_mul,
                  ← traceNorm_conjTranspose (Ueᴴ * Mdiff)]
                exact (traceNorm_mul_le_opNorm_mul_traceNorm Ueᴴ (Ueᴴ * Mdiff)ᴴ).trans
                  (mul_le_mul_of_nonneg_right (by rw [opNorm_conjTranspose]) (traceNorm_nonneg _))
            _ ≤ 1 * (1 * traceNorm Mdiff) := by
                refine mul_le_mul hop1 (h2.trans (mul_le_mul_of_nonneg_right hop2 (traceNorm_nonneg _)))
                  (traceNorm_nonneg _) zero_le_one
            _ = traceNorm Mdiff := by ring
        have hle2 : traceNorm Mdiff ≤ traceNorm (Ueᴴ * Mdiff * Ue) := by
          have hback : Mdiff = Ue * (Ueᴴ * Mdiff * Ue) * Ueᴴ := by
            calc Mdiff = 1 * Mdiff * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
              _ = (Ue * Ueᴴ) * Mdiff * (Ue * Ueᴴ) := by rw [hUe_iso2]
              _ = Ue * (Ueᴴ * Mdiff * Ue) * Ueᴴ := by simp only [Matrix.mul_assoc]
          conv_lhs => rw [hback]
          calc traceNorm (Ue * (Ueᴴ * Mdiff * Ue) * Ueᴴ)
              ≤ opNorm Ueᴴ * traceNorm (Ue * (Ueᴴ * Mdiff * Ue)) := by
                rw [← traceNorm_conjTranspose (Ue * (Ueᴴ * Mdiff * Ue) * Ueᴴ), Matrix.conjTranspose_mul,
                  Matrix.conjTranspose_conjTranspose, ← traceNorm_conjTranspose (Ue * (Ueᴴ * Mdiff * Ue))]
                exact (traceNorm_mul_le_opNorm_mul_traceNorm Ue (Ue * (Ueᴴ * Mdiff * Ue))ᴴ).trans
                  (mul_le_mul_of_nonneg_right (by rw [← opNorm_conjTranspose Ue]) (traceNorm_nonneg _))
            _ ≤ 1 * (1 * traceNorm (Ueᴴ * Mdiff * Ue)) := by
                refine mul_le_mul hop2 ((traceNorm_mul_le_opNorm_mul_traceNorm Ue _).trans
                  (mul_le_mul_of_nonneg_right hop1 (traceNorm_nonneg _)))
                  (traceNorm_nonneg _) zero_le_one
            _ = traceNorm (Ueᴴ * Mdiff * Ue) := by ring
        exact le_antisymm hle1 hle2
      rw [← hdiff, htn_sub] at htn1
      rw [traceDistance_eq_half_traceNorm, traceDistance_eq_half_traceNorm]; linarith
    have hpm := (pure_mixed_helstrom_bounds (P.toStrategy.output N₀) (P.evalOp 1) P.evalOp_one_normSq).2.2.1
    have hpure : P.toStrategy.output (idChannel dA) = pureState (P.evalOp 1) P.evalOp_one_normSq := by
      cases h : P.toStrategy.output (idChannel dA)
      congr 1; exact (congrArg DensityMatrix.mat h).symm.trans P.toStrategy_output_id
    rw [← hpure] at hpm
    have hov : (vecInner (P.evalOp 1) ((P.toStrategy.output N₀).mat.mulVec (P.evalOp 1))).re = purifiedOverlap N₀ P :=
      (purifiedOverlap_eq_inner N₀ P).symm
    rw [hov] at hpm
    have hle : adaptiveOverlapInf N₀ n ≤ purifiedOverlap N₀ P := csInf_le hbdd_P ⟨dOut', P, rfl⟩
    linarith
  · -- Upper bound: for every purified `P`, `adaptiveError ≤ helstromError (P.toStrategy.output N₀) (P.toStrategy.output id) ≤ (1/2) purifiedOverlap N₀ P`.
    have h1 : ∀ v ∈ { v : ℝ | ∃ (dOut : ℕ) (P : PurifiedAdaptive dA n dOut), v = purifiedOverlap N₀ P },
        adaptiveError N₀ (idChannel dA) n ≤ (1 / 2 : ℝ) * v := by
      rintro _ ⟨dOut, P, rfl⟩
      have hle : adaptiveError N₀ (idChannel dA) n ≤ helstromError (P.toStrategy.output N₀) (P.toStrategy.output (idChannel dA)) :=
        csInf_le hbdd_E ⟨dOut, P.toStrategy, rfl⟩
      have hpm := (pure_mixed_helstrom_bounds (P.toStrategy.output N₀) (P.evalOp 1) P.evalOp_one_normSq).2.2.2
      have hpure : P.toStrategy.output (idChannel dA) = pureState (P.evalOp 1) P.evalOp_one_normSq := by
        cases h : P.toStrategy.output (idChannel dA)
        congr 1; exact (congrArg DensityMatrix.mat h).symm.trans P.toStrategy_output_id
      rw [← hpure, ← purifiedOverlap_eq_inner N₀ P] at hpm
      exact hle.trans hpm
    have h2 : 2 * adaptiveError N₀ (idChannel dA) n ≤ adaptiveOverlapInf N₀ n := by
      apply le_csInf hne_P
      intro v hv; linarith [h1 v hv]
    linarith

/-- Submultiplicativity of `adaptiveOverlapInf`: `L_adap(m + n) ≤ L_adap(m) * L_adap(n)`. -/
lemma adaptiveOverlapInf_submul {dA : ℕ} (N₀ : QuantumChannel dA dA) (m n : ℕ) :
    adaptiveOverlapInf N₀ (m + n) ≤ adaptiveOverlapInf N₀ m * adaptiveOverlapInf N₀ n := by
  have hbdd_mn : BddBelow { v : ℝ | ∃ (dOut : ℕ) (P : PurifiedAdaptive dA (m + n) dOut), v = purifiedOverlap N₀ P } := by
    refine ⟨0, ?_⟩; rintro _ ⟨_, _, rfl⟩; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnonneg_m : 0 ≤ adaptiveOverlapInf N₀ m :=
    Real.sInf_nonneg fun _ ⟨_, _, h⟩ => h ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnonneg_n : 0 ≤ adaptiveOverlapInf N₀ n :=
    Real.sInf_nonneg fun _ ⟨_, _, h⟩ => h ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpair : ∀ (d₁ : ℕ) (P₁ : PurifiedAdaptive dA m d₁) (d₂ : ℕ) (P₂ : PurifiedAdaptive dA n d₂),
      adaptiveOverlapInf N₀ (m + n) ≤ purifiedOverlap N₀ P₁ * purifiedOverlap N₀ P₂ := by
    intro d₁ P₁ d₂ P₂
    obtain ⟨dOut, P, e, hOp, hStr⟩ := exists_concat_purifiedAdaptive P₁ P₂
    have hov_eq : purifiedOverlap N₀ P = purifiedOverlap N₀ P₁ * purifiedOverlap N₀ P₂ := by
      unfold purifiedOverlap
      let eW : (Fin m → Fin N₀.numKraus) × (Fin n → Fin N₀.numKraus) ≃ (Fin (m + n) → Fin N₀.numKraus) :=
        { toFun := fun p k => if h : k.1 < m then p.1 ⟨k.1, h⟩ else p.2 ⟨k.1 - m, by omega⟩
          invFun := fun ω => (fun k => ω (Fin.castAdd n k), fun k => ω (Fin.natAdd m k))
          left_inv := fun ⟨ω₁, ω₂⟩ => by
            ext k
            · simp [Fin.castAdd]
            · simp [Fin.natAdd]
          right_inv := fun ω => by
            ext k; by_cases h : k.1 < m
            · simp [h, Fin.castAdd]
            · simp only [h, ↓reduceDIte, Fin.natAdd]
              exact congrArg (fun x => (ω x).1) (Fin.ext (Nat.add_sub_of_le (not_lt.mp h))) }
      rw [← Equiv.sum_comp eW, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω₂ _ => ?_
      have hinner : vecInner (P.evalOp 1) (P.evalString N₀.kraus (eW (ω₁, ω₂))) =
          vecInner (P₁.evalOp 1) (P₁.evalString N₀.kraus ω₁) * vecInner (P₂.evalOp 1) (P₂.evalString N₀.kraus ω₂) := by
        unfold vecInner
        rw [← Equiv.sum_comp e, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        rw [hOp 1 i₁ i₂, hStr N₀ (eW (ω₁, ω₂)) i₁ i₂]
        have h1 : (fun k : Fin m => eW (ω₁, ω₂) (Fin.castAdd n k)) = ω₁ := by
          funext k; simp [eW, Fin.castAdd]
        have h2 : (fun k : Fin n => eW (ω₁, ω₂) (Fin.natAdd m k)) = ω₂ := by
          funext k; simp [eW, Fin.natAdd]
        rw [h1, h2, star_mul']; ring
      rw [hinner, norm_mul, mul_pow]
    rw [← hov_eq]
    exact csInf_le hbdd_mn ⟨dOut, P, rfl⟩
  by_cases hne_m : { v : ℝ | ∃ (d₁ : ℕ) (P₁ : PurifiedAdaptive dA m d₁), v = purifiedOverlap N₀ P₁ }.Nonempty
  · by_cases hne_n : { v : ℝ | ∃ (d₂ : ℕ) (P₂ : PurifiedAdaptive dA n d₂), v = purifiedOverlap N₀ P₂ }.Nonempty
    · have h1 : ∀ (d₁ : ℕ) (P₁ : PurifiedAdaptive dA m d₁),
          adaptiveOverlapInf N₀ (m + n) ≤ purifiedOverlap N₀ P₁ * adaptiveOverlapInf N₀ n := by
        intro d₁ P₁
        by_cases h0 : purifiedOverlap N₀ P₁ = 0
        · obtain ⟨_, d₂, P₂, rfl⟩ := hne_n
          have h := hpair d₁ P₁ d₂ P₂; rw [h0, zero_mul] at h; rw [h0, zero_mul]; exact h
        · have hpos : 0 < purifiedOverlap N₀ P₁ :=
            lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Ne.symm h0)
          rw [← div_le_iff₀' hpos]
          apply le_csInf hne_n
          rintro _ ⟨d₂, P₂, rfl⟩
          exact (div_le_iff₀' hpos).mpr (hpair d₁ P₁ d₂ P₂)
      by_cases h0 : adaptiveOverlapInf N₀ n = 0
      · obtain ⟨_, d₁, P₁, rfl⟩ := hne_m
        have h := h1 d₁ P₁; rw [h0, mul_zero] at h; rw [h0, mul_zero]; exact h
      · have hpos : 0 < adaptiveOverlapInf N₀ n := lt_of_le_of_ne hnonneg_n (Ne.symm h0)
        rw [← div_le_iff₀ hpos]
        apply le_csInf hne_m
        rintro _ ⟨d₁, P₁, rfl⟩
        exact (div_le_iff₀ hpos).mpr (h1 d₁ P₁)
    · unfold adaptiveOverlapInf
      rw [Set.not_nonempty_iff_eq_empty.mp hne_n, Real.sInf_empty, mul_zero]
      -- Wait: if `hne_n` is empty then `dA = 0` or impossible; actually `hne_n` is always nonempty since `n` can use `dA` or `1`
      -- Wait: if `n ≥ 1` and `dA = 0`, `hne_n` is empty and `hne_mn` is also empty!
      have hne_mn : ¬ { v : ℝ | ∃ (dOut : ℕ) (P : PurifiedAdaptive dA (m + n) dOut), v = purifiedOverlap N₀ P }.Nonempty := by
        rintro ⟨_, dOut, P, rfl⟩
        -- If `m + n = 0`, then `n = 0` and `hne_n` was nonempty via `base 1`!
        have hn0 : n ≠ 0 := by
          intro hn; subst hn
          exact hne_n ⟨_, 1, PurifiedAdaptive.base 1 one_pos (fun _ => 1) (by simp [vecNormSq]), rfl⟩
        -- If `n > 0`, `m + n > 0`, so `P` is a `step`, hence `dA > 0`, which makes `hne_n` nonempty!
        have hdA_pos : 0 < dA := by
          cases hmn : m + n with
          | zero => omega
          | succ k =>
            rw [hmn] at P
            cases P with
            | step prev dR hdR V hV =>
              by_contra hd0; push Not at hd0
              have : dA = 0 := Nat.le_zero.mp hd0
              -- `V` has `dR * 0 = 0` rows, so `Vᴴ * V = 0 ≠ 1` on `Fin dPrev` (where `dPrev > 0`)
              have hn_p := (PurifiedAdaptive.step prev dR hdR V hV).evalOp_one_normSq
              have : vecNormSq ((PurifiedAdaptive.step prev dR hdR V hV).evalOp 1) = 0 :=
                Finset.sum_eq_zero fun i _ => absurd (lt_of_lt_of_eq i.2 (by simp [this])) (Nat.not_lt_zero _)
              rw [this] at hn_p; norm_num at hn_p
        have htriv : ∀ k : ℕ, ∃ (dO : ℕ) (Q : PurifiedAdaptive dA k dO), True := by
          intro k; induction k with
          | zero => exact ⟨1, PurifiedAdaptive.base 1 one_pos (fun _ => 1) (by simp [vecNormSq]), trivial⟩
          | succ k ih =>
            obtain ⟨dP, Q, _⟩ := ih
            have hdP_pos : 0 < dP := by
              by_contra h0'; push Not at h0'
              have hn' := Q.evalOp_one_normSq
              have : vecNormSq (Q.evalOp 1) = 0 := Finset.sum_eq_zero fun i _ => absurd (lt_of_lt_of_eq i.2 (Nat.le_zero.mp h0')) (Nat.not_lt_zero _)
              rw [this] at hn'; norm_num at hn'
            let V : Matrix (Fin (dP * dA)) (Fin dP) ℂ := Matrix.of fun x j =>
              let px := finProdFinEquiv.symm x; if px.1 = j ∧ px.2 = ⟨0, hdA_pos⟩ then 1 else 0
            have hV : Vᴴ * V = 1 := by
              ext i j; simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
              rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single i]
              · rw [Finset.sum_eq_single ⟨0, hdA_pos⟩]
                · simp [eq_comm]
                · intro a _ ha; rw [Equiv.symm_apply_apply]; simp [ha]
                · intro h0'; exact absurd (Finset.mem_univ _) h0'
              · intro r _ hr; apply Finset.sum_eq_zero; intro a _; rw [Equiv.symm_apply_apply]; simp [hr]
              · intro h0'; exact absurd (Finset.mem_univ _) h0'
            exact ⟨dP * dA, PurifiedAdaptive.step Q dP hdP_pos V hV, trivial⟩
        obtain ⟨dO, Q, _⟩ := htriv n
        exact hne_n ⟨_, dO, Q, rfl⟩
      rw [Set.not_nonempty_iff_eq_empty.mp hne_mn, Real.sInf_empty]
  · unfold adaptiveOverlapInf
    rw [Set.not_nonempty_iff_eq_empty.mp hne_m, Real.sInf_empty, zero_mul]
    have hne_mn : ¬ { v : ℝ | ∃ (dOut : ℕ) (P : PurifiedAdaptive dA (m + n) dOut), v = purifiedOverlap N₀ P }.Nonempty := by
      rintro ⟨_, dOut, P, rfl⟩
      have hm0 : m ≠ 0 := by
        intro hm; subst hm
        exact hne_m ⟨_, 1, PurifiedAdaptive.base 1 one_pos (fun _ => 1) (by simp [vecNormSq]), rfl⟩
      have hdA_pos : 0 < dA := by
        cases hmn : m + n with
        | zero => omega
        | succ k =>
          rw [hmn] at P
          cases P with
          | step prev dR hdR V hV =>
            by_contra hd0; push Not at hd0
            have : dA = 0 := Nat.le_zero.mp hd0
            have hn_p := (PurifiedAdaptive.step prev dR hdR V hV).evalOp_one_normSq
            have : vecNormSq ((PurifiedAdaptive.step prev dR hdR V hV).evalOp 1) = 0 :=
              Finset.sum_eq_zero fun i _ => absurd (lt_of_lt_of_eq i.2 (by simp [this])) (Nat.not_lt_zero _)
            rw [this] at hn_p; norm_num at hn_p
      have htriv : ∀ k : ℕ, ∃ (dO : ℕ) (Q : PurifiedAdaptive dA k dO), True := by
        intro k; induction k with
        | zero => exact ⟨1, PurifiedAdaptive.base 1 one_pos (fun _ => 1) (by simp [vecNormSq]), trivial⟩
        | succ k ih =>
          obtain ⟨dP, Q, _⟩ := ih
          have hdP_pos : 0 < dP := by
            by_contra h0'; push Not at h0'
            have hn' := Q.evalOp_one_normSq
            have : vecNormSq (Q.evalOp 1) = 0 := Finset.sum_eq_zero fun i _ => absurd (lt_of_lt_of_eq i.2 (Nat.le_zero.mp h0')) (Nat.not_lt_zero _)
            rw [this] at hn'; norm_num at hn'
          let V : Matrix (Fin (dP * dA)) (Fin dP) ℂ := Matrix.of fun x j =>
            let px := finProdFinEquiv.symm x; if px.1 = j ∧ px.2 = ⟨0, hdA_pos⟩ then 1 else 0
          have hV : Vᴴ * V = 1 := by
            ext i j; simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
            rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single i]
            · rw [Finset.sum_eq_single ⟨0, hdA_pos⟩]
              · simp [eq_comm]
              · intro a _ ha; rw [Equiv.symm_apply_apply]; simp [ha]
              · intro h0'; exact absurd (Finset.mem_univ _) h0'
            · intro r _ hr; apply Finset.sum_eq_zero; intro a _; rw [Equiv.symm_apply_apply]; simp [hr]
            · intro h0'; exact absurd (Finset.mem_univ _) h0'
          exact ⟨dP * dA, PurifiedAdaptive.step Q dP hdP_pos V hV, trivial⟩
      obtain ⟨dO, Q, _⟩ := htriv m
      exact hne_m ⟨_, dO, Q, rfl⟩
    rw [Set.not_nonempty_iff_eq_empty.mp hne_mn, Real.sInf_empty]

/-- **Theorem 3(a) (`thm:unitary`)**: Both the parallel and adaptive Chernoff exponent limits exist
    for `(N₀, id_A)`, and equal `sup_{n ≥ 1} (1/n) (-ln L_par(n))` and `sup_{n ≥ 1} (1/n) (-ln L_adap(n))`. -/
theorem theorem3_a {dA : ℕ} (hdA : 0 < dA) (N₀ : QuantumChannel dA dA) :
    (lowerParExponent N₀ (idChannel dA) = upperParExponent N₀ (idChannel dA) ∧
     lowerParExponent N₀ (idChannel dA) = ⨆ n : ℕ+, negLogEReal (parallelOverlapInf N₀ n) / ((n : ℕ) : EReal)) ∧
    (lowerAdapExponent N₀ (idChannel dA) = upperAdapExponent N₀ (idChannel dA) ∧
     lowerAdapExponent N₀ (idChannel dA) = ⨆ n : ℕ+, negLogEReal (adaptiveOverlapInf N₀ n) / ((n : ℕ) : EReal)) := by
  have hsup_eq : ∀ f : ℕ → EReal,
      sSup { v : EReal | ∃ k : ℕ, 0 < k ∧ v = f k } = ⨆ n : ℕ+, f n := fun f => by
    apply le_antisymm
    · apply sSup_le; rintro _ ⟨k, hk, rfl⟩
      exact le_iSup (fun n : ℕ+ => f n) ⟨k, hk⟩
    · apply iSup_le; intro n
      exact le_sSup ⟨n.1, n.2, rfl⟩
  have hpar := fekete_submultiplicative_exponent (parallelOverlapInf N₀) (parallelError N₀ (idChannel dA))
    (fun n => (parallelError_bounds_parallelOverlapInf hdA N₀ n).1)
    (fun n => (parallelError_bounds_parallelOverlapInf hdA N₀ n).2.1)
    (fun n => (parallelError_bounds_parallelOverlapInf hdA N₀ n).2.2.1)
    (fun n => (parallelError_bounds_parallelOverlapInf hdA N₀ n).2.2.2)
    (fun m n => parallelOverlapInf_submul hdA N₀ m n)
  have hadap_le1 : ∀ n : ℕ, adaptiveOverlapInf N₀ n ≤ 1 := fun n => by
    have hb := adaptiveError_bounds_adaptiveOverlapInf hdA N₀ n
    have hpe : adaptiveError N₀ (idChannel dA) n ≤ 1 / 2 := by
      have h0 := (parallelError_bounds_parallelOverlapInf hdA N₀ n).2.1
      have h1 := (parallelError_bounds_parallelOverlapInf hdA N₀ n).2.2.2
      -- Even simpler: `adaptiveOverlapInf N₀ n ≤ purifiedOverlap N₀ P ≤ 1` via `P.evalOp_one_normSq`!
      have hne_P : { v : ℝ | ∃ (dOut : ℕ) (P : PurifiedAdaptive dA n dOut), v = purifiedOverlap N₀ P }.Nonempty := by
        have htriv : ∀ k : ℕ, ∃ (dOut : ℕ) (P : PurifiedAdaptive dA k dOut), True := by
          intro k; induction k with
          | zero => exact ⟨1, PurifiedAdaptive.base 1 one_pos (fun _ => 1) (by simp [vecNormSq]), trivial⟩
          | succ k ih =>
            obtain ⟨dP, P, _⟩ := ih
            have hdP_pos : 0 < dP := by
              by_contra h0'; push Not at h0'
              have hn' := P.evalOp_one_normSq
              have : vecNormSq (P.evalOp 1) = 0 := Finset.sum_eq_zero fun i _ => absurd (lt_of_lt_of_eq i.2 (Nat.le_zero.mp h0')) (Nat.not_lt_zero _)
              rw [this] at hn'; norm_num at hn'
            let V : Matrix (Fin (dP * dA)) (Fin dP) ℂ := Matrix.of fun x j =>
              let px := finProdFinEquiv.symm x; if px.1 = j ∧ px.2 = ⟨0, hdA⟩ then 1 else 0
            have hV : Vᴴ * V = 1 := by
              ext i j; simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
              rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single i]
              · rw [Finset.sum_eq_single ⟨0, hdA⟩]
                · simp
                · intro a _ ha; rw [Equiv.symm_apply_apply]; simp [ha]
                · intro h0'; exact absurd (Finset.mem_univ _) h0'
              · intro r _ hr; apply Finset.sum_eq_zero; intro a _; rw [Equiv.symm_apply_apply]; simp [hr]
              · intro h0'; exact absurd (Finset.mem_univ _) h0'
            exact ⟨dP * dA, PurifiedAdaptive.step P dP hdP_pos V hV, trivial⟩
        obtain ⟨dOut, P, _⟩ := htriv n
        exact ⟨_, dOut, P, rfl⟩
      obtain ⟨_, dOut, P, rfl⟩ := hne_P
      have hbdd : BddBelow { r : ℝ | ∃ (dO : ℕ) (S : AdaptiveStrategy dA dA n dO), r = helstromError (S.output N₀) (S.output (idChannel dA)) } :=
        ⟨0, by rintro _ ⟨_, _, rfl⟩; exact helstromError_nonneg _ _⟩
      exact (csInf_le hbdd ⟨dOut, P.toStrategy, rfl⟩).trans (helstromError_le_half _ _)
    -- Actually directly `adaptiveOverlapInf N₀ n ≤ purifiedOverlap N₀ P ≤ 1`!
    have htriv : ∀ k : ℕ, ∃ (dOut : ℕ) (P : PurifiedAdaptive dA k dOut), True := by
      intro k; induction k with
      | zero => exact ⟨1, PurifiedAdaptive.base 1 one_pos (fun _ => 1) (by simp [vecNormSq]), trivial⟩
      | succ k ih =>
        obtain ⟨dP, P, _⟩ := ih
        have hdP_pos : 0 < dP := by
          by_contra h0'; push Not at h0'
          have hn' := P.evalOp_one_normSq
          have : vecNormSq (P.evalOp 1) = 0 := Finset.sum_eq_zero fun i _ => absurd (lt_of_lt_of_eq i.2 (Nat.le_zero.mp h0')) (Nat.not_lt_zero _)
          rw [this] at hn'; norm_num at hn'
        let V : Matrix (Fin (dP * dA)) (Fin dP) ℂ := Matrix.of fun x j =>
          let px := finProdFinEquiv.symm x; if px.1 = j ∧ px.2 = ⟨0, hdA⟩ then 1 else 0
        have hV : Vᴴ * V = 1 := by
          ext i j; simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single ⟨0, hdA⟩]
            · simp
            · intro a _ ha; rw [Equiv.symm_apply_apply]; simp [ha]
            · intro h0'; exact absurd (Finset.mem_univ _) h0'
          · intro r _ hr; apply Finset.sum_eq_zero; intro a _; rw [Equiv.symm_apply_apply]; simp [hr]
          · intro h0'; exact absurd (Finset.mem_univ _) h0'
        exact ⟨dP * dA, PurifiedAdaptive.step P dP hdP_pos V hV, trivial⟩
    obtain ⟨dOut, P, _⟩ := htriv n
    have hbdd_P : BddBelow { v : ℝ | ∃ (dO : ℕ) (Q : PurifiedAdaptive dA n dO), v = purifiedOverlap N₀ Q } :=
      ⟨0, by rintro _ ⟨_, _, rfl⟩; exact Finset.sum_nonneg fun _ _ => sq_nonneg _⟩
    have hle_P : adaptiveOverlapInf N₀ n ≤ purifiedOverlap N₀ P := csInf_le hbdd_P ⟨dOut, P, rfl⟩
    have hP_le1 : purifiedOverlap N₀ P ≤ 1 := by
      rw [purifiedOverlap_eq_inner]
      exact (pure_mixed_helstrom_bounds (P.toStrategy.output N₀) (P.evalOp 1) P.evalOp_one_normSq).2.1
    exact hle_P.trans hP_le1
  have hadap := fekete_submultiplicative_exponent (adaptiveOverlapInf N₀) (adaptiveError N₀ (idChannel dA))
    (fun n => Real.sInf_nonneg fun _ ⟨_, _, h⟩ => h ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _)
    hadap_le1
    (fun n => (adaptiveError_bounds_adaptiveOverlapInf hdA N₀ n).1)
    (fun n => (adaptiveError_bounds_adaptiveOverlapInf hdA N₀ n).2)
    (fun m n => adaptiveOverlapInf_submul N₀ m n)
  exact ⟨⟨by rw [lowerParExponent, upperParExponent, hpar.2.1, hpar.2.2],
          by rw [lowerParExponent, hpar.2.1, hsup_eq]⟩,
         ⟨by rw [lowerAdapExponent, upperAdapExponent, hadap.2.1, hadap.2.2],
          by rw [lowerAdapExponent, hadap.2.1, hsup_eq]⟩⟩

/-! ## Section 4: Theorem 3(b) — Parallel Collapse Criterion -/

/-- Canonical minimizer `ρ⋆` of `q_1 = min_ρ ‖h(ρ)‖_2^2`. -/
noncomputable def unitaryRhoStar {dA : ℕ} (hdA : 0 < dA) (N₀ : QuantumChannel dA dA) :
    DensityMatrix dA :=
  Classical.choose (unitary_basic_props hdA N₀).2.2.2

/-- Canonical Hermitian/non-Hermitian operator `H = K(h̄)` (Eq. 25), independent of the choice of minimizer `ρ⋆`. -/
noncomputable def unitaryH {dA : ℕ} (hdA : 0 < dA) (N₀ : QuantumChannel dA dA) :
    Matrix (Fin dA) (Fin dA) ℂ :=
  unitaryK N₀ (fun i => star (unitaryKrausTrace N₀ (unitaryRhoStar hdA N₀).mat i))

/-- Helper: product of `n` Kraus operators `K_{ω 0} ⊗ ... ⊗ K_{ω (n-1)}`. -/
private def kronKraus {dA : ℕ} (N₀ : QuantumChannel dA dA) :
    ∀ n : ℕ, (Fin n → Fin N₀.numKraus) → Matrix (Fin (dA ^ n)) (Fin (dA ^ n)) ℂ
  | 0, _ => 1
  | n + 1, ω => kronMat (kronKraus N₀ n (fun k => ω k.castSucc)) (N₀.kraus (ω (Fin.last n)))

/-- `kronPower (unitaryK N₀ x) n = ∑ ω, (∏ k, x (ω k)) • kronKraus N₀ n ω`. -/
private lemma kronPower_unitaryK {dA : ℕ} (N₀ : QuantumChannel dA dA)
    (x : Fin N₀.numKraus → ℂ) :
    ∀ n : ℕ, kronPower (unitaryK N₀ x) n =
      ∑ ω : Fin n → Fin N₀.numKraus, (∏ k : Fin n, x (ω k)) • kronKraus N₀ n ω := by
  intro n
  induction n with
  | zero =>
    rw [Finset.sum_eq_single (fun k => Fin.elim0 k)]
    · simp only [kronPower, kronKraus, Finset.univ_eq_empty, Finset.prod_empty, one_smul]
    · intro ω _ hω; exfalso; apply hω; funext k; exact Fin.elim0 k
    · intro h0; exact absurd (Finset.mem_univ _) h0
  | succ n ih =>
    let eW : (Fin n → Fin N₀.numKraus) × Fin N₀.numKraus ≃ (Fin (n + 1) → Fin N₀.numKraus) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun ω => (fun k => ω k.castSucc, ω (Fin.last n))
        left_inv := fun ⟨ω₁, i⟩ => by
          ext k
          · simp [Fin.snoc_castSucc]
          · simp [Fin.snoc_last]
        right_inv := fun ω => by
          funext k; refine Fin.lastCases ?_ (fun j => ?_) k
          · simp [Fin.snoc_last]
          · simp [Fin.snoc_castSucc] }
    rw [← Equiv.sum_comp eW, Fintype.sum_prod_type]
    have hterm : ∀ (ω₁ : Fin n → Fin N₀.numKraus) (i : Fin N₀.numKraus),
        (∏ k : Fin (n + 1), x (eW (ω₁, i) k)) • kronKraus N₀ (n + 1) (eW (ω₁, i)) =
        kronMat ((∏ k : Fin n, x (ω₁ k)) • kronKraus N₀ n ω₁) (x i • N₀.kraus i) := fun ω₁ i => by
      have hprod : ∏ k : Fin (n + 1), x (eW (ω₁, i) k) = (∏ k : Fin n, x (ω₁ k)) * x i := by
        rw [Fin.prod_univ_castSucc]
        simp only [eW, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last]
      have hk : kronKraus N₀ (n + 1) (eW (ω₁, i)) = kronMat (kronKraus N₀ n ω₁) (N₀.kraus i) := by
        simp only [kronKraus, eW, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last]; rfl
      rw [hprod, hk]
      ext u v
      obtain ⟨r₁, a₁, rfl⟩ : ∃ r₁ a₁, u = finProdFinEquiv (r₁, a₁) :=
        ⟨(finProdFinEquiv.symm u).1, (finProdFinEquiv.symm u).2, (finProdFinEquiv.apply_symm_apply u).symm⟩
      obtain ⟨r₂, a₂, rfl⟩ : ∃ r₂ a₂, v = finProdFinEquiv (r₂, a₂) :=
        ⟨(finProdFinEquiv.symm v).1, (finProdFinEquiv.symm v).2, (finProdFinEquiv.apply_symm_apply v).symm⟩
      change (((∏ k, x (ω₁ k)) * x i) • kronMat (kronKraus N₀ n ω₁) (N₀.kraus i))
          (finProdFinEquiv (r₁, a₁)) (finProdFinEquiv (r₂, a₂)) = _
      simp only [Matrix.smul_apply, smul_eq_mul, kronMat_finProd']; ring
    have hsum_eq : ∑ ω₁ : Fin n → Fin N₀.numKraus, ∑ i : Fin N₀.numKraus,
        (∏ k : Fin (n + 1), x (eW (ω₁, i) k)) • kronKraus N₀ (n + 1) (eW (ω₁, i)) =
        ∑ ω₁ : Fin n → Fin N₀.numKraus, ∑ i : Fin N₀.numKraus,
        kronMat ((∏ k : Fin n, x (ω₁ k)) • kronKraus N₀ n ω₁) (x i • N₀.kraus i) :=
      Finset.sum_congr rfl fun ω₁ _ => Finset.sum_congr rfl fun i _ => hterm ω₁ i
    rw [hsum_eq]
    have hsr : ∀ ω₁ : Fin n → Fin N₀.numKraus,
        ∑ i : Fin N₀.numKraus, kronMat ((∏ k : Fin n, x (ω₁ k)) • kronKraus N₀ n ω₁) (x i • N₀.kraus i) =
        kronMat ((∏ k : Fin n, x (ω₁ k)) • kronKraus N₀ n ω₁) (unitaryK N₀ x) := fun ω₁ => by
      exact (kronMat_sum_right _ _ _).symm
    simp_rw [hsr]
    rw [← kronMat_sum_left, ← ih]; rfl

/-- Parallel overlap of a density matrix `τ : DensityMatrix (dA ^ n)` equals `∑ ω, |Tr(τ K_ω)|^2`. -/
private lemma parallelOverlap_eq_kronKraus {dA : ℕ} (N₀ : QuantumChannel dA dA) :
    ∀ (n : ℕ) (τ : DensityMatrix (dA ^ n)),
      ∑ i : Fin (channelPower N₀ n).numKraus, ‖(τ.mat * (channelPower N₀ n).kraus i).trace‖ ^ 2 =
      ∑ ω : Fin n → Fin N₀.numKraus, ‖(τ.mat * kronKraus N₀ n ω).trace‖ ^ 2 := by
  intro n
  have heq : ∃ e : (Fin n → Fin N₀.numKraus) ≃ Fin (channelPower N₀ n).numKraus,
      ∀ ω, (channelPower N₀ n).kraus (e ω) = kronKraus N₀ n ω := by
    induction n with
    | zero =>
      refine ⟨{ toFun := fun _ => ⟨0, by simp [channelPower, idChannel]⟩
                invFun := fun _ k => Fin.elim0 k
                left_inv := fun ω => by funext k; exact Fin.elim0 k
                right_inv := fun i => Fin.ext (Nat.lt_one_iff.mp (by simpa [channelPower, idChannel] using i.2)).symm },
        fun _ => rfl⟩
    | succ n ih =>
      obtain ⟨e_n, he_n⟩ := ih
      let eW : (Fin (n + 1) → Fin N₀.numKraus) ≃ (Fin n → Fin N₀.numKraus) × Fin N₀.numKraus :=
        { toFun := fun ω => (fun k => ω k.castSucc, ω (Fin.last n))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun ω => by
            funext k; refine Fin.lastCases ?_ (fun j => ?_) k
            · simp [Fin.snoc_last]
            · simp [Fin.snoc_castSucc]
          right_inv := fun ⟨ω₁, i⟩ => by
            ext k
            · simp [Fin.snoc_castSucc]
            · simp [Fin.snoc_last] }
      let e' : (Fin (n + 1) → Fin N₀.numKraus) ≃ Fin (channelPower N₀ (n + 1)).numKraus :=
        (eW.trans (e_n.prodCongr (Equiv.refl _))).trans finProdFinEquiv
      refine ⟨e', fun ω => ?_⟩
      change kronMat ((channelPower N₀ n).kraus (finProdFinEquiv.symm (finProdFinEquiv (e_n (fun k => ω k.castSucc), ω (Fin.last n)))).1)
        (N₀.kraus (finProdFinEquiv.symm (finProdFinEquiv (e_n (fun k => ω k.castSucc), ω (Fin.last n)))).2) = _
      rw [Equiv.symm_apply_apply, he_n]; rfl
  obtain ⟨e, he⟩ := heq
  intro τ
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun ω _ => by rw [he ω]

/-- Trace of `densityPower ρ n * kronKraus N₀ n ω` factors as `∏ k, Tr(ρ * K_{ω k})`. -/
private lemma trace_densityPower_kronKraus {dA : ℕ} (N₀ : QuantumChannel dA dA)
    (ρ : DensityMatrix dA) :
    ∀ (n : ℕ) (ω : Fin n → Fin N₀.numKraus),
      ((densityPower ρ n).mat * kronKraus N₀ n ω).trace =
      ∏ k : Fin n, unitaryKrausTrace N₀ ρ.mat (ω k) := by
  intro n
  induction n with
  | zero =>
    intro ω
    change ((1 : Matrix (Fin (dA ^ 0)) (Fin (dA ^ 0)) ℂ) * 1).trace = 1
    rw [Matrix.one_mul, Matrix.trace_one, Fintype.card_fin]; simp
  | succ n ih =>
    intro ω
    change (kronMat (densityPower ρ n).mat ρ.mat * kronMat (kronKraus N₀ n (fun k => ω k.castSucc)) (N₀.kraus (ω (Fin.last n)))).trace = _
    rw [kronMat_mul, kronMat_trace, ih, Fin.prod_univ_castSucc]; rfl

/-- Any non-Hermitian matrix `H` has a density matrix `σ` with `(σ * H).trace.im ≠ 0`. -/
private lemma exists_state_im_trace_ne_zero {dA : ℕ} (hdA : 0 < dA)
    (H : Matrix (Fin dA) (Fin dA) ℂ) (hH : ¬ H.IsHermitian) :
    ∃ σ : DensityMatrix dA, (σ.mat * H).trace.im ≠ 0 := by
  let S : Matrix (Fin dA) (Fin dA) ℂ := (1 / (2 * Complex.I)) • (H - Hᴴ)
  have hS_herm : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    have hc : star (1 / (2 * Complex.I)) = -(1 / (2 * Complex.I)) := by
      rw [Complex.star_def]; simp [Complex.conj_I, map_ofNat]
    rw [hc, neg_smul, ← smul_neg, neg_sub]
  have hS_ne : S ≠ 0 := by
    intro h0
    apply hH
    have h1 : H - Hᴴ = 0 := by
      have := congrArg (fun M => (2 * Complex.I) • M) h0
      simp only [S, smul_smul, smul_zero] at this
      have hne : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
      rw [mul_one_div_cancel hne, one_smul] at this
      exact this
    exact (sub_eq_zero.mp h1).symm
  -- Find a vector `x` with `vecInner x (S.mulVec x) ≠ 0` by polarization
  have hex_x : ∃ x : Fin dA → ℂ, vecInner x (S.mulVec x) ≠ 0 := by
    by_contra hall; push Not at hall
    -- Polarization: for all `u, v`, `vecInner u (S.mulVec v) = 0`
    have hpol : ∀ u v : Fin dA → ℂ, vecInner u (S.mulVec v) = 0 := by
      intro u v
      have h1 := hall (u + v)
      have h2 := hall (u - v)
      have h3 := hall (u + Complex.I • v)
      have h4 := hall (u - Complex.I • v)
      have hu := hall u
      have hv := hall v
      simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
        vecInner_add_left, vecInner_add_right, vecInner_sub_left, vecInner_sub_right,
        vecInner_smul_left, vecInner_smul_right, hu, hv, zero_add, add_zero, sub_zero, zero_sub] at h1 h2 h3 h4
      have hI : star Complex.I = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
      rw [hI] at h3 h4
      have hsum : (vecInner u (S.mulVec v) + vecInner v (S.mulVec u)) = 0 := by linear_combination (h1 - h2) / 2
      have hdiff : Complex.I * (vecInner u (S.mulVec v) - vecInner v (S.mulVec u)) = 0 := by
        linear_combination (h3 - h4) / 2
      have hdiff' : vecInner u (S.mulVec v) - vecInner v (S.mulVec u) = 0 :=
        (mul_eq_zero.mp hdiff).resolve_left Complex.I_ne_zero
      linear_combination (hsum + hdiff') / 2
    apply hS_ne; ext i j
    have := hpol (Pi.single i 1) (Pi.single j 1)
    simpa [vecInner, Matrix.mulVec, dotProduct, Pi.single_apply] using this
  obtain ⟨x, hx⟩ := hex_x
  have hxn : 0 < vecNormSq x := by
    by_contra h0; push Not at h0
    have hx0 : x = 0 := vecNormSq_eq_zero_iff.mp (le_antisymm h0 (vecNormSq_nonneg x))
    rw [hx0, Matrix.mulVec_zero] at hx; exact hx (by simp [vecInner])
  let u : Fin dA → ℂ := fun i => ((1 / Real.sqrt (vecNormSq x) : ℝ) : ℂ) * x i
  have hu : vecNormSq u = 1 := by
    have hterm : ∀ i, ‖u i‖ ^ 2 = (vecNormSq x)⁻¹ * ‖x i‖ ^ 2 := fun i => by
      simp only [u, norm_mul, mul_pow, Complex.norm_real, one_div]
      rw [Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hxn.le]
    have hsum : vecNormSq u = (vecNormSq x)⁻¹ * vecNormSq x := by
      change ∑ i, ‖u i‖ ^ 2 = (vecNormSq x)⁻¹ * ∑ i, ‖x i‖ ^ 2; simp_rw [hterm, ← Finset.mul_sum]
    rw [hsum, inv_mul_cancel₀ hxn.ne']
  refine ⟨pureState u hu, ?_⟩
  have htr_S : ((pureState u hu).mat * S).trace = vecInner u (S.mulVec u) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState, vecOuter, Matrix.of_apply,
      vecInner, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have htr_H : ((pureState u hu).mat * H).trace = vecInner u (H.mulVec u) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState, vecOuter, Matrix.of_apply,
      vecInner, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have him_eq : (((pureState u hu).mat * H).trace.im : ℂ) = vecInner u (S.mulVec u) := by
    rw [htr_H, ← htr_S]
    have hS_tr : ((pureState u hu).mat * S).trace =
        (1 / (2 * Complex.I)) * (((pureState u hu).mat * H).trace - star (((pureState u hu).mat * H).trace)) := by
      have hconj_tr : ((pureState u hu).mat * Hᴴ).trace = star (((pureState u hu).mat * H).trace) := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (pureState u hu).posSemidef.isHermitian.eq,
          Matrix.trace_mul_comm]
      simp only [S, Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul, hconj_tr]
    rw [hS_tr, htr_H]
    have hsub : vecInner u (H.mulVec u) - star (vecInner u (H.mulVec u)) =
        2 * Complex.I * (vecInner u (H.mulVec u)).im := by
      rw [Complex.star_def, Complex.sub_conj]; push_cast; ring
    rw [hsub]; field_simp [Complex.I_ne_zero]
  intro him0
  rw [him0, Complex.ofReal_zero] at him_eq
  have hux : u = ((1 / Real.sqrt (vecNormSq x) : ℝ) : ℂ) • x := rfl
  rw [hux, Matrix.mulVec_smul, vecInner_smul_left, vecInner_smul_right] at him_eq
  have hne_c : ((1 / Real.sqrt (vecNormSq x) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (div_pos one_pos (Real.sqrt_pos.mpr hxn)).ne'
  have hne_star : star ((1 / Real.sqrt (vecNormSq x) : ℝ) : ℂ) ≠ 0 := star_ne_zero.mpr hne_c
  have h0' : star ((1 / Real.sqrt (vecNormSq x) : ℝ) : ℂ) *
      (((1 / Real.sqrt (vecNormSq x) : ℝ) : ℂ) * vecInner x (S.mulVec x)) = 0 := him_eq.symm
  exact hx ((mul_eq_zero.mp ((mul_eq_zero.mp h0').resolve_left hne_star)).resolve_left hne_c)

/-- **Theorem 3(b) (`thm:unitary`)**: `ξ_par(N₀, id_A) = -ln q_1` if and only if `H = H†`. -/
theorem theorem3_b {dA : ℕ} (hdA : 0 < dA) (N₀ : QuantumChannel dA dA) :
    lowerParExponent N₀ (idChannel dA) = negLogEReal (unitaryQ1 N₀) ↔
    (unitaryH hdA N₀).IsHermitian := by
  have hprops := unitary_basic_props hdA N₀
  have hq1_nn : 0 ≤ unitaryQ1 N₀ := hprops.2.2.1.1.trans hprops.2.2.1.2.1
  let ρstar := unitaryRhoStar hdA N₀
  have hρstar_spec := Classical.choose_spec hprops.2.2.2
  have hρstar_val : vecNormSq (unitaryKrausTrace N₀ ρstar.mat) = unitaryQ1 N₀ := hρstar_spec.1
  let h := unitaryKrausTrace N₀ ρstar.mat
  let H := unitaryH hdA N₀
  have hReH_ge : ((1 / 2 : ℂ) • (H + Hᴴ) - (unitaryQ1 N₀ : ℂ) • (1 : Matrix (Fin dA) (Fin dA) ℂ)).PosSemidef :=
    hρstar_spec.2.2.1
  -- Always `negLogEReal q_1 ≤ lowerParExponent` via i.i.d. `ρstar^{⊗ n}`
  have hlb_par : ∀ n : ℕ, parallelOverlapInf N₀ n ≤ (unitaryQ1 N₀) ^ n := fun n => by
    have hbdd : BddBelow { v : ℝ | ∃ τ : DensityMatrix (dA ^ n),
        v = ∑ i : Fin (channelPower N₀ n).numKraus, ‖(τ.mat * (channelPower N₀ n).kraus i).trace‖ ^ 2 } := by
      refine ⟨0, ?_⟩; rintro _ ⟨_, rfl⟩; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hval : ∑ i : Fin (channelPower N₀ n).numKraus,
        ‖((densityPower ρstar n).mat * (channelPower N₀ n).kraus i).trace‖ ^ 2 = (unitaryQ1 N₀) ^ n := by
      rw [parallelOverlap_eq_kronKraus]
      simp_rw [trace_densityPower_kronKraus, norm_prod, ← Finset.prod_pow]
      rw [← Fintype.prod_sum (fun (_ : Fin n) (i : Fin N₀.numKraus) => ‖unitaryKrausTrace N₀ ρstar.mat i‖ ^ 2)]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact hρstar_val ▸ rfl
    rw [← hval]
    exact csInf_le hbdd ⟨densityPower ρstar n, rfl⟩
  have hexp_ge : negLogEReal (unitaryQ1 N₀) ≤ lowerParExponent N₀ (idChannel dA) := by
    rw [(theorem3_a hdA N₀).1.2]
    have h1 := le_iSup (fun n : ℕ+ => negLogEReal (parallelOverlapInf N₀ n) / ((n : ℕ) : EReal)) 1
    have hle1 : parallelOverlapInf N₀ 1 ≤ unitaryQ1 N₀ := by simpa using hlb_par 1
    have hmon : negLogEReal (unitaryQ1 N₀) ≤ negLogEReal (parallelOverlapInf N₀ 1) := by
      unfold negLogEReal
      by_cases h0 : parallelOverlapInf N₀ 1 ≤ 0
      · simp [h0]
      · have hpos1 : 0 < parallelOverlapInf N₀ 1 := lt_of_not_ge h0
        have hpos2 : 0 < unitaryQ1 N₀ := lt_of_lt_of_le hpos1 hle1
        rw [if_neg (not_le.mpr hpos2), if_neg h0, EReal.coe_le_coe_iff]
        exact neg_le_neg (Real.log_le_log hpos1 hle1)
    have hdiv1 : negLogEReal (parallelOverlapInf N₀ 1) / ((1 : ℕ) : EReal) = negLogEReal (parallelOverlapInf N₀ 1) := by
      simp
    exact hmon.trans (hdiv1 ▸ h1)
  constructor
  · -- `ξ_par = -ln q_1 → H.IsHermitian` (by contrapositive)
    intro heq
    by_contra hnot_herm
    have hq1_pos : 0 < unitaryQ1 N₀ := by
      by_contra h0; push Not at h0
      have hq0 : unitaryQ1 N₀ = 0 := le_antisymm h0 hq1_nn
      rw [hq0] at hρstar_val
      have hh0 : h = 0 := vecNormSq_eq_zero_iff.mp hρstar_val
      have hH0 : unitaryH hdA N₀ = 0 := by
        dsimp [unitaryH, unitaryK]; apply Finset.sum_eq_zero; intro i _
        have : unitaryKrausTrace N₀ (unitaryRhoStar hdA N₀).mat i = 0 := congrFun hh0 i
        simp [this]
      rw [hH0] at hnot_herm; exact hnot_herm Matrix.isHermitian_zero
    obtain ⟨σ, hσ_im⟩ := exists_state_im_trace_ne_zero hdA H hnot_herm
    let k : ℂ := (σ.mat * H).trace
    have hk_re : unitaryQ1 N₀ ≤ k.re := by
      have hnn := (posSemidef_mul_trace_nonneg hReH_ge σ.posSemidef).1
      rw [sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_smul, σ.trace_one, smul_eq_mul, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at hnn
      have hre_eq : ((1 / 2 : ℂ) * ((H + Hᴴ) * σ.mat).trace).re = (σ.mat * H).trace.re := by
        rw [add_mul, Matrix.trace_add]
        have hconj : (Hᴴ * σ.mat).trace = star (σ.mat * H).trace := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, σ.posSemidef.isHermitian.eq]
        rw [hconj, Matrix.trace_mul_comm H σ.mat, Complex.star_def, Complex.add_conj]
        simp
      rw [hre_eq] at hnn; linarith
    have hk_re_pos : 0 < k.re := lt_of_lt_of_le hq1_pos hk_re
    have hk_ne : k ≠ 0 := fun h0 => hσ_im (by rw [show (σ.mat * H).trace = 0 from h0]; rfl)
    -- Pick `n ≥ 2` with `(k ^ n).re < 0`
    let θ := |k.arg|
    have hθ_pos : 0 < θ := by
      dsimp [θ]; rw [abs_pos]; intro harg0
      have him0 : k.im = 0 := by
        have := Complex.norm_mul_sin_arg k; rw [harg0, Real.sin_zero, mul_zero] at this; exact this.symm
      exact hσ_im him0
    have hθ_lt : θ < Real.pi / 2 := by
      have h1 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hk_re_pos)
      have h2 := Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hk_re_pos)
      exact abs_lt.mpr ⟨h2, h1⟩
    let n : ℕ := Nat.floor (Real.pi / (2 * θ)) + 1
    have hn_ge2 : 2 ≤ n := by
      have hgt1 : 1 < Real.pi / (2 * θ) := (one_lt_div (by positivity)).mpr (by linarith)
      have hfl : 1 ≤ Nat.floor (Real.pi / (2 * θ)) := Nat.le_floor hgt1.le
      omega
    have hnθ_gt : Real.pi / 2 < (n : ℝ) * θ := by
      have hlt := Nat.lt_floor_add_one (Real.pi / (2 * θ))
      have h1 : Real.pi / (2 * θ) < (n : ℝ) := by exact_mod_cast hlt
      have := (div_lt_iff₀ (by positivity : 0 < 2 * θ)).mp h1
      linarith
    have hnθ_lt : (n : ℝ) * θ < Real.pi := by
      have hle : (Nat.floor (Real.pi / (2 * θ)) : ℝ) ≤ Real.pi / (2 * θ) :=
        Nat.floor_le (by positivity)
      have h1 : (n : ℝ) ≤ Real.pi / (2 * θ) + 1 := by push_cast [n]; linarith
      have h2 : (n : ℝ) * (2 * θ) ≤ Real.pi + 2 * θ := by
        calc (n : ℝ) * (2 * θ) ≤ (Real.pi / (2 * θ) + 1) * (2 * θ) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = Real.pi + 2 * θ := by field_simp [(by positivity : (2 * θ) ≠ 0)]
      linarith
    have hkn_re_neg : (k ^ n).re < 0 := by
      have hk_polar : k = (‖k‖ : ℂ) * Complex.exp (Complex.I * (k.arg : ℂ)) := by
        have := Complex.norm_mul_exp_arg_mul_I k; rw [mul_comm (k.arg : ℂ) Complex.I] at this; exact this.symm
      have hkn : k ^ n = ((‖k‖ ^ n : ℝ) : ℂ) * Complex.exp (Complex.I * (((n : ℝ) * k.arg : ℝ) : ℂ)) := by
        conv_lhs => rw [hk_polar]
        rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
        congr 2; push_cast; ring
      rw [hkn, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hexp_re : (Complex.exp (Complex.I * (((n : ℝ) * k.arg : ℝ) : ℂ))).re = Real.cos ((n : ℝ) * k.arg) := by
        rw [mul_comm, Complex.exp_mul_I, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, ← Complex.ofReal_cos, Complex.ofReal_re, ← Complex.ofReal_sin,
          Complex.ofReal_im]; ring
      rw [hexp_re]
      have hcos_eq : Real.cos ((n : ℝ) * k.arg) = Real.cos ((n : ℝ) * θ) := by
        dsimp [θ]
        rcases le_or_gt 0 k.arg with hpos | hneg
        · rw [abs_of_nonneg hpos]
        · rw [abs_of_neg hneg, mul_neg, Real.cos_neg]
      rw [hcos_eq]
      have hcos_neg : Real.cos ((n : ℝ) * θ) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hnθ_gt (by linarith)
      exact mul_neg_of_pos_of_neg (pow_pos (norm_pos_iff.mpr hk_ne) n) hcos_neg
    -- Convex combination `τ_t = (1 - t) ρstar^{⊗ n} + t σ^{⊗ n}` has `L(τ_t) < q_1^n` for small `t > 0`
    let B : ℝ := ∑ ω : Fin n → Fin N₀.numKraus, ‖((densityPower σ n).mat * kronKraus N₀ n ω).trace‖ ^ 2
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
    let C : ℝ := (unitaryQ1 N₀) ^ n - 2 * (k ^ n).re + B
    have hC_pos : 0 < C := by dsimp [C]; linarith [pow_pos hq1_pos n]
    let t : ℝ := min (1 / 2) (((unitaryQ1 N₀) ^ n - (k ^ n).re) / C)
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos (by linarith [pow_pos hq1_pos n]) hC_pos)
    have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
    let τt : DensityMatrix (dA ^ n) :=
      { mat := ((1 - t : ℝ) : ℂ) • (densityPower ρstar n).mat + (t : ℂ) • (densityPower σ n).mat
        posSemidef := (Matrix.PosSemidef.smul (densityPower ρstar n).posSemidef
            (Complex.le_def.mpr ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; linarith,
              by simp only [Complex.zero_im, Complex.ofReal_im]⟩)).add
          (Matrix.PosSemidef.smul (densityPower σ n).posSemidef
            (Complex.le_def.mpr ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; exact ht0.le,
              by simp only [Complex.zero_im, Complex.ofReal_im]⟩))
        trace_one := by
          rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, (densityPower ρstar n).trace_one,
            (densityPower σ n).trace_one, smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add]; simp }
    have hLt_eq : ∑ i : Fin (channelPower N₀ n).numKraus, ‖(τt.mat * (channelPower N₀ n).kraus i).trace‖ ^ 2 =
        (unitaryQ1 N₀) ^ n + 2 * t * ((k ^ n).re - (unitaryQ1 N₀) ^ n) + t ^ 2 * C := by
      rw [parallelOverlap_eq_kronKraus]
      have hterm : ∀ ω : Fin n → Fin N₀.numKraus,
          ‖(τt.mat * kronKraus N₀ n ω).trace‖ ^ 2 =
          (1 - t) ^ 2 * ‖((densityPower ρstar n).mat * kronKraus N₀ n ω).trace‖ ^ 2 +
          2 * t * (1 - t) * (star ((densityPower ρstar n).mat * kronKraus N₀ n ω).trace *
            ((densityPower σ n).mat * kronKraus N₀ n ω).trace).re +
          t ^ 2 * ‖((densityPower σ n).mat * kronKraus N₀ n ω).trace‖ ^ 2 := fun ω => by
        have hlin : (τt.mat * kronKraus N₀ n ω).trace =
            ((1 - t : ℝ) : ℂ) * ((densityPower ρstar n).mat * kronKraus N₀ n ω).trace +
            (t : ℂ) * ((densityPower σ n).mat * kronKraus N₀ n ω).trace := by
          simp only [τt, add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
        rw [hlin]
        set a := ((densityPower ρstar n).mat * kronKraus N₀ n ω).trace
        set b := ((densityPower σ n).mat * kronKraus N₀ n ω).trace
        have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := fun z => by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        rw [hsq, hsq, hsq]
        simp only [star_add, star_mul', RCLike.star_def, Complex.conj_ofReal]
        have hba : (star b * a).re = (star a * b).re := by
          rw [← Complex.conj_re (star a * b), map_mul, Complex.star_def, Complex.conj_conj, mul_comm]
        have h1 : (((1 - t : ℝ) : ℂ) * star a + (t : ℂ) * star b) * (((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b) =
            (((1 - t) ^ 2 : ℝ) : ℂ) * (star a * a) + ((t * (1 - t) : ℝ) : ℂ) * (star a * b + star b * a) +
            ((t ^ 2 : ℝ) : ℂ) * (star b * b) := by push_cast; ring
        change ((((1 - t : ℝ) : ℂ) * star a + (t : ℂ) * star b) * (((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b)).re = _
        rw [h1]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hba,
          Complex.star_def, Complex.conj_re, Complex.conj_im]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsum_ρ : ∑ ω : Fin n → Fin N₀.numKraus, ‖((densityPower ρstar n).mat * kronKraus N₀ n ω).trace‖ ^ 2 =
          (unitaryQ1 N₀) ^ n := by
        simp_rw [trace_densityPower_kronKraus, norm_prod, ← Finset.prod_pow]
        rw [← Fintype.prod_sum (fun (_ : Fin n) (i : Fin N₀.numKraus) => ‖unitaryKrausTrace N₀ ρstar.mat i‖ ^ 2)]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact hρstar_val ▸ rfl
      have hsum_cross : ∑ ω : Fin n → Fin N₀.numKraus,
          (star ((densityPower ρstar n).mat * kronKraus N₀ n ω).trace *
            ((densityPower σ n).mat * kronKraus N₀ n ω).trace).re = (k ^ n).re := by
        rw [← Complex.re_sum]
        congr 1
        simp_rw [trace_densityPower_kronKraus, star_prod, ← Finset.prod_mul_distrib]
        rw [← Fintype.prod_sum (fun (_ : Fin n) (i : Fin N₀.numKraus) =>
          star (unitaryKrausTrace N₀ ρstar.mat i) * unitaryKrausTrace N₀ σ.mat i)]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        simp only [k, H, unitaryH, unitaryK, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
          smul_eq_mul, unitaryKrausTrace]
        rfl
      rw [hsum_ρ, hsum_cross]
      dsimp [C, B]; ring
    have hLt_lt : ∑ i : Fin (channelPower N₀ n).numKraus, ‖(τt.mat * (channelPower N₀ n).kraus i).trace‖ ^ 2 <
        (unitaryQ1 N₀) ^ n := by
      rw [hLt_eq]
      have ht_le : t ≤ ((unitaryQ1 N₀) ^ n - (k ^ n).re) / C := min_le_right _ _
      have htC : t * C ≤ (unitaryQ1 N₀) ^ n - (k ^ n).re := (le_div_iff₀ hC_pos).mp ht_le
      nlinarith [pow_pos hq1_pos n]
    have hLpar_lt : parallelOverlapInf N₀ n < (unitaryQ1 N₀) ^ n := by
      have hbdd : BddBelow { v : ℝ | ∃ τ : DensityMatrix (dA ^ n),
          v = ∑ i : Fin (channelPower N₀ n).numKraus, ‖(τ.mat * (channelPower N₀ n).kraus i).trace‖ ^ 2 } := by
        refine ⟨0, ?_⟩; rintro _ ⟨_, rfl⟩; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact lt_of_le_of_lt (csInf_le hbdd ⟨τt, rfl⟩) hLt_lt
    -- Deduce `lowerParExponent > negLogEReal q_1`, contradicting `heq`
    have hstrict : negLogEReal (unitaryQ1 N₀) < lowerParExponent N₀ (idChannel dA) := by
      rw [(theorem3_a hdA N₀).1.2]
      let np : ℕ+ := ⟨n, by omega⟩
      have hle_sup := le_iSup (fun m : ℕ+ => negLogEReal (parallelOverlapInf N₀ m) / ((m : ℕ) : EReal)) np
      refine lt_of_lt_of_le ?_ hle_sup
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      rw [negLogEReal, if_neg (not_le.mpr hq1_pos)]
      by_cases h0 : parallelOverlapInf N₀ n ≤ 0
      · change ((-Real.log (unitaryQ1 N₀) : ℝ) : EReal) < negLogEReal (parallelOverlapInf N₀ n) / ((n : ℕ) : EReal)
        rw [negLogEReal, if_pos h0]
        have htop : (⊤ : EReal) / ((n : ℕ) : EReal) = ⊤ :=
          EReal.top_div_of_pos_ne_top (by exact_mod_cast (by omega : 0 < n)) (EReal.coe_ne_top _)
        rw [htop]; exact EReal.coe_lt_top _
      · have hposL : 0 < parallelOverlapInf N₀ n := lt_of_not_ge h0
        change ((-Real.log (unitaryQ1 N₀) : ℝ) : EReal) < negLogEReal (parallelOverlapInf N₀ n) / ((n : ℕ) : EReal)
        rw [negLogEReal, if_neg h0, show ((n : ℕ) : EReal) = ((n : ℝ) : EReal) from rfl, ← EReal.coe_div,
          EReal.coe_lt_coe_iff]
        rw [lt_div_iff₀ hn_pos]
        have hlog := Real.log_lt_log hposL hLpar_lt
        rw [Real.log_pow] at hlog; linarith
    rw [heq] at hstrict; exact lt_irrefl _ hstrict
  · -- `H.IsHermitian → ξ_par = -ln q_1`
    intro hH_herm
    apply le_antisymm _ hexp_ge
    by_cases hq0 : unitaryQ1 N₀ = 0
    · rw [hq0, negLogEReal, if_pos le_rfl]; exact le_top
    · have hq1_pos : 0 < unitaryQ1 N₀ := lt_of_le_of_ne hq1_nn (Ne.symm hq0)
      have hH_ge : (H - (unitaryQ1 N₀ : ℂ) • (1 : Matrix (Fin dA) (Fin dA) ℂ)).PosSemidef := by
        have h1 : (1 / 2 : ℂ) • (H + Hᴴ) = H := by
          rw [hH_herm.eq]; ext i j; simp; ring
        rwa [h1] at hReH_ge
      rw [(theorem3_a hdA N₀).1.2]
      apply iSup_le; intro m
      have hL_ge : (unitaryQ1 N₀) ^ (m : ℕ) ≤ parallelOverlapInf N₀ m := by
        have hne : { v : ℝ | ∃ τ : DensityMatrix (dA ^ (m : ℕ)),
            v = ∑ i : Fin (channelPower N₀ m).numKraus, ‖(τ.mat * (channelPower N₀ m).kraus i).trace‖ ^ 2 }.Nonempty :=
          ⟨_, densityPower ρstar m, rfl⟩
        apply le_csInf hne
        rintro _ ⟨τ, rfl⟩
        rw [parallelOverlap_eq_kronKraus]
        have hKn_ge : (unitaryQ1 N₀) ^ (m : ℕ) ≤ (τ.mat * kronPower H m).trace.re := by
          have hpsd := kronPower_posSemidef_ge H (unitaryQ1 N₀) hq1_nn hH_ge m
          have hnn := (posSemidef_mul_trace_nonneg hpsd τ.posSemidef).1
          rw [sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
            τ.trace_one, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re,
            Matrix.trace_mul_comm (kronPower H m) τ.mat] at hnn
          linarith
        -- Cauchy-Schwarz: `q_1^(2m) ≤ |Tr(τ H^{⊗ m})|^2 ≤ q_1^m * L(τ)`
        let eW := Fintype.equivFin (Fin m → Fin N₀.numKraus)
        let a : Fin (Fintype.card (Fin m → Fin N₀.numKraus)) → ℂ := fun idx => ∏ k : Fin m, h (eW.symm idx k)
        let b : Fin (Fintype.card (Fin m → Fin N₀.numKraus)) → ℂ := fun idx => (τ.mat * kronKraus N₀ m (eW.symm idx)).trace
        have hcs := vecInner_cauchy_schwarz a b
        have hna : vecNormSq a = (unitaryQ1 N₀) ^ (m : ℕ) := by
          unfold vecNormSq
          rw [← Equiv.sum_comp eW]
          simp_rw [a, Equiv.symm_apply_apply, norm_prod, ← Finset.prod_pow]
          rw [← Fintype.prod_sum (fun (_ : Fin m) (i : Fin N₀.numKraus) => ‖h i‖ ^ 2)]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact hρstar_val ▸ rfl
        have hnb : vecNormSq b = ∑ ω : Fin m → Fin N₀.numKraus, ‖(τ.mat * kronKraus N₀ m ω).trace‖ ^ 2 := by
          unfold vecNormSq; rw [← Equiv.sum_comp eW]; simp_rw [b, Equiv.symm_apply_apply]
        have hab : vecInner a b = (τ.mat * kronPower H m).trace := by
          unfold vecInner; rw [← Equiv.sum_comp eW]; simp_rw [a, b, Equiv.symm_apply_apply]
          change ∑ ω : Fin m → Fin N₀.numKraus, star (∏ k : Fin m, h (ω k)) * (τ.mat * kronKraus N₀ m ω).trace =
            (τ.mat * kronPower (unitaryK N₀ (fun i => star (h i))) m).trace
          rw [kronPower_unitaryK N₀ (fun i => star (h i)) m, Matrix.mul_sum, Matrix.trace_sum]
          refine Finset.sum_congr rfl fun ω _ => ?_
          simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, star_prod]
        have hge : (unitaryQ1 N₀) ^ (m : ℕ) ≤ ‖vecInner a b‖ := by
          rw [hab]; exact hKn_ge.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
        have hsq : ((unitaryQ1 N₀) ^ (m : ℕ)) ^ 2 ≤ (unitaryQ1 N₀) ^ (m : ℕ) * vecNormSq b := by
          calc ((unitaryQ1 N₀) ^ (m : ℕ)) ^ 2 ≤ ‖vecInner a b‖ ^ 2 := pow_le_pow_left₀ (pow_nonneg hq1_nn _) hge 2
            _ ≤ vecNormSq a * vecNormSq b := hcs
            _ = (unitaryQ1 N₀) ^ (m : ℕ) * vecNormSq b := by rw [hna]
        have hpos : 0 < (unitaryQ1 N₀) ^ (m : ℕ) := pow_pos hq1_pos _
        rw [← hnb]; nlinarith
      have hposL : 0 < parallelOverlapInf N₀ m := lt_of_lt_of_le (pow_pos hq1_pos _) hL_ge
      rw [negLogEReal, if_neg (not_le.mpr hposL), negLogEReal, if_neg (not_le.mpr hq1_pos),
        show ((m : ℕ) : EReal) = (((m : ℕ) : ℝ) : EReal) from rfl, ← EReal.coe_div, EReal.coe_le_coe_iff]
      have hm_pos : (0 : ℝ) < (m : ℕ) := Nat.cast_pos.mpr m.pos
      rw [div_le_iff₀ hm_pos]
      have hlog := Real.log_le_log (pow_pos hq1_pos _) hL_ge
      rw [Real.log_pow] at hlog; linarith

/-! ## Section 5: Theorem 3(c) — Coherent Adaptive Improvement Criterion -/

/-- Helper: given a `2 × 2` logical unitary sequence `U : Fin n → Matrix (Fin 2) (Fin 2) ℂ`
    and two states `ρ₀, ρ₁ : DensityMatrix dA`, build an `n`-query `PurifiedAdaptive` strategy
    whose overlap amplitude on Kraus string `ω` equals
    `(M_{ω(n-1)} * U_{n-1} * ... * M_{ω(0)} * U_0 |0⟩)` paired with `(U_{n-1} * ... * U_0 |0⟩)`
    — more precisely, for any `V_step : Fin n → Matrix (Fin 2) (Fin 2) ℂ` of unitaries,
    `vecInner (P.evalOp 1) (P.evalString N₀.kraus ω) = vecInner (W_id |0⟩) (W_ω |0⟩)` where
    `W_id = V_{n-1} * ... * V_0` and `W_ω = M_{ω(n-1)} * V_{n-1} * ... * M_{ω(0)} * V_0`
    with `M_i = diag(Tr(ρ₀ K_i), Tr(ρ₁ K_i))`. -/
private lemma exists_logical2D_purifiedAdaptive {dA : ℕ} (hdA : 0 < dA)
    (ρ₀ ρ₁ : DensityMatrix dA) :
    ∀ (n : ℕ) (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (_hU : ∀ k, (U k)ᴴ * U k = 1),
      ∃ (dOut : ℕ) (P : PurifiedAdaptive dA n dOut),
        ∀ (N₀ : QuantumChannel dA dA) (ω : Fin n → Fin N₀.numKraus),
          let M : Fin N₀.numKraus → Matrix (Fin 2) (Fin 2) ℂ := fun i =>
            Matrix.diagonal fun b : Fin 2 =>
              if b = 0 then unitaryKrausTrace N₀ ρ₀.mat i else unitaryKrausTrace N₀ ρ₁.mat i
          let e0 : Fin 2 → ℂ := fun b => if b = 0 then 1 else 0
          let vId : Fin 2 → ℂ := Fin.foldl n (fun acc k => (U k).mulVec acc) e0
          let vStr : Fin 2 → ℂ := Fin.foldl n (fun acc k => (M (ω k)).mulVec ((U k).mulVec acc)) e0
          vecInner (P.evalOp 1) (P.evalString N₀.kraus ω) = vecInner vId vStr := by
  -- Canonical purifications `ψ₀, ψ₁ : Fin (dA * dA) → ℂ` of `ρ₀, ρ₁`
  let S₀ := CFC.sqrt ρ₀.mat
  let S₁ := CFC.sqrt ρ₁.mat
  have hS₀_sq : S₀ * S₀ᴴ = ρ₀.mat := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ₀.mat)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self ρ₀.mat (Matrix.nonneg_iff_posSemidef.mpr ρ₀.posSemidef)]
  have hS₁_sq : S₁ * S₁ᴴ = ρ₁.mat := by
    rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ₁.mat)).isHermitian.eq,
      CFC.sqrt_mul_sqrt_self ρ₁.mat (Matrix.nonneg_iff_posSemidef.mpr ρ₁.posSemidef)]
  let ψ₀ : Fin (dA * dA) → ℂ := fun idx => let p := finProdFinEquiv.symm idx; S₀ p.2 p.1
  let ψ₁ : Fin (dA * dA) → ℂ := fun idx => let p := finProdFinEquiv.symm idx; S₁ p.2 p.1
  have hψ_tr : ∀ (S : Matrix (Fin dA) (Fin dA) ℂ) (ρ : DensityMatrix dA),
      S * Sᴴ = ρ.mat →
      ∀ (A : Matrix (Fin dA) (Fin dA) ℂ),
        let ψ : Fin (dA * dA) → ℂ := fun idx => let p := finProdFinEquiv.symm idx; S p.2 p.1
        vecInner ψ ((kronMat (1 : Matrix (Fin dA) (Fin dA) ℂ) A).mulVec ψ) = (ρ.mat * A).trace := by
    intro S ρ hS A ψ
    rw [← hS]
    simp only [vecInner, Matrix.mulVec, dotProduct, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hlhs : ∑ r : Fin dA, ∑ a₁ : Fin dA,
        star (ψ (finProdFinEquiv (r, a₁))) *
          ∑ x : Fin (dA * dA), kronMat (1 : Matrix (Fin dA) (Fin dA) ℂ) A (finProdFinEquiv (r, a₁)) x * ψ x =
        ∑ r : Fin dA, ∑ a₁ : Fin dA, ∑ a₂ : Fin dA,
          star (S a₁ r) * (A a₁ a₂ * S a₂ r) := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a₁ _ => ?_
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single r]
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ => by
          rw [kronMat_finProd', Matrix.one_apply_eq, one_mul]; simp only [ψ, Equiv.symm_apply_apply]
      · intro r' _ hr'; apply Finset.sum_eq_zero; intro a₂ _
        rw [kronMat_finProd', Matrix.one_apply_ne (Ne.symm hr'), zero_mul, zero_mul]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hlhs]
    have hrhs : ∑ x : Fin dA, ∑ y : Fin dA, (∑ z : Fin dA, S x z * star (S y z)) * A y x =
        ∑ r : Fin dA, ∑ a₁ : Fin dA, ∑ a₂ : Fin dA, star (S a₁ r) * (A a₁ a₂ * S a₂ r) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext a₁; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by ring
    exact hrhs.symm
  have hS_tr : ∀ (S : Matrix (Fin dA) (Fin dA) ℂ) (ρ : DensityMatrix dA),
      S * Sᴴ = ρ.mat →
      ∀ A : Matrix (Fin dA) (Fin dA) ℂ,
        (∑ r : Fin dA, ∑ a₁ : Fin dA, ∑ a₂ : Fin dA, star (S a₁ r) * A a₁ a₂ * S a₂ r) = (ρ.mat * A).trace := by
    intro S ρ hS A
    rw [← hS, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by ring
  -- Preparation isometry `V_prep : Fin ((2 * dA) * dA) × Fin 2 → ℂ`
  let Vprep : Matrix (Fin ((2 * dA) * dA)) (Fin 2) ℂ := Matrix.of fun x b =>
    let px := finProdFinEquiv.symm x
    let pbr := finProdFinEquiv.symm px.1
    if pbr.1 = b then (if b = 0 then S₀ px.2 pbr.2 else S₁ px.2 pbr.2) else 0
  have hVprep_iso : Vprepᴴ * Vprep = 1 := by
    ext b₁ b₂
    simp only [Vprep, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hinner : ∀ x : Fin (2 * dA),
        ∑ a : Fin dA,
          star (if (finProdFinEquiv.symm x).1 = b₁ then (if b₁ = 0 then S₀ a (finProdFinEquiv.symm x).2 else S₁ a (finProdFinEquiv.symm x).2) else 0) *
          (if (finProdFinEquiv.symm x).1 = b₂ then (if b₂ = 0 then S₀ a (finProdFinEquiv.symm x).2 else S₁ a (finProdFinEquiv.symm x).2) else 0) =
        if (finProdFinEquiv.symm x).1 = b₁ ∧ b₁ = b₂ then
          ∑ a : Fin dA, star (if b₁ = 0 then S₀ a (finProdFinEquiv.symm x).2 else S₁ a (finProdFinEquiv.symm x).2) *
            (if b₁ = 0 then S₀ a (finProdFinEquiv.symm x).2 else S₁ a (finProdFinEquiv.symm x).2)
        else 0 := fun x => by
      by_cases h1 : (finProdFinEquiv.symm x).1 = b₁ ∧ b₁ = b₂
      · rcases h1 with ⟨hx, hb⟩; subst hb; simp only [hx, and_self, ↓reduceIte]
      · rw [if_neg h1]; apply Finset.sum_eq_zero; intro a _
        by_cases hx1 : (finProdFinEquiv.symm x).1 = b₁
        · have hne : b₁ ≠ b₂ := fun h2 => h1 ⟨hx1, h2⟩
          simp only [hx1, if_neg hne, ↓reduceIte, mul_zero]
        · simp only [hx1, ↓reduceIte, star_zero, zero_mul]
    simp_rw [Equiv.symm_apply_apply, hinner]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    simp_rw [Equiv.symm_apply_apply]
    by_cases hb : b₁ = b₂
    · subst hb; rw [if_pos rfl, Finset.sum_eq_single b₁]
      · simp only [and_self, ↓reduceIte]
        by_cases hb0 : b₁ = 0
        · simp only [hb0, ↓reduceIte]
          have h := hψ_tr S₀ ρ₀ hS₀_sq 1
          dsimp only at h
          rw [kronMat_one, Matrix.one_mulVec, Matrix.mul_one, ρ₀.trace_one] at h
          rw [← h]; unfold vecInner
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
          simp_rw [Equiv.symm_apply_apply]
        · simp only [hb0, ↓reduceIte]
          have h := hψ_tr S₁ ρ₁ hS₁_sq 1
          dsimp only at h
          rw [kronMat_one, Matrix.one_mulVec, Matrix.mul_one, ρ₁.trace_one] at h
          rw [← h]; unfold vecInner
          rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
          simp_rw [Equiv.symm_apply_apply]
      · intro b _ hb'; apply Finset.sum_eq_zero; intro r _; simp [hb']
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · rw [if_neg hb]; apply Finset.sum_eq_zero; intro b _; apply Finset.sum_eq_zero; intro r _; simp [hb]
  -- Core identity: `Vprepᴴ * (I_{2 dA} ⊗ A) * Vprep = diag(Tr(ρ₀ A), Tr(ρ₁ A))`
  have hVprep_diag : ∀ A : Matrix (Fin dA) (Fin dA) ℂ,
      Vprepᴴ * kronMat (1 : Matrix (Fin (2 * dA)) (Fin (2 * dA)) ℂ) A * Vprep =
      Matrix.diagonal fun b : Fin 2 => if b = 0 then (ρ₀.mat * A).trace else (ρ₁.mat * A).trace := by
    intro A; ext b₁ b₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    have hinner : ∀ x : Fin ((2 * dA) * dA),
        (∑ y : Fin ((2 * dA) * dA), star (Vprep y b₁) * kronMat (1 : Matrix (Fin (2 * dA)) (Fin (2 * dA)) ℂ) A y x) =
        let px := finProdFinEquiv.symm x
        let pbr := finProdFinEquiv.symm px.1
        if pbr.1 = b₁ then ∑ a₁ : Fin dA, star (if b₁ = 0 then S₀ a₁ pbr.2 else S₁ a₁ pbr.2) * A a₁ px.2 else 0 := fun x => by
      obtain ⟨br, a₂, rfl⟩ : ∃ br a₂, x = finProdFinEquiv (br, a₂) :=
        ⟨(finProdFinEquiv.symm x).1, (finProdFinEquiv.symm x).2, (finProdFinEquiv.apply_symm_apply x).symm⟩
      obtain ⟨b, r, rfl⟩ : ∃ b r, br = finProdFinEquiv (b, r) :=
        ⟨(finProdFinEquiv.symm br).1, (finProdFinEquiv.symm br).2, (finProdFinEquiv.apply_symm_apply br).symm⟩
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single (finProdFinEquiv (b, r))]
      · simp only [Equiv.symm_apply_apply]
        by_cases hbb : b = b₁
        · rw [if_pos hbb]; refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [kronMat_finProd', Matrix.one_apply_eq, one_mul]
          simp only [Vprep, Matrix.of_apply, Equiv.symm_apply_apply, hbb, ↓reduceIte]
        · rw [if_neg hbb]; apply Finset.sum_eq_zero; intro a₁ _
          rw [kronMat_finProd', Matrix.one_apply_eq, one_mul]
          simp only [Vprep, Matrix.of_apply, Equiv.symm_apply_apply, hbb, ↓reduceIte, star_zero, zero_mul]
      · intro br' _ hbr'; apply Finset.sum_eq_zero; intro a₁ _
        rw [kronMat_finProd', Matrix.one_apply_ne hbr', zero_mul, mul_zero]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    simp_rw [hinner]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    by_cases hb : b₁ = b₂
    · subst hb; rw [if_pos rfl, Finset.sum_eq_single b₁]
      · have hr : ∀ r : Fin dA, ∑ a₂ : Fin dA,
            (∑ a₁ : Fin dA, star (if b₁ = 0 then S₀ a₁ r else S₁ a₁ r) * A a₁ a₂) *
              Vprep (finProdFinEquiv (finProdFinEquiv (b₁, r), a₂)) b₁ =
            ∑ a₁ : Fin dA, ∑ a₂ : Fin dA,
              star (if b₁ = 0 then S₀ a₁ r else S₁ a₁ r) * A a₁ a₂ * (if b₁ = 0 then S₀ a₂ r else S₁ a₂ r) := fun r => by
          simp only [↓reduceIte, Vprep, Matrix.of_apply, Equiv.symm_apply_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
        simp only [Equiv.symm_apply_apply, ↓reduceIte]
        simp_rw [hr]
        by_cases hb0 : b₁ = 0
        · simp only [hb0, ↓reduceIte]
          exact hS_tr S₀ ρ₀ hS₀_sq A
        · simp only [hb0, ↓reduceIte]
          exact hS_tr S₁ ρ₁ hS₁_sq A
      · intro b _ hbb; apply Finset.sum_eq_zero; intro r _; apply Finset.sum_eq_zero; intro a₂ _
        simp only [Equiv.symm_apply_apply, if_neg hbb, zero_mul]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    · rw [if_neg hb]; apply Finset.sum_eq_zero; intro b _; apply Finset.sum_eq_zero; intro r _
      apply Finset.sum_eq_zero; intro a₂ _
      by_cases hbb : b = b₁
      · subst hbb
        simp only [Vprep, Matrix.of_apply, Equiv.symm_apply_apply, ↓reduceIte, if_neg hb, mul_zero]
      · simp only [Equiv.symm_apply_apply, if_neg hbb, zero_mul]
  -- Stronger inductive invariant: at step `n`, we also maintain an isometry `J : Fin dOut × Fin 2 → ℂ`
  -- such that `P.evalOp 1 = J *ᵥ vId` and `Jᴴ *ᵥ (P.evalString N₀.kraus ω) = vStr`!
  have hind : ∀ (n : ℕ) (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (_hU : ∀ k, (U k)ᴴ * U k = 1),
      ∃ (dOut : ℕ) (P : PurifiedAdaptive dA n dOut) (J : Matrix (Fin dOut) (Fin 2) ℂ),
        Jᴴ * J = 1 ∧
        P.evalOp 1 = J.mulVec (Fin.foldl n (fun acc k => (U k).mulVec acc) (fun b => if b = 0 then 1 else 0)) ∧
        ∀ (N₀ : QuantumChannel dA dA) (ω : Fin n → Fin N₀.numKraus),
          let M : Fin N₀.numKraus → Matrix (Fin 2) (Fin 2) ℂ := fun i =>
            Matrix.diagonal fun b : Fin 2 =>
              if b = 0 then unitaryKrausTrace N₀ ρ₀.mat i else unitaryKrausTrace N₀ ρ₁.mat i
          Jᴴ.mulVec (P.evalString N₀.kraus ω) =
            Fin.foldl n (fun acc k => (M (ω k)).mulVec ((U k).mulVec acc)) (fun b => if b = 0 then 1 else 0) := by
    intro n
    induction n with
    | zero =>
      intro U _
      let e0 : Fin 2 → ℂ := fun b => if b = 0 then 1 else 0
      have he0 : vecNormSq e0 = 1 := by simp [vecNormSq, e0, Fin.sum_univ_two]
      refine ⟨2, PurifiedAdaptive.base 2 (by norm_num) e0 he0, 1, by simp, ?_, fun N₀ ω => ?_⟩
      · simp [PurifiedAdaptive.evalOp, e0]
      · simp [PurifiedAdaptive.evalString, e0]
    | succ n ih =>
      intro U hU
      obtain ⟨dPrev, Pprev, Jprev, hJprev, hOp_prev, hStr_prev⟩ :=
        ih (fun k => U k.castSucc) (fun k => hU k.castSucc)
      let Un := U (Fin.last n)
      have hUn : Unᴴ * Un = 1 := hU (Fin.last n)
      let Pproj : Matrix (Fin dPrev) (Fin dPrev) ℂ := Jprev * Jprevᴴ
      have hP_herm : Pprojᴴ = Pproj := by simp [Pproj, Matrix.conjTranspose_mul]
      have hP_idem : Pproj * Pproj = Pproj := by
        dsimp [Pproj]; rw [Matrix.mul_assoc, ← Matrix.mul_assoc Jprevᴴ, hJprev, Matrix.one_mul]
      let dR := 2 * dA + dPrev
      have hdR : 0 < dR := by dsimp [dR]; omega
      let eSplit : Fin (2 * dA) ⊕ Fin dPrev ≃ Fin dR := finSumFinEquiv
      have heSplit_inl : ∀ r : Fin (2 * dA), (eSplit (Sum.inl r)).1 = r.1 := fun r => by
        dsimp [eSplit, dR]
      have heSplit_inr : ∀ r : Fin dPrev, (eSplit (Sum.inr r)).1 = 2 * dA + r.1 := fun r => by
        dsimp [eSplit, dR]
      -- Step isometry `W : Fin (dR * dA) × Fin dPrev → ℂ`:
      -- live block `r < 2 * dA`: `Vprep * Un * Jprevᴴ`
      -- garbage block `r ≥ 2 * dA`: `(1 - Pproj) ⊗ |0⟩_A`
      let W : Matrix (Fin (dR * dA)) (Fin dPrev) ℂ := Matrix.of fun x j =>
        let px := finProdFinEquiv.symm x
        if hlt : px.1.1 < 2 * dA then
          (Vprep * Un * Jprevᴴ) (finProdFinEquiv (⟨px.1.1, hlt⟩, px.2)) j
        else if px.2 = ⟨0, hdA⟩ then
          (1 - Pproj) ⟨px.1.1 - 2 * dA, by dsimp [dR] at px; omega⟩ j
        else 0
      have hW_iso : Wᴴ * W = 1 := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        -- Split sum over `r : Fin (2 * dA + dPrev)` into `Fin (2 * dA)` and `Fin dPrev`
        rw [← Equiv.sum_comp eSplit, Fintype.sum_sum_type]
        have hlive : ∑ r : Fin (2 * dA), ∑ a : Fin dA,
            star (W (finProdFinEquiv (eSplit (Sum.inl r), a)) i) *
              W (finProdFinEquiv (eSplit (Sum.inl r), a)) j = Pproj i j := by
          have hterm : ∀ (r : Fin (2 * dA)) (a : Fin dA),
              star (W (finProdFinEquiv (eSplit (Sum.inl r), a)) i) *
                W (finProdFinEquiv (eSplit (Sum.inl r), a)) j =
              star ((Vprep * Un * Jprevᴴ) (finProdFinEquiv (r, a)) i) *
                (Vprep * Un * Jprevᴴ) (finProdFinEquiv (r, a)) j := fun r a => by
            simp only [W, Matrix.of_apply, Equiv.symm_apply_apply, heSplit_inl, r.2, ↓reduceDIte]
          simp_rw [hterm]
          rw [← Fintype.sum_prod_type', Equiv.sum_comp finProdFinEquiv
            (fun x => star ((Vprep * Un * Jprevᴴ) x i) * (Vprep * Un * Jprevᴴ) x j)]
          have hmul : (Vprep * Un * Jprevᴴ)ᴴ * (Vprep * Un * Jprevᴴ) = Pproj := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
            calc Jprev * (Unᴴ * Vprepᴴ) * (Vprep * Un * Jprevᴴ)
                = Jprev * ((Unᴴ * (Vprepᴴ * Vprep) * Un) * Jprevᴴ) := by simp only [Matrix.mul_assoc]
              _ = Pproj := by rw [hVprep_iso, Matrix.mul_one, hUn, Matrix.one_mul]
          have h := congrFun (congrFun hmul i) j
          simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
        have hgarb : ∑ r : Fin dPrev, ∑ a : Fin dA,
            star (W (finProdFinEquiv (eSplit (Sum.inr r), a)) i) *
              W (finProdFinEquiv (eSplit (Sum.inr r), a)) j = (1 - Pproj) i j := by
          have hterm : ∀ r : Fin dPrev,
              ∑ a : Fin dA,
                star (W (finProdFinEquiv (eSplit (Sum.inr r), a)) i) *
                  W (finProdFinEquiv (eSplit (Sum.inr r), a)) j =
              star ((1 - Pproj) r i) * (1 - Pproj) r j := fun r => by
            rw [Finset.sum_eq_single ⟨0, hdA⟩]
            · have hnot : ¬ (2 * dA + r.1 < 2 * dA) := by omega
              have hsub : (⟨2 * dA + r.1 - 2 * dA, by omega⟩ : Fin dPrev) = r := Fin.ext (by dsimp; omega)
              simp only [W, Matrix.of_apply, Equiv.symm_apply_apply, heSplit_inr, hnot, ↓reduceDIte, ↓reduceIte, hsub]
            · intro a _ ha
              have hnot : ¬ (2 * dA + r.1 < 2 * dA) := by omega
              simp only [W, Matrix.of_apply, Equiv.symm_apply_apply, heSplit_inr, hnot, ↓reduceDIte,
                ite_eq_right_iff, star_zero, zero_mul]
              simp [ha]
            · intro h0; exact absurd (Finset.mem_univ _) h0
          simp_rw [hterm]
          have hmul : (1 - Pproj)ᴴ * (1 - Pproj) = 1 - Pproj := by
            rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm, sub_mul, mul_sub, mul_sub,
              Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hP_idem]; abel
          have h := congrFun (congrFun hmul i) j
          simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
        rw [hlive, hgarb]; simp only [Matrix.sub_apply, add_sub_cancel, Matrix.one_apply]
      -- Next embedding isometry `Jnext : Fin (dR * dA) × Fin 2 → ℂ` (embeds `Vprep` into the live block)
      let Jnext : Matrix (Fin (dR * dA)) (Fin 2) ℂ := Matrix.of fun x b =>
        let px := finProdFinEquiv.symm x
        if hlt : px.1.1 < 2 * dA then Vprep (finProdFinEquiv (⟨px.1.1, hlt⟩, px.2)) b else 0
      have hJnext_iso : Jnextᴴ * Jnext = 1 := by
        ext b₁ b₂
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        rw [← Equiv.sum_comp eSplit, Fintype.sum_sum_type]
        have h0 : ∑ r : Fin dPrev, ∑ a : Fin dA,
            star (Jnext (finProdFinEquiv (eSplit (Sum.inr r), a)) b₁) *
              Jnext (finProdFinEquiv (eSplit (Sum.inr r), a)) b₂ = 0 := by
          apply Finset.sum_eq_zero; intro r _; apply Finset.sum_eq_zero; intro a _
          have hnot : ¬ (2 * dA + r.1 < 2 * dA) := by omega
          simp only [Jnext, Matrix.of_apply, Equiv.symm_apply_apply, heSplit_inr, hnot, ↓reduceDIte, star_zero, zero_mul]
        rw [h0, add_zero]
        have h1 : ∑ r : Fin (2 * dA), ∑ a : Fin dA,
            star (Jnext (finProdFinEquiv (eSplit (Sum.inl r), a)) b₁) *
              Jnext (finProdFinEquiv (eSplit (Sum.inl r), a)) b₂ = (Vprepᴴ * Vprep) b₁ b₂ := by
          have hterm : ∀ (r : Fin (2 * dA)) (a : Fin dA),
              star (Jnext (finProdFinEquiv (eSplit (Sum.inl r), a)) b₁) *
                Jnext (finProdFinEquiv (eSplit (Sum.inl r), a)) b₂ =
              star (Vprep (finProdFinEquiv (r, a)) b₁) * Vprep (finProdFinEquiv (r, a)) b₂ := fun r a => by
            simp only [Jnext, Matrix.of_apply, Equiv.symm_apply_apply, heSplit_inl, r.2, ↓reduceDIte]
          simp_rw [hterm]
          rw [← Fintype.sum_prod_type', Equiv.sum_comp finProdFinEquiv
            (fun x => star (Vprep x b₁) * Vprep x b₂)]
          rfl
        rw [h1, hVprep_iso, Matrix.one_apply]
      -- Key action: `Jnextᴴ * (I_dR ⊗ A) * W = diag(Tr(ρ₀ A), Tr(ρ₁ A)) * Un * Jprevᴴ`
      have haction : ∀ A : Matrix (Fin dA) (Fin dA) ℂ,
          Jnextᴴ * kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) A * W =
          (Matrix.diagonal fun b : Fin 2 => if b = 0 then (ρ₀.mat * A).trace else (ρ₁.mat * A).trace) * Un * Jprevᴴ := by
        intro A
        rw [← hVprep_diag A]
        ext b j
        change ∑ x : Fin (dR * dA),
            (∑ y : Fin (dR * dA), star (Jnext y b) * kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) A y x) * W x j =
          ((Vprepᴴ * kronMat (1 : Matrix (Fin (2 * dA)) (Fin (2 * dA)) ℂ) A * Vprep) * Un * Jprevᴴ) b j
        -- Both sides only sum over live indices `r < 2 * dA`
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        rw [← Equiv.sum_comp eSplit, Fintype.sum_sum_type]
        have hgarb0 : ∑ r : Fin dPrev, ∑ a₂ : Fin dA,
            (∑ y : Fin (dR * dA), star (Jnext y b) * kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) A y (finProdFinEquiv (eSplit (Sum.inr r), a₂))) *
              W (finProdFinEquiv (eSplit (Sum.inr r), a₂)) j = 0 := by
          apply Finset.sum_eq_zero; intro r _; apply Finset.sum_eq_zero; intro a₂ _
          have hinner0 : ∑ y : Fin (dR * dA), star (Jnext y b) *
              kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) A y (finProdFinEquiv (eSplit (Sum.inr r), a₂)) = 0 := by
            rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single (eSplit (Sum.inr r))]
            · apply Finset.sum_eq_zero; intro a₁ _
              have hnot : ¬ (2 * dA + r.1 < 2 * dA) := by omega
              simp only [Jnext, Matrix.of_apply, Equiv.symm_apply_apply, heSplit_inr, hnot, ↓reduceDIte, star_zero, zero_mul]
            · intro r' _ hr'; apply Finset.sum_eq_zero; intro a₁ _
              rw [kronMat_finProd', Matrix.one_apply_ne hr', zero_mul, mul_zero]
            · intro h0; exact absurd (Finset.mem_univ _) h0
          rw [hinner0, zero_mul]
        rw [hgarb0, add_zero]
        have hlive_eq : ∑ r : Fin (2 * dA), ∑ a₂ : Fin dA,
            (∑ y : Fin (dR * dA), star (Jnext y b) * kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) A y (finProdFinEquiv (eSplit (Sum.inl r), a₂))) *
              W (finProdFinEquiv (eSplit (Sum.inl r), a₂)) j =
            ((Vprepᴴ * kronMat (1 : Matrix (Fin (2 * dA)) (Fin (2 * dA)) ℂ) A) * (Vprep * Un * Jprevᴴ)) b j := by
          have hinner_eq : ∀ (r : Fin (2 * dA)) (a₂ : Fin dA),
              (∑ y : Fin (dR * dA), star (Jnext y b) * kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) A y (finProdFinEquiv (eSplit (Sum.inl r), a₂))) =
              (Vprepᴴ * kronMat (1 : Matrix (Fin (2 * dA)) (Fin (2 * dA)) ℂ) A) b (finProdFinEquiv (r, a₂)) := fun r a₂ => by
            rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single (eSplit (Sum.inl r))]
            · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
              rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single r]
              · refine Finset.sum_congr rfl fun a₁ _ => ?_
                rw [kronMat_finProd', kronMat_finProd', Matrix.one_apply_eq, Matrix.one_apply_eq, one_mul]
                simp only [Jnext, Matrix.of_apply, Equiv.symm_apply_apply, heSplit_inl, r.2, ↓reduceDIte]
              · intro r' _ hr'; apply Finset.sum_eq_zero; intro a₁ _
                rw [kronMat_finProd', Matrix.one_apply_ne hr', zero_mul, mul_zero]
              · intro h0; exact absurd (Finset.mem_univ _) h0
            · intro r' _ hr'; apply Finset.sum_eq_zero; intro a₁ _
              rw [kronMat_finProd', Matrix.one_apply_ne hr', zero_mul, mul_zero]
            · intro h0; exact absurd (Finset.mem_univ _) h0
          simp_rw [hinner_eq]
          have hW_eq : ∀ (r : Fin (2 * dA)) (a₂ : Fin dA),
              W (finProdFinEquiv (eSplit (Sum.inl r), a₂)) j = (Vprep * Un * Jprevᴴ) (finProdFinEquiv (r, a₂)) j := fun r a₂ => by
            simp only [W, Matrix.of_apply, Equiv.symm_apply_apply, heSplit_inl, r.2, ↓reduceDIte]
          simp_rw [hW_eq]
          rw [← Fintype.sum_prod_type', Equiv.sum_comp finProdFinEquiv
            (fun x => (Vprepᴴ * kronMat (1 : Matrix (Fin (2 * dA)) (Fin (2 * dA)) ℂ) A) b x * (Vprep * Un * Jprevᴴ) x j)]
          rfl
        rw [hlive_eq]
        simp only [Matrix.mul_assoc]
      refine ⟨dR * dA, PurifiedAdaptive.step Pprev dR hdR W hW_iso, Jnext, hJnext_iso, ?_, ?_⟩
      · -- `evalOp 1 = Jnext *ᵥ (Un *ᵥ vId_prev)`
        change (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) 1).mulVec (W.mulVec (Pprev.evalOp 1)) = _
        rw [kronMat_one, Matrix.one_mulVec, hOp_prev, Fin.foldl_succ_last]
        -- Check `W * Jprev = Jnext * Un`
        have hWJ : W * Jprev = Jnext * Un := by
          ext y b
          obtain ⟨r', a', rfl⟩ : ∃ r' a', y = finProdFinEquiv (r', a') :=
            ⟨(finProdFinEquiv.symm y).1, (finProdFinEquiv.symm y).2, (finProdFinEquiv.apply_symm_apply y).symm⟩
          by_cases hlt : r'.1 < 2 * dA
          · simp only [Matrix.mul_apply, W, Jnext, Matrix.of_apply, Equiv.symm_apply_apply, hlt, ↓reduceDIte]
            have h1 : (Vprep * Un * Jprevᴴ) * Jprev = Vprep * Un := by
              rw [Matrix.mul_assoc (Vprep * Un), hJprev, Matrix.mul_one]
            have h := congrFun (congrFun h1 (finProdFinEquiv (⟨r'.1, hlt⟩, a'))) b
            simpa [Matrix.mul_apply] using h
          · simp only [Matrix.mul_apply, W, Jnext, Matrix.of_apply, Equiv.symm_apply_apply, hlt, ↓reduceDIte,
              zero_mul, Finset.sum_const_zero]
            by_cases ha0 : a' = ⟨0, hdA⟩
            · simp only [ha0, ↓reduceIte]
              have h1 : (1 - Pproj) * Jprev = 0 := by
                dsimp [Pproj]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hJprev, Matrix.mul_one, sub_self]
              have h := congrFun (congrFun h1 ⟨r'.1 - 2 * dA, by dsimp [dR] at r'; omega⟩) b
              simpa only [Matrix.mul_apply, Matrix.zero_apply] using h
            · simp [ha0]
        rw [Matrix.mulVec_mulVec, hWJ, ← Matrix.mulVec_mulVec]
      · intro N₀ ω
        change Jnextᴴ.mulVec ((kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (N₀.kraus (ω (Fin.last n)))).mulVec
          (W.mulVec (Pprev.evalString N₀.kraus (fun k => ω k.castSucc)))) = _
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, haction (N₀.kraus (ω (Fin.last n))),
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hStr_prev N₀ (fun k => ω k.castSucc), Fin.foldl_succ_last]; rfl
  intro n U hU
  obtain ⟨dOut, P, J, hJ, hOp, hStr⟩ := hind n U hU
  refine ⟨dOut, P, fun N₀ ω => ?_⟩
  rw [hOp, vecInner_mulVec_left, hStr N₀ ω]

set_option maxHeartbeats 800000 in
/-- **Theorem 3(c) (`thm:unitary`)**:
    `ξ_adap(N₀, id_A) = -ln q_1 ↔ q_1 = q_A ↔ H = q_1 • 1`.
    In particular, whenever `H = H†`, `ξ_adap(N₀, id_A) = ξ_par(N₀, id_A) ↔ q_1 = q_A`. -/
theorem theorem3_c {dA : ℕ} (hdA : 0 < dA) (N₀ : QuantumChannel dA dA) :
    (lowerAdapExponent N₀ (idChannel dA) = negLogEReal (unitaryQ1 N₀) ↔ unitaryQ1 N₀ = unitaryQA N₀) ∧
    (unitaryQ1 N₀ = unitaryQA N₀ ↔ unitaryH hdA N₀ = (unitaryQ1 N₀ : ℂ) • 1) ∧
    ((unitaryH hdA N₀).IsHermitian →
      (lowerAdapExponent N₀ (idChannel dA) = lowerParExponent N₀ (idChannel dA) ↔ unitaryQ1 N₀ = unitaryQA N₀)) := by
  have hprops := unitary_basic_props hdA N₀
  have hqA_nn : 0 ≤ unitaryQA N₀ := hprops.2.2.1.1
  have hqA_le_q1 : unitaryQA N₀ ≤ unitaryQ1 N₀ := hprops.2.2.1.2.1
  have hq1_nn : 0 ≤ unitaryQ1 N₀ := hqA_nn.trans hqA_le_q1
  let ρstar := unitaryRhoStar hdA N₀
  have hρstar_spec := Classical.choose_spec hprops.2.2.2
  have hρstar_val : vecNormSq (unitaryKrausTrace N₀ ρstar.mat) = unitaryQ1 N₀ := hρstar_spec.1
  let h := unitaryKrausTrace N₀ ρstar.mat
  let H := unitaryH hdA N₀
  have hReH_ge : ((1 / 2 : ℂ) • (H + Hᴴ) - (unitaryQ1 N₀ : ℂ) • (1 : Matrix (Fin dA) (Fin dA) ℂ)).PosSemidef :=
    hρstar_spec.2.2.1
  have hH_iff : H = (unitaryQ1 N₀ : ℂ) • 1 ↔ unitaryQ1 N₀ = unitaryQA N₀ := hρstar_spec.2.2.2
  -- Always `negLogEReal q_1 ≤ lowerParExponent ≤ lowerAdapExponent`
  have hlb_adap : negLogEReal (unitaryQ1 N₀) ≤ lowerAdapExponent N₀ (idChannel dA) := by
    have hpar_ge : negLogEReal (unitaryQ1 N₀) ≤ lowerParExponent N₀ (idChannel dA) := by
      rw [(theorem3_a hdA N₀).1.2]
      have h1 := le_iSup (fun n : ℕ+ => negLogEReal (parallelOverlapInf N₀ n) / ((n : ℕ) : EReal)) 1
      have hbdd : BddBelow { v : ℝ | ∃ τ : DensityMatrix (dA ^ 1),
          v = ∑ i : Fin (channelPower N₀ 1).numKraus, ‖(τ.mat * (channelPower N₀ 1).kraus i).trace‖ ^ 2 } := by
        refine ⟨0, ?_⟩; rintro _ ⟨_, rfl⟩; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hval : ∑ i : Fin (channelPower N₀ 1).numKraus,
          ‖((densityPower ρstar 1).mat * (channelPower N₀ 1).kraus i).trace‖ ^ 2 = unitaryQ1 N₀ := by
        rw [parallelOverlap_eq_kronKraus]
        simp_rw [trace_densityPower_kronKraus, norm_prod, ← Finset.prod_pow]
        rw [← Fintype.prod_sum (fun (_ : Fin 1) (i : Fin N₀.numKraus) => ‖unitaryKrausTrace N₀ ρstar.mat i‖ ^ 2)]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]; exact hρstar_val
      have hle1 : parallelOverlapInf N₀ 1 ≤ unitaryQ1 N₀ := by
        rw [← hval]; exact csInf_le hbdd ⟨densityPower ρstar 1, rfl⟩
      have hmon : negLogEReal (unitaryQ1 N₀) ≤ negLogEReal (parallelOverlapInf N₀ 1) := by
        unfold negLogEReal
        by_cases h0 : parallelOverlapInf N₀ 1 ≤ 0
        · simp [h0]
        · have hpos1 : 0 < parallelOverlapInf N₀ 1 := lt_of_not_ge h0
          have hpos2 : 0 < unitaryQ1 N₀ := lt_of_lt_of_le hpos1 hle1
          rw [if_neg (not_le.mpr hpos2), if_neg h0, EReal.coe_le_coe_iff]
          exact neg_le_neg (Real.log_le_log hpos1 hle1)
      have hdiv1 : negLogEReal (parallelOverlapInf N₀ 1) / ((1 : ℕ) : EReal) = negLogEReal (parallelOverlapInf N₀ 1) := by simp
      exact hmon.trans (hdiv1 ▸ h1)
    exact hpar_ge.trans ((proposition1_a hdA N₀ (idChannel dA)).1.2.1.trans (theorem3_a hdA N₀).2.1.symm.le)
  have hmain_iff : lowerAdapExponent N₀ (idChannel dA) = negLogEReal (unitaryQ1 N₀) ↔ unitaryQ1 N₀ = unitaryQA N₀ := by
    constructor
    · -- `ξ_adap = -ln q_1 → q_1 = q_A` via 2D coherent adaptive block
      intro heq
      by_contra hne
      have hqA_lt_q1 : unitaryQA N₀ < unitaryQ1 N₀ := lt_of_le_of_ne hqA_le_q1 (Ne.symm hne)
      have hq1_pos : 0 < unitaryQ1 N₀ := lt_of_le_of_lt hqA_nn hqA_lt_q1
      have hH_ne : H ≠ (unitaryQ1 N₀ : ℂ) • 1 := fun h1 => hne (hH_iff.mp h1)
      -- Find a density matrix `σ` with `k := (σ.mat * H).trace ≠ q_1`
      have hex_σ : ∃ σ : DensityMatrix dA, (σ.mat * H).trace ≠ (unitaryQ1 N₀ : ℂ) := by
        by_contra hall; push Not at hall
        apply hH_ne
        -- If `Tr(σ (H - q_1 • 1)) = 0` for all states `σ`, then `H - q_1 • 1 = 0`!
        let D := H - (unitaryQ1 N₀ : ℂ) • 1
        have hD_tr : ∀ σ : DensityMatrix dA, (σ.mat * D).trace = 0 := fun σ => by
          rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
            σ.trace_one, smul_eq_mul, mul_one, hall σ, sub_self]
        have hqf : ∀ x : Fin dA → ℂ, vecInner x (D.mulVec x) = 0 := fun x => by
          by_cases hx : vecNormSq x = 0
          · rw [vecNormSq_eq_zero_iff.mp hx, Matrix.mulVec_zero]; simp [vecInner]
          · have hxp : 0 < vecNormSq x := lt_of_le_of_ne (vecNormSq_nonneg x) (Ne.symm hx)
            let u : Fin dA → ℂ := fun i => ((1 / Real.sqrt (vecNormSq x) : ℝ) : ℂ) * x i
            have hu : vecNormSq u = 1 := by
              have hterm : ∀ i, ‖u i‖ ^ 2 = (vecNormSq x)⁻¹ * ‖x i‖ ^ 2 := fun i => by
                simp only [u, norm_mul, mul_pow, Complex.norm_real, one_div]
                rw [Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hxp.le]
              have hsum : vecNormSq u = (vecNormSq x)⁻¹ * vecNormSq x := by
                change ∑ i, ‖u i‖ ^ 2 = (vecNormSq x)⁻¹ * ∑ i, ‖x i‖ ^ 2; simp_rw [hterm, ← Finset.mul_sum]
              rw [hsum, inv_mul_cancel₀ hxp.ne']
            have h0 := hD_tr (pureState u hu)
            have htr : ((pureState u hu).mat * D).trace = vecInner u (D.mulVec u) := by
              simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureState, vecOuter, Matrix.of_apply,
                vecInner, Matrix.mulVec, dotProduct, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            rw [htr] at h0
            have hux : u = ((1 / Real.sqrt (vecNormSq x) : ℝ) : ℂ) • x := rfl
            rw [hux, Matrix.mulVec_smul, vecInner_smul_left, vecInner_smul_right] at h0
            have hne_c : ((1 / Real.sqrt (vecNormSq x) : ℝ) : ℂ) ≠ 0 := by
              exact_mod_cast (div_pos one_pos (Real.sqrt_pos.mpr hxp)).ne'
            exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (star_ne_zero.mpr hne_c))).resolve_left hne_c
        -- Polarization gives `D = 0`
        have hD0 : D = 0 := by
          ext i j
          have hpol : ∀ u v : Fin dA → ℂ, vecInner u (D.mulVec v) = 0 := fun u v => by
            have h1 := hqf (u + v); have h2 := hqf (u - v)
            have h3 := hqf (u + Complex.I • v); have h4 := hqf (u - Complex.I • v)
            have hu := hqf u; have hv := hqf v
            simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
              vecInner_add_left, vecInner_add_right, vecInner_sub_left, vecInner_sub_right,
              vecInner_smul_left, vecInner_smul_right, hu, hv, zero_add, add_zero, sub_zero, zero_sub] at h1 h2 h3 h4
            have hI : star Complex.I = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
            rw [hI] at h3 h4
            have hsum : vecInner u (D.mulVec v) + vecInner v (D.mulVec u) = 0 := by linear_combination (h1 - h2) / 2
            have hdiff : Complex.I * (vecInner u (D.mulVec v) - vecInner v (D.mulVec u)) = 0 := by
              linear_combination (h3 - h4) / 2
            have hdiff' : vecInner u (D.mulVec v) - vecInner v (D.mulVec u) = 0 :=
              (mul_eq_zero.mp hdiff).resolve_left Complex.I_ne_zero
            linear_combination (hsum + hdiff') / 2
          simpa [vecInner, Matrix.mulVec, dotProduct, Pi.single_apply] using hpol (Pi.single i 1) (Pi.single j 1)
        exact sub_eq_zero.mp hD0
      obtain ⟨σ, hσ_ne⟩ := hex_σ
      let g := unitaryKrausTrace N₀ σ.mat
      let d : Fin N₀.numKraus → ℂ := fun i => g i - h i
      let k : ℂ := (σ.mat * H).trace
      have hk_eq : k = vecInner h g := by
        simp only [k, H, unitaryH, unitaryK, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
          smul_eq_mul, vecInner, g, h, unitaryKrausTrace]; rfl
      have hhd_eq : vecInner h d = k - (unitaryQ1 N₀ : ℂ) := by
        have h1 : vecInner h d = vecInner h g - vecInner h h := by
          simp only [d, vecInner, mul_sub, Finset.sum_sub_distrib]
        rw [h1, ← hk_eq, vecInner_self, hρstar_val]
      have hk_re : unitaryQ1 N₀ ≤ k.re := by
        have hnn := (posSemidef_mul_trace_nonneg hReH_ge σ.posSemidef).1
        rw [sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
          Matrix.trace_smul, σ.trace_one, smul_eq_mul, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re] at hnn
        have hre_eq : ((1 / 2 : ℂ) * ((H + Hᴴ) * σ.mat).trace).re = (σ.mat * H).trace.re := by
          rw [add_mul, Matrix.trace_add]
          have hconj : (Hᴴ * σ.mat).trace = star (σ.mat * H).trace := by
            rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, σ.posSemidef.isHermitian.eq]
          rw [hconj, Matrix.trace_mul_comm H σ.mat, Complex.star_def, Complex.add_conj]
          simp
        rw [hre_eq] at hnn; linarith
      have hk_norm_gt : unitaryQ1 N₀ < ‖k‖ := by
        have hsq : ‖k‖ ^ 2 = k.re ^ 2 + k.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have hgt_sq : (unitaryQ1 N₀) ^ 2 < ‖k‖ ^ 2 := by
          by_cases him : k.im = 0
          · have hre_ne : k.re ≠ unitaryQ1 N₀ := fun hre => hσ_ne (Complex.ext hre him)
            have hre_gt : unitaryQ1 N₀ < k.re := lt_of_le_of_ne hk_re (Ne.symm hre_ne)
            nlinarith
          · have him_pos : 0 < k.im ^ 2 := sq_pos_of_ne_zero him
            nlinarith
        nlinarith [norm_nonneg k]
      have hk_ne : k ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hq1_pos hk_norm_gt.le)
      have hkd_ne : k - (unitaryQ1 N₀ : ℂ) ≠ 0 := sub_ne_zero.mpr hσ_ne
      -- Choose `n ≥ 2` such that `‖k - q_1‖^2 * ‖k‖^(n - 2) > 2 * (k - q_1).re * q_1^(n - 1)`
      have hex_n : ∃ n : ℕ, 2 ≤ n ∧ 2 * (k - (unitaryQ1 N₀ : ℂ)).re * (unitaryQ1 N₀) ^ (n - 1) <
          ‖k - (unitaryQ1 N₀ : ℂ)‖ ^ 2 * ‖k‖ ^ (n - 2) := by
        let r := ‖k‖ / unitaryQ1 N₀
        have hr_gt1 : 1 < r := (one_lt_div hq1_pos).mpr hk_norm_gt
        let C0 := 2 * (k - (unitaryQ1 N₀ : ℂ)).re * unitaryQ1 N₀ / ‖k - (unitaryQ1 N₀ : ℂ)‖ ^ 2
        obtain ⟨m, hm'⟩ := (Filter.tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hr_gt1) (C0 + 1)).exists
        have hm : C0 < r ^ m := by linarith
        refine ⟨m + 2, by omega, ?_⟩
        simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
        have hpow_eq : r ^ m = ‖k‖ ^ m / (unitaryQ1 N₀) ^ m := div_pow _ _ _
        rw [hpow_eq, div_lt_div_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hkd_ne)) (pow_pos hq1_pos m)] at hm
        have h1 : (unitaryQ1 N₀) ^ (m + 1) = unitaryQ1 N₀ * (unitaryQ1 N₀) ^ m := by rw [pow_succ']
        rw [h1]; linarith
      obtain ⟨n, hn2, hn_ineq⟩ := hex_n
      -- Choose relative phase `e^{iβ}` so `Re(e^{iβ} (k - q_1)^2 k^{n-2}) = -‖k - q_1‖^2 ‖k‖^{n-2}`
      let z_ph : ℂ := (k - (unitaryQ1 N₀ : ℂ)) ^ 2 * k ^ (n - 2)
      have hz_ne : z_ph ≠ 0 := mul_ne_zero (pow_ne_zero 2 hkd_ne) (pow_ne_zero (n - 2) hk_ne)
      let eβ : ℂ := -(star z_ph / (‖z_ph‖ : ℂ))
      have heβ_norm : ‖eβ‖ = 1 := by
        dsimp [eβ]; rw [norm_neg, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hz_ne)]
      have heβ_prod : eβ * z_ph = (-(‖z_ph‖ : ℝ) : ℂ) := by
        dsimp [eβ]
        have hmul : (starRingEnd ℂ) z_ph * z_ph = ((‖z_ph‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hnorm_ne : (‖z_ph‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz_ne)
        rw [neg_mul, div_mul_eq_mul_div, hmul]
        push_cast
        rw [sq, mul_div_cancel_right₀ _ hnorm_ne]
      -- For any `s ∈ (0, 1)`, construct the `n`-query unitary sequence `U_s` on `Fin 2`
      let i0 : Fin n := ⟨0, by omega⟩
      let iLast : Fin n := ⟨n - 1, by omega⟩
      let buildL : ℝ → ℝ := fun s =>
        ∑ ω : Fin n → Fin N₀.numKraus,
          ‖(h (ω i0) + (s : ℂ) * d (ω i0)) * (h (ω iLast) + (s : ℂ) * d (ω iLast)) *
              (∏ j : Fin (n - 2), h (ω ⟨j.1 + 1, by omega⟩)) +
            eβ * ((s * (1 - s) : ℝ) : ℂ) * d (ω i0) * d (ω iLast) *
              (∏ j : Fin (n - 2), g (ω ⟨j.1 + 1, by omega⟩))‖ ^ 2
      -- Step 3a: For every `s ∈ (0, 1)`, `adaptiveOverlapInf N₀ n ≤ buildL s` via `exists_logical2D_purifiedAdaptive`
      have hadap_le_buildL : ∀ s : ℝ, 0 < s → s < 1 → adaptiveOverlapInf N₀ n ≤ buildL s := by
        intro s hs0 hs1
        let c := Real.sqrt (1 - s)
        let sn := Real.sqrt s
        have hc2 : c ^ 2 = 1 - s := Real.sq_sqrt (by linarith)
        have hs2 : sn ^ 2 = s := Real.sq_sqrt hs0.le
        -- `U1` has phase `eβ` (so `U1ᴴ |1⟩ = (√s, eβ √(1-s))^T`), `Un` has phase `1` (`Unᴴ |1⟩ = (√s, √(1-s))^T`)
        let mkU : ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun φ =>
          Matrix.of fun i j =>
            if i = 0 then (if j = 0 then (c : ℂ) else -(star φ) * (sn : ℂ))
            else (if j = 0 then (sn : ℂ) else (star φ) * (c : ℂ))
        have hmkU_uni : ∀ φ : ℂ, ‖φ‖ = 1 → (mkU φ)ᴴ * mkU φ = 1 := fun φ hφ => by
          have hφ2 : φ * (starRingEnd ℂ) φ = 1 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hφ]; norm_num
          have hc' : (c : ℂ) * (c : ℂ) = 1 - (s : ℂ) := by
            rw [← Complex.ofReal_mul, ← sq, hc2, Complex.ofReal_sub, Complex.ofReal_one]
          have hs' : (sn : ℂ) * (sn : ℂ) = (s : ℂ) := by rw [← Complex.ofReal_mul, ← sq, hs2]
          ext i j
          fin_cases i <;> fin_cases j <;> (
            simp only [mkU, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
              Fin.sum_univ_two, Fin.mk_zero, Fin.mk_one, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
              zero_ne_one, Nat.reduceEqDiff, star_neg, star_mul', star_star, Complex.star_def, map_neg, map_mul,
              Complex.conj_conj, Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_one]
            try linear_combination hc' + hs'
            try linear_combination (φ * (starRingEnd ℂ) φ) * (hc' + hs') + hφ2
            try ring)
        let U1 := mkU eβ
        let Un := mkU 1
        have hU1 : U1ᴴ * U1 = 1 := hmkU_uni eβ heβ_norm
        have hUn : Unᴴ * Un = 1 := hmkU_uni 1 norm_one
        -- Build the `n`-step unitary sequence: step 0 is `U1`, step 1 is `U1ᴴ` (if `n > 2`) or `Un * U1ᴴ` (if `n = 2`),
        -- intermediate steps are `1`, last step (if `n > 2`) is `Un`!
        let Useq : Fin n → Matrix (Fin 2) (Fin 2) ℂ := fun k =>
          if k.1 = 0 then U1
          else if k.1 = 1 ∧ n = 2 then Un * U1ᴴ
          else if k.1 = 1 then U1ᴴ
          else if k.1 = n - 1 then Un
          else 1
        have hUseq : ∀ k : Fin n, (Useq k)ᴴ * Useq k = 1 := fun k => by
          dsimp only [Useq]
          split_ifs
          · exact hU1
          · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
              ← Matrix.mul_assoc Unᴴ, hUn, Matrix.one_mul]
            exact mul_eq_one_comm.mp hU1
          · rw [Matrix.conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hU1
          · exact hUn
          · simp
        obtain ⟨dOut, P, hP⟩ := exists_logical2D_purifiedAdaptive hdA ρstar σ n Useq hUseq
        have hbdd_P : BddBelow { v : ℝ | ∃ (dO : ℕ) (Q : PurifiedAdaptive dA n dO), v = purifiedOverlap N₀ Q } := by
          refine ⟨0, ?_⟩; rintro _ ⟨_, _, rfl⟩; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hov_eq : purifiedOverlap N₀ P = buildL s := by
          unfold purifiedOverlap
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [hP N₀ ω]
          -- Compute `vId = Un *ᵥ e0` and `vStr = M_{ω(n-1)} * Un * M_{ω(n-2)} * ... * M_{ω(1)} * U1ᴴ * M_{ω(0)} * U1 *ᵥ e0`
          -- By induction on `m` (`1 ≤ m ≤ n - 1`), `foldl` after `m` steps equals `...`
          let M : Fin N₀.numKraus → Matrix (Fin 2) (Fin 2) ℂ := fun i =>
            Matrix.diagonal fun b : Fin 2 =>
              if b = 0 then h i else g i
          let e0 : Fin 2 → ℂ := fun b => if b = 0 then 1 else 0
          -- Helper: `Uᴴ * M_i * U` formula
          have hconjM : ∀ (φ : ℂ) (hφ : ‖φ‖ = 1) (i : Fin N₀.numKraus),
              (mkU φ)ᴴ * M i * mkU φ =
              Matrix.of fun a b : Fin 2 =>
                if a = 0 then (if b = 0 then h i + (s : ℂ) * d i else star φ * ((sn * c : ℝ) : ℂ) * d i)
                else (if b = 0 then φ * ((sn * c : ℝ) : ℂ) * d i else h i + ((1 - s : ℝ) : ℂ) * d i) := fun φ hφ i => by
            have hφ2 : φ * (starRingEnd ℂ) φ = 1 := by
              rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hφ]; norm_num
            have hc' : (c : ℂ) * (c : ℂ) = 1 - (s : ℂ) := by
              rw [← Complex.ofReal_mul, ← sq, hc2, Complex.ofReal_sub, Complex.ofReal_one]
            have hs' : (sn : ℂ) * (sn : ℂ) = (s : ℂ) := by rw [← Complex.ofReal_mul, ← sq, hs2]
            ext a b
            fin_cases a <;> fin_cases b <;> (
              simp only [mkU, M, d, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
                Matrix.diagonal_apply, Fin.sum_univ_two, Fin.mk_zero, Fin.mk_one, ↓reduceIte, Fin.one_eq_zero_iff,
                OfNat.ofNat_ne_one, zero_ne_one, Nat.reduceEqDiff, zero_mul, mul_zero, add_zero, zero_add,
                star_neg, star_mul', star_star, Complex.star_def, map_neg, map_mul, Complex.conj_conj,
                Complex.conj_ofReal, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
              try linear_combination h i * hc' + g i * hs'
              try linear_combination (g i - h i) * (sn : ℂ) * (c : ℂ) * ((starRingEnd ℂ) φ - (starRingEnd ℂ) φ)
              try linear_combination (g i - h i) * (sn : ℂ) * (c : ℂ) * (φ - φ)
              try linear_combination h i * (φ * (starRingEnd ℂ) φ) * hs' + g i * (φ * (starRingEnd ℂ) φ) * hc' +
                (h i * (s : ℂ) + g i * (1 - (s : ℂ))) * hφ2)
          -- Evaluate `vId` and `vStr` explicitly using `Fin.foldl_succ_last` / induction on `k`
          have hvId : Fin.foldl n (fun acc k => (Useq k).mulVec acc) e0 = Un.mulVec e0 := by
            have hstep_id : ∀ (m : ℕ) (_hm1 : 1 ≤ m) (hmn : m ≤ n),
                Fin.foldl m (fun acc (k : Fin m) => (Useq ⟨k.1, by omega⟩).mulVec acc) e0 =
                if m = 1 then U1.mulVec e0 else if m = n then Un.mulVec e0 else e0 := by
              intro m
              induction m with
              | zero => intro hm1 _; omega
              | succ m ih =>
                intro hm1 hmn
                rw [Fin.foldl_succ_last]
                simp only [Fin.val_castSucc, Fin.val_last]
                by_cases hm0 : m = 0
                · subst hm0; simp [Useq]
                · have hih := ih (by omega) (by omega)
                  rw [hih]
                  by_cases hm1' : m = 1
                  · subst hm1'
                    rw [if_pos rfl, if_neg (by omega : (1 + 1 : ℕ) ≠ 1)]
                    by_cases hn2' : n = 2
                    · have hlast : Useq ⟨1, by omega⟩ = Un * U1ᴴ := by simp [Useq, hn2']
                      rw [if_pos (by omega : (1 + 1 : ℕ) = n), hlast, Matrix.mulVec_mulVec, Matrix.mul_assoc, hU1, Matrix.mul_one]
                    · have hlast : Useq ⟨1, by omega⟩ = U1ᴴ := by simp [Useq, hn2']
                      rw [if_neg (by omega : (1 + 1 : ℕ) ≠ n), hlast, Matrix.mulVec_mulVec, hU1, Matrix.one_mulVec]
                  · have hmn' : m ≠ n := by omega
                    rw [if_neg hm1', if_neg hmn']
                    by_cases hlast_eq : m + 1 = n
                    · have hlast : Useq ⟨m, by omega⟩ = Un := by
                        have h0 : m ≠ 0 := hm0
                        have h1 : m ≠ 1 := hm1'
                        have hn1 : m = n - 1 := by omega
                        change (if m = 0 then U1 else if m = 1 ∧ n = 2 then Un * U1ᴴ else if m = 1 then U1ᴴ else if m = n - 1 then Un else 1) = Un
                        rw [if_neg h0, if_neg (fun h => h1 h.1), if_neg h1, if_pos hn1]
                      rw [if_neg (by omega), if_pos hlast_eq, hlast]
                    · have hlast : Useq ⟨m, by omega⟩ = 1 := by
                        have h0 : m ≠ 0 := hm0
                        have h1 : m ≠ 1 := hm1'
                        have hn1 : m ≠ n - 1 := by omega
                        change (if m = 0 then U1 else if m = 1 ∧ n = 2 then Un * U1ᴴ else if m = 1 then U1ᴴ else if m = n - 1 then Un else 1) = 1
                        simp only [h0, h1, hn1, false_and, ↓reduceIte]
                      rw [if_neg (by omega), if_neg hlast_eq, hlast, Matrix.one_mulVec]
            have h := hstep_id n (by omega) le_rfl
            rw [if_neg (by omega), if_pos rfl] at h
            exact h
          have hvStr : vecInner (Un.mulVec e0)
              (Fin.foldl n (fun acc k => (M (ω k)).mulVec ((Useq k).mulVec acc)) e0) =
              (h (ω i0) + (s : ℂ) * d (ω i0)) * (h (ω iLast) + (s : ℂ) * d (ω iLast)) *
                (∏ j : Fin (n - 2), h (ω ⟨j.1 + 1, by omega⟩)) +
              eβ * ((s * (1 - s) : ℝ) : ℂ) * d (ω i0) * d (ω iLast) *
                (∏ j : Fin (n - 2), g (ω ⟨j.1 + 1, by omega⟩)) := by
            let B1 : Matrix (Fin 2) (Fin 2) ℂ := U1ᴴ * M (ω i0) * U1
            let An : Matrix (Fin 2) (Fin 2) ℂ := Unᴴ * M (ω iLast) * Un
            -- Show `foldl` up to `m` (`2 ≤ m ≤ n - 1`) gives `diag(∏ h, ∏ g) *ᵥ (B1 *ᵥ e0)`
            have hmid : ∀ (m : ℕ) (_hm1 : 1 ≤ m) (hmn1 : m ≤ n - 1),
                Fin.foldl m (fun acc (k : Fin m) => (M (ω ⟨k.1, by omega⟩)).mulVec ((Useq ⟨k.1, by omega⟩).mulVec acc)) e0 =
                if m = 1 then (M (ω i0)).mulVec (U1.mulVec e0)
                else (Matrix.diagonal fun b : Fin 2 =>
                  if b = 0 then ∏ j : Fin (m - 1), h (ω ⟨j.1 + 1, by omega⟩)
                  else ∏ j : Fin (m - 1), g (ω ⟨j.1 + 1, by omega⟩)).mulVec (B1.mulVec e0) := by
              intro m
              induction m with
              | zero => intro hm1 _; omega
              | succ m ih =>
                intro hm1 hmn1
                rw [Fin.foldl_succ_last]
                simp only [Fin.val_castSucc, Fin.val_last]
                by_cases hm0 : m = 0
                · subst hm0; simp [Useq, i0]
                · have hih := ih (by omega) (by omega)
                  rw [hih]
                  by_cases hm1' : m = 1
                  · subst hm1'
                    have hn2' : n ≠ 2 := by omega
                    have hlast : Useq ⟨1, by omega⟩ = U1ᴴ := by simp [Useq, hn2']
                    rw [if_pos rfl, if_neg (by omega), hlast, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
                      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
                    have hmat : M (ω ⟨1, by omega⟩) * U1ᴴ * M (ω i0) * U1 =
                        (Matrix.diagonal fun b : Fin 2 =>
                          if b = 0 then ∏ j : Fin (1 + 1 - 1), h (ω ⟨j.1 + 1, by omega⟩)
                          else ∏ j : Fin (1 + 1 - 1), g (ω ⟨j.1 + 1, by omega⟩)) * B1 := by
                      have hdiag : (Matrix.diagonal fun b : Fin 2 =>
                          if b = 0 then ∏ j : Fin (1 + 1 - 1), h (ω ⟨j.1 + 1, by omega⟩)
                          else ∏ j : Fin (1 + 1 - 1), g (ω ⟨j.1 + 1, by omega⟩)) = M (ω ⟨1, by omega⟩) := by
                        ext b₁ b₂; fin_cases b₁ <;> fin_cases b₂ <;> simp [M, Fin.prod_univ_one]
                      rw [hdiag]; dsimp only [B1]; simp only [Matrix.mul_assoc]
                    rw [hmat]
                  · rw [if_neg hm1', if_neg (by omega)]
                    have hlast : Useq ⟨m, by omega⟩ = 1 := by
                      have h0 : m ≠ 0 := hm0
                      have h1 : m ≠ 1 := hm1'
                      have hn1 : m ≠ n - 1 := by omega
                      simp [Useq, h0, h1, hn1]
                    rw [hlast, Matrix.one_mulVec, Matrix.mulVec_mulVec]
                    congr 1; ext b₁ b₂
                    have hsub_m : m + 1 - 1 = (m - 1) + 1 := by omega
                    have hprod_step : ∀ f : Fin n → ℂ,
                        f ⟨m, by omega⟩ * (∏ j : Fin (m - 1), f ⟨j.1 + 1, by omega⟩) =
                        ∏ j : Fin (m + 1 - 1), f ⟨j.1 + 1, by omega⟩ := fun f => by
                      have heq_p : (∏ j : Fin (m + 1 - 1), f ⟨j.1 + 1, by omega⟩) =
                          ∏ j : Fin ((m - 1) + 1), f ⟨j.1 + 1, by omega⟩ :=
                        Fintype.prod_equiv (finCongr hsub_m) _ _ (fun _ => rfl)
                      rw [heq_p, Fin.prod_univ_castSucc, mul_comm]
                      congr 1
                      exact congrArg f (Fin.ext (by simp; omega))
                    fin_cases b₁ <;> fin_cases b₂ <;> (
                      simp only [M, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Fin.mk_zero,
                        Fin.mk_one, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, zero_ne_one,
                        Nat.reduceEqDiff, zero_mul, mul_zero, add_zero, zero_add]
                      try exact hprod_step (fun k => h (ω k))
                      try exact hprod_step (fun k => g (ω k)))
            -- Now finish step `n`: `foldl n = M (ω (n-1)) * Useq (n-1) * foldl (n-1)`
            have hsplit_n : Fin.foldl n (fun acc k => (M (ω k)).mulVec ((Useq k).mulVec acc)) e0 =
                (M (ω iLast)).mulVec ((Useq iLast).mulVec
                  (Fin.foldl (n - 1) (fun acc (k : Fin (n - 1)) => (M (ω ⟨k.1, by omega⟩)).mulVec ((Useq ⟨k.1, by omega⟩).mulVec acc)) e0)) := by
              obtain ⟨k, hk_eq⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
              subst hk_eq
              rw [Fin.foldl_succ_last]; rfl
            rw [hsplit_n, hmid (n - 1) (by omega) le_rfl, vecInner_mulVec_left, Matrix.mulVec_mulVec]
            have hmid_vec : (Unᴴ * M (ω iLast)).mulVec ((Useq iLast).mulVec
                (if n - 1 = 1 then (M (ω i0)).mulVec (U1.mulVec e0)
                 else (Matrix.diagonal fun b : Fin 2 =>
                   if b = 0 then ∏ j : Fin (n - 1 - 1), h (ω ⟨j.1 + 1, by omega⟩)
                   else ∏ j : Fin (n - 1 - 1), g (ω ⟨j.1 + 1, by omega⟩)).mulVec (B1.mulVec e0))) =
                (An * (Matrix.diagonal fun b : Fin 2 =>
                  if b = 0 then ∏ j : Fin (n - 2), h (ω ⟨j.1 + 1, by omega⟩)
                  else ∏ j : Fin (n - 2), g (ω ⟨j.1 + 1, by omega⟩)) * B1).mulVec e0 := by
              by_cases hn2' : n = 2
              · have h1 : n - 1 = 1 := by omega
                have h2 : n - 2 = 0 := by omega
                have hlast : Useq iLast = Un * U1ᴴ := by simp [Useq, iLast, hn2']
                rw [if_pos h1, hlast, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
                have hdiag1 : (Matrix.diagonal fun b : Fin 2 =>
                    if b = 0 then ∏ j : Fin (n - 2), h (ω ⟨j.1 + 1, by omega⟩)
                    else ∏ j : Fin (n - 2), g (ω ⟨j.1 + 1, by omega⟩)) = 1 := by
                  ext b₁ b₂; fin_cases b₁ <;> fin_cases b₂ <;> simp [h2]
                rw [hdiag1, Matrix.mul_one]
                simp only [An, B1, Matrix.mul_assoc]
              · have hne1 : n - 1 ≠ 1 := by omega
                have hlast : Useq iLast = Un := by
                  have h0 : n - 1 ≠ 0 := by omega
                  simp [Useq, iLast, h0, hne1]
                rw [if_neg hne1, hlast, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
                have hsub2 : n - 1 - 1 = n - 2 := by omega
                have hprod_eq : ∀ f : Fin n → ℂ,
                    (∏ j : Fin (n - 1 - 1), f ⟨j.1 + 1, by omega⟩) = ∏ j : Fin (n - 2), f ⟨j.1 + 1, by omega⟩ := fun f =>
                  Fintype.prod_equiv (finCongr hsub2) _ _ fun j => rfl
                simp only [hprod_eq (fun k => h (ω k)), hprod_eq (fun k => g (ω k)), An, Matrix.mul_assoc]
            rw [hmid_vec]
            have he0_inner : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, vecInner e0 (X.mulVec e0) = X 0 0 := fun X => by
              simp [vecInner, Matrix.mulVec, dotProduct, e0, Fin.sum_univ_two]
            rw [he0_inner]
            dsimp only [An, B1, U1, Un]
            rw [hconjM 1 norm_one (ω iLast), hconjM eβ heβ_norm (ω i0)]
            simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply, Fin.sum_univ_two, ↓reduceIte,
              Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, zero_ne_one, Nat.reduceEqDiff, zero_mul, mul_zero, add_zero,
              zero_add, star_one, map_one, one_mul]
            have hsc2 : ((sn * c : ℝ) : ℂ) * ((sn * c : ℝ) : ℂ) = ((s * (1 - s) : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul]; congr 1
              calc (sn * c) * (sn * c) = sn ^ 2 * c ^ 2 := by ring
                _ = s * (1 - s) := by rw [hs2, hc2]
            linear_combination eβ * d (ω i0) * d (ω iLast) *
              (∏ j : Fin (n - 2), g (ω ⟨j.1 + 1, by omega⟩)) * hsc2
          rw [hvId, hvStr]
        rw [← hov_eq]
        exact csInf_le hbdd_P ⟨dOut, P, rfl⟩
      -- Step 3b: Expand `buildL s = q_1^n + s * α₁ + s^2 * R(s)` where `α₁ < 0`, so `buildL s < q_1^n` for small `s > 0`
      let A_amp : (Fin n → Fin N₀.numKraus) → ℂ := fun ω =>
        h (ω i0) * h (ω iLast) * ∏ j : Fin (n - 2), h (ω ⟨j.1 + 1, by omega⟩)
      let B_amp : (Fin n → Fin N₀.numKraus) → ℂ := fun ω =>
        (d (ω i0) * h (ω iLast) + h (ω i0) * d (ω iLast)) *
          (∏ j : Fin (n - 2), h (ω ⟨j.1 + 1, by omega⟩)) +
        eβ * d (ω i0) * d (ω iLast) * (∏ j : Fin (n - 2), g (ω ⟨j.1 + 1, by omega⟩))
      let C_amp : (Fin n → Fin N₀.numKraus) → ℂ := fun ω =>
        d (ω i0) * d (ω iLast) * (∏ j : Fin (n - 2), h (ω ⟨j.1 + 1, by omega⟩)) -
        eβ * d (ω i0) * d (ω iLast) * (∏ j : Fin (n - 2), g (ω ⟨j.1 + 1, by omega⟩))
      -- Factor sums over `ω : Fin n → Fin N₀.numKraus` into `(ω i0, ω iLast, middle)`
      let eSplitW : (Fin n → Fin N₀.numKraus) ≃
          Fin N₀.numKraus × Fin N₀.numKraus × (Fin (n - 2) → Fin N₀.numKraus) :=
        { toFun := fun ω => (ω i0, ω iLast, fun j => ω ⟨j.1 + 1, by omega⟩)
          invFun := fun ⟨a0, alast, mid⟩ k =>
            if h0 : k.1 = 0 then a0
            else if hlt : k.1 = n - 1 then alast
            else mid ⟨k.1 - 1, by omega⟩
          left_inv := fun ω => by
            funext k
            by_cases h0 : k.1 = 0
            · simp only [h0, ↓reduceDIte]; congr 1; exact Fin.ext h0.symm
            · by_cases hl : k.1 = n - 1
              · have hne : n - 1 ≠ 0 := by omega
                simp only [h0, hl, hne, ↓reduceDIte]; congr 1; exact Fin.ext hl.symm
              · simp only [h0, hl, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
          right_inv := fun ⟨a0, alast, mid⟩ => by
            refine Prod.ext (by simp [i0]) (Prod.ext ?_ ?_)
            · have hne : n - 1 ≠ 0 := by omega
              simp [iLast, hne]
            · funext j
              have hne1 : j.1 + 1 ≠ 0 := by omega
              have hne2 : j.1 + 1 ≠ n - 1 := by omega
              simp [hne1, hne2] }
      have hsumA : ∑ ω : Fin n → Fin N₀.numKraus, ‖A_amp ω‖ ^ 2 = (unitaryQ1 N₀) ^ n := by
        rw [← Equiv.sum_comp eSplitW.symm]
        simp_rw [Fintype.sum_prod_type]
        have hterm : ∀ a0 alast mid,
            ‖A_amp (eSplitW.symm (a0, alast, mid))‖ ^ 2 =
            ‖h a0‖ ^ 2 * ‖h alast‖ ^ 2 * ∏ j : Fin (n - 2), ‖h (mid j)‖ ^ 2 := fun a0 alast mid => by
          have h0 : eSplitW.symm (a0, alast, mid) i0 = a0 := by simp [eSplitW, i0]
          have hl : eSplitW.symm (a0, alast, mid) iLast = alast := by
            have hne : n - 1 ≠ 0 := by omega
            simp [eSplitW, iLast, hne]
          have hm : ∀ j : Fin (n - 2), eSplitW.symm (a0, alast, mid) ⟨j.1 + 1, by omega⟩ = mid j := fun j => by
            have h1 : j.1 + 1 ≠ 0 := by omega
            have h2 : j.1 + 1 ≠ n - 1 := by omega
            simp [eSplitW, h1, h2]
          simp only [A_amp, h0, hl, hm, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
        simp_rw [hterm, ← Finset.mul_sum]
        rw [← Fintype.prod_sum (fun (_ : Fin (n - 2)) (i : Fin N₀.numKraus) => ‖h i‖ ^ 2)]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hval : ∑ i : Fin N₀.numKraus, ‖h i‖ ^ 2 = unitaryQ1 N₀ := hρstar_val
        simp only [← Finset.sum_mul, ← Finset.mul_sum, hval]
        rw [mul_assoc, ← pow_succ', ← pow_succ']; congr 1; omega
      have hsumAB : ∑ ω : Fin n → Fin N₀.numKraus, star (A_amp ω) * B_amp ω =
          2 * (k - (unitaryQ1 N₀ : ℂ)) * (unitaryQ1 N₀ : ℂ) ^ (n - 1) + eβ * z_ph := by
        rw [← Equiv.sum_comp eSplitW.symm]
        simp_rw [Fintype.sum_prod_type]
        have hterm : ∀ a0 alast mid,
            star (A_amp (eSplitW.symm (a0, alast, mid))) * B_amp (eSplitW.symm (a0, alast, mid)) =
            (star (h a0) * d a0) * (star (h alast) * h alast) * (∏ j : Fin (n - 2), star (h (mid j)) * h (mid j)) +
            (star (h a0) * h a0) * (star (h alast) * d alast) * (∏ j : Fin (n - 2), star (h (mid j)) * h (mid j)) +
            eβ * (star (h a0) * d a0) * (star (h alast) * d alast) * (∏ j : Fin (n - 2), star (h (mid j)) * g (mid j)) := fun a0 alast mid => by
          have h0 : eSplitW.symm (a0, alast, mid) i0 = a0 := by simp [eSplitW, i0]
          have hl : eSplitW.symm (a0, alast, mid) iLast = alast := by
            have hne : n - 1 ≠ 0 := by omega
            simp [eSplitW, iLast, hne]
          have hm : ∀ j : Fin (n - 2), eSplitW.symm (a0, alast, mid) ⟨j.1 + 1, by omega⟩ = mid j := fun j => by
            have h1 : j.1 + 1 ≠ 0 := by omega
            have h2 : j.1 + 1 ≠ n - 1 := by omega
            simp [eSplitW, h1, h2]
          simp only [A_amp, B_amp, h0, hl, hm, star_mul', star_prod, Finset.prod_mul_distrib]; ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [← Fintype.prod_sum (fun (_ : Fin (n - 2)) (i : Fin N₀.numKraus) => star (h i) * h i),
            ← Fintype.prod_sum (fun (_ : Fin (n - 2)) (i : Fin N₀.numKraus) => star (h i) * g i)]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hhh : ∑ i : Fin N₀.numKraus, star (h i) * h i = (unitaryQ1 N₀ : ℂ) := by
          change vecInner h h = _; rw [vecInner_self, hρstar_val]
        have hhd : ∑ i : Fin N₀.numKraus, star (h i) * d i = k - (unitaryQ1 N₀ : ℂ) := hhd_eq
        have hhg : ∑ i : Fin N₀.numKraus, star (h i) * g i = k := hk_eq.symm
        simp only [← Finset.sum_mul, ← Finset.mul_sum, hhh, hhd, hhg]
        dsimp only [z_ph]
        have hpow1 : (unitaryQ1 N₀ : ℂ) * (unitaryQ1 N₀ : ℂ) ^ (n - 2) = (unitaryQ1 N₀ : ℂ) ^ (n - 1) := by
          rw [← pow_succ']; congr 1; omega
        linear_combination 2 * (k - (unitaryQ1 N₀ : ℂ)) * hpow1
      let α1 : ℝ := 2 * (∑ ω : Fin n → Fin N₀.numKraus, star (A_amp ω) * B_amp ω).re
      have hα1_neg : α1 < 0 := by
        dsimp only [α1]
        rw [hsumAB, heβ_prod]
        simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
          Complex.im_ofNat, zero_mul, mul_zero, sub_zero, ← Complex.ofReal_pow, Complex.neg_re]
        have hz_norm : ‖z_ph‖ = ‖k - (unitaryQ1 N₀ : ℂ)‖ ^ 2 * ‖k‖ ^ (n - 2) := by
          dsimp [z_ph]; rw [norm_mul, norm_pow, norm_pow]
        rw [hz_norm]; linarith
      let M_rem : ℝ := ∑ ω : Fin n → Fin N₀.numKraus,
        (‖B_amp ω‖ ^ 2 + 2 * ‖A_amp ω‖ * ‖C_amp ω‖ + 2 * ‖B_amp ω‖ * ‖C_amp ω‖ + ‖C_amp ω‖ ^ 2)
      have hM_nn : 0 ≤ M_rem := Finset.sum_nonneg fun ω _ => by positivity
      have hbuildL_le : ∀ s : ℝ, 0 < s → s < 1 → buildL s ≤ (unitaryQ1 N₀) ^ n + s * α1 + s ^ 2 * M_rem := by
        intro s hs0 hs1
        have hterm : ∀ ω : Fin n → Fin N₀.numKraus,
            ‖(h (ω i0) + (s : ℂ) * d (ω i0)) * (h (ω iLast) + (s : ℂ) * d (ω iLast)) *
                (∏ j : Fin (n - 2), h (ω ⟨j.1 + 1, by omega⟩)) +
              eβ * ((s * (1 - s) : ℝ) : ℂ) * d (ω i0) * d (ω iLast) *
                (∏ j : Fin (n - 2), g (ω ⟨j.1 + 1, by omega⟩))‖ ^ 2 ≤
            ‖A_amp ω‖ ^ 2 + 2 * s * (star (A_amp ω) * B_amp ω).re +
            s ^ 2 * (‖B_amp ω‖ ^ 2 + 2 * ‖A_amp ω‖ * ‖C_amp ω‖ + 2 * ‖B_amp ω‖ * ‖C_amp ω‖ + ‖C_amp ω‖ ^ 2) := fun ω => by
          have halg : (h (ω i0) + (s : ℂ) * d (ω i0)) * (h (ω iLast) + (s : ℂ) * d (ω iLast)) *
                (∏ j : Fin (n - 2), h (ω ⟨j.1 + 1, by omega⟩)) +
              eβ * ((s * (1 - s) : ℝ) : ℂ) * d (ω i0) * d (ω iLast) *
                (∏ j : Fin (n - 2), g (ω ⟨j.1 + 1, by omega⟩)) =
              A_amp ω + (s : ℂ) * B_amp ω + ((s ^ 2 : ℝ) : ℂ) * C_amp ω := by
            dsimp only [A_amp, B_amp, C_amp]
            set Ph := ∏ j : Fin (n - 2), h (ω ⟨j.1 + 1, by omega⟩)
            set Pg := ∏ j : Fin (n - 2), g (ω ⟨j.1 + 1, by omega⟩)
            push_cast; ring
          rw [halg]
          set a := A_amp ω; set b := B_amp ω; set c := C_amp ω
          have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := fun z => by
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
          rw [hsq (a + (s : ℂ) * b + ((s ^ 2 : ℝ) : ℂ) * c)]
          have hsym : ∀ u v : ℂ, (star u * v + star v * u).re = 2 * (star u * v).re := fun u v => by
            rw [Complex.add_re]
            have : (star v * u).re = (star u * v).re := by
              rw [← Complex.conj_re (star u * v), map_mul, Complex.star_def, Complex.conj_conj, mul_comm]
            linarith
          have hexp : star (a + (s : ℂ) * b + ((s ^ 2 : ℝ) : ℂ) * c) * (a + (s : ℂ) * b + ((s ^ 2 : ℝ) : ℂ) * c) =
              star a * a + (s : ℂ) * (star a * b + star b * a) +
              ((s ^ 2 : ℝ) : ℂ) * (star b * b + (star a * c + star c * a)) +
              ((s ^ 3 : ℝ) : ℂ) * (star b * c + star c * b) +
              ((s ^ 4 : ℝ) : ℂ) * (star c * c) := by
            simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal]; push_cast; ring
          rw [hexp]
          simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            hsym, ← hsq]
          have hAC : (star a * c).re ≤ ‖a‖ * ‖c‖ :=
            (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star]))
          have hBC : (star b * c).re ≤ ‖b‖ * ‖c‖ :=
            (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans (by rw [norm_mul, norm_star]))
          have hs3 : s ^ 3 ≤ s ^ 2 := by nlinarith
          have hs4 : s ^ 4 ≤ s ^ 2 := by nlinarith
          have hterm_ac : 2 * s ^ 2 * (star a * c).re ≤ 2 * s ^ 2 * (‖a‖ * ‖c‖) := by nlinarith [hAC]
          have hterm_bc : 2 * s ^ 3 * (star b * c).re ≤ 2 * s ^ 2 * (‖b‖ * ‖c‖) := by
            have h1 : 2 * s ^ 3 * (star b * c).re ≤ 2 * s ^ 3 * (‖b‖ * ‖c‖) :=
              mul_le_mul_of_nonneg_left hBC (by positivity)
            have h2 : 2 * s ^ 3 * (‖b‖ * ‖c‖) ≤ 2 * s ^ 2 * (‖b‖ * ‖c‖) :=
              mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (norm_nonneg b) (norm_nonneg c))
            exact h1.trans h2
          have hterm_c : s ^ 4 * ‖c‖ ^ 2 ≤ s ^ 2 * ‖c‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hs4 (sq_nonneg ‖c‖)
          rw [Complex.mul_re] at hterm_ac hterm_bc
          linarith
        calc buildL s ≤ ∑ ω, (‖A_amp ω‖ ^ 2 + 2 * s * (star (A_amp ω) * B_amp ω).re +
              s ^ 2 * (‖B_amp ω‖ ^ 2 + 2 * ‖A_amp ω‖ * ‖C_amp ω‖ + 2 * ‖B_amp ω‖ * ‖C_amp ω‖ + ‖C_amp ω‖ ^ 2)) :=
            Finset.sum_le_sum fun ω _ => hterm ω
          _ = (unitaryQ1 N₀) ^ n + s * α1 + s ^ 2 * M_rem := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsumA]
            dsimp only [α1, M_rem]; rw [Complex.re_sum]; ring
      let s0 : ℝ := min (1 / 2) (-α1 / (2 * (M_rem + 1)))
      have hs0_pos : 0 < s0 := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
      have hs0_lt1 : s0 < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hL_lt : adaptiveOverlapInf N₀ n < (unitaryQ1 N₀) ^ n := by
        have h1 := (hadap_le_buildL s0 hs0_pos hs0_lt1).trans (hbuildL_le s0 hs0_pos hs0_lt1)
        have hs0_le : s0 ≤ -α1 / (2 * (M_rem + 1)) := min_le_right _ _
        have hmul : s0 * (2 * (M_rem + 1)) ≤ -α1 := (le_div_iff₀ (by positivity)).mp hs0_le
        nlinarith
      have hstrict : negLogEReal (unitaryQ1 N₀) < lowerAdapExponent N₀ (idChannel dA) := by
        rw [(theorem3_a hdA N₀).2.2]
        let np : ℕ+ := ⟨n, by omega⟩
        have hle_sup := le_iSup (fun m : ℕ+ => negLogEReal (adaptiveOverlapInf N₀ m) / ((m : ℕ) : EReal)) np
        refine lt_of_lt_of_le ?_ hle_sup
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        rw [negLogEReal, if_neg (not_le.mpr hq1_pos)]
        change ((-Real.log (unitaryQ1 N₀) : ℝ) : EReal) < negLogEReal (adaptiveOverlapInf N₀ n) / ((n : ℕ) : EReal)
        by_cases h0 : adaptiveOverlapInf N₀ n ≤ 0
        · rw [negLogEReal, if_pos h0]
          have htop : (⊤ : EReal) / ((n : ℕ) : EReal) = ⊤ :=
            EReal.top_div_of_pos_ne_top (by exact_mod_cast (by omega : 0 < n)) (EReal.coe_ne_top _)
          rw [htop]; exact EReal.coe_lt_top _
        · have hposL : 0 < adaptiveOverlapInf N₀ n := lt_of_not_ge h0
          rw [negLogEReal, if_neg h0, show ((n : ℕ) : EReal) = ((n : ℝ) : EReal) from rfl, ← EReal.coe_div,
            EReal.coe_lt_coe_iff, lt_div_iff₀ hn_pos]
          have hlog := Real.log_lt_log hposL hL_lt
          rw [Real.log_pow] at hlog; linarith
      rw [heq] at hstrict; exact lt_irrefl _ hstrict
    · -- `q_1 = q_A → ξ_adap = -ln q_1` via Theorem 1(c)
      intro heq
      apply le_antisymm _ hlb_adap
      rw [(theorem3_a hdA N₀).2.1]
      have hconv := (theorem1_adaptive_converse hdA N₀ (idChannel dA)).2.2
      have h2log : (2 : EReal) * negLogEReal (amortizedRootFidelity N₀ (idChannel dA)) = negLogEReal (unitaryQ1 N₀) := by
        rw [heq]; unfold unitaryQA negLogEReal
        have hFA_nn : 0 ≤ amortizedRootFidelity N₀ (idChannel dA) := by
          obtain ⟨_, ⟨X, _, hX⟩, _⟩ := theorem1_primal hdA N₀ (idChannel dA)
          exact hX ▸ traceNorm_nonneg _
        by_cases hFA0 : amortizedRootFidelity N₀ (idChannel dA) = 0
        · simp [hFA0]; exact EReal.mul_top_of_pos (by norm_num)
        · have hFA_pos : 0 < amortizedRootFidelity N₀ (idChannel dA) := lt_of_le_of_ne hFA_nn (Ne.symm hFA0)
          rw [if_neg (not_le.mpr hFA_pos), if_neg (not_le.mpr (pow_pos hFA_pos 2))]
          rw [show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_mul, Real.log_pow]
          congr 1; push_cast; ring
      exact hconv.1.trans h2log.le
  refine ⟨hmain_iff, hH_iff.symm, fun hH_herm => ?_⟩
  rw [(theorem3_b hdA N₀).mpr hH_herm]
  exact hmain_iff

/-! ## Section 6: Theorem 3(d) — Holomorphic Kraus-Polynomial Jensen Converse -/

/-- Helper: `‖e^{iθ} - 1‖ ≤ |θ|` for all real `θ`. -/
private lemma norm_exp_I_mul_sub_one_le (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have h1 : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
      (2 : ℂ) * Complex.I * Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) * (Real.sin (θ / 2) : ℂ) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos θ, ← Complex.ofReal_sin θ, ← Complex.ofReal_cos (θ / 2), ← Complex.ofReal_sin (θ / 2)]
    have hcos : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
      have := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at this
      have hsc := Real.sin_sq_add_cos_sq (θ / 2); linarith
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have := Real.sin_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at this; exact this
    apply Complex.ext <;>
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
        Complex.re_ofNat, Complex.im_ofNat, hcos, hsin] <;> ring
  rw [h1, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hsin_le : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin_le
  linarith

/-- Helper: Jensen's lower bound `Real.log ‖g 0‖ ≤ circleAverage (fun z => Real.log ‖g z‖) 0 r`
    for an entire function `g` with `g 0 ≠ 0` and `r > 0`. -/
private lemma log_norm_zero_le_circleAverage (g : ℂ → ℂ) (hg : AnalyticOnNhd ℂ g Set.univ)
    (hg0 : g 0 ≠ 0) (r : ℝ) (hr : 0 < r) :
    Real.log ‖g 0‖ ≤ Real.circleAverage (fun z => Real.log ‖g z‖) 0 r := by
  have hg_ball : AnalyticOnNhd ℂ g (Metric.closedBall 0 |r|) := hg.mono (Set.subset_univ _)
  have hjensen := hg_ball.circleAverage_log_norm hg0
  rw [hjensen]
  have hsum_nn : 0 ≤ ∑ᶠ u : ℂ, (MeromorphicOn.divisor g (Metric.closedBall 0 |r|) u : ℝ) *
      Real.log (r * ‖(0 : ℂ) - u‖⁻¹) := by
    apply finsum_nonneg
    intro u
    by_cases hu : u ∈ Metric.closedBall 0 |r|
    · by_cases hu0 : u = 0
      · subst hu0
        have hord : MeromorphicOn.divisor g (Metric.closedBall 0 |r|) 0 = 0 := by
          rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hg_ball hu]
          have := (hg_ball 0 hu).analyticOrderAt_eq_zero.mpr hg0
          simp [this]
        simp [hord]
      · refine mul_nonneg (mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hg_ball u) ?_
        apply Real.log_nonneg
        have hle : ‖(0 : ℂ) - u‖ ≤ r := by
          simpa [Metric.mem_closedBall, dist_eq_norm, abs_of_pos hr] using hu
        have hpos : 0 < ‖(0 : ℂ) - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hu0))
        rw [← div_eq_mul_inv, one_le_div hpos]; exact hle
    · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
  linarith

set_option maxHeartbeats 800000 in
/-- **Theorem 3(d) (`thm:unitary`, Eq. 27)**:
    Whenever `0 < q_A < q_1`,
    `-ln q_1 < ξ_adap(N₀, id_A) ≤ -ln q_A - (q_1 - q_A)^2 / (64 π^2) < -2 ln F_A(N₀, id_A)`. -/
theorem theorem3_d {dA : ℕ} (hdA : 0 < dA) (N₀ : QuantumChannel dA dA)
    (hqA_pos : 0 < unitaryQA N₀) (hqA_lt_q1 : unitaryQA N₀ < unitaryQ1 N₀) :
    negLogEReal (unitaryQ1 N₀) < lowerAdapExponent N₀ (idChannel dA) ∧
    lowerAdapExponent N₀ (idChannel dA) ≤
      (((-Real.log (unitaryQA N₀) - (unitaryQ1 N₀ - unitaryQA N₀) ^ 2 / (64 * Real.pi ^ 2) : ℝ) : EReal)) ∧
    (((-Real.log (unitaryQA N₀) - (unitaryQ1 N₀ - unitaryQA N₀) ^ 2 / (64 * Real.pi ^ 2) : ℝ) : EReal)) <
      (2 : EReal) * negLogEReal (amortizedRootFidelity N₀ (idChannel dA)) := by
  have hprops := unitary_basic_props hdA N₀
  have hq1_le1 : unitaryQ1 N₀ ≤ 1 := hprops.2.2.1.2.2
  have hqA_lt1 : unitaryQA N₀ < 1 := lt_of_lt_of_le hqA_lt_q1 hq1_le1
  have hq1_pos : 0 < unitaryQ1 N₀ := lt_trans hqA_pos hqA_lt_q1
  let δ : ℝ := unitaryQ1 N₀ - unitaryQA N₀
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt1 : δ < 1 := by dsimp [δ]; linarith
  -- Left strict inequality from `theorem3_c`
  have hleft : negLogEReal (unitaryQ1 N₀) < lowerAdapExponent N₀ (idChannel dA) := by
    have hne : lowerAdapExponent N₀ (idChannel dA) ≠ negLogEReal (unitaryQ1 N₀) :=
      mt (theorem3_c hdA N₀).1.mp (ne_of_gt hqA_lt_q1)
    have hge : negLogEReal (unitaryQ1 N₀) ≤ lowerAdapExponent N₀ (idChannel dA) := by
      have hpar_ge : negLogEReal (unitaryQ1 N₀) ≤ lowerParExponent N₀ (idChannel dA) := by
        rw [(theorem3_a hdA N₀).1.2]
        have h1 := le_iSup (fun n : ℕ+ => negLogEReal (parallelOverlapInf N₀ n) / ((n : ℕ) : EReal)) 1
        let ρstar := unitaryRhoStar hdA N₀
        have hρstar_val : vecNormSq (unitaryKrausTrace N₀ ρstar.mat) = unitaryQ1 N₀ :=
          (Classical.choose_spec hprops.2.2.2).1
        have hbdd : BddBelow { v : ℝ | ∃ τ : DensityMatrix (dA ^ 1),
            v = ∑ i : Fin (channelPower N₀ 1).numKraus, ‖(τ.mat * (channelPower N₀ 1).kraus i).trace‖ ^ 2 } := by
          refine ⟨0, ?_⟩; rintro _ ⟨_, rfl⟩; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hval : ∑ i : Fin (channelPower N₀ 1).numKraus,
            ‖((densityPower ρstar 1).mat * (channelPower N₀ 1).kraus i).trace‖ ^ 2 = unitaryQ1 N₀ := by
          rw [parallelOverlap_eq_kronKraus]
          simp_rw [trace_densityPower_kronKraus, norm_prod, ← Finset.prod_pow]
          rw [← Fintype.prod_sum (fun (_ : Fin 1) (i : Fin N₀.numKraus) => ‖unitaryKrausTrace N₀ ρstar.mat i‖ ^ 2)]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]; exact hρstar_val
        have hle1 : parallelOverlapInf N₀ 1 ≤ unitaryQ1 N₀ := by
          rw [← hval]; exact csInf_le hbdd ⟨densityPower ρstar 1, rfl⟩
        have hmon : negLogEReal (unitaryQ1 N₀) ≤ negLogEReal (parallelOverlapInf N₀ 1) := by
          unfold negLogEReal
          by_cases h0 : parallelOverlapInf N₀ 1 ≤ 0
          · simp [h0]
          · have hpos1 : 0 < parallelOverlapInf N₀ 1 := lt_of_not_ge h0
            rw [if_neg (not_le.mpr hq1_pos), if_neg h0, EReal.coe_le_coe_iff]
            exact neg_le_neg (Real.log_le_log hpos1 hle1)
        have hdiv1 : negLogEReal (parallelOverlapInf N₀ 1) / ((1 : ℕ) : EReal) = negLogEReal (parallelOverlapInf N₀ 1) := by simp
        exact hmon.trans (hdiv1 ▸ h1)
      exact hpar_ge.trans ((proposition1_a hdA N₀ (idChannel dA)).1.2.1.trans (theorem3_a hdA N₀).2.1.symm.le)
    exact lt_of_le_of_ne hge (Ne.symm hne)
  -- Right strict inequality
  have hright : (((-Real.log (unitaryQA N₀) - δ ^ 2 / (64 * Real.pi ^ 2) : ℝ) : EReal)) <
      (2 : EReal) * negLogEReal (amortizedRootFidelity N₀ (idChannel dA)) := by
    have hFA_nn : 0 ≤ amortizedRootFidelity N₀ (idChannel dA) := by
      obtain ⟨_, ⟨X, _, hX⟩, _⟩ := theorem1_primal hdA N₀ (idChannel dA)
      exact hX ▸ traceNorm_nonneg _
    have hFA_pos : 0 < amortizedRootFidelity N₀ (idChannel dA) := by
      by_contra h0; push Not at h0
      have hFA0 : amortizedRootFidelity N₀ (idChannel dA) = 0 := le_antisymm h0 hFA_nn
      have : unitaryQA N₀ = 0 := by unfold unitaryQA; rw [hFA0, zero_pow two_ne_zero]
      linarith
    have h2eq : (2 : EReal) * negLogEReal (amortizedRootFidelity N₀ (idChannel dA)) =
        ((-Real.log (unitaryQA N₀) : ℝ) : EReal) := by
      unfold negLogEReal unitaryQA
      rw [if_neg (not_le.mpr hFA_pos), show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_mul, Real.log_pow]
      congr 1; push_cast; ring
    rw [h2eq, EReal.coe_lt_coe_iff]
    have hpos : 0 < δ ^ 2 / (64 * Real.pi ^ 2) := div_pos (sq_pos_of_pos hδ_pos) (by positivity)
    linarith
  -- Middle inequality via holomorphic Kraus-polynomial Jensen converse
  -- Step 1: Extract affine minimizer `h₀ = unitaryKrausTrace N₀ Y₀` with `‖h₀‖² = q_A` and `K(h̄₀) = q_A • 1`
  obtain ⟨_, ⟨Xstar, hXstar_tr, hXstar⟩, _⟩ := theorem1_primal hdA N₀ (idChannel dA)
  let Y₀ : Matrix (Fin dA) (Fin dA) ℂ := Xstarᴴ
  have hY₀_tr : Y₀.trace = 1 := by rw [Matrix.trace_conjTranspose, hXstar_tr, star_one]
  let h₀ := unitaryKrausTrace N₀ Y₀
  have hh₀_norm : vecNormSq h₀ = unitaryQA N₀ := by
    have h1 : vecNormSq h₀ = traceNorm (transferMap N₀ (idChannel dA) Xstar) ^ 2 := by
      rw [transferMap_id_traceNorm_sq]
    rw [h1, hXstar]; rfl
  -- Orthogonality: for every traceless `Z`, `vecInner h₀ (unitaryKrausTrace N₀ Z) = 0`
  have hh₀_orth : ∀ Z : Matrix (Fin dA) (Fin dA) ℂ, Z.trace = 0 →
      vecInner h₀ (unitaryKrausTrace N₀ Z) = 0 := by
    intro Z hZ
    have hmin_t : ∀ t : ℂ, unitaryQA N₀ ≤ vecNormSq (unitaryKrausTrace N₀ (Y₀ + t • Z)) := fun t => by
      rw [hprops.2.1]
      have hbdd : BddBelow {r : ℝ | ∃ Y : Matrix (Fin dA) (Fin dA) ℂ, Y.trace = 1 ∧ r = vecNormSq (unitaryKrausTrace N₀ Y)} := by
        refine ⟨0, ?_⟩; rintro _ ⟨_, _, rfl⟩; exact vecNormSq_nonneg _
      exact csInf_le hbdd ⟨Y₀ + t • Z, by rw [Matrix.trace_add, Matrix.trace_smul, hY₀_tr, hZ, smul_zero, add_zero], rfl⟩
    let w := unitaryKrausTrace N₀ Z
    have hquad : ∀ t : ℂ, 0 ≤ 2 * (t * vecInner h₀ w).re + ‖t‖ ^ 2 * vecNormSq w := fun t => by
      have hlin : unitaryKrausTrace N₀ (Y₀ + t • Z) = h₀ + t • w := by
        ext i; simp [unitaryKrausTrace, h₀, w, add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul]
      have h1 := hmin_t t; rw [hlin] at h1
      have hexp : vecNormSq (h₀ + t • w) = vecNormSq h₀ + 2 * (t * vecInner h₀ w).re + ‖t‖ ^ 2 * vecNormSq w := by
        have h : (vecNormSq (h₀ + t • w) : ℂ) = (vecNormSq h₀ : ℂ) + t * vecInner h₀ w + star (t * vecInner h₀ w) +
            ((‖t‖ ^ 2 : ℝ) : ℂ) * (vecNormSq w : ℂ) := by
          rw [← vecInner_self, vecInner_add_left, vecInner_add_right, vecInner_add_right,
            vecInner_smul_left, vecInner_smul_right, vecInner_smul_left, vecInner_smul_right,
            vecInner_self, vecInner_self, ← vecInner_conj_symm w h₀]
          have ht : star t * t = ((‖t‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          simp only [star_mul', star_star]
          rw [← mul_assoc (star t) t, ht]; ring
        have hre := congrArg Complex.re h
        simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.star_def, Complex.conj_re] at hre
        rw [Complex.mul_re]; linarith
      rw [hexp, hh₀_norm] at h1; linarith
    by_contra hne
    let t0 : ℂ := -star (vecInner h₀ w) / (((vecNormSq w + 1) : ℝ) : ℂ)
    have hq := hquad t0
    have hmul : (t0 * vecInner h₀ w).re = -(‖vecInner h₀ w‖ ^ 2) / (vecNormSq w + 1) := by
      dsimp [t0]
      have h1 : -(starRingEnd ℂ) (vecInner h₀ w) * vecInner h₀ w = ((-(‖vecInner h₀ w‖ ^ 2) : ℝ) : ℂ) := by
        rw [neg_mul, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_neg]
      rw [div_mul_eq_mul_div, h1, ← Complex.ofReal_div, Complex.ofReal_re]
    have hnorm : ‖t0‖ ^ 2 = ‖vecInner h₀ w‖ ^ 2 / (vecNormSq w + 1) ^ 2 := by
      dsimp [t0]
      rw [norm_div, norm_neg, Complex.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [vecNormSq_nonneg w]), div_pow]
    rw [hmul, hnorm] at hq
    have hden : 0 < vecNormSq w + 1 := by linarith [vecNormSq_nonneg w]
    have hpos_v : 0 < ‖vecInner h₀ w‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne)
    have hlt : 2 * (-(‖vecInner h₀ w‖ ^ 2) / (vecNormSq w + 1)) +
        ‖vecInner h₀ w‖ ^ 2 / (vecNormSq w + 1) ^ 2 * vecNormSq w < 0 := by
      rw [show 2 * (-(‖vecInner h₀ w‖ ^ 2) / (vecNormSq w + 1)) +
          ‖vecInner h₀ w‖ ^ 2 / (vecNormSq w + 1) ^ 2 * vecNormSq w =
          -(‖vecInner h₀ w‖ ^ 2 * (vecNormSq w + 2)) / (vecNormSq w + 1) ^ 2 by field_simp [hden.ne']; ring]
      exact div_neg_of_neg_of_pos (by nlinarith [vecNormSq_nonneg w]) (sq_pos_of_pos hden)
    linarith
  -- Deduce `K(h̄₀) = q_A • 1`
  have hKh₀ : unitaryK N₀ (fun i => star (h₀ i)) = (unitaryQA N₀ : ℂ) • 1 := by
    let H₀ := unitaryK N₀ (fun i => star (h₀ i))
    have htr_H₀ : ∀ Y : Matrix (Fin dA) (Fin dA) ℂ, (Y * H₀).trace = vecInner h₀ (unitaryKrausTrace N₀ Y) := fun Y => by
      simp only [H₀, unitaryK, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, vecInner, unitaryKrausTrace]
    have htr_Z : ∀ Z : Matrix (Fin dA) (Fin dA) ℂ, Z.trace = 0 → (Z * H₀).trace = 0 := fun Z hZ => by
      rw [htr_H₀, hh₀_orth Z hZ]
    -- Off-diagonal entries of `H₀` are 0, diagonal entries are equal
    have hoff : ∀ i j : Fin dA, i ≠ j → H₀ i j = 0 := fun i j hij => by
      let Z : Matrix (Fin dA) (Fin dA) ℂ := Matrix.single j i 1
      have hZ : Z.trace = 0 := by simp [Z, Matrix.trace, Matrix.diag_apply, Matrix.single_apply, Ne.symm hij]
      have h := htr_Z Z hZ
      simp only [Z, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply] at h
      rw [Finset.sum_eq_single j] at h
      · rw [Finset.sum_eq_single i] at h
        · simpa using h
        · intro k _ hk; simp [Ne.symm hk]
        · intro h0; exact absurd (Finset.mem_univ _) h0
      · intro k _ hk; apply Finset.sum_eq_zero; intro l _; simp [Ne.symm hk]
      · intro h0; exact absurd (Finset.mem_univ _) h0
    have hdiag : ∀ i j : Fin dA, H₀ i i = H₀ j j := fun i j => by
      by_cases hij : i = j
      · rw [hij]
      · let Z : Matrix (Fin dA) (Fin dA) ℂ := Matrix.single i i 1 - Matrix.single j j 1
        have hZ : Z.trace = 0 := by simp [Z, Matrix.trace, Matrix.diag_apply, Matrix.single_apply]
        have h := htr_Z Z hZ
        have htr_single : ∀ k : Fin dA, (Matrix.single k k (1 : ℂ) * H₀).trace = H₀ k k := fun k => by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
          rw [Finset.sum_eq_single k]
          · rw [Finset.sum_eq_single k]
            · simp
            · intro l _ hl; simp [Ne.symm hl]
            · intro h0; exact absurd (Finset.mem_univ _) h0
          · intro l _ hl; apply Finset.sum_eq_zero; intro m _; simp [Ne.symm hl]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        rw [sub_mul, Matrix.trace_sub, htr_single i, htr_single j] at h
        exact sub_eq_zero.mp h
    let i0 : Fin dA := ⟨0, hdA⟩
    let lam : ℂ := H₀ i0 i0
    have hH₀_sc : H₀ = lam • 1 := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [lam, hdiag i i0]
      · simp [Matrix.one_apply_ne hij, hoff i j hij]
    have hlam : lam = (unitaryQA N₀ : ℂ) := by
      have h1 : (Y₀ * H₀).trace = (unitaryQA N₀ : ℂ) := by
        rw [htr_H₀]; change vecInner h₀ h₀ = _; rw [vecInner_self, hh₀_norm]
      rw [hH₀_sc, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, hY₀_tr, smul_eq_mul, mul_one] at h1
      exact h1
    exact hH₀_sc.trans (by rw [hlam])
  -- Define `x₀ = h̄₀ / q_A`, `y = h̄ - h̄₀`, `A = K(y) = H - q_A • 1`
  let ρstar := unitaryRhoStar hdA N₀
  have hρstar_spec := Classical.choose_spec hprops.2.2.2
  have hρstar_val : vecNormSq (unitaryKrausTrace N₀ ρstar.mat) = unitaryQ1 N₀ := hρstar_spec.1
  let h := unitaryKrausTrace N₀ ρstar.mat
  let H := unitaryH hdA N₀
  have hReH_ge : ((1 / 2 : ℂ) • (H + Hᴴ) - (unitaryQ1 N₀ : ℂ) • (1 : Matrix (Fin dA) (Fin dA) ℂ)).PosSemidef :=
    hρstar_spec.2.2.1
  let x₀ : Fin N₀.numKraus → ℂ := fun i => star (h₀ i) / (unitaryQA N₀ : ℂ)
  let y : Fin N₀.numKraus → ℂ := fun i => star (h i) - star (h₀ i)
  let A : Matrix (Fin dA) (Fin dA) ℂ := unitaryK N₀ y
  have hKx₀ : unitaryK N₀ x₀ = 1 := by
    have h1 : unitaryK N₀ x₀ = (1 / (unitaryQA N₀ : ℂ)) • unitaryK N₀ (fun i => star (h₀ i)) := by
      simp only [unitaryK, x₀, Finset.smul_sum, smul_smul]; refine Finset.sum_congr rfl fun i _ => by
        congr 1; ring
    rw [h1, hKh₀, smul_smul]
    have hne : (unitaryQA N₀ : ℂ) ≠ 0 := by exact_mod_cast hqA_pos.ne'
    rw [one_div_mul_cancel hne, one_smul]
  have hA_eq : A = H - (unitaryQA N₀ : ℂ) • 1 := by
    rw [← hKh₀]
    simp only [A, H, unitaryH, unitaryK, y, sub_smul, Finset.sum_sub_distrib]; rfl
  have hx₀_norm : vecNormSq x₀ = 1 / unitaryQA N₀ := by
    unfold vecNormSq; simp only [x₀, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hqA_pos.le,
      div_pow, ← Finset.sum_div]
    change vecNormSq h₀ / unitaryQA N₀ ^ 2 = 1 / unitaryQA N₀
    rw [hh₀_norm]; field_simp [hqA_pos.ne']
  have hy_orth_x₀ : vecInner x₀ y = 0 := by
    have htr0 : (ρstar.mat - Y₀).trace = 0 := by rw [Matrix.trace_sub, ρstar.trace_one, hY₀_tr, sub_self]
    have horth := hh₀_orth (ρstar.mat - Y₀) htr0
    have hdiff : unitaryKrausTrace N₀ (ρstar.mat - Y₀) = fun i => h i - h₀ i := by
      ext i; simp [unitaryKrausTrace, h, h₀, sub_mul, Matrix.trace_sub]
    rw [hdiff] at horth
    have h1 : vecInner x₀ y = (1 / (unitaryQA N₀ : ℂ)) * star (vecInner h₀ (fun i => h i - h₀ i)) := by
      simp only [vecInner, x₀, y, star_div₀, star_star, Complex.star_def, Complex.conj_ofReal,
        star_sum, star_mul', star_sub, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, horth, star_zero, mul_zero]
  have hy_norm : vecNormSq y = δ := by
    have htr0 : (ρstar.mat - Y₀).trace = 0 := by rw [Matrix.trace_sub, ρstar.trace_one, hY₀_tr, sub_self]
    have horth := hh₀_orth (ρstar.mat - Y₀) htr0
    have hdiff : unitaryKrausTrace N₀ (ρstar.mat - Y₀) = fun i => h i - h₀ i := by
      ext i; simp [unitaryKrausTrace, h, h₀, sub_mul, Matrix.trace_sub]
    rw [hdiff] at horth
    have hpyth : (vecNormSq h : ℂ) = (vecNormSq h₀ : ℂ) + (vecNormSq (fun i => h i - h₀ i) : ℂ) := by
      have hh_eq : h = h₀ + (fun i => h i - h₀ i) := by ext i; simp
      conv_lhs => rw [hh_eq]
      rw [← vecInner_self, vecInner_add_left, vecInner_add_right, vecInner_add_right,
        vecInner_self, vecInner_self, horth, ← vecInner_conj_symm h₀, horth, star_zero]; ring
    have hpyth_r : vecNormSq h = vecNormSq h₀ + vecNormSq (fun i => h i - h₀ i) := by exact_mod_cast hpyth
    have hy_eq : vecNormSq y = vecNormSq (fun i => h i - h₀ i) := by
      unfold vecNormSq; refine Finset.sum_congr rfl fun i _ => by
        simp only [y, ← star_sub, norm_star]
    rw [hy_eq]; dsimp [δ]; linarith [hρstar_val, hh₀_norm]
  have hA_op : opNorm A ≤ Real.sqrt δ := by
    have h := unitaryK_opNorm_le N₀ y; rwa [hy_norm] at h
  -- Step 2: Uniform lower bound `q_A^n * exp(n * δ^2 / (64 π^2)) ≤ purifiedOverlap N₀ P`
  have hmiddle : lowerAdapExponent N₀ (idChannel dA) ≤
      (((-Real.log (unitaryQA N₀) - δ ^ 2 / (64 * Real.pi ^ 2) : ℝ) : EReal)) := by
    rw [(theorem3_a hdA N₀).2.2]
    apply iSup_le; intro n
    have hn_pos : (0 : ℝ) < (n : ℕ) := Nat.cast_pos.mpr n.pos
    have hL_lb : (unitaryQA N₀) ^ (n : ℕ) * Real.exp ((n : ℕ) * (δ ^ 2 / (64 * Real.pi ^ 2))) ≤
        adaptiveOverlapInf N₀ n := by
      have hne_P : { v : ℝ | ∃ (dOut : ℕ) (P : PurifiedAdaptive dA n dOut), v = purifiedOverlap N₀ P }.Nonempty := by
        have htriv : ∀ k : ℕ, ∃ (dO : ℕ) (Q : PurifiedAdaptive dA k dO), True := by
          intro k; induction k with
          | zero => exact ⟨1, PurifiedAdaptive.base 1 one_pos (fun _ => 1) (by simp [vecNormSq]), trivial⟩
          | succ k ih =>
            obtain ⟨dP, Q, _⟩ := ih
            have hdP_pos : 0 < dP := by
              by_contra h0'; push Not at h0'
              have hn' := Q.evalOp_one_normSq
              have : vecNormSq (Q.evalOp 1) = 0 := Finset.sum_eq_zero fun i _ => absurd (lt_of_lt_of_eq i.2 (Nat.le_zero.mp h0')) (Nat.not_lt_zero _)
              rw [this] at hn'; norm_num at hn'
            let V : Matrix (Fin (dP * dA)) (Fin dP) ℂ := Matrix.of fun x j =>
              let px := finProdFinEquiv.symm x; if px.1 = j ∧ px.2 = ⟨0, hdA⟩ then 1 else 0
            have hV : Vᴴ * V = 1 := by
              ext i j; simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
              rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single i]
              · rw [Finset.sum_eq_single ⟨0, hdA⟩]
                · simp [eq_comm]
                · intro a _ ha; rw [Equiv.symm_apply_apply]; simp [ha]
                · intro h0'; exact absurd (Finset.mem_univ _) h0'
              · intro r _ hr; apply Finset.sum_eq_zero; intro a _; rw [Equiv.symm_apply_apply]; simp [hr]
              · intro h0'; exact absurd (Finset.mem_univ _) h0'
            exact ⟨dP * dA, PurifiedAdaptive.step Q dP hdP_pos V hV, trivial⟩
        obtain ⟨dO, Q, _⟩ := htriv n
        exact ⟨_, dO, Q, rfl⟩
      apply le_csInf hne_P
      rintro _ ⟨dOut, P, rfl⟩
      let L := purifiedOverlap N₀ P
      -- Define holomorphic polynomial `g(z) = ⟨P.evalOp 1, P.evalOp (K(x₀ - z y))⟩`
      let g : ℂ → ℂ := fun z =>
        vecInner (P.evalOp 1) (P.evalOp (unitaryK N₀ (fun i => x₀ i - z * y i)))
      have hg_poly : ∀ z : ℂ, g z = ∑ ω : Fin n → Fin N₀.numKraus,
          (∏ k : Fin n, (x₀ (ω k) - z * y (ω k))) * vecInner (P.evalOp 1) (P.evalString N₀.kraus ω) := fun z => by
        dsimp only [g]
        rw [P.evalOp_unitaryK N₀ (fun i => x₀ i - z * y i)]
        simp only [vecInner, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ => ?_
        refine Finset.sum_congr rfl fun i _ => by ring
      have hg0 : g 0 = 1 := by
        dsimp only [g]
        have hx : (fun i => x₀ i - (0 : ℂ) * y i) = x₀ := by funext i; simp
        rw [hx, hKx₀, vecInner_self, P.evalOp_one_normSq, Complex.ofReal_one]
      have hg_an : AnalyticOnNhd ℂ g Set.univ := by
        have heq : g = ∑ ω : Fin n → Fin N₀.numKraus,
            fun z => (∏ k : Fin n, (x₀ (ω k) - z * y (ω k))) * vecInner (P.evalOp 1) (P.evalString N₀.kraus ω) := by
          ext z; simp [hg_poly z]
        rw [heq]
        refine Finset.analyticOnNhd_sum _ fun ω _ => ?_
        have hprod : AnalyticOnNhd ℂ (fun z => ∏ k : Fin n, (x₀ (ω k) - z * y (ω k))) Set.univ := by
          have hp : (fun z => ∏ k : Fin n, (x₀ (ω k) - z * y (ω k))) =
              ∏ k : Fin n, fun z => (x₀ (ω k) - z * y (ω k)) := by ext z; simp
          rw [hp]
          refine Finset.analyticOnNhd_prod _ fun k _ => ?_
          exact analyticOnNhd_const.sub (analyticOnNhd_id.mul analyticOnNhd_const)
        exact hprod.mul analyticOnNhd_const
      -- Two bounds on `‖g z‖`: `‖g z‖ ≤ (opNorm (K(x₀ - z y)))^n` and `‖g z‖ ≤ √L * (√‖x₀ - z y‖²)^n`
      have hg_op_le : ∀ z : ℂ, ‖g z‖ ≤ (opNorm (unitaryK N₀ (fun i => x₀ i - z * y i))) ^ (n : ℕ) := fun z => by
        have hcs := vecInner_cauchy_schwarz (P.evalOp 1) (P.evalOp (unitaryK N₀ (fun i => x₀ i - z * y i)))
        rw [P.evalOp_one_normSq, one_mul] at hcs
        have hle := hcs.trans (P.evalOp_normSq_le (unitaryK N₀ (fun i => x₀ i - z * y i)))
        rw [mul_comm 2 (n : ℕ), pow_mul] at hle
        exact le_of_sq_le_sq hle (pow_nonneg (opNorm_nonneg _) _)
      have hg_L_le : ∀ z : ℂ, ‖g z‖ ^ 2 ≤ L * (vecNormSq (fun i => x₀ i - z * y i)) ^ (n : ℕ) := fun z => by
        rw [hg_poly z]
        have hcs : ‖∑ ω : Fin n → Fin N₀.numKraus,
            (∏ k : Fin n, (x₀ (ω k) - z * y (ω k))) * vecInner (P.evalOp 1) (P.evalString N₀.kraus ω)‖ ^ 2 ≤
            (∑ ω : Fin n → Fin N₀.numKraus, ‖∏ k : Fin n, (x₀ (ω k) - z * y (ω k))‖ ^ 2) *
            (∑ ω : Fin n → Fin N₀.numKraus, ‖vecInner (P.evalOp 1) (P.evalString N₀.kraus ω)‖ ^ 2) := by
          calc ‖∑ ω : Fin n → Fin N₀.numKraus,
                (∏ k : Fin n, (x₀ (ω k) - z * y (ω k))) * vecInner (P.evalOp 1) (P.evalString N₀.kraus ω)‖ ^ 2
              ≤ (∑ ω : Fin n → Fin N₀.numKraus,
                  ‖(∏ k : Fin n, (x₀ (ω k) - z * y (ω k))) * vecInner (P.evalOp 1) (P.evalString N₀.kraus ω)‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
            _ = (∑ ω : Fin n → Fin N₀.numKraus,
                  ‖∏ k : Fin n, (x₀ (ω k) - z * y (ω k))‖ * ‖vecInner (P.evalOp 1) (P.evalString N₀.kraus ω)‖) ^ 2 := by
                simp_rw [norm_mul]
            _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        have hna : ∑ ω : Fin n → Fin N₀.numKraus, ‖∏ k : Fin n, (x₀ (ω k) - z * y (ω k))‖ ^ 2 =
            (vecNormSq (fun i => x₀ i - z * y i)) ^ (n : ℕ) := by
          simp_rw [norm_prod, ← Finset.prod_pow]
          rw [← Fintype.prod_sum (fun (_ : Fin n) (i : Fin N₀.numKraus) => ‖x₀ i - z * y i‖ ^ 2)]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rfl
        rw [hna, mul_comm] at hcs; exact hcs
      -- From `hg_L_le 0`: `1 ≤ L / q_A^n`, so `L > 0` and `G := (1/n) ln(L / q_A^n) ≥ 0`
      have hL_ge_qA : (unitaryQA N₀) ^ (n : ℕ) ≤ L := by
        have h0 := hg_L_le 0
        have hx : (fun i => x₀ i - (0 : ℂ) * y i) = x₀ := by funext i; simp
        rw [hg0, norm_one, one_pow, hx, hx₀_norm, one_div, inv_pow] at h0
        have hpos_q : 0 < (unitaryQA N₀) ^ (n : ℕ) := pow_pos hqA_pos _
        have h1 := mul_le_mul_of_nonneg_right h0 hpos_q.le
        rw [one_mul, mul_assoc, inv_mul_cancel₀ hpos_q.ne', mul_one] at h1; exact h1
      have hL_pos : 0 < L := lt_of_lt_of_le (pow_pos hqA_pos _) hL_ge_qA
      let G : ℝ := (1 / (n : ℝ)) * Real.log (L / (unitaryQA N₀) ^ (n : ℕ))
      have hG_nn : 0 ≤ G := mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div (pow_pos hqA_pos _)).mpr hL_ge_qA))
      -- Set `f = √δ / (2π)`, `r = f / 4 = √δ / (8π)`
      let f : ℝ := Real.sqrt δ / (2 * Real.pi)
      let r : ℝ := f / 4
      have hf_pos : 0 < f := div_pos (Real.sqrt_pos.mpr hδ_pos) (by positivity)
      have hr_pos : 0 < r := by dsimp [r]; positivity
      have hsd_lt1 : Real.sqrt δ < 1 := by
        rw [Real.sqrt_lt' one_pos]; linarith
      have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
      have hsd2_lt_pi : Real.sqrt δ / 2 < Real.pi := by linarith
      have hr_lt_half : r < 1 / 2 := by
        dsimp [r, f]
        have h1 : Real.sqrt δ / (2 * Real.pi) < 1 / (2 * 2) := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith
      have h1_sub_pos : 0 < 1 - r * δ / 2 := by nlinarith
      -- Global bound on the circle `|z| = r`: `Real.log ‖g (circleMap 0 r θ)‖ ≤ (n / 2) * (G + r^2 * δ)`
      have hglob : ∀ θ : ℝ, Real.log ‖g (circleMap 0 r θ)‖ ≤ ((n : ℕ) / 2 : ℝ) * (G + r ^ 2 * δ) := by
        intro θ
        set z := circleMap 0 r θ
        have hz_norm : ‖z‖ = r := by simp [z, circleMap, abs_of_pos hr_pos]
        by_cases hgz : g z = 0
        · rw [hgz, norm_zero, Real.log_zero]; positivity
        · have hgz_pos : 0 < ‖g z‖ := norm_pos_iff.mpr hgz
          have hvec_sq : vecNormSq (fun i => x₀ i - z * y i) = (1 + unitaryQA N₀ * r ^ 2 * δ) / unitaryQA N₀ := by
            have h1 : (vecNormSq (fun i => x₀ i - z * y i) : ℂ) =
                (vecNormSq x₀ : ℂ) + ((‖z‖ ^ 2 : ℝ) : ℂ) * (vecNormSq y : ℂ) := by
              have hfun : (fun i => x₀ i - z * y i) = x₀ - z • y := rfl
              rw [hfun, ← vecInner_self, vecInner_sub_left, vecInner_sub_right, vecInner_sub_right,
                vecInner_smul_left, vecInner_smul_right, vecInner_smul_left, vecInner_smul_right,
                vecInner_self, vecInner_self, hy_orth_x₀, ← vecInner_conj_symm x₀ y, hy_orth_x₀, star_zero]
              have hz2 : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
                rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
              linear_combination (vecNormSq y : ℂ) * hz2
            have h2 : vecNormSq (fun i => x₀ i - z * y i) = vecNormSq x₀ + ‖z‖ ^ 2 * vecNormSq y := by exact_mod_cast h1
            rw [h2, hx₀_norm, hy_norm, hz_norm]; field_simp [hqA_pos.ne']
          have hle := hg_L_le z
          rw [hvec_sq] at hle
          have hpos_num : 0 < 1 + unitaryQA N₀ * r ^ 2 * δ := by
            have := mul_nonneg (mul_nonneg hqA_pos.le (sq_nonneg r)) hδ_pos.le; linarith
          have hlog := Real.log_le_log (sq_pos_of_pos hgz_pos) hle
          rw [Real.log_pow, Real.log_mul hL_pos.ne' (pow_pos (div_pos hpos_num hqA_pos) _).ne',
            Real.log_pow, Real.log_div hpos_num.ne' hqA_pos.ne'] at hlog
          have hlog1 : Real.log (1 + unitaryQA N₀ * r ^ 2 * δ) ≤ r ^ 2 * δ := by
            have h1 := Real.log_le_sub_one_of_pos hpos_num
            nlinarith [mul_nonneg (sq_nonneg r) hδ_pos.le]
          have hG_def : Real.log L - ((n : ℕ) : ℝ) * Real.log (unitaryQA N₀) = ((n : ℕ) : ℝ) * G := by
            dsimp [G]; rw [Real.log_div hL_pos.ne' (pow_pos hqA_pos _).ne', Real.log_pow]
            field_simp [hn_pos.ne']
          have hmul_le : ((n : ℕ) : ℝ) * Real.log (1 + unitaryQA N₀ * r ^ 2 * δ) ≤ ((n : ℕ) : ℝ) * (r ^ 2 * δ) :=
            mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg _)
          have h2log : 2 * Real.log ‖g z‖ ≤ ((n : ℕ) : ℝ) * (G + r ^ 2 * δ) := by
            have hlog' : 2 * Real.log ‖g z‖ ≤
                Real.log L + ((n : ℕ) : ℝ) * (Real.log (1 + unitaryQA N₀ * r ^ 2 * δ) - Real.log (unitaryQA N₀)) := by
              simpa only [Nat.cast_ofNat] using hlog
            linarith
          linarith
      -- Arc bound: whenever `g (circleMap 0 r θ) ≠ 0` and `‖e^{iθ} - 1‖ ≤ √δ / 2`, `Real.log ‖g (circleMap 0 r θ)‖ ≤ (n / 2) * (-r * δ / 2)`
      have harc : ∀ θ : ℝ, g (circleMap 0 r θ) ≠ 0 → ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ Real.sqrt δ / 2 →
          Real.log ‖g (circleMap 0 r θ)‖ ≤ ((n : ℕ) / 2 : ℝ) * (-(r * δ / 2)) := by
        intro θ hgz hθ_arc
        set z := circleMap 0 r θ
        have hz_eq : z = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by simp [z, circleMap]
        have hgz_pos : 0 < ‖g z‖ := norm_pos_iff.mpr hgz
        -- Operator norm bound: `opNorm (1 - z • A) ^ 2 ≤ 1 - r * δ / 2`
        have hK_eq : unitaryK N₀ (fun i => x₀ i - z * y i) = 1 - z • A := by
          have h1 : unitaryK N₀ (fun i => x₀ i - z * y i) = unitaryK N₀ x₀ - z • unitaryK N₀ y := by
            simp only [unitaryK, sub_smul, mul_smul, Finset.sum_sub_distrib, Finset.smul_sum]
          rw [h1, hKx₀]
        have hop_le : opNorm (1 - z • A) ≤ Real.sqrt (1 - r * δ / 2) := by
          rw [opNorm_le_iff (Real.sqrt_nonneg _), Real.sq_sqrt h1_sub_pos.le]
          intro ψ
          -- `‖(1 - z A) ψ‖² = ‖ψ‖² - 2 r Re(e^{iθ} ⟨ψ, A ψ⟩) + r² ‖A ψ‖²`
          have hexp : vecNormSq ((1 - z • A).mulVec ψ) =
              vecNormSq ψ - 2 * r * (Complex.exp ((θ : ℂ) * Complex.I) * vecInner ψ (A.mulVec ψ)).re +
              r ^ 2 * vecNormSq (A.mulVec ψ) := by
            have h1 : (vecNormSq ((1 - z • A).mulVec ψ) : ℂ) =
                (vecNormSq ψ : ℂ) - z * vecInner ψ (A.mulVec ψ) - star (z * vecInner ψ (A.mulVec ψ)) +
                ((r ^ 2 : ℝ) : ℂ) * (vecNormSq (A.mulVec ψ) : ℂ) := by
              rw [← vecInner_self, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
                vecInner_sub_left, vecInner_sub_right, vecInner_sub_right,
                vecInner_smul_left, vecInner_smul_right, vecInner_smul_left, vecInner_smul_right,
                vecInner_self, vecInner_self, ← vecInner_conj_symm (A.mulVec ψ) ψ]
              have hz2 : star z * z = ((r ^ 2 : ℝ) : ℂ) := by
                rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
                  hz_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
                  Complex.norm_exp_ofReal_mul_I, mul_one]
              simp only [star_mul', star_star]
              rw [← mul_assoc (star z) z, hz2]; ring
            have hre := congrArg Complex.re h1
            simp only [Complex.ofReal_re, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_im,
              zero_mul, sub_zero, Complex.star_def, Complex.conj_re] at hre
            have hzre : (z * vecInner ψ (A.mulVec ψ)).re =
                r * (Complex.exp ((θ : ℂ) * Complex.I) * vecInner ψ (A.mulVec ψ)).re := by
              rw [hz_eq, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            rw [Complex.mul_re] at hzre
            linarith
          -- `Re ⟨ψ, A ψ⟩ ≥ δ ‖ψ‖²`
          have hReA : δ * vecNormSq ψ ≤ (vecInner ψ (A.mulVec ψ)).re := by
            have hA_re_psd : ((1 / 2 : ℂ) • (A + Aᴴ) - (δ : ℂ) • (1 : Matrix (Fin dA) (Fin dA) ℂ)).PosSemidef := by
              have heq : (1 / 2 : ℂ) • (A + Aᴴ) - (δ : ℂ) • (1 : Matrix (Fin dA) (Fin dA) ℂ) =
                  (1 / 2 : ℂ) • (H + Hᴴ) - (unitaryQ1 N₀ : ℂ) • (1 : Matrix (Fin dA) (Fin dA) ℂ) := by
                rw [hA_eq, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
                ext i j; simp [δ, Complex.star_def, Complex.conj_ofReal]; ring
              rw [heq]; exact hReH_ge
            have hqf := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA_re_psd).2 ψ
            rw [Complex.le_def] at hqf
            have hnn : 0 ≤ (vecInner ψ (((1 / 2 : ℂ) • (A + Aᴴ) - (δ : ℂ) • 1).mulVec ψ)).re := hqf.1
            rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
              Matrix.add_mulVec, vecInner_sub_right, vecInner_smul_right, vecInner_smul_right,
              vecInner_add_right, vecInner_self] at hnn
            have hconj : vecInner ψ (Aᴴ.mulVec ψ) = star (vecInner ψ (A.mulVec ψ)) := by
              rw [← vecInner_conj_symm, vecInner_mulVec_left, Matrix.conjTranspose_conjTranspose]
            simp only [hconj, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, Complex.add_re, Complex.star_def, Complex.conj_re,
              show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num, show ((1 / 2 : ℂ)).im = 0 by norm_num] at hnn
            linarith
          -- `|⟨ψ, A ψ⟩| ≤ √δ ‖ψ‖²`
          have hnormA : ‖vecInner ψ (A.mulVec ψ)‖ ≤ Real.sqrt δ * vecNormSq ψ := by
            have hcs := vecInner_cauchy_schwarz ψ (A.mulVec ψ)
            have hle := vecNormSq_mulVec_le_opNorm A ψ
            have hsq : ‖vecInner ψ (A.mulVec ψ)‖ ^ 2 ≤ (Real.sqrt δ * vecNormSq ψ) ^ 2 := by
              calc ‖vecInner ψ (A.mulVec ψ)‖ ^ 2 ≤ vecNormSq ψ * vecNormSq (A.mulVec ψ) := hcs
                _ ≤ vecNormSq ψ * (opNorm A ^ 2 * vecNormSq ψ) :=
                    mul_le_mul_of_nonneg_left hle (vecNormSq_nonneg ψ)
                _ ≤ vecNormSq ψ * (Real.sqrt δ ^ 2 * vecNormSq ψ) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                      (pow_le_pow_left₀ (opNorm_nonneg A) hA_op 2) (vecNormSq_nonneg ψ)) (vecNormSq_nonneg ψ)
                _ = (Real.sqrt δ * vecNormSq ψ) ^ 2 := by ring
            exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (vecNormSq_nonneg ψ))
          -- `Re(e^{iθ} ⟨ψ, A ψ⟩) ≥ (δ/2) ‖ψ‖²`
          have hRe_rot : (δ / 2) * vecNormSq ψ ≤ (Complex.exp ((θ : ℂ) * Complex.I) * vecInner ψ (A.mulVec ψ)).re := by
            have hsplit : Complex.exp ((θ : ℂ) * Complex.I) * vecInner ψ (A.mulVec ψ) =
                vecInner ψ (A.mulVec ψ) + (Complex.exp ((θ : ℂ) * Complex.I) - 1) * vecInner ψ (A.mulVec ψ) := by ring
            rw [hsplit, Complex.add_re]
            have hdiff_le : |((Complex.exp ((θ : ℂ) * Complex.I) - 1) * vecInner ψ (A.mulVec ψ)).re| ≤ (δ / 2) * vecNormSq ψ := by
              calc |((Complex.exp ((θ : ℂ) * Complex.I) - 1) * vecInner ψ (A.mulVec ψ)).re|
                  ≤ ‖(Complex.exp ((θ : ℂ) * Complex.I) - 1) * vecInner ψ (A.mulVec ψ)‖ := Complex.abs_re_le_norm _
                _ = ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ * ‖vecInner ψ (A.mulVec ψ)‖ := norm_mul _ _
                _ ≤ (Real.sqrt δ / 2) * (Real.sqrt δ * vecNormSq ψ) :=
                    mul_le_mul hθ_arc hnormA (norm_nonneg _) (by positivity)
                _ = (Real.sqrt δ ^ 2 / 2) * vecNormSq ψ := by ring
                _ = (δ / 2) * vecNormSq ψ := by rw [Real.sq_sqrt hδ_pos.le]
            have h1 := neg_abs_le ((Complex.exp ((θ : ℂ) * Complex.I) - 1) * vecInner ψ (A.mulVec ψ)).re
            linarith
          have hAψ : vecNormSq (A.mulVec ψ) ≤ δ * vecNormSq ψ := by
            calc vecNormSq (A.mulVec ψ) ≤ opNorm A ^ 2 * vecNormSq ψ := vecNormSq_mulVec_le_opNorm A ψ
              _ ≤ Real.sqrt δ ^ 2 * vecNormSq ψ :=
                  mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (opNorm_nonneg A) hA_op 2) (vecNormSq_nonneg ψ)
              _ = δ * vecNormSq ψ := by rw [Real.sq_sqrt hδ_pos.le]
          rw [hexp]
          have hr2 : r ^ 2 * δ ≤ r * δ / 2 := by
            have := mul_le_mul_of_nonneg_right hr_lt_half.le (mul_nonneg hr_pos.le hδ_pos.le); linarith
          nlinarith [vecNormSq_nonneg ψ, hr2]
        have hgz_le : ‖g z‖ ≤ (Real.sqrt (1 - r * δ / 2)) ^ (n : ℕ) := by
          calc ‖g z‖ ≤ opNorm (1 - z • A) ^ (n : ℕ) := by rw [← hK_eq]; exact hg_op_le z
            _ ≤ (Real.sqrt (1 - r * δ / 2)) ^ (n : ℕ) := pow_le_pow_left₀ (opNorm_nonneg _) hop_le _
        have hlog := Real.log_le_log hgz_pos hgz_le
        rw [Real.log_pow, Real.log_sqrt h1_sub_pos.le] at hlog
        have hlog_sub : Real.log (1 - r * δ / 2) ≤ -(r * δ / 2) := by
          have := Real.log_le_sub_one_of_pos h1_sub_pos; linarith
        nlinarith
      -- Wait: replace `harc` cleanly with an explicit `g (circleMap 0 r θ) ≠ 0` hypothesis and apply `integral_mono_ae`!
      -- Actually, even better: `g (circleMap 0 r θ) ≠ 0` holds away from the finite zero set of `g` on the circle,
      -- OR we just bound `Real.log ‖g z‖` directly via `Real.circleAverage`!
      -- Wait: `harc` above has `exfalso; exact hgz hgz` in the `g z = 0` branch — let's NOT use `exfalso`!
      -- Instead, let's prove `harc_ne : ∀ θ, g (circleMap 0 r θ) ≠ 0 → ‖e^{iθ} - 1‖ ≤ √δ / 2 → ...`
      -- and show `{θ ∈ [0, 2π] | g (circleMap 0 r θ) = 0}` is finite (hence measure 0)!
      have hG_lb : δ ^ 2 / (64 * Real.pi ^ 2) ≤ G := by
        -- Let `a = √δ / 2`, `b = 2π - √δ / 2`, so `0 < a < b < 2π`.
        let a : ℝ := Real.sqrt δ / 2
        let b : ℝ := 2 * Real.pi - Real.sqrt δ / 2
        have ha_pos : 0 < a := by positivity
        have hab : a < b := by dsimp [a, b]; linarith
        have hb_lt : b < 2 * Real.pi := by dsimp [b]; linarith [Real.sqrt_pos.mpr hδ_pos]
        have hj := log_norm_zero_le_circleAverage g hg_an (by rw [hg0]; exact one_ne_zero) r hr_pos
        rw [hg0, norm_one, Real.log_one] at hj
        -- Unpack `Real.circleAverage`: `0 ≤ (2π)⁻¹ * ∫ θ in 0..(2π), Real.log ‖g (circleMap 0 r θ)‖`
        have hint_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖g (circleMap 0 r θ)‖ := by
          rw [Real.circleAverage_def, smul_eq_mul] at hj
          exact nonneg_of_mul_nonneg_right hj (by positivity)
        -- `Real.log ‖g (circleMap 0 r θ)‖` is interval integrable on `[0, 2π]`
        have hint : IntervalIntegrable (fun θ => Real.log ‖g (circleMap 0 r θ)‖) MeasureTheory.volume 0 (2 * Real.pi) :=
          (hg_an.mono (Set.subset_univ _)).meromorphicOn.circleIntegrable_log_norm
        -- Split integral into `[0, a]`, `[a, b]`, `[b, 2π]`
        have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
          (hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨ha_pos.le, by linarith⟩))))
          (hint.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨ha_pos.le, by linarith⟩))))
        have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
          (hint.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨ha_pos.le, by linarith⟩))
            (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hb_lt.le⟩))))
          (hint.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hb_lt.le⟩))))
        have htotal : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log ‖g (circleMap 0 r θ)‖ =
            (∫ θ in (0 : ℝ)..a, Real.log ‖g (circleMap 0 r θ)‖) +
            (∫ θ in a..b, Real.log ‖g (circleMap 0 r θ)‖) +
            (∫ θ in b..(2 * Real.pi), Real.log ‖g (circleMap 0 r θ)‖) := by linarith
        -- Bound each of the 3 pieces using `integral_mono_ae` (zero set of `g ∘ circleMap 0 r` on `[0, 2π]` is finite!)
        have hzero_fin : ({θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | g (circleMap 0 r θ) = 0}).Finite := by
          -- `g` is a non-zero polynomial of degree `≤ n`, so `{z | g z = 0}` is finite!
          -- Better: `g` is analytic on `closedBall 0 |r|` and `g 0 ≠ 0`, so `divisor g (closedBall 0 |r|)` has finite support,
          -- and every zero of `g` on `sphere 0 |r|` is in its support!
          have hg_ball : AnalyticOnNhd ℂ g (Metric.closedBall 0 |r|) := hg_an.mono (Set.subset_univ _)
          have hsupp_fin := (MeromorphicOn.divisor g (Metric.closedBall 0 |r|)).finiteSupport (isCompact_closedBall 0 |r|)
          have hzeros_sub : {z ∈ Metric.sphere (0 : ℂ) |r| | g z = 0} ⊆
              (MeromorphicOn.divisor g (Metric.closedBall 0 |r|)).support := by
            intro z ⟨hz_sph, hgz0⟩
            have hz_ball : z ∈ Metric.closedBall 0 |r| := Metric.sphere_subset_closedBall hz_sph
            rw [Function.mem_support, MeromorphicOn.AnalyticOnNhd.divisor_apply hg_ball hz_ball]
            have hne_top : analyticOrderAt g z ≠ ⊤ := by
              -- `g` is connected on `univ` and `g 0 ≠ 0`, so `g` is not locally zero at `z`
              intro htop
              have hident : Set.EqOn g 0 Set.univ :=
                AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hg_an isPreconnected_univ (Set.mem_univ z)
                  (analyticOrderAt_eq_top.mp htop)
              have : g 0 = 0 := hident (Set.mem_univ 0)
              rw [hg0] at this; exact one_ne_zero this
            have hpos : 0 < analyticOrderAt g z := by
              by_contra h0; push Not at h0
              have : analyticOrderAt g z = 0 := le_antisymm h0 (OrderBot.bot_le _)
              exact ((hg_ball z hz_ball).analyticOrderAt_eq_zero.mp this) hgz0
            intro h0
            have hord0 : analyticOrderAt g z = 0 := by
              cases ho : analyticOrderAt g z with
              | top => exact absurd ho hne_top
              | coe k =>
                rw [ho] at h0
                have hk0 : k = 0 := by simpa using h0
                simp [hk0]
            exact ne_of_gt hpos hord0
          have hsph_fin : ({z ∈ Metric.sphere (0 : ℂ) |r| | g z = 0}).Finite := hsupp_fin.subset hzeros_sub
          -- Map `θ ↦ circleMap 0 r θ` is at most 2-to-1 on `[0, 2π]` (injective on `[0, 2π)`!)
          have hinj : Set.InjOn (circleMap (0 : ℂ) r) (Set.Ico (0 : ℝ) (2 * Real.pi)) := by
            intro θ₁ h₁ θ₂ h₂ heq
            have h1 : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) := by
              simp only [circleMap, zero_add] at heq
              exact mul_left_cancel₀ (by exact_mod_cast hr_pos.ne') heq
            rw [Complex.exp_eq_exp_iff_exists_int] at h1
            obtain ⟨k, hk⟩ := h1
            have hk_r : θ₁ = θ₂ + k * (2 * Real.pi) := by
              have := congrArg (fun w : ℂ => (w / Complex.I).re) hk
              simp [mul_div_cancel_right₀ _ Complex.I_ne_zero, mul_assoc] at this
              linarith
            have hk0 : k = 0 := by
              by_contra hkne
              rcases lt_or_gt_of_ne hkne with hlt | hgt
              · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
                nlinarith [h₁.1, h₂.2, Real.pi_pos]
              · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
                nlinarith [h₁.2, h₂.1, Real.pi_pos]
            rw [hk0] at hk_r; simp at hk_r; exact hk_r
          have hsub_union : {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | g (circleMap 0 r θ) = 0} ⊆
              ({θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | g (circleMap 0 r θ) = 0}) ∪ {2 * Real.pi} := by
            intro θ ⟨⟨h0, h2⟩, hgz⟩
            rcases lt_or_eq_of_le h2 with hlt | rfl
            · exact Or.inl ⟨⟨h0, hlt⟩, hgz⟩
            · exact Or.inr rfl
          refine (Set.Finite.union ?_ (Set.finite_singleton _)).subset hsub_union
          refine Set.Finite.of_finite_image (s := {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | g (circleMap 0 r θ) = 0})
            (f := circleMap 0 r) ?_ (hinj.mono fun _ h => h.1)
          refine hsph_fin.subset ?_
          rintro z ⟨θ, ⟨_, hgz⟩, rfl⟩
          exact ⟨by simp [circleMap, Metric.mem_sphere, abs_of_pos hr_pos], hgz⟩
        have hae_ne : ∀ᵐ θ ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))), g (circleMap 0 r θ) ≠ 0 := by
          rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc, MeasureTheory.ae_iff]
          have hsub : {θ | ¬ (θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) → g (circleMap 0 r θ) ≠ 0)} ⊆
              {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | g (circleMap 0 r θ) = 0} := by
            intro θ hθ; push Not at hθ
            exact ⟨hθ.1, hθ.2⟩
          exact MeasureTheory.measure_mono_null hsub (hzero_fin.countable.measure_zero MeasureTheory.volume)
        have hpiece1 : ∫ θ in (0 : ℝ)..a, Real.log ‖g (circleMap 0 r θ)‖ ≤ a * (((n : ℕ) / 2 : ℝ) * (-(r * δ / 2))) := by
          set C1 : ℝ := ((n : ℕ) / 2 : ℝ) * (-(r * δ / 2))
          have hc1 : a * C1 = ∫ _ in (0 : ℝ)..a, C1 := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
          rw [hc1]
          refine intervalIntegral.integral_mono_ae_restrict ha_pos.le
            (hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨ha_pos.le, by linarith⟩))))
            intervalIntegrable_const ?_
          have hae1 : ∀ᵐ θ ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) a)), g (circleMap 0 r θ) ≠ 0 :=
            MeasureTheory.ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right (by linarith)) hae_ne
          filter_upwards [hae1, MeasureTheory.ae_restrict_mem measurableSet_Icc] with θ hne hmem
          have hθ_arc : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ Real.sqrt δ / 2 :=
            (norm_exp_I_mul_sub_one_le θ).trans (by rw [abs_of_nonneg hmem.1]; exact hmem.2)
          exact harc θ hne hθ_arc
        have hpiece2 : ∫ θ in a..b, Real.log ‖g (circleMap 0 r θ)‖ ≤ (b - a) * (((n : ℕ) / 2 : ℝ) * (G + r ^ 2 * δ)) := by
          set C2 : ℝ := ((n : ℕ) / 2 : ℝ) * (G + r ^ 2 * δ)
          have hc2 : (b - a) * C2 = ∫ _ in a..b, C2 := by rw [intervalIntegral.integral_const, smul_eq_mul]
          rw [hc2]
          exact intervalIntegral.integral_mono_on hab.le
            (hint.mono_set (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ⟨ha_pos.le, by linarith⟩))
              (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hb_lt.le⟩))))
            intervalIntegrable_const (fun θ _ => hglob θ)
        have hpiece3 : ∫ θ in b..(2 * Real.pi), Real.log ‖g (circleMap 0 r θ)‖ ≤
            (2 * Real.pi - b) * (((n : ℕ) / 2 : ℝ) * (-(r * δ / 2))) := by
          set C1 : ℝ := ((n : ℕ) / 2 : ℝ) * (-(r * δ / 2))
          have hc3 : (2 * Real.pi - b) * C1 = ∫ _ in b..(2 * Real.pi), C1 := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
          rw [hc3]
          refine intervalIntegral.integral_mono_ae_restrict hb_lt.le
            (hint.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, hb_lt.le⟩))))
            intervalIntegrable_const ?_
          have hae3 : ∀ᵐ θ ∂(MeasureTheory.volume.restrict (Set.Icc b (2 * Real.pi))), g (circleMap 0 r θ) ≠ 0 :=
            MeasureTheory.ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_left (by linarith)) hae_ne
          filter_upwards [hae3, MeasureTheory.ae_restrict_mem measurableSet_Icc] with θ hne hmem
          have hper : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp (((θ - 2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
            rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.ofReal_mul, Complex.ofReal_ofNat,
              Complex.exp_two_pi_mul_I, div_one]
          have hθ_arc : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ Real.sqrt δ / 2 := by
            rw [hper]
            refine (norm_exp_I_mul_sub_one_le (θ - 2 * Real.pi)).trans ?_
            rw [abs_of_nonpos (by linarith [hmem.2])]; dsimp [b] at hmem; linarith [hmem.1]
          exact harc θ hne hθ_arc
        -- Combine: `0 ≤ (2a) * (n/2) * (-r δ / 2) + (2π - 2a) * (n/2) * (G + r² δ)`
        have hcomb : 0 ≤ a * (((n : ℕ) / 2 : ℝ) * (-(r * δ / 2))) +
            (b - a) * (((n : ℕ) / 2 : ℝ) * (G + r ^ 2 * δ)) +
            (2 * Real.pi - b) * (((n : ℕ) / 2 : ℝ) * (-(r * δ / 2))) := by linarith
        have hba : b - a = 2 * Real.pi - Real.sqrt δ := by dsimp [a, b]; ring
        have h2pb : 2 * Real.pi - b = a := by dsimp [a, b]; ring
        rw [hba, h2pb] at hcomb
        have hdiv_n : 0 ≤ Real.sqrt δ * (-(r * δ / 2)) + (2 * Real.pi - Real.sqrt δ) * (G + r ^ 2 * δ) := by
          have h1 : a * (((n : ℕ) / 2 : ℝ) * (-(r * δ / 2))) +
              (2 * Real.pi - Real.sqrt δ) * (((n : ℕ) / 2 : ℝ) * (G + r ^ 2 * δ)) +
              a * (((n : ℕ) / 2 : ℝ) * (-(r * δ / 2))) =
              ((n : ℕ) / 2 : ℝ) * (Real.sqrt δ * (-(r * δ / 2)) + (2 * Real.pi - Real.sqrt δ) * (G + r ^ 2 * δ)) := by
            dsimp [a]; ring
          rw [h1] at hcomb
          exact nonneg_of_mul_nonneg_right hcomb (by positivity)
        have hdrop : (2 * Real.pi - Real.sqrt δ) * (G + r ^ 2 * δ) ≤ (2 * Real.pi) * (G + r ^ 2 * δ) := by
          have hpos_gr : 0 ≤ G + r ^ 2 * δ := by positivity
          nlinarith [Real.sqrt_nonneg δ]
        have h2pi_G : Real.sqrt δ * (r * δ / 2) ≤ (2 * Real.pi) * (G + r ^ 2 * δ) := by linarith
        have hdiv2pi : f * (r * δ / 2) ≤ G + r ^ 2 * δ := by
          dsimp [f]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]; linarith
        -- Substitute `r = f / 4`: `G ≥ f^2 * δ / 16 = δ^2 / (64 π^2)`
        have hfr : f * (r * δ / 2) - r ^ 2 * δ = δ ^ 2 / (64 * Real.pi ^ 2) := by
          dsimp [r, f]
          have hsd2 : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ_pos.le
          have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
          calc Real.sqrt δ / (2 * Real.pi) * (Real.sqrt δ / (2 * Real.pi) / 4 * δ / 2) -
                (Real.sqrt δ / (2 * Real.pi) / 4) ^ 2 * δ
              = Real.sqrt δ ^ 2 * δ / (64 * Real.pi ^ 2) := by field_simp [hpi_ne]; ring
            _ = δ ^ 2 / (64 * Real.pi ^ 2) := by rw [hsd2, ← sq]
        linarith
      -- Convert `G ≥ δ^2 / (64 π^2)` back to `q_A^n * exp(n * δ^2 / (64 π^2)) ≤ L`
      have hlog_ge : (n : ℝ) * (δ ^ 2 / (64 * Real.pi ^ 2)) ≤ Real.log (L / (unitaryQA N₀) ^ (n : ℕ)) := by
        dsimp [G] at hG_lb
        have := mul_le_mul_of_nonneg_left hG_lb hn_pos.le
        rw [← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul] at this; exact this
      have hexp_le : Real.exp ((n : ℕ) * (δ ^ 2 / (64 * Real.pi ^ 2))) ≤ L / (unitaryQA N₀) ^ (n : ℕ) := by
        rw [← Real.exp_log (div_pos hL_pos (pow_pos hqA_pos _))]
        exact Real.exp_le_exp.mpr hlog_ge
      rw [le_div_iff₀ (pow_pos hqA_pos _), mul_comm] at hexp_le
      exact hexp_le
    -- Convert `hL_lb` to `negLogEReal (adaptiveOverlapInf N₀ n) / n ≤ -ln q_A - δ^2 / (64 π^2)`
    have hposL : 0 < adaptiveOverlapInf N₀ n :=
      lt_of_lt_of_le (mul_pos (pow_pos hqA_pos _) (Real.exp_pos _)) hL_lb
    rw [negLogEReal, if_neg (not_le.mpr hposL),
      show ((n : ℕ) : EReal) = (((n : ℕ) : ℝ) : EReal) from rfl, ← EReal.coe_div, EReal.coe_le_coe_iff,
      div_le_iff₀ hn_pos]
    have hlog := Real.log_le_log (mul_pos (pow_pos hqA_pos _) (Real.exp_pos _)) hL_lb
    rw [Real.log_mul (pow_pos hqA_pos _).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at hlog
    linarith
  exact ⟨hleft, hmiddle, hright⟩

/-! ## Section 7: Unitary Reduction and Corollary 1 (GAD Phase Diagram) -/

/-- Unitary conjugation invariance of the trace norm: `‖W† M W‖₁ = ‖M‖₁` whenever `W† W = 1` and `W W† = 1`. -/
private lemma traceNorm_unitary_conj {d : ℕ} (M W : Matrix (Fin d) (Fin d) ℂ)
    (hW_iso : Wᴴ * W = 1) (hW_uni : W * Wᴴ = 1) :
    traceNorm (Wᴴ * M * W) = traceNorm M := by
  have hop1 : opNorm W ≤ 1 := by
    rw [opNorm_le_iff zero_le_one]; intro x; rw [one_pow, one_mul]
    have h : (vecNormSq (W.mulVec x) : ℂ) = (vecNormSq x : ℂ) := by
      rw [← vecInner_self, ← vecInner_self, vecInner_mulVec_left, Matrix.mulVec_mulVec, hW_iso, Matrix.one_mulVec]
    exact (by exact_mod_cast h : vecNormSq (W.mulVec x) = vecNormSq x).le
  have hop2 : opNorm Wᴴ ≤ 1 := by
    rw [opNorm_le_iff zero_le_one]; intro x; rw [one_pow, one_mul]
    have h : (vecNormSq (Wᴴ.mulVec x) : ℂ) = (vecNormSq x : ℂ) := by
      rw [← vecInner_self, ← vecInner_self, vecInner_mulVec_left, Matrix.mulVec_mulVec,
        Matrix.conjTranspose_conjTranspose, hW_uni, Matrix.one_mulVec]
    exact (by exact_mod_cast h : vecNormSq (Wᴴ.mulVec x) = vecNormSq x).le
  have hle1 : traceNorm (Wᴴ * M * W) ≤ traceNorm M := by
    calc traceNorm (Wᴴ * M * W)
        ≤ opNorm W * traceNorm (Wᴴ * M) := by
          rw [← traceNorm_conjTranspose (Wᴴ * M * W), Matrix.conjTranspose_mul,
            ← traceNorm_conjTranspose (Wᴴ * M)]
          exact (traceNorm_mul_le_opNorm_mul_traceNorm Wᴴ (Wᴴ * M)ᴴ).trans
            (mul_le_mul_of_nonneg_right (by rw [opNorm_conjTranspose]) (traceNorm_nonneg _))
      _ ≤ 1 * (1 * traceNorm M) :=
          mul_le_mul hop1 ((traceNorm_mul_le_opNorm_mul_traceNorm Wᴴ M).trans
            (mul_le_mul_of_nonneg_right hop2 (traceNorm_nonneg _))) (traceNorm_nonneg _) zero_le_one
      _ = traceNorm M := by ring
  have hle2 : traceNorm M ≤ traceNorm (Wᴴ * M * W) := by
    have hback : M = W * (Wᴴ * M * W) * Wᴴ := by
      calc M = 1 * M * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (W * Wᴴ) * M * (W * Wᴴ) := by rw [hW_uni]
        _ = W * (Wᴴ * M * W) * Wᴴ := by simp only [Matrix.mul_assoc]
    conv_lhs => rw [hback]
    calc traceNorm (W * (Wᴴ * M * W) * Wᴴ)
        ≤ opNorm Wᴴ * traceNorm (W * (Wᴴ * M * W)) := by
          rw [← traceNorm_conjTranspose (W * (Wᴴ * M * W) * Wᴴ), Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose, ← traceNorm_conjTranspose (W * (Wᴴ * M * W))]
          exact (traceNorm_mul_le_opNorm_mul_traceNorm W (W * (Wᴴ * M * W))ᴴ).trans
            (mul_le_mul_of_nonneg_right (by rw [← opNorm_conjTranspose W]) (traceNorm_nonneg _))
      _ ≤ 1 * (1 * traceNorm (Wᴴ * M * W)) :=
          mul_le_mul hop2 ((traceNorm_mul_le_opNorm_mul_traceNorm W _).trans
            (mul_le_mul_of_nonneg_right hop1 (traceNorm_nonneg _))) (traceNorm_nonneg _) zero_le_one
      _ = traceNorm (Wᴴ * M * W) := by ring
  exact le_antisymm hle1 hle2

/-- Pre-composition / post-composition of `N₀` with `U†`: `(U† · U) ∘ N₀` has Kraus operators `U† K_i`. -/
def composeUnitaryAdj {dA : ℕ} (N₀ : QuantumChannel dA dA)
    (U : Matrix (Fin dA) (Fin dA) ℂ) (hU : Uᴴ * U = 1) : QuantumChannel dA dA where
  numKraus := N₀.numKraus
  kraus := fun i => Uᴴ * N₀.kraus i
  tracePreserving := by
    have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
    calc ∑ i, (Uᴴ * N₀.kraus i)ᴴ * (Uᴴ * N₀.kraus i)
        = ∑ i, (N₀.kraus i)ᴴ * (U * Uᴴ) * N₀.kraus i := by
            refine Finset.sum_congr rfl fun i _ => by
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; simp [Matrix.mul_assoc]
      _ = ∑ i, (N₀.kraus i)ᴴ * N₀.kraus i := by simp [hUU]
      _ = 1 := N₀.tracePreserving

set_option maxHeartbeats 800000 in
/-- **Unitary Reduction (`thm:unitary`, final sentence)**:
    For any unitary `U` (`U† U = 1`), the parallel and adaptive error probabilities (and hence all
    Chernoff exponents) for `(N₀, U)` equal those for `(U† ∘ N₀, id_A)`. -/
theorem theorem3_unitary {dA : ℕ} (N₀ : QuantumChannel dA dA)
    (U : Matrix (Fin dA) (Fin dA) ℂ) (hU : Uᴴ * U = 1) :
    let N₀' := composeUnitaryAdj N₀ U hU
    let NU := unitaryChannel U hU
    (∀ n : ℕ, parallelError N₀ NU n = parallelError N₀' (idChannel dA) n) ∧
    (∀ n : ℕ, adaptiveError N₀ NU n = adaptiveError N₀' (idChannel dA) n) ∧
    lowerParExponent N₀ NU = lowerParExponent N₀' (idChannel dA) ∧
    upperParExponent N₀ NU = upperParExponent N₀' (idChannel dA) ∧
    lowerAdapExponent N₀ NU = lowerAdapExponent N₀' (idChannel dA) ∧
    upperAdapExponent N₀ NU = upperAdapExponent N₀' (idChannel dA) := by
  intro N₀' NU
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  let Uadj : QuantumChannel dA dA := unitaryChannel Uᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact hUU)
  have hpar_eq : ∀ n : ℕ, parallelError N₀ NU n = parallelError N₀' (idChannel dA) n := by
    intro n
    -- Unitary `1 ⊗ U^{⊗ n}` is invertible, so `helstromError ((id ⊗ N₀^{⊗ n}) ρ) ((id ⊗ NU^{⊗ n}) ρ) = helstromError ((id ⊗ N₀'^{⊗ n}) ρ) ((id ⊗ id^{⊗ n}) ρ)`!
    have hhel_eq : ∀ (dR : ℕ) (ρ : DensityMatrix (dR * dA ^ n)),
        helstromError (applyDensity (idTensorChannel dR (channelPower N₀ n)) ρ)
                      (applyDensity (idTensorChannel dR (channelPower NU n)) ρ) =
        helstromError (applyDensity (idTensorChannel dR (channelPower N₀' n)) ρ)
                      (applyDensity (idTensorChannel dR (channelPower (idChannel dA) n)) ρ) := by
      intro dR ρ
      let W : Matrix (Fin (dR * dA ^ n)) (Fin (dR * dA ^ n)) ℂ :=
        kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (kronPower U n)
      have hU_pow : ∀ k : ℕ, (kronPower U k)ᴴ * kronPower U k = 1 := fun k => by
        induction k with
        | zero =>
          change (1 : Matrix (Fin (dA ^ 0)) (Fin (dA ^ 0)) ℂ)ᴴ * 1 = 1
          rw [Matrix.conjTranspose_one, Matrix.one_mul]
        | succ k ih =>
          change (kronMat (kronPower U k) U)ᴴ * kronMat (kronPower U k) U = 1
          rw [kronMat_conjTranspose, kronMat_mul, ih, hU, kronMat_one]
      have hW_iso : Wᴴ * W = 1 := by
        dsimp [W]; rw [kronMat_conjTranspose, Matrix.conjTranspose_one, kronMat_mul, Matrix.one_mul, hU_pow n, kronMat_one]
      have hW_uni : W * Wᴴ = 1 := mul_eq_one_comm.mp hW_iso
      -- Show `(id ⊗ N₀'^{⊗ n}) ρ = Wᴴ * (id ⊗ N₀^{⊗ n}) ρ * W` and similarly for `id` vs `NU`
      have hconj_N0 : (applyDensity (idTensorChannel dR (channelPower N₀' n)) ρ).mat =
          Wᴴ * (applyDensity (idTensorChannel dR (channelPower N₀ n)) ρ).mat * W := by
        have hkr : ∀ k : ℕ, (channelPower N₀' k).numKraus = (channelPower N₀ k).numKraus ∧
            ∀ (i : Fin (channelPower N₀' k).numKraus) (j : Fin (channelPower N₀ k).numKraus),
              i.1 = j.1 → (channelPower N₀' k).kraus i = (kronPower U k)ᴴ * (channelPower N₀ k).kraus j := by
          intro k; induction k with
          | zero =>
            refine ⟨rfl, fun i j _ => ?_⟩
            change (1 : Matrix (Fin (dA ^ 0)) (Fin (dA ^ 0)) ℂ) = (1 : Matrix (Fin (dA ^ 0)) (Fin (dA ^ 0)) ℂ)ᴴ * 1
            rw [Matrix.conjTranspose_one, Matrix.one_mul]
            rfl
          | succ k ih =>
            refine ⟨by simp only [channelPower, tensorChannel, ih.1]; rfl, fun i j hij => ?_⟩
            let pi := finProdFinEquiv.symm i
            let pj := finProdFinEquiv.symm j
            have h1 : pi.1.1 = pj.1.1 ∧ pi.2.1 = pj.2.1 :=
              ⟨by change i.1 / N₀'.numKraus = j.1 / N₀.numKraus; rw [hij]; rfl,
               by change i.1 % N₀'.numKraus = j.1 % N₀.numKraus; rw [hij]; rfl⟩
            change kronMat ((channelPower N₀' k).kraus pi.1) (N₀'.kraus pi.2) =
              (kronMat (kronPower U k) U)ᴴ * kronMat ((channelPower N₀ k).kraus pj.1) (N₀.kraus pj.2)
            rw [kronMat_conjTranspose, kronMat_mul, ih.2 pi.1 pj.1 h1.1]
            congr 1; simp only [N₀', composeUnitaryAdj]; congr 1; exact congrArg N₀.kraus (Fin.ext h1.2)
        have hnum := (hkr n).1
        let e : Fin (channelPower N₀' n).numKraus ≃ Fin (channelPower N₀ n).numKraus := finCongr hnum
        change (∑ a : Fin (channelPower N₀' n).numKraus,
            kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) ((channelPower N₀' n).kraus a) * ρ.mat *
            (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) ((channelPower N₀' n).kraus a))ᴴ) =
          Wᴴ * (∑ a : Fin (channelPower N₀ n).numKraus,
            kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) ((channelPower N₀ n).kraus a) * ρ.mat *
            (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) ((channelPower N₀ n).kraus a))ᴴ) * W
        rw [Matrix.mul_sum, Matrix.sum_mul, ← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hkj := (hkr n).2 (e.symm j) j (by simp [e])
        rw [hkj]
        have hwk : kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) ((kronPower U n)ᴴ * (channelPower N₀ n).kraus j) =
            Wᴴ * kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) ((channelPower N₀ n).kraus j) := by
          dsimp [W]; rw [kronMat_conjTranspose, Matrix.conjTranspose_one, kronMat_mul, Matrix.one_mul]
        rw [hwk, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; simp [Matrix.mul_assoc]
      have hconj_id : (applyDensity (idTensorChannel dR (channelPower (idChannel dA) n)) ρ).mat =
          Wᴴ * (applyDensity (idTensorChannel dR (channelPower NU n)) ρ).mat * W := by
        have hid_all : ∀ k : ℕ, (channelPower (idChannel dA) k).numKraus = 1 ∧
            ∀ i : Fin (channelPower (idChannel dA) k).numKraus, (channelPower (idChannel dA) k).kraus i = 1 := fun k => by
          induction k with
          | zero => exact ⟨rfl, fun _ => rfl⟩
          | succ k ih =>
            refine ⟨by simp only [channelPower, tensorChannel, ih.1]; rfl, fun i => ?_⟩
            change kronMat ((channelPower (idChannel dA) k).kraus _) 1 = 1
            rw [ih.2 _, kronMat_one]; rfl
        have hNU_all : ∀ k : ℕ, (channelPower NU k).numKraus = 1 ∧
            ∀ i : Fin (channelPower NU k).numKraus, (channelPower NU k).kraus i = kronPower U k := fun k => by
          induction k with
          | zero => exact ⟨rfl, fun _ => rfl⟩
          | succ k ih =>
            refine ⟨by simp only [channelPower, tensorChannel, ih.1]; rfl, fun i => ?_⟩
            change kronMat ((channelPower NU k).kraus _) U = kronMat (kronPower U k) U
            rw [ih.2 _]
        have hnum1 := (hid_all n).1
        have hnum2 := (hNU_all n).1
        have hk1 := (hid_all n).2
        have hk2 := (hNU_all n).2
        change (∑ i : Fin (channelPower (idChannel dA) n).numKraus,
            kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) ((channelPower (idChannel dA) n).kraus i) * ρ.mat *
            (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) ((channelPower (idChannel dA) n).kraus i))ᴴ) =
          Wᴴ * (∑ i : Fin (channelPower NU n).numKraus,
            kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) ((channelPower NU n).kraus i) * ρ.mat *
            (kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) ((channelPower NU n).kraus i))ᴴ) * W
        rw [Finset.sum_eq_single ⟨0, by omega⟩, Finset.sum_eq_single ⟨0, by omega⟩]
        · rw [hk1, hk2, kronMat_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
          change ρ.mat = Wᴴ * (W * ρ.mat * Wᴴ) * W
          calc ρ.mat = (Wᴴ * W) * ρ.mat * (Wᴴ * W) := by rw [hW_iso, Matrix.one_mul, Matrix.mul_one]
            _ = Wᴴ * (W * ρ.mat * Wᴴ) * W := by simp only [Matrix.mul_assoc]
        · intro i _ hi; exfalso; apply hi; exact Fin.ext (Nat.lt_one_iff.mp (by omega))
        · intro h0; exact absurd (Finset.mem_univ _) h0
        · intro i _ hi; exfalso; apply hi; exact Fin.ext (Nat.lt_one_iff.mp (by omega))
        · intro h0; exact absurd (Finset.mem_univ _) h0
      unfold helstromError; simp_rw [traceDistance_eq_half_traceNorm]
      have hdiff : (applyDensity (idTensorChannel dR (channelPower N₀' n)) ρ).mat -
          (applyDensity (idTensorChannel dR (channelPower (idChannel dA) n)) ρ).mat =
          Wᴴ * ((applyDensity (idTensorChannel dR (channelPower N₀ n)) ρ).mat -
            (applyDensity (idTensorChannel dR (channelPower NU n)) ρ).mat) * W := by
        rw [hconj_N0, hconj_id, Matrix.mul_sub, Matrix.sub_mul]
      rw [hdiff, traceNorm_unitary_conj _ W hW_iso hW_uni]
    unfold parallelError
    congr 1; ext r
    constructor
    · rintro ⟨S, rfl⟩; exact ⟨S, hhel_eq S.dR S.input⟩
    · rintro ⟨S, rfl⟩; exact ⟨S, (hhel_eq S.dR S.input).symm⟩
  have hadap_eq : ∀ n : ℕ, adaptiveError N₀ NU n = adaptiveError N₀' (idChannel dA) n := by
    intro n
    -- Every adaptive strategy `S` for `(N₀, NU)` corresponds bijectively to `S'` for `(N₀', id)` by absorbing `I ⊗ U†` into the next prep / final unitary!
    have hmap : ∀ (C₀ C₁ : QuantumChannel dA dA) (V : Matrix (Fin dA) (Fin dA) ℂ) (hV : Vᴴ * V = 1)
        (k dOut : ℕ) (S : AdaptiveStrategy dA dA k dOut),
        ∃ (dOut' : ℕ) (S' : AdaptiveStrategy dA dA k dOut'),
          helstromError (S'.output (composeUnitaryAdj C₀ V hV)) (S'.output (composeUnitaryAdj C₁ V hV)) =
          helstromError (S.output C₀) (S.output C₁) := by
      intro C₀ C₁ V hV k dOut S
      -- Actually by induction on `S`, we can keep the EXACT same `dOut` and conjugate the output by `I ⊗ V†` (which preserves `helstromError`)!
      have hVV : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
      let hstep : ∀ {m dO : ℕ} (T : AdaptiveStrategy dA dA m dO),
          ∃ (T' : AdaptiveStrategy dA dA m dO) (W : Matrix (Fin dO) (Fin dO) ℂ),
            Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
            ∀ (Φ : QuantumChannel dA dA),
              (T'.output (composeUnitaryAdj Φ V hV)).mat = Wᴴ * (T.output Φ).mat * W := by
        intro m dO T
        induction T with
        | base dR hdR init =>
          exact ⟨AdaptiveStrategy.base dR hdR init, 1,
            by rw [Matrix.conjTranspose_one, Matrix.one_mul],
            by rw [Matrix.conjTranspose_one, Matrix.one_mul],
            fun Φ => by simp [AdaptiveStrategy.output, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]⟩
        | step prev dR hdR prep ih =>
          obtain ⟨prev', Wprev, hWprev_iso, hWprev_uni, hprev_eq⟩ := ih
          -- New prep: `prep' = prep ∘ (Wprev · Wprevᴴ)`
          let Wch : QuantumChannel _ _ := unitaryChannel Wprev hWprev_iso
          let prep' : QuantumChannel _ (dR * dA) :=
            { numKraus := prep.numKraus
              kraus := fun i => prep.kraus i * Wprev
              tracePreserving := by
                calc ∑ i, (prep.kraus i * Wprev)ᴴ * (prep.kraus i * Wprev)
                    = Wprevᴴ * (∑ i, (prep.kraus i)ᴴ * prep.kraus i) * Wprev := by
                        rw [Matrix.mul_sum, Matrix.sum_mul]
                        refine Finset.sum_congr rfl fun i _ => by rw [Matrix.conjTranspose_mul]; simp [Matrix.mul_assoc]
                  _ = Wprevᴴ * Wprev := by rw [prep.tracePreserving, Matrix.mul_one]
                  _ = 1 := hWprev_iso }
          let Wnext : Matrix (Fin (dR * dA)) (Fin (dR * dA)) ℂ := kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) V
          have hWnext_iso : Wnextᴴ * Wnext = 1 := by
            dsimp [Wnext]; rw [kronMat_conjTranspose, Matrix.conjTranspose_one, kronMat_mul, Matrix.one_mul, hV, kronMat_one]
          have hWnext_uni : Wnext * Wnextᴴ = 1 := mul_eq_one_comm.mp hWnext_iso
          refine ⟨AdaptiveStrategy.step prev' dR hdR prep', Wnext, hWnext_iso, hWnext_uni, fun Φ => ?_⟩
          have hprep_eq : (applyDensity prep' (prev'.output (composeUnitaryAdj Φ V hV))).mat =
              (applyDensity prep (prev.output Φ)).mat := by
            simp only [applyDensity, QuantumChannel.applyMat, prep', hprev_eq Φ]
            refine Finset.sum_congr rfl fun i _ => by
              rw [Matrix.conjTranspose_mul]
              calc prep.kraus i * Wprev * (Wprevᴴ * (prev.output Φ).mat * Wprev) * (Wprevᴴ * (prep.kraus i)ᴴ)
                  = prep.kraus i * ((Wprev * Wprevᴴ) * (prev.output Φ).mat * (Wprev * Wprevᴴ)) * (prep.kraus i)ᴴ := by
                      simp [Matrix.mul_assoc]
                _ = prep.kraus i * (prev.output Φ).mat * (prep.kraus i)ᴴ := by rw [hWprev_uni, Matrix.one_mul, Matrix.mul_one]
          have hprep_dm : applyDensity prep' (prev'.output (composeUnitaryAdj Φ V hV)) =
              applyDensity prep (prev.output Φ) := by
            cases h1 : applyDensity prep' (prev'.output (composeUnitaryAdj Φ V hV))
            cases h2 : applyDensity prep (prev.output Φ)
            congr 1
            exact (congrArg DensityMatrix.mat h1).symm.trans (hprep_eq.trans (congrArg DensityMatrix.mat h2))
          simp only [AdaptiveStrategy.output]
          rw [hprep_dm]
          simp only [applyDensity, QuantumChannel.applyMat, idTensorChannel, composeUnitaryAdj,
            Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hw : kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (Vᴴ * Φ.kraus i) =
              Wnextᴴ * kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) (Φ.kraus i) := by
            dsimp [Wnext]; rw [kronMat_conjTranspose, Matrix.conjTranspose_one, kronMat_mul, Matrix.one_mul]
          rw [hw, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]; simp [Matrix.mul_assoc]
      obtain ⟨S', W, hW_iso, hW_uni, hS'⟩ := hstep S
      refine ⟨dOut, S', ?_⟩
      unfold helstromError; simp_rw [traceDistance_eq_half_traceNorm]
      have hdiff : (S'.output (composeUnitaryAdj C₀ V hV)).mat - (S'.output (composeUnitaryAdj C₁ V hV)).mat =
          Wᴴ * ((S.output C₀).mat - (S.output C₁).mat) * W := by
        rw [hS' C₀, hS' C₁, mul_sub, sub_mul]
      rw [hdiff, traceNorm_unitary_conj _ W hW_iso hW_uni]
    have hUadj : Uᴴᴴ * Uᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hUU
    have hcomp_NU : composeUnitaryAdj NU U hU = idChannel dA := by
      unfold composeUnitaryAdj NU unitaryChannel idChannel
      congr 1; funext _; exact hU
    have hcomp_N0' : composeUnitaryAdj N₀' Uᴴ hUadj = N₀ := by
      cases N₀ with
      | mk nk kr tp =>
        dsimp only [N₀', composeUnitaryAdj]
        simp only [Matrix.conjTranspose_conjTranspose]
        congr 1; funext i; rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
    have hcomp_id : composeUnitaryAdj (idChannel dA) Uᴴ hUadj = NU := by
      unfold composeUnitaryAdj idChannel NU unitaryChannel
      congr 1; funext _; simp [Matrix.conjTranspose_conjTranspose]
    apply le_antisymm
    · -- `adaptiveError N₀ NU n ≤ adaptiveError N₀' id n`
      have hbdd : BddBelow {r : ℝ | ∃ (dO : ℕ) (S : AdaptiveStrategy dA dA n dO), r = helstromError (S.output N₀) (S.output NU)} := by
        refine ⟨0, ?_⟩; rintro _ ⟨_, _, rfl⟩; exact helstromError_nonneg _ _
      by_cases hne : {r : ℝ | ∃ (dO : ℕ) (S : AdaptiveStrategy dA dA n dO), r = helstromError (S.output N₀') (S.output (idChannel dA))}.Nonempty
      · apply le_csInf hne
        rintro _ ⟨dO, S, rfl⟩
        obtain ⟨dO', S', hS'⟩ := hmap N₀' (idChannel dA) Uᴴ hUadj n dO S
        rw [hcomp_N0', hcomp_id] at hS'
        rw [← hS']; exact csInf_le hbdd ⟨dO', S', rfl⟩
      · have hne2 : ¬ {r : ℝ | ∃ (dO : ℕ) (S : AdaptiveStrategy dA dA n dO), r = helstromError (S.output N₀) (S.output NU)}.Nonempty := by
          rintro ⟨_, dO, S, rfl⟩; exact hne ⟨_, dO, S, rfl⟩
        rw [adaptiveError, adaptiveError, Set.not_nonempty_iff_eq_empty.mp hne,
          Set.not_nonempty_iff_eq_empty.mp hne2]
    · -- `adaptiveError N₀' id n ≤ adaptiveError N₀ NU n`
      have hbdd : BddBelow {r : ℝ | ∃ (dO : ℕ) (S : AdaptiveStrategy dA dA n dO), r = helstromError (S.output N₀') (S.output (idChannel dA))} := by
        refine ⟨0, ?_⟩; rintro _ ⟨_, _, rfl⟩; exact helstromError_nonneg _ _
      by_cases hne : {r : ℝ | ∃ (dO : ℕ) (S : AdaptiveStrategy dA dA n dO), r = helstromError (S.output N₀) (S.output NU)}.Nonempty
      · apply le_csInf hne
        rintro _ ⟨dO, S, rfl⟩
        obtain ⟨dO', S', hS'⟩ := hmap N₀ NU U hU n dO S
        rw [hcomp_NU] at hS'
        rw [← hS']; exact csInf_le hbdd ⟨dO', S', rfl⟩
      · have hne2 : ¬ {r : ℝ | ∃ (dO : ℕ) (S : AdaptiveStrategy dA dA n dO), r = helstromError (S.output N₀') (S.output (idChannel dA))}.Nonempty := by
          rintro ⟨_, dO, S, rfl⟩; exact hne ⟨_, dO, S, rfl⟩
        rw [adaptiveError, adaptiveError, Set.not_nonempty_iff_eq_empty.mp hne,
          Set.not_nonempty_iff_eq_empty.mp hne2]
  refine ⟨hpar_eq, hadap_eq, ?_, ?_, ?_, ?_⟩
  · simp only [lowerParExponent, hpar_eq]
  · simp only [upperParExponent, hpar_eq]
  · simp only [lowerAdapExponent, hadap_eq]
  · simp only [upperAdapExponent, hadap_eq]

/-- Generalized amplitude damping (GAD) channel `G_{γ, t}` on a qubit (`d = 2`) for `γ ∈ [0, 1]`, `t ∈ [0, 1]`. -/
noncomputable def gadChannel (γ t : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    QuantumChannel 2 2 where
  numKraus := 4
  kraus := fun i =>
    let b := Real.sqrt (1 - γ)
    let sg := Real.sqrt γ
    let st := Real.sqrt t
    let s1t := Real.sqrt (1 - t)
    match i with
    | ⟨0, _⟩ => Matrix.of fun r c => if r = 0 ∧ c = 0 then (st : ℂ) else if r = 1 ∧ c = 1 then ((st * b : ℝ) : ℂ) else 0
    | ⟨1, _⟩ => Matrix.of fun r c => if r = 0 ∧ c = 1 then ((st * sg : ℝ) : ℂ) else 0
    | ⟨2, _⟩ => Matrix.of fun r c => if r = 0 ∧ c = 0 then ((s1t * b : ℝ) : ℂ) else if r = 1 ∧ c = 1 then (s1t : ℂ) else 0
    | ⟨3, _⟩ => Matrix.of fun r c => if r = 1 ∧ c = 0 then ((s1t * sg : ℝ) : ℂ) else 0
  tracePreserving := by
    have hb2 : Real.sqrt (1 - γ) * Real.sqrt (1 - γ) = 1 - γ := Real.mul_self_sqrt (by linarith)
    have hg2 : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt hγ0
    have ht2 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0
    have h1t2 : Real.sqrt (1 - t) * Real.sqrt (1 - t) = 1 - t := Real.mul_self_sqrt (by linarith)
    ext i j
    fin_cases i <;> fin_cases j <;> (
      simp [Matrix.sum_apply, Fin.sum_univ_four, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      try (apply Complex.ext <;> simp <;> nlinarith [hb2, hg2, ht2, h1t2]))

set_option maxHeartbeats 800000 in
/-- **Corollary 1 (`cor:gad`, Eqs. 33–34)**:
    Exact equality phase diagram for `G_{γ, t}` versus `id_2` with `γ ∈ (0, 1)`, `b = √(1 - γ)`, `t ∈ (0, 1)`. -/
theorem corollary1_gad (γ t : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    let G := gadChannel γ t hγ0.le hγ1.le ht0.le ht1.le
    let b := Real.sqrt (1 - γ)
    let qA := (1 + b) ^ 2 * t * (1 - t)
    let q1 := if 1 / (1 + b) < t then t * b ^ 2 + (1 - t)
              else if t < b / (1 + b) then t + (1 - t) * b ^ 2
              else qA
    unitaryQA G = qA ∧
    unitaryQ1 G = q1 ∧
    (lowerAdapExponent G (idChannel 2) = lowerParExponent G (idChannel 2) ↔
      b / (1 + b) ≤ t ∧ t ≤ 1 / (1 + b)) ∧
    ((b / (1 + b) ≤ t ∧ t ≤ 1 / (1 + b)) →
      lowerParExponent G (idChannel 2) = negLogEReal qA ∧
      lowerAdapExponent G (idChannel 2) = negLogEReal qA) ∧
    ((t < b / (1 + b) ∨ 1 / (1 + b) < t) →
      negLogEReal q1 = lowerParExponent G (idChannel 2) ∧
      lowerParExponent G (idChannel 2) < lowerAdapExponent G (idChannel 2) ∧
      lowerAdapExponent G (idChannel 2) ≤
        (((-Real.log qA - (q1 - qA) ^ 2 / (64 * Real.pi ^ 2) : ℝ) : EReal)) ∧
      (((-Real.log qA - (q1 - qA) ^ 2 / (64 * Real.pi ^ 2) : ℝ) : EReal)) < negLogEReal qA) := by
  intro G b qA q1
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hb_lt1 : b < 1 := by rw [Real.sqrt_lt' one_pos]; linarith
  have h1b_pos : 0 < 1 + b := by linarith
  have h1mb_pos : 0 < 1 - b := by linarith
  have hb2 : b ^ 2 = 1 - γ := Real.sq_sqrt (by linarith)
  have ht2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
  have h1t2 : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  -- Objective `vecNormSq (unitaryKrausTrace G Y)` for any trace-1 matrix `Y`
  let k0 : Fin G.numKraus := ⟨0, by dsimp [G, gadChannel]; omega⟩
  let k1 : Fin G.numKraus := ⟨1, by dsimp [G, gadChannel]; omega⟩
  let k2 : Fin G.numKraus := ⟨2, by dsimp [G, gadChannel]; omega⟩
  let k3 : Fin G.numKraus := ⟨3, by dsimp [G, gadChannel]; omega⟩
  have hobj_ge : ∀ (Y : Matrix (Fin 2) (Fin 2) ℂ), Y.trace = 1 →
      t * (1 - (1 - b) * (Y 1 1).re) ^ 2 + (1 - t) * (b + (1 - b) * (Y 1 1).re) ^ 2 ≤
      vecNormSq (unitaryKrausTrace G Y) := fun Y hY => by
    have hY00 : (Y 0 0).re = 1 - (Y 1 1).re := by
      have h := congrArg Complex.re hY
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at h; linarith
    have h0 : ‖unitaryKrausTrace G Y k0‖ ^ 2 ≥ t * (1 - (1 - b) * (Y 1 1).re) ^ 2 := by
      have htr : (unitaryKrausTrace G Y k0).re = Real.sqrt t * (1 - (1 - b) * (Y 1 1).re) := by
        simp only [unitaryKrausTrace, G, gadChannel, k0, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Matrix.of_apply, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
          Nat.reduceEqDiff, and_true, and_false, false_and, true_and, mul_zero, add_zero, zero_add,
          Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hY00]
        dsimp [b]; ring
      have hle : |(unitaryKrausTrace G Y k0).re| ≤ ‖unitaryKrausTrace G Y k0‖ := Complex.abs_re_le_norm _
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
      rw [sq_abs, htr, mul_pow, ht2] at hsq; exact hsq
    have h2 : ‖unitaryKrausTrace G Y k2‖ ^ 2 ≥ (1 - t) * (b + (1 - b) * (Y 1 1).re) ^ 2 := by
      have htr : (unitaryKrausTrace G Y k2).re = Real.sqrt (1 - t) * (b + (1 - b) * (Y 1 1).re) := by
        simp only [unitaryKrausTrace, G, gadChannel, k2, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Matrix.of_apply, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
          Nat.reduceEqDiff, and_true, and_false, false_and, true_and, mul_zero, add_zero, zero_add,
          Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hY00]
        dsimp [b]; ring
      have hle : |(unitaryKrausTrace G Y k2).re| ≤ ‖unitaryKrausTrace G Y k2‖ := Complex.abs_re_le_norm _
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
      rw [sq_abs, htr, mul_pow, h1t2] at hsq; exact hsq
    change ∑ i : Fin 4, ‖unitaryKrausTrace G Y i‖ ^ 2 ≥ _
    rw [Fin.sum_univ_four]
    change ‖unitaryKrausTrace G Y k0‖ ^ 2 + ‖unitaryKrausTrace G Y k1‖ ^ 2 +
      ‖unitaryKrausTrace G Y k2‖ ^ 2 + ‖unitaryKrausTrace G Y k3‖ ^ 2 ≥ _
    linarith [h0, h2, sq_nonneg ‖unitaryKrausTrace G Y k1‖, sq_nonneg ‖unitaryKrausTrace G Y k3‖]
  -- Exact value on real diagonal `diagY x = diag(1 - x, x)`
  let diagY : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun x =>
    Matrix.diagonal fun i : Fin 2 => if i = 0 then ((1 - x : ℝ) : ℂ) else (x : ℂ)
  have hdiagY_tr : ∀ x : ℝ, (diagY x).trace = 1 := fun x => by
    simp [diagY, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have hdiagY_val : ∀ x : ℝ, vecNormSq (unitaryKrausTrace G (diagY x)) =
      t * (1 - (1 - b) * x) ^ 2 + (1 - t) * (b + (1 - b) * x) ^ 2 := fun x => by
    change ∑ i : Fin 4, ‖unitaryKrausTrace G (diagY x) i‖ ^ 2 = _
    rw [Fin.sum_univ_four]
    have h0 : ‖unitaryKrausTrace G (diagY x) k0‖ ^ 2 = t * (1 - (1 - b) * x) ^ 2 := by
      have htr : unitaryKrausTrace G (diagY x) k0 = ((Real.sqrt t * (1 - (1 - b) * x) : ℝ) : ℂ) := by
        simp only [unitaryKrausTrace, G, gadChannel, k0, diagY, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Matrix.diagonal_apply, Matrix.of_apply, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff,
          OfNat.ofNat_ne_one, Nat.reduceEqDiff, and_true, and_false, false_and, true_and,
          mul_zero, zero_mul, add_zero, zero_add]
        dsimp [b]; push_cast; ring
      rw [htr, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ht2]
    have h1 : ‖unitaryKrausTrace G (diagY x) k1‖ ^ 2 = 0 := by
      have htr : unitaryKrausTrace G (diagY x) k1 = 0 := by
        simp [unitaryKrausTrace, G, gadChannel, k1, diagY, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Matrix.diagonal_apply, Fin.sum_univ_two]
      rw [htr, norm_zero, zero_pow two_ne_zero]
    have h2 : ‖unitaryKrausTrace G (diagY x) k2‖ ^ 2 = (1 - t) * (b + (1 - b) * x) ^ 2 := by
      have htr : unitaryKrausTrace G (diagY x) k2 = ((Real.sqrt (1 - t) * (b + (1 - b) * x) : ℝ) : ℂ) := by
        simp only [unitaryKrausTrace, G, gadChannel, k2, diagY, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Matrix.diagonal_apply, Matrix.of_apply, Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff,
          OfNat.ofNat_ne_one, Nat.reduceEqDiff, and_true, and_false, false_and, true_and,
          mul_zero, zero_mul, add_zero, zero_add]
        dsimp [b]; push_cast; ring
      rw [htr, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, h1t2]
    have h3 : ‖unitaryKrausTrace G (diagY x) k3‖ ^ 2 = 0 := by
      have htr : unitaryKrausTrace G (diagY x) k3 = 0 := by
        simp [unitaryKrausTrace, G, gadChannel, k3, diagY, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Matrix.diagonal_apply, Fin.sum_univ_two]
      rw [htr, norm_zero, zero_pow two_ne_zero]
    change ‖unitaryKrausTrace G (diagY x) k0‖ ^ 2 + ‖unitaryKrausTrace G (diagY x) k1‖ ^ 2 +
      ‖unitaryKrausTrace G (diagY x) k2‖ ^ 2 + ‖unitaryKrausTrace G (diagY x) k3‖ ^ 2 = _
    rw [h0, h1, h2, h3]; ring
  have hdiagY_psd : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (diagY x).PosSemidef := fun x hx0 hx1 => by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [diagY], fun z => ?_⟩
    simp only [dotProduct, Matrix.mulVec, diagY, Fin.sum_univ_two, Matrix.diagonal_apply, Pi.star_apply,
      ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, zero_ne_one, zero_mul, mul_zero, add_zero, zero_add]
    have h1 : 0 ≤ ((1 - x : ℝ) : ℂ) * (star (z 0) * z 0) := by
      rw [mul_comm (star (z 0)), Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.le_def]
      exact ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; exact mul_nonneg (by linarith) (Complex.normSq_nonneg _),
        by simp only [Complex.zero_im, Complex.ofReal_im]⟩
    have h2 : 0 ≤ (x : ℂ) * (star (z 1) * z 1) := by
      rw [mul_comm (star (z 1)), Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.le_def]
      exact ⟨by simp only [Complex.zero_re, Complex.ofReal_re]; exact mul_nonneg hx0 (Complex.normSq_nonneg _),
        by simp only [Complex.zero_im, Complex.ofReal_im]⟩
    have hrew : star (z 0) * (((1 - x : ℝ) : ℂ) * z 0) + star (z 1) * ((x : ℂ) * z 1) =
        ((1 - x : ℝ) : ℂ) * (star (z 0) * z 0) + (x : ℂ) * (star (z 1) * z 1) := by ring
    rw [hrew]; exact add_nonneg h1 h2
  -- Completing the square identity: `t(1-(1-b)x)^2 + (1-t)(b+(1-b)x)^2 = qA + ((1-b)x - (t - (1-t)b))^2`
  have hsq_id : ∀ x : ℝ, t * (1 - (1 - b) * x) ^ 2 + (1 - t) * (b + (1 - b) * x) ^ 2 =
      qA + ((1 - b) * x - (t - (1 - t) * b)) ^ 2 := fun x => by dsimp [qA]; ring
  let x0 : ℝ := (t - (1 - t) * b) / (1 - b)
  have hx0_eq : (1 - b) * x0 - (t - (1 - t) * b) = 0 := by dsimp [x0]; field_simp [h1mb_pos.ne']; ring
  have hprops := unitary_basic_props (by norm_num : 0 < 2) G
  -- Compute `unitaryQA G = qA`
  have hqA_eq : unitaryQA G = qA := by
    rw [hprops.2.1]
    apply le_antisymm
    · have hbdd : BddBelow {r : ℝ | ∃ Y : Matrix (Fin 2) (Fin 2) ℂ, Y.trace = 1 ∧ r = vecNormSq (unitaryKrausTrace G Y)} := by
        refine ⟨0, ?_⟩; rintro _ ⟨_, _, rfl⟩; exact vecNormSq_nonneg _
      have hval : vecNormSq (unitaryKrausTrace G (diagY x0)) = qA := by
        rw [hdiagY_val, hsq_id, hx0_eq]; ring
      rw [← hval]; exact csInf_le hbdd ⟨diagY x0, hdiagY_tr x0, rfl⟩
    · refine le_csInf ⟨_, diagY x0, hdiagY_tr x0, rfl⟩ ?_
      rintro _ ⟨Y, hY, rfl⟩
      have h := hobj_ge Y hY; rw [hsq_id] at h; nlinarith [sq_nonneg ((1 - b) * (Y 1 1).re - (t - (1 - t) * b))]
  -- Compute `unitaryQ1 G = q1` and identify the real diagonal minimizer `ρstar = diagY xstar`
  let xstar : ℝ := if 1 / (1 + b) < t then 1 else if t < b / (1 + b) then 0 else x0
  have hxstar_range : 0 ≤ xstar ∧ xstar ≤ 1 := by
    dsimp [xstar]; split_ifs with h1 h2
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · push Not at h1 h2
      dsimp [x0]
      constructor
      · exact div_nonneg (by have := (div_le_iff₀ h1b_pos).mp h2; linarith) h1mb_pos.le
      · rw [div_le_one h1mb_pos]; have := (le_div_iff₀ h1b_pos).mp h1; linarith
  let ρstar_gad : DensityMatrix 2 := ⟨diagY xstar, hdiagY_psd xstar hxstar_range.1 hxstar_range.2, hdiagY_tr xstar⟩
  have hρstar_val : vecNormSq (unitaryKrausTrace G ρstar_gad.mat) = q1 := by
    change vecNormSq (unitaryKrausTrace G (diagY xstar)) = q1
    rw [hdiagY_val]
    dsimp only [xstar, q1]
    split_ifs with h1 h2
    · ring
    · ring
    · rw [hsq_id, hx0_eq]; ring
  have hq1_eq : unitaryQ1 G = q1 := by
    rw [hprops.1]
    apply le_antisymm
    · have hbdd : BddBelow {r : ℝ | ∃ ρ : DensityMatrix 2, r = vecNormSq (unitaryKrausTrace G ρ.mat)} := by
        refine ⟨0, ?_⟩; rintro _ ⟨_, rfl⟩; exact vecNormSq_nonneg _
      rw [← hρstar_val]; exact csInf_le hbdd ⟨ρstar_gad, rfl⟩
    · refine le_csInf ⟨_, ρstar_gad, rfl⟩ ?_
      rintro _ ⟨ρ, rfl⟩
      have hx0 : 0 ≤ (ρ.mat 1 1).re := by
        have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.posSemidef).2 (Pi.single 1 1)
        rw [Complex.le_def] at h; simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h.1
      have hx1 : (ρ.mat 1 1).re ≤ 1 := by
        have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.posSemidef).2 (Pi.single 0 1)
        rw [Complex.le_def] at h
        have h0 : 0 ≤ (ρ.mat 0 0).re := by simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h.1
        have htr := congrArg Complex.re ρ.trace_one
        simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at htr; linarith
      have hge := hobj_ge ρ.mat ρ.trace_one
      rw [hsq_id] at hge
      dsimp only [q1]
      split_ifs with h1 h2
      · have hgt : 1 - b < t - (1 - t) * b := by have := (div_lt_iff₀ h1b_pos).mp h1; linarith
        have hle1 : (1 - b) * (ρ.mat 1 1).re ≤ 1 - b := by nlinarith
        have hsq : ((t - (1 - t) * b) - (1 - b)) ^ 2 ≤ ((t - (1 - t) * b) - (1 - b) * (ρ.mat 1 1).re) ^ 2 := by nlinarith
        have hq1_id : t * b ^ 2 + (1 - t) = qA + ((t - (1 - t) * b) - (1 - b)) ^ 2 := by dsimp [qA]; ring
        linarith
      · have hlt : t - (1 - t) * b < 0 := by have := (lt_div_iff₀ h1b_pos).mp h2; linarith
        have hsq : (t - (1 - t) * b) ^ 2 ≤ ((1 - b) * (ρ.mat 1 1).re - (t - (1 - t) * b)) ^ 2 := by
          nlinarith [mul_nonneg h1mb_pos.le hx0]
        have hq1_id : t + (1 - t) * b ^ 2 = qA + (t - (1 - t) * b) ^ 2 := by dsimp [qA]; ring
        linarith
      · nlinarith [sq_nonneg ((1 - b) * (ρ.mat 1 1).re - (t - (1 - t) * b))]
  -- Show `unitaryH G` is Hermitian (real diagonal!)
  have hH_herm : (unitaryH (by norm_num : 0 < 2) G).IsHermitian := by
    have huniq := (Classical.choose_spec hprops.2.2.2).2.1 ρstar_gad (hρstar_val.trans hq1_eq.symm)
    have hHeq : unitaryH (by norm_num : 0 < 2) G = unitaryK G (fun i => star (unitaryKrausTrace G ρstar_gad.mat i)) := by
      dsimp only [unitaryH, unitaryRhoStar]; rw [← huniq]
    rw [hHeq]
    have h1 : unitaryKrausTrace G ρstar_gad.mat k1 = 0 := by
      simp [unitaryKrausTrace, G, gadChannel, k1, ρstar_gad, diagY, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.diagonal_apply, Fin.sum_univ_two]
    have h3 : unitaryKrausTrace G ρstar_gad.mat k3 = 0 := by
      simp [unitaryKrausTrace, G, gadChannel, k3, ρstar_gad, diagY, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.diagonal_apply, Fin.sum_univ_two]
    have h0_re : (unitaryKrausTrace G ρstar_gad.mat k0).im = 0 := by
      simp [unitaryKrausTrace, G, gadChannel, k0, ρstar_gad, diagY, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.diagonal_apply, Fin.sum_univ_two]
    have h2_re : (unitaryKrausTrace G ρstar_gad.mat k2).im = 0 := by
      simp [unitaryKrausTrace, G, gadChannel, k2, ρstar_gad, diagY, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.diagonal_apply, Fin.sum_univ_two]
    have h0_star : star (unitaryKrausTrace G ρstar_gad.mat k0) = unitaryKrausTrace G ρstar_gad.mat k0 :=
      Complex.conj_eq_iff_im.mpr h0_re
    have h2_star : star (unitaryKrausTrace G ρstar_gad.mat k2) = unitaryKrausTrace G ρstar_gad.mat k2 :=
      Complex.conj_eq_iff_im.mpr h2_re
    have hsum_eq : unitaryK G (fun i => star (unitaryKrausTrace G ρstar_gad.mat i)) =
        unitaryKrausTrace G ρstar_gad.mat k0 • G.kraus k0 +
        unitaryKrausTrace G ρstar_gad.mat k2 • G.kraus k2 := by
      change ∑ m : Fin 4, star (unitaryKrausTrace G ρstar_gad.mat m) • G.kraus m = _
      rw [Fin.sum_univ_four]
      change star (unitaryKrausTrace G ρstar_gad.mat k0) • G.kraus k0 +
          star (unitaryKrausTrace G ρstar_gad.mat k1) • G.kraus k1 +
          star (unitaryKrausTrace G ρstar_gad.mat k2) • G.kraus k2 +
          star (unitaryKrausTrace G ρstar_gad.mat k3) • G.kraus k3 = _
      simp only [h1, h3, h0_star, h2_star, star_zero, zero_smul, add_zero]
    rw [hsum_eq, Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, h0_star, h2_star]
    have hK0_herm : (G.kraus k0)ᴴ = G.kraus k0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [G, gadChannel, k0]
    have hK2_herm : (G.kraus k2)ᴴ = G.kraus k2 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [G, gadChannel, k2]
    rw [hK0_herm, hK2_herm]
  -- `q1 = qA ↔ b / (1 + b) ≤ t ∧ t ≤ 1 / (1 + b)`
  have hq1_eq_qA_iff : q1 = qA ↔ b / (1 + b) ≤ t ∧ t ≤ 1 / (1 + b) := by
    dsimp only [q1]
    split_ifs with h1 h2
    · have hgt : 1 - b < t - (1 - t) * b := by have := (div_lt_iff₀ h1b_pos).mp h1; linarith
      have hq1_id : t * b ^ 2 + (1 - t) = qA + ((t - (1 - t) * b) - (1 - b)) ^ 2 := by dsimp [qA]; ring
      constructor
      · intro heq; nlinarith [sq_pos_of_pos (by linarith : 0 < (t - (1 - t) * b) - (1 - b))]
      · rintro ⟨_, hle⟩; linarith
    · have hlt : t - (1 - t) * b < 0 := by have := (lt_div_iff₀ h1b_pos).mp h2; linarith
      have hq1_id : t + (1 - t) * b ^ 2 = qA + (t - (1 - t) * b) ^ 2 := by dsimp [qA]; ring
      constructor
      · intro heq; nlinarith [sq_pos_of_neg hlt]
      · rintro ⟨hle, _⟩; linarith
    · push Not at h1 h2; exact ⟨fun _ => ⟨h2, h1⟩, fun _ => rfl⟩
  have hth3b := (theorem3_b (by norm_num : 0 < 2) G).mpr hH_herm
  have hth3c := (theorem3_c (by norm_num : 0 < 2) G).2.2 hH_herm
  refine ⟨hqA_eq, hq1_eq, ?_, ?_, ?_⟩
  · rw [hth3c, hq1_eq, hqA_eq, hq1_eq_qA_iff]
  · intro hmem
    have hqeq : q1 = qA := hq1_eq_qA_iff.mpr hmem
    have hpar : lowerParExponent G (idChannel 2) = negLogEReal qA := by rw [hth3b, hq1_eq, hqeq]
    have hadap : lowerAdapExponent G (idChannel 2) = negLogEReal qA := by
      rw [(hth3c.mpr (by rw [hq1_eq, hqA_eq, hqeq])), hpar]
    exact ⟨hpar, hadap⟩
  · intro hout
    have hqA_pos : 0 < qA := by dsimp [qA]; positivity
    have hnot_mem : ¬ (b / (1 + b) ≤ t ∧ t ≤ 1 / (1 + b)) := by rintro ⟨h1, h2⟩; rcases hout with h | h <;> linarith
    have hq1_ne_qA : q1 ≠ qA := fun h => hnot_mem (hq1_eq_qA_iff.mp h)
    have hqA_lt_q1 : unitaryQA G < unitaryQ1 G := lt_of_le_of_ne hprops.2.2.1.2.1 (by rw [hqA_eq, hq1_eq]; exact Ne.symm hq1_ne_qA)
    have hth3d := theorem3_d (by norm_num : 0 < 2) G (hqA_eq.symm ▸ hqA_pos) hqA_lt_q1
    rw [hq1_eq, hqA_eq] at hth3d
    have hpar_eq : negLogEReal q1 = lowerParExponent G (idChannel 2) := by rw [hth3b, hq1_eq]
    have h2FA : (2 : EReal) * negLogEReal (amortizedRootFidelity G (idChannel 2)) = negLogEReal qA := by
      have hFA_nn : 0 ≤ amortizedRootFidelity G (idChannel 2) := by
        obtain ⟨_, ⟨X, _, hX⟩, _⟩ := theorem1_primal (by norm_num : 0 < 2) G (idChannel 2)
        exact hX ▸ traceNorm_nonneg _
      have hFA_pos : 0 < amortizedRootFidelity G (idChannel 2) := by
        by_contra h0; push Not at h0
        have : unitaryQA G = 0 := by unfold unitaryQA; rw [le_antisymm h0 hFA_nn, zero_pow two_ne_zero]
        linarith [hqA_eq]
      rw [← hqA_eq]; unfold negLogEReal unitaryQA
      rw [if_neg (not_le.mpr hFA_pos), if_neg (not_le.mpr (pow_pos hFA_pos 2)),
        show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_mul, Real.log_pow]
      congr 1; push_cast; ring
    rw [h2FA] at hth3d
    exact ⟨hpar_eq, hpar_eq ▸ hth3d.1, hth3d.2.1, hth3d.2.2⟩

end InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff

