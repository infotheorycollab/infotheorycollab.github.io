import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.Peeling
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.PeelingExamples

/-!
# Commuting-Optimizer Peeling Criterion (Theorem 2(c))

Formalizes Theorem 2(c) (`thm:peeling`(c)) of `regularized-ree-additivity-bounds`:
- `moorePenrose`: Moore–Penrose pseudoinverse `σ⁺` for Hermitian matrices via spectral calculus
- `commuting_optimizer_hSEP_le_one`: first-order KKT optimality `h_SEP(r σ_r⁺) ≤ 1` for a
  closest separable state `σ_r` commuting with `r` (including when `σ_r` is rank-deficient)
- `peeling_commuting_optimizer`: if `[r, σ_r] = 0` and `r σ_r⁺ ∈ ConeSEP`, then for every
  joint state `z` with `z_{AB} = r`, `E_R(z) ≥ E_R(r) + E_R(z_{A'B'})`,
  `E_R^∞(z) ≥ E_R(r) + E_R^∞(z_{A'B'})`, and `E_R^∞(r) = E_R(r)`.
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology MeasureTheory

namespace InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

open InfoTheory

section CommutingOptimizer

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Moore–Penrose pseudoinverse `M⁺` for Hermitian `M` (inverts nonzero eigenvalues, 0 on kernel). -/
noncomputable def moorePenrose (M : Matrix I I ℂ) : Matrix I I ℂ :=
  matFunc (fun x => if 0 < x then x⁻¹ else 0) M

/-- If `A` and `B` are Hermitian and commute (`A * B = B * A`), then `A` commutes with `matFunc f B`. -/
lemma commute_matFunc_of_commute (f : ℝ → ℝ) {A B : Matrix I I ℂ}
    (hB : B.IsHermitian) (hcomm : A * B = B * A) :
    A * matFunc f B = matFunc f B * A := by
  let U : Matrix I I ℂ := hB.eigenvectorUnitary
  have hU'U : Uᴴ * U = 1 := eigenvectorUnitary_mul_left hB
  have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU'U
  have hinter : Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ)) * (Uᴴ * A * U) =
      (Uᴴ * A * U) * Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ)) := by
    have hsp := spectral_decomp_mat hB
    calc Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ)) * (Uᴴ * A * U)
        = Uᴴ * (U * Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ)) * Uᴴ) * A * U := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU'U, Matrix.one_mul]
      _ = Uᴴ * (B * A) * U := by rw [← hsp]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * (A * B) * U := by rw [hcomm]
      _ = Uᴴ * A * (U * Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ)) * Uᴴ) * U := by
          rw [← hsp]; simp only [Matrix.mul_assoc]
      _ = (Uᴴ * A * U) * Matrix.diagonal (fun i => (hB.eigenvalues i : ℂ)) := by
          simp only [Matrix.mul_assoc, hU'U, Matrix.mul_one]
  have hinter_f := diagonal_intertwine_map f hB.eigenvalues hB.eigenvalues (Uᴴ * A * U) hinter
  rw [matFunc_eq_of_isHermitian f hB]
  calc A * (U * Matrix.diagonal (fun i => (f (hB.eigenvalues i) : ℂ)) * Uᴴ)
      = U * ((Uᴴ * A * U) * Matrix.diagonal (fun i => (f (hB.eigenvalues i) : ℂ))) * Uᴴ := by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U Uᴴ, hUU', Matrix.one_mul]
    _ = U * (Matrix.diagonal (fun i => (f (hB.eigenvalues i) : ℂ)) * (Uᴴ * A * U)) * Uᴴ := by
        rw [← hinter_f]
    _ = (U * Matrix.diagonal (fun i => (f (hB.eigenvalues i) : ℂ)) * Uᴴ) * A := by
        simp only [Matrix.mul_assoc, hUU', Matrix.mul_one]

private lemma matFunc_isHermitian_pc {I : Type*} [Fintype I] [DecidableEq I]
    (f : ℝ → ℝ) {M : Matrix I I ℂ} (hM : M.IsHermitian) :
    (matFunc f M).IsHermitian := by
  rw [matFunc_eq_of_isHermitian f hM]
  change ((hM.eigenvectorUnitary : Matrix I I ℂ) *
      Matrix.diagonal (fun i => (f (hM.eigenvalues i) : ℂ)) *
      (hM.eigenvectorUnitary : Matrix I I ℂ)ᴴ)ᴴ = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2

/-- Support projection `P_M = matFunc (1_{x > 0}) M` satisfies `r * P_M = r` whenever `suppIncluded r M`. -/
lemma mul_supportProj_of_suppIncluded {r M : Matrix I I ℂ}
    (hr : r.PosSemidef) (hM : M.PosSemidef) (hsupp : suppIncluded r M) :
    r * matFunc (fun x => if 0 < x then 1 else 0) M = r := by
  have hMH := hM.isHermitian
  let Q := matFunc (fun x => if 0 < x then 1 else 0) M
  have hMQ : M * (1 - Q) = 0 := by
    have hM_id : M = matFunc (id : ℝ → ℝ) M := by
      rw [matFunc_eq_of_isHermitian _ hMH]; exact spectral_decomp_mat hMH
    have hMQ_eq : M * Q = M := by
      calc M * Q = matFunc (id : ℝ → ℝ) M * matFunc (fun x => if 0 < x then 1 else 0) M := by
            rw [← hM_id]
        _ = matFunc (fun x => id x * if 0 < x then 1 else 0) M := matFunc_mul_matFunc _ _ hMH
        _ = M := by
            rw [matFunc_eq_of_isHermitian _ hMH]
            have hdiag : Matrix.diagonal (fun i => ((id (hMH.eigenvalues i) *
                if 0 < hMH.eigenvalues i then (1 : ℝ) else 0 : ℝ) : ℂ)) =
                Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) := by
              ext i j; by_cases hij : i = j
              · subst hij
                by_cases hp : 0 < hMH.eigenvalues i
                · simp [hp]
                · have h0 : hMH.eigenvalues i = 0 := le_antisymm (not_lt.mp hp) (hM.eigenvalues_nonneg i)
                  simp [hp, h0]
              · simp [hij]
            rw [hdiag, ← spectral_decomp_mat hMH]
    rw [Matrix.mul_sub, Matrix.mul_one, hMQ_eq, sub_self]
  have hrQ : r * (1 - Q) = 0 := by
    ext i j
    have hv : (r * (1 - Q)).mulVec (Pi.single j 1) = 0 := by
      rw [← Matrix.mulVec_mulVec]
      exact hsupp _ (by rw [Matrix.mulVec_mulVec, hMQ, Matrix.zero_mulVec])
    have hi := congrFun hv i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hi
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hrQ
  exact hrQ.symm

/-- Purely algebraic trace-cyclicity split for the second-order resolvent identity (opaque matrices). -/
private lemma trace_resolvent_split {J : Type*} [Fintype J] [DecidableEq J]
    {r Ai Bi fBu Δ : Matrix J J ℂ} {t : ℝ}
    (hr_Bi : r * Bi = r * fBu) (hBi_r : Bi * r = fBu * r)
    (hres : Ai - Bi = Bi * ((t : ℂ) • Δ) * Bi + Bi * ((t : ℂ) • Δ) * Ai * ((t : ℂ) • Δ) * Bi) :
    (r * (Ai - fBu)).trace =
      (t : ℂ) * (r * fBu * Δ * fBu).trace +
      ((t ^ 2 : ℝ) : ℂ) * (Ai * (Δ * fBu * r * fBu * Δ)).trace := by
  have h1 : r * (Ai - fBu) = r * (Ai - Bi) := by
    rw [Matrix.mul_sub, Matrix.mul_sub, hr_Bi]
  rw [h1, hres, Matrix.mul_add, Matrix.trace_add]
  congr 1
  · calc (r * (Bi * ((t : ℂ) • Δ) * Bi)).trace
        = (t : ℂ) * (r * Bi * Δ * Bi).trace := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
      _ = (t : ℂ) * (Bi * (r * Bi * Δ)).trace := by
          congr 1; rw [Matrix.trace_mul_comm]
      _ = (t : ℂ) * (fBu * (r * fBu * Δ)).trace := by
          congr 1; rw [show Bi * (r * Bi * Δ) = (Bi * r) * Bi * Δ by simp only [Matrix.mul_assoc],
            hBi_r, show fBu * r * Bi * Δ = fBu * (r * Bi) * Δ by simp only [Matrix.mul_assoc],
            hr_Bi]; simp only [Matrix.mul_assoc]
      _ = (t : ℂ) * (r * fBu * Δ * fBu).trace := by
          congr 1; rw [Matrix.trace_mul_comm]
  · calc (r * (Bi * ((t : ℂ) • Δ) * Ai * ((t : ℂ) • Δ) * Bi)).trace
        = ((t ^ 2 : ℝ) : ℂ) * (r * Bi * Δ * Ai * Δ * Bi).trace := by
          have hpull : (r * (Bi * ((t : ℂ) • Δ) * Ai * ((t : ℂ) • Δ) * Bi)).trace =
              (t : ℂ) * ((t : ℂ) * (r * Bi * Δ * Ai * Δ * Bi).trace) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
          rw [hpull, Complex.ofReal_pow, sq, ← mul_assoc]
      _ = ((t ^ 2 : ℝ) : ℂ) * (Ai * (Δ * Bi * r * Bi * Δ)).trace := by
          congr 1
          rw [show r * Bi * Δ * Ai * Δ * Bi = (r * Bi * Δ) * (Ai * (Δ * Bi)) by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = ((t ^ 2 : ℝ) : ℂ) * (Ai * (Δ * fBu * r * fBu * Δ)).trace := by
          have hmid : Δ * Bi * r * Bi * Δ = Δ * fBu * r * fBu * Δ := by
            rw [show Δ * Bi * r * Bi * Δ = Δ * (Bi * r) * Bi * Δ by simp only [Matrix.mul_assoc],
              hBi_r, show Δ * (fBu * r) * Bi * Δ = Δ * fBu * (r * Bi) * Δ by simp only [Matrix.mul_assoc],
              hr_Bi]
            simp only [Matrix.mul_assoc]
          rw [hmid]

/-- Second-order resolvent identity:
`A⁻¹ - B⁻¹ = B⁻¹ (B - A) B⁻¹ + B⁻¹ (B - A) A⁻¹ (B - A) B⁻¹`. -/
lemma resolvent_second_order {A B Ai Bi : Matrix I I ℂ}
    (hA : A * Ai = 1) (hA' : Ai * A = 1) (hB : B * Bi = 1) (hB' : Bi * B = 1) :
    Ai - Bi = Bi * (B - A) * Bi + Bi * (B - A) * Ai * (B - A) * Bi := by
  have h1 : Ai - Bi = Ai * (B - A) * Bi := by
    calc Ai - Bi = Ai * 1 - 1 * Bi := by rw [Matrix.mul_one, Matrix.one_mul]
      _ = Ai * (B * Bi) - (Ai * A) * Bi := by rw [hB, hA']
      _ = Ai * (B - A) * Bi := by noncomm_ring
  have h2 : Ai * (B - A) * Bi - Bi * (B - A) * Bi = (Ai - Bi) * (B - A) * Bi := by noncomm_ring
  have h3 : (Ai - Bi) * (B - A) * Bi = Bi * (B - A) * Ai * (B - A) * Bi := by
    have h1' : Ai - Bi = Bi * (B - A) * Ai := by
      calc Ai - Bi = 1 * Ai - Bi * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (Bi * B) * Ai - Bi * (A * Ai) := by rw [hB', hA]
        _ = Bi * (B - A) * Ai := by noncomm_ring
    rw [h1']
  calc Ai - Bi = Bi * (B - A) * Bi + (Ai * (B - A) * Bi - Bi * (B - A) * Bi) := by rw [← h1]; abel
    _ = Bi * (B - A) * Bi + Bi * (B - A) * Ai * (B - A) * Bi := by rw [h2, h3]

lemma trace_mul_matFunc_re (f : ℝ → ℝ) (A : Matrix I I ℂ) {B : Matrix I I ℂ} (hB : B.IsHermitian) :
    (A * matFunc f B).trace.re =
      ∑ j : I, (((hB.eigenvectorUnitary : Matrix I I ℂ)ᴴ * A *
        (hB.eigenvectorUnitary : Matrix I I ℂ)) j j).re * f (hB.eigenvalues j) := by
  rw [matFunc_eq_of_isHermitian f hB]
  let U : Matrix I I ℂ := hB.eigenvectorUnitary
  have hcyc : (A * (U * Matrix.diagonal (fun j => (f (hB.eigenvalues j) : ℂ)) * Uᴴ)).trace =
      ∑ j : I, (Uᴴ * A * U) j j * (f (hB.eigenvalues j) : ℂ) := by
    calc (A * (U * Matrix.diagonal (fun j => (f (hB.eigenvalues j) : ℂ)) * Uᴴ)).trace
        = (Uᴴ * (A * (U * Matrix.diagonal (fun j => (f (hB.eigenvalues j) : ℂ))))).trace := by
          rw [← Matrix.mul_assoc A, Matrix.trace_mul_comm]
      _ = ((Uᴴ * A * U) * Matrix.diagonal (fun j => (f (hB.eigenvalues j) : ℂ))).trace := by
          simp only [Matrix.mul_assoc]
      _ = ∑ j, (Uᴴ * A * U) j j * (f (hB.eigenvalues j) : ℂ) := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [show (A * ((hB.eigenvectorUnitary : Matrix I I ℂ) *
      Matrix.diagonal (fun j => (f (hB.eigenvalues j) : ℂ)) *
      (hB.eigenvectorUnitary : Matrix I I ℂ)ᴴ)).trace =
      ∑ j : I, (Uᴴ * A * U) j j * (f (hB.eigenvalues j) : ℂ) from hcyc, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm, Complex.re_ofReal_mul, mul_comm]

lemma tendsto_inv_nat_add_two :
    Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

set_option maxHeartbeats 800000 in
/-- First-order KKT optimality for a commuting closest separable state `σ_r`:
if `r` is a density matrix, `σ_r ∈ SEP A B` attains `E_R(r) = D(r ‖ σ_r)` with `supp r ⊆ supp σ_r`,
and `r * σ_r = σ_r * r`, then `h_SEP(r σ_r⁺) ≤ 1` (even when `σ_r` is rank-deficient). -/
theorem commuting_optimizer_hSEP_le_one {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Nonempty A] [Nonempty B]
    {r σr : Matrix (A × B) (A × B) ℂ}
    (hr : IsDensityMatrix r) (hσr : σr ∈ SEP A B) (hsupp : suppIncluded r σr)
    (hopt : relEntEntang r = qRelEnt r σr) (hcomm : r * σr = σr * r) :
    hSEP (r * moorePenrose σr) ≤ 1 := by
  have hσr_psd := posSemidef_of_mem_coneSEP hσr.1
  have hσrH := hσr_psd.isHermitian
  let Kr : Matrix (A × B) (A × B) ℂ := r * moorePenrose σr
  -- It suffices to show `(Kr * σ).trace.re ≤ 1` for every `σ ∈ SEP A B`
  suffices htr_le : ∀ σ ∈ SEP A B, (Kr * σ).trace.re ≤ 1 by
    -- `hSEP Kr = sSup { ⟨u ⊗ v | Kr | u ⊗ v⟩ }`
    unfold hSEP
    refine csSup_le ?_ ?_
    · obtain ⟨a₀⟩ := ‹Nonempty A›; obtain ⟨b₀⟩ := ‹Nonempty B›
      let u : A → ℂ := Pi.single a₀ 1; let v : B → ℂ := Pi.single b₀ 1
      have hu : vecNormSq u = 1 := by
        simp only [vecNormSq, u]; rw [Finset.sum_eq_single a₀] <;> simp +contextual [Pi.single_eq_of_ne]
      have hv : vecNormSq v = 1 := by
        simp only [vecNormSq, v]; rw [Finset.sum_eq_single b₀] <;> simp +contextual [Pi.single_eq_of_ne]
      exact ⟨_, u, v, hu, hv, rfl⟩
    · rintro x ⟨u, v, hu, hv, rfl⟩
      have hprod_SEP : kron (outerProd u) (outerProd v) ∈ SEP A B :=
        ⟨outerProd_prodVec_mem_coneSEP u v, by
          rw [kron_trace, outerProd_trace, outerProd_trace, hu, hv]; simp⟩
      have h1 := htr_le _ hprod_SEP
      rwa [← outerProd_prodVec, trace_mul_outerProd] at h1
  intro σ hσ
  have hσ_psd := posSemidef_of_mem_coneSEP hσ.1
  -- Perturb `σ` to `σ_ε = (1 - ε) σ + ε σ₀` where `σ₀ = (1/D) I ∈ SEP` so `σ_ε ≥ (ε/D) I > 0`
  let D : ℕ := Fintype.card A * Fintype.card B
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (Nat.mul_pos Fintype.card_pos Fintype.card_pos)
  let σ₀ : Matrix (A × B) (A × B) ℂ := ((1 / (D : ℝ) : ℝ) : ℂ) • 1
  have hσ₀_SEP : σ₀ ∈ SEP A B := maxMixed_mem_SEP
  -- Prove `(Kr * σ_ε).trace.re ≤ 1` for every `ε ∈ (0, 1)`, then let `ε → 0+`
  suffices hε_bound : ∀ ε : ℝ, 0 < ε → ε < 1 →
      (Kr * (((1 - ε : ℝ) : ℂ) • σ + (ε : ℂ) • σ₀)).trace.re ≤ 1 by
    have hcont : Continuous (fun ε : ℝ => (Kr * (((1 - ε : ℝ) : ℂ) • σ + (ε : ℂ) • σ₀)).trace.re) := by
      have hlin : ∀ ε : ℝ, (Kr * (((1 - ε : ℝ) : ℂ) • σ + (ε : ℂ) • σ₀)).trace.re =
          (1 - ε) * (Kr * σ).trace.re + ε * (Kr * σ₀).trace.re := fun ε => by
        rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
          Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      simp_rw [hlin]
      fun_prop
    have htend : Tendsto (fun n : ℕ => (Kr * (((1 - (1 / ((n : ℝ) + 2)) : ℝ) : ℂ) • σ +
        ((1 / ((n : ℝ) + 2) : ℝ) : ℂ) • σ₀)).trace.re) atTop (𝓝 (Kr * σ).trace.re) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_inv_nat_add_two
      have h1 := hcont.continuousAt.tendsto.comp h0
      have h0_val : (Kr * (((1 - (0 : ℝ) : ℝ) : ℂ) • σ + ((0 : ℝ) : ℂ) • σ₀)).trace.re =
          (Kr * σ).trace.re := by simp
      rwa [h0_val] at h1
    exact le_of_tendsto htend (eventually_atTop.mpr ⟨0, fun n _ =>
      hε_bound (1 / ((n : ℝ) + 2)) (by positivity) (by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])⟩)
  intro ε hε0 hε1
  let σε : Matrix (A × B) (A × B) ℂ := ((1 - ε : ℝ) : ℂ) • σ + (ε : ℂ) • σ₀
  have hσε_SEP : σε ∈ SEP A B := by
    refine ⟨add_mem_coneSEP (smul_mem_coneSEP hσ.1 (by linarith)) (smul_mem_coneSEP hσ₀_SEP.1 hε0.le), ?_⟩
    simp only [σε, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hσ.2, hσ₀_SEP.2, mul_one]
    push_cast; ring
  let c : ℝ := ε / (D : ℝ)
  have hc_pos : 0 < c := div_pos hε0 hD_pos
  have hσε_ge : (σε - (c : ℂ) • 1).PosSemidef := by
    have heq : σε - (c : ℂ) • 1 = ((1 - ε : ℝ) : ℂ) • σ := by
      ext i j; simp only [σε, σ₀, c, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]; push_cast; ring
    rw [heq]
    exact hσ_psd.smul (Complex.zero_le_real.mpr (by linarith))
  -- Minimum positive eigenvalue of `σ_r` (exists since `r` has trace 1 and `supp r ⊆ supp σ_r`)
  have hpos_set : (Finset.univ.filter (fun j : A × B => 0 < hσrH.eigenvalues j)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hσr0 : σr = 0 := by
      rw [spectral_decomp_mat hσrH]
      have hdiag0 : Matrix.diagonal (fun j => (hσrH.eigenvalues j : ℂ)) = 0 := by
        ext i j; by_cases hij : i = j
        · subst hij
          have hnot : ¬ (0 < hσrH.eigenvalues i) := by
            intro h
            have hmem : i ∈ Finset.univ.filter (fun j : A × B => 0 < hσrH.eigenvalues j) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩
            rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
          have h0 : hσrH.eigenvalues i = 0 := le_antisymm (not_lt.mp hnot) (hσr_psd.eigenvalues_nonneg i)
          simp [h0]
        · simp [Matrix.diagonal_apply_ne _ hij]
      rw [hdiag0, Matrix.mul_zero, Matrix.zero_mul]
    have htr := hσr.2; rw [hσr0, Matrix.trace_zero] at htr; exact zero_ne_one htr
  let sMin : ℝ := (Finset.univ.filter (fun j : A × B => 0 < hσrH.eigenvalues j)).inf' hpos_set hσrH.eigenvalues
  have hsMin_pos : 0 < sMin := (Finset.lt_inf'_iff hpos_set).mpr fun j hj => (Finset.mem_filter.mp hj).2
  have hsMin_le : ∀ j, 0 < hσrH.eigenvalues j → sMin ≤ hσrH.eigenvalues j := fun j hj =>
    Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
  -- Support projector `P` of `σ_r`
  let P : Matrix (A × B) (A × B) ℂ := matFunc (fun x => if 0 < x then 1 else 0) σr
  have hrP : r * P = r := mul_supportProj_of_suppIncluded hr.1 hσr_psd hsupp
  have hPr : P * r = r := by
    have h1 := congrArg Matrix.conjTranspose hrP
    have hP_herm : P.IsHermitian := matFunc_isHermitian_pc _ hσrH
    simpa [Matrix.conjTranspose_mul, hr.1.isHermitian.eq, hP_herm.eq] using h1
  -- Frobenius norm squared bound for `r * (σ_r - σ_ε)^2`:
  let Δ : Matrix (A × B) (A × B) ℂ := σr - σε
  have hΔH : Δ.IsHermitian := hσrH.sub (posSemidef_of_mem_coneSEP hσε_SEP.1).isHermitian
  -- For any `t ∈ (0, 1)`, let `σ_t = (1 - t) σ_r + t σ_ε` and use the 2nd-order resolvent bound!
  have hC_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t < 1 →
      0 ≤ (1 - (Kr * σε).trace.re) + t * C * (sMin⁻¹ ^ 2 * (1 + Real.log (1 + (t * c)⁻¹)) + 1) := by
    -- Constant `C = (Δ * Δ).trace.re` (since `r ≤ 1`, `Tr(M_u) ≤ (sMin + u)⁻² * Tr(Δ²)`!)
    let C : ℝ := (Δ * Δ).trace.re
    have hΔ2_psd : (Δ * Δ).PosSemidef := by
      simpa [hΔH.eq] using Matrix.posSemidef_conjTranspose_mul_self Δ
    have hC_nn : 0 ≤ C := by
      simp only [C, Matrix.trace, Matrix.diag, Complex.re_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      have hq : (star (Pi.single i 1) ⬝ᵥ (Δ * Δ).mulVec (Pi.single i 1)).re = ((Δ * Δ) i i).re := by
        congr 1; simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        rw [Finset.sum_eq_single i]
        · simp only [Pi.single_eq_same, star_one, one_mul]
          rw [Finset.sum_eq_single i] <;> simp +contextual [Pi.single_eq_of_ne]
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← hq]; exact hΔ2_psd.re_dotProduct_nonneg _
    refine ⟨C, hC_nn, fun t ht0 ht1 => ?_⟩
    let σt : Matrix (A × B) (A × B) ℂ := ((1 - t : ℝ) : ℂ) • σr + (t : ℂ) • σε
    have hσt_SEP : σt ∈ SEP A B := by
      refine ⟨add_mem_coneSEP (smul_mem_coneSEP hσr.1 (by linarith)) (smul_mem_coneSEP hσε_SEP.1 ht0.le), ?_⟩
      simp only [σt, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, hσr.2, hσε_SEP.2, mul_one]
      push_cast; ring
    have hσt_ge : (σt - ((t * c : ℝ) : ℂ) • 1).PosSemidef := by
      have heq : σt - ((t * c : ℝ) : ℂ) • 1 =
          ((1 - t : ℝ) : ℂ) • σr + (t : ℂ) • (σε - (c : ℂ) • 1) := by
        ext i j; simp only [σt, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, Complex.ofReal_mul]; ring
      rw [heq]
      exact (hσr_psd.smul (Complex.zero_le_real.mpr (by linarith))).add
        (hσε_ge.smul (Complex.zero_le_real.mpr ht0.le))
    have hσt_pos : IsStrictlyPos σt := by
      have heq : σt = (σt - ((t * c : ℝ) : ℂ) • 1) + ((t * c : ℝ) : ℂ) • 1 := by abel
      rw [heq]
      exact posSemidef_add_smul_one_strictlyPos hσt_ge (mul_pos ht0 hc_pos)
    have hσtH := hσt_pos.isHermitian
    -- Optimality: `0 ≤ qRelEnt r σt - qRelEnt r σr`
    have hopt_diff : 0 ≤ qRelEnt r σt - qRelEnt r σr := by
      have hle := relEntEntang_le_qRelEnt hr hσt_SEP (suppIncluded_of_isStrictlyPos r hσt_pos)
      linarith
    -- Rewrite in terms of `ln` traces
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiff_ln : 0 ≤ (r * matFunc (fun x => if 0 < x then Real.log x else 0) σr -
        r * matFunc (fun x => if 0 < x then Real.log x else 0) σt).trace.re := by
      have h1 := qRelEnt_eq_trace_log hr.1 hσt_pos.posSemidef (suppIncluded_of_isStrictlyPos r hσt_pos)
      have h2 := qRelEnt_eq_trace_log hr.1 hσr_psd hsupp
      have hscale_log : ∀ M : Matrix (A × B) (A × B) ℂ, M.IsHermitian →
          matLog M = (((Real.log 2)⁻¹ : ℝ) : ℂ) • matFunc (fun x => if 0 < x then Real.log x else 0) M := by
        intro M hM
        rw [matLog_eq_of_isHermitian hM, matFunc_eq_of_isHermitian _ hM]
        rw [← Matrix.smul_mul, ← Matrix.mul_smul]
        congr 2; ext i j
        by_cases hij : i = j
        · subst hij; simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
          by_cases hp : 0 < hM.eigenvalues i
          · simp only [hp, ↓reduceIte, log2, div_eq_inv_mul, Complex.ofReal_mul]
          · simp [hp]
        · simp [Matrix.diagonal_apply_ne _ hij]
      rw [hscale_log σt hσtH] at h1
      rw [hscale_log σr hσrH] at h2
      have hsub : qRelEnt r σt - qRelEnt r σr =
          (Real.log 2)⁻¹ * (r * matFunc (fun x => if 0 < x then Real.log x else 0) σr -
            r * matFunc (fun x => if 0 < x then Real.log x else 0) σt).trace.re := by
        rw [h1, h2, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
          Complex.sub_re, Complex.sub_re, Complex.sub_re, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
          Complex.re_ofReal_mul, Complex.re_ofReal_mul]
        ring
      rw [hsub] at hopt_diff
      exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr hln2)).mp hopt_diff
    -- For every `R > 0`, define the finite-horizon resolvent integral `I(R)`
    -- Using `matFunc (fun x => (x + u)⁻¹) σt` and `matFunc (fun x => if 0 < x then (x + u)⁻¹ else 0) σr`
    let fA : ℝ → Matrix (A × B) (A × B) ℂ := fun u =>
      matFunc (fun x => (x + u)⁻¹) σt
    let fB : ℝ → Matrix (A × B) (A × B) ℂ := fun u =>
      matFunc (fun x => if 0 < x then (x + u)⁻¹ else 0) σr
    -- Evaluate `∫ u in (0:ℝ)..R, (r * (fA u - fB u)).trace.re` exactly!
    have hint_exact : ∀ R : ℝ, 0 < R →
        (∫ u in (0 : ℝ)..R, (r * (fA u - fB u)).trace.re) =
          (r * matFunc (fun x => Real.log (x + R) - Real.log x) σt -
           r * matFunc (fun x => if 0 < x then Real.log (x + R) - Real.log x else 0) σr).trace.re := by
      intro R hR
      let U_t : Matrix (A × B) (A × B) ℂ := hσtH.eigenvectorUnitary
      let U_r : Matrix (A × B) (A × B) ℂ := hσrH.eigenvectorUnitary
      have hA_tr : ∀ u : ℝ, (r * fA u).trace.re =
          ∑ j : A × B, ((U_tᴴ * r * U_t) j j).re * (hσtH.eigenvalues j + u)⁻¹ := fun u =>
        trace_mul_matFunc_re _ r hσtH
      have hB_tr : ∀ u : ℝ, (r * fB u).trace.re =
          ∑ j : A × B, ((U_rᴴ * r * U_r) j j).re * (if 0 < hσrH.eigenvalues j then (hσrH.eigenvalues j + u)⁻¹ else 0) := fun u =>
        trace_mul_matFunc_re _ r hσrH
      have hlog_inv : ∀ a : ℝ, 0 < a →
          (∫ u in (0 : ℝ)..R, (a + u)⁻¹) = Real.log (a + R) - Real.log a := fun a ha => by
        have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) R,
            HasDerivAt (fun x => Real.log (a + x)) (a + u)⁻¹ u := fun u hu => by
          rw [Set.uIcc_of_le hR.le] at hu
          have hpos : a + u ≠ 0 := (add_pos_of_pos_of_nonneg ha hu.1).ne'
          simpa using ((hasDerivAt_id u).const_add a).log hpos
        have hcont : ContinuousOn (fun u => (a + u)⁻¹) (Set.uIcc (0 : ℝ) R) := by
          refine ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun u hu => ?_
          rw [Set.uIcc_of_le hR.le] at hu
          exact (add_pos_of_pos_of_nonneg ha hu.1).ne'
        simpa [add_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)
      have hsub_tr : ∀ u : ℝ, (r * (fA u - fB u)).trace.re = (r * fA u).trace.re - (r * fB u).trace.re := fun u => by
        rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      simp_rw [hsub_tr, hA_tr, hB_tr]
      have hintA : ∀ j ∈ Finset.univ, IntervalIntegrable
          (fun u => ((U_tᴴ * r * U_t) j j).re * (hσtH.eigenvalues j + u)⁻¹) volume 0 R := fun j _ => by
        refine (ContinuousOn.mul continuousOn_const
          (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun u hu => ?_)).intervalIntegrable
        rw [Set.uIcc_of_le hR.le] at hu
        exact (add_pos_of_pos_of_nonneg (hσt_pos.eigenvalues_pos j) hu.1).ne'
      have hintB : ∀ j ∈ Finset.univ, IntervalIntegrable
          (fun u => ((U_rᴴ * r * U_r) j j).re * (if 0 < hσrH.eigenvalues j then (hσrH.eigenvalues j + u)⁻¹ else 0)) volume 0 R := fun j _ => by
        by_cases hp : 0 < hσrH.eigenvalues j
        · simp only [hp, ↓reduceIte]
          refine (ContinuousOn.mul continuousOn_const
            (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun u hu => ?_)).intervalIntegrable
          rw [Set.uIcc_of_le hR.le] at hu
          exact (add_pos_of_pos_of_nonneg hp hu.1).ne'
        · simp only [hp, ↓reduceIte, mul_zero]; exact intervalIntegrable_const
      rw [intervalIntegral.integral_sub (intervalIntegrable_sum_finset hintA) (intervalIntegrable_sum_finset hintB),
        integral_sum_finset hintA, integral_sum_finset hintB]
      have hA_eval : ∑ j, (∫ u in (0 : ℝ)..R, ((U_tᴴ * r * U_t) j j).re * (hσtH.eigenvalues j + u)⁻¹) =
          (r * matFunc (fun x => Real.log (x + R) - Real.log x) σt).trace.re := by
        have h1 : ∀ j, (∫ u in (0 : ℝ)..R, ((U_tᴴ * r * U_t) j j).re * (hσtH.eigenvalues j + u)⁻¹) =
            ((U_tᴴ * r * U_t) j j).re * (Real.log (hσtH.eigenvalues j + R) - Real.log (hσtH.eigenvalues j)) := fun j => by
          rw [intervalIntegral.integral_const_mul, hlog_inv _ (hσt_pos.eigenvalues_pos j)]
        simp_rw [h1]
        dsimp only [U_t]
        exact (trace_mul_matFunc_re (fun x => Real.log (x + R) - Real.log x) r hσtH).symm
      have hB_eval : ∑ j, (∫ u in (0 : ℝ)..R, ((U_rᴴ * r * U_r) j j).re *
            (if 0 < hσrH.eigenvalues j then (hσrH.eigenvalues j + u)⁻¹ else 0)) =
          (r * matFunc (fun x => if 0 < x then Real.log (x + R) - Real.log x else 0) σr).trace.re := by
        have h1 : ∀ j, (∫ u in (0 : ℝ)..R, ((U_rᴴ * r * U_r) j j).re *
              (if 0 < hσrH.eigenvalues j then (hσrH.eigenvalues j + u)⁻¹ else 0)) =
            ((U_rᴴ * r * U_r) j j).re * (if 0 < hσrH.eigenvalues j then Real.log (hσrH.eigenvalues j + R) - Real.log (hσrH.eigenvalues j) else 0) := fun j => by
          by_cases hp : 0 < hσrH.eigenvalues j
          · simp only [hp, ↓reduceIte, intervalIntegral.integral_const_mul, hlog_inv _ hp]
          · simp [hp]
        simp_rw [h1]
        dsimp only [U_r]
        exact (trace_mul_matFunc_re (fun x => if 0 < x then Real.log (x + R) - Real.log x else 0) r hσrH).symm
      rw [hA_eval, hB_eval, Matrix.trace_sub, Complex.sub_re]
    -- Pointwise upper bound on `(r * (fA u - fB u)).trace.re` for every `u > 0`!
    have hptwise : ∀ u : ℝ, 0 < u →
        (r * (fA u - fB u)).trace.re ≤
          t * (r * fB u * Δ * fB u).trace.re +
            t ^ 2 * C * ((sMin + u)⁻¹ ^ 2 * (t * c + u)⁻¹) := by
      intro u hu
      -- For `u > 0`, `A_u = σt + u I` and `B_u = σr + u I` are strictly positive
      let Au := σt + (u : ℂ) • 1
      let Bu := σr + (u : ℂ) • 1
      let Ai := fA u
      let Bi := matFunc (fun x => (x + u)⁻¹) σr
      have hAu_Ai : Au * Ai = 1 := by
        have h1 : Au = matFunc (fun x => x + u) σt := by
          rw [matFunc_eq_of_isHermitian _ hσtH]
          have hU'U := eigenvectorUnitary_mul_left hσtH
          have hUU' := mul_eq_one_comm.mp hU'U
          calc σt + (u : ℂ) • 1
              = (hσtH.eigenvectorUnitary : Matrix _ _ ℂ) * Matrix.diagonal (fun j => (hσtH.eigenvalues j : ℂ)) *
                  (hσtH.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ +
                (hσtH.eigenvectorUnitary : Matrix _ _ ℂ) * Matrix.diagonal (fun _ => (u : ℂ)) *
                  (hσtH.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
                rw [← spectral_decomp_mat hσtH]
                congr 1
                rw [show Matrix.diagonal (fun _ : A × B => (u : ℂ)) = (u : ℂ) • 1 by ext i j; by_cases h : i = j <;> simp [h]]
                rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU']
            _ = _ := by
                rw [← Matrix.add_mul, ← Matrix.mul_add]
                congr 2; ext i j; by_cases h : i = j <;> simp [h]
        rw [h1, matFunc_mul_matFunc _ _ hσtH]
        have hfg : (fun x => (x + u) * (x + u)⁻¹) = fun x => if x + u = 0 then 0 else 1 := by
          ext x; by_cases h : x + u = 0 <;> simp [h]
        rw [matFunc_eq_of_isHermitian _ hσtH]
        have hdiag1 : Matrix.diagonal (fun j => (((hσtH.eigenvalues j + u) * (hσtH.eigenvalues j + u)⁻¹ : ℝ) : ℂ)) = 1 := by
          ext i j; by_cases h : i = j
          · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
              mul_inv_cancel₀ (add_pos (hσt_pos.eigenvalues_pos i) hu).ne', Complex.ofReal_one]
          · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
        rw [hdiag1, Matrix.mul_one]
        exact mul_eq_one_comm.mp (eigenvectorUnitary_mul_left hσtH)
      have hAi_Au : Ai * Au = 1 := mul_eq_one_comm.mp hAu_Ai
      have hBu_Bi : Bu * Bi = 1 := by
        have h1 : Bu = matFunc (fun x => x + u) σr := by
          rw [matFunc_eq_of_isHermitian _ hσrH]
          have hUU' := mul_eq_one_comm.mp (eigenvectorUnitary_mul_left hσrH)
          calc σr + (u : ℂ) • 1
              = (hσrH.eigenvectorUnitary : Matrix _ _ ℂ) * Matrix.diagonal (fun j => (hσrH.eigenvalues j : ℂ)) *
                  (hσrH.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ +
                (hσrH.eigenvectorUnitary : Matrix _ _ ℂ) * Matrix.diagonal (fun _ => (u : ℂ)) *
                  (hσrH.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
                rw [← spectral_decomp_mat hσrH]
                congr 1
                rw [show Matrix.diagonal (fun _ : A × B => (u : ℂ)) = (u : ℂ) • 1 by ext i j; by_cases h : i = j <;> simp [h]]
                rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU']
            _ = _ := by
                rw [← Matrix.add_mul, ← Matrix.mul_add]
                congr 2; ext i j; by_cases h : i = j <;> simp [h]
        rw [h1, matFunc_mul_matFunc _ _ hσrH, matFunc_eq_of_isHermitian _ hσrH]
        have hdiag1 : Matrix.diagonal (fun j => (((hσrH.eigenvalues j + u) * (hσrH.eigenvalues j + u)⁻¹ : ℝ) : ℂ)) = 1 := by
          ext i j; by_cases h : i = j
          · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
              mul_inv_cancel₀ (add_pos_of_nonneg_of_pos (hσr_psd.eigenvalues_nonneg i) hu).ne', Complex.ofReal_one]
          · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
        rw [hdiag1, Matrix.mul_one]
        exact mul_eq_one_comm.mp (eigenvectorUnitary_mul_left hσrH)
      have hBi_Bu : Bi * Bu = 1 := mul_eq_one_comm.mp hBu_Bi
      -- `r * fB u = r * Bi` and `fB u * r = Bi * r`
      have hP_Bi : P * Bi = fB u := by
        dsimp [P, Bi, fB]
        rw [matFunc_mul_matFunc _ _ hσrH]
        congr 1; ext x; by_cases h : 0 < x <;> simp [h]
      have hBi_P : Bi * P = fB u := by
        dsimp [P, Bi, fB]
        rw [matFunc_mul_matFunc _ _ hσrH]
        congr 1; ext x; by_cases h : 0 < x <;> simp [h]
      have hr_Bi : r * Bi = r * fB u := by conv_lhs => rw [← hrP, Matrix.mul_assoc, hP_Bi]
      have hBi_r : Bi * r = fB u * r := by conv_lhs => rw [← hPr, ← Matrix.mul_assoc, hBi_P]
      -- `Bu - Au = t • Δ`
      have hBA : Bu - Au = (t : ℂ) • Δ := by
        ext i j; simp only [Bu, Au, σt, Δ, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]; ring
      -- Apply `resolvent_second_order`
      have hres := resolvent_second_order hAu_Ai hAi_Au hBu_Bi hBi_Bu
      rw [hBA] at hres
      have htr_split : (r * (fA u - fB u)).trace =
          (t : ℂ) * (r * fB u * Δ * fB u).trace +
          ((t ^ 2 : ℝ) : ℂ) * (Ai * (Δ * fB u * r * fB u * Δ)).trace :=
        trace_resolvent_split hr_Bi hBi_r hres
      rw [htr_split, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
      -- Bound `(Ai * M).trace.re ≤ (t * c + u)⁻¹ * M.trace.re ≤ (t * c + u)⁻¹ * (sMin + u)⁻² * C`
      let M := Δ * fB u * r * fB u * Δ
      have hfB_herm : (fB u).IsHermitian := matFunc_isHermitian_pc _ hσrH
      have hM_psd : M.PosSemidef := by
        have h1 : M = (Δ * fB u) * r * (Δ * fB u)ᴴ := by
          dsimp [M]; rw [Matrix.conjTranspose_mul, hfB_herm.eq, hΔH.eq]; simp only [Matrix.mul_assoc]
        rw [h1]; exact hr.1.mul_mul_conjTranspose_same _
      -- `Ai ≤ (t * c + u)⁻¹ • 1`
      have hAi_le : ((((t * c + u)⁻¹ : ℝ) : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) - Ai).PosSemidef := by
        have htc_u : 0 < t * c + u := add_pos (mul_pos ht0 hc_pos) hu
        have hAu_ge : (Au - ((t * c + u : ℝ) : ℂ) • 1).PosSemidef := by
          have heq : Au - ((t * c + u : ℝ) : ℂ) • 1 = σt - ((t * c : ℝ) : ℂ) • 1 := by
            ext i j; simp only [Au, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
            push_cast; ring
          rw [heq]; exact hσt_ge
        have h1 := inv_antitone_strictlyPos
          (posSemidef_add_smul_one_strictlyPos Matrix.PosSemidef.zero htc_u)
          (posSemidef_add_smul_one_strictlyPos hσt_pos.posSemidef hu)
          (by simpa [Au, zero_add] using hAu_ge)
        have hinv1 : matFunc (fun x => x⁻¹) (0 + ((t * c + u : ℝ) : ℂ) • (1 : Matrix (A × B) (A × B) ℂ)) =
            (((t * c + u)⁻¹ : ℝ) : ℂ) • 1 := by
          rw [zero_add]
          have h1H : (((t * c + u : ℝ) : ℂ) • (1 : Matrix (A × B) (A × B) ℂ)).IsHermitian := by
            simp [Matrix.IsHermitian]
          rw [matFunc_eq_of_isHermitian _ h1H]
          have hspec : ∀ j, h1H.eigenvalues j = t * c + u := fun j => by
            have hv := eigenvec_mulVec h1H j
            have hnorm := eigenvec_norm_one h1H j
            have hnz : (fun i => (h1H.eigenvectorUnitary : Matrix (A × B) (A × B) ℂ) i j) ≠ 0 := by
              intro h0; rw [h0] at hnorm; simp [vecNormSq] at hnorm
            obtain ⟨i, hi⟩ := Function.ne_iff.mp hnz
            have hi' := congrFun hv i
            simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at hi'
            exact_mod_cast mul_right_cancel₀ hi hi'.symm
          have hdiag : Matrix.diagonal (fun j => (((h1H.eigenvalues j)⁻¹ : ℝ) : ℂ)) =
              (((t * c + u)⁻¹ : ℝ) : ℂ) • 1 := by
            ext i j; by_cases h : i = j
            · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
                smul_eq_mul, mul_one, hspec i]
            · simp [h]
          rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
            mul_eq_one_comm.mp (eigenvectorUnitary_mul_left h1H)]
        have hinv2 : matFunc (fun x => x⁻¹) Au = Ai := by
          have hAu_inv := matFunc_inv_mul (posSemidef_add_smul_one_strictlyPos hσt_pos.posSemidef hu)
          calc matFunc (fun x => x⁻¹) Au = matFunc (fun x => x⁻¹) Au * (Au * Ai) := by rw [hAu_Ai, Matrix.mul_one]
            _ = (matFunc (fun x => x⁻¹) Au * Au) * Ai := by rw [Matrix.mul_assoc]
            _ = Ai := by rw [hAu_inv.2, Matrix.one_mul]
        rwa [hinv1, hinv2] at h1
      -- Trace of product of PSD matrices is nonnegative
      have hpsd_tr_mul : ∀ {X Y : Matrix (A × B) (A × B) ℂ}, X.PosSemidef → Y.PosSemidef → 0 ≤ (X * Y).trace.re := by
        intro X Y hX hY
        have hYH := hY.isHermitian
        have hYeq : Y = matFunc (id : ℝ → ℝ) Y := by
          rw [matFunc_eq_of_isHermitian _ hYH]; exact spectral_decomp_mat hYH
        rw [hYeq, trace_mul_matFunc_re (id : ℝ → ℝ) X hYH]
        refine Finset.sum_nonneg fun j _ => ?_
        set UY : Matrix (A × B) (A × B) ℂ := (hYH.eigenvectorUnitary : Matrix (A × B) (A × B) ℂ)
        have hq : ((UYᴴ * X * UY) j j).re =
            (star (fun i => UY i j) ⬝ᵥ X.mulVec (fun i => UY i j)).re := by
          congr 1
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
            Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        change ((UYᴴ * X * UY) j j).re * hYH.eigenvalues j ≥ 0
        rw [hq]
        exact mul_nonneg (hX.re_dotProduct_nonneg _) (hY.eigenvalues_nonneg j)
      have hAiM : (Ai * M).trace.re ≤ (t * c + u)⁻¹ * M.trace.re := by
        have hnn := hpsd_tr_mul hAi_le hM_psd
        rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, Matrix.smul_mul, Matrix.one_mul,
          Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at hnn
        linarith
      -- Bound `M.trace.re = Tr((fB u * r * fB u) * Δ²) ≤ (sMin + u)⁻² * Tr(Δ²) = (sMin + u)⁻² * C`
      have hM_tr : M.trace.re ≤ (sMin + u)⁻¹ ^ 2 * C := by
        have hM_cyc : M.trace = ((fB u * r * fB u) * (Δ * Δ)).trace := by
          dsimp [M]
          calc (Δ * fB u * r * fB u * Δ).trace
              = (Δ * (Δ * fB u * r * fB u)).trace := Matrix.trace_mul_comm _ _
            _ = ((Δ * Δ) * (fB u * r * fB u)).trace := by simp only [Matrix.mul_assoc]
            _ = ((fB u * r * fB u) * (Δ * Δ)).trace := Matrix.trace_mul_comm _ _
        -- `r ≤ 1` (density matrix has eigenvalues ≤ 1)
        have hr_le_one : ((1 : Matrix (A × B) (A × B) ℂ) - r).PosSemidef := by
          have hrH := hr.1.isHermitian
          let Ur : Matrix (A × B) (A × B) ℂ := hrH.eigenvectorUnitary
          have hUr' := mul_eq_one_comm.mp (eigenvectorUnitary_mul_left hrH)
          have heig_le : ∀ j, hrH.eigenvalues j ≤ 1 := fun j => by
            have hsum : ∑ i, hrH.eigenvalues i = 1 := by
              have h1 : (∑ i, (hrH.eigenvalues i : ℂ)) = r.trace := by
                conv_rhs => rw [spectral_decomp_mat hrH]
                rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, eigenvectorUnitary_mul_left hrH, Matrix.one_mul]
                simp [Matrix.trace, Matrix.diag]
              rw [hr.2] at h1
              have h2 := congrArg Complex.re h1
              simpa [Complex.re_sum] using h2
            calc hrH.eigenvalues j ≤ ∑ i, hrH.eigenvalues i :=
                  Finset.single_le_sum (fun i _ => hr.1.eigenvalues_nonneg i) (Finset.mem_univ j)
              _ = 1 := hsum
          have heq : 1 - r = Ur * Matrix.diagonal (fun j => ((1 - hrH.eigenvalues j : ℝ) : ℂ)) * Urᴴ := by
            calc 1 - r = Ur * Urᴴ - Ur * Matrix.diagonal (fun j => (hrH.eigenvalues j : ℂ)) * Urᴴ := by
                  rw [hUr', ← spectral_decomp_mat hrH]
              _ = Ur * Matrix.diagonal (fun _ : A × B => (1 : ℂ)) * Urᴴ -
                  Ur * Matrix.diagonal (fun j => (hrH.eigenvalues j : ℂ)) * Urᴴ := by
                  simp [Matrix.diagonal_one]
              _ = Ur * Matrix.diagonal (fun j => ((1 - hrH.eigenvalues j : ℝ) : ℂ)) * Urᴴ := by
                  rw [← Matrix.sub_mul, ← Matrix.mul_sub]
                  congr 2; ext i j; by_cases h : i = j <;> simp [h]
          rw [heq]
          exact (Matrix.PosSemidef.diagonal fun j =>
            Complex.zero_le_real.mpr (by linarith [heig_le j])).mul_mul_conjTranspose_same Ur
        -- Hence `fB u * r * fB u ≤ fB u * fB u ≤ (sMin + u)⁻² • 1`
        have hfBrfB_le : ((((sMin + u)⁻¹ ^ 2 : ℝ) : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) -
            fB u * r * fB u).PosSemidef := by
          have h1 : (fB u * fB u - fB u * r * fB u).PosSemidef := by
            have heq : fB u * fB u - fB u * r * fB u = fB u * (1 - r) * (fB u)ᴴ := by
              rw [hfB_herm.eq]; noncomm_ring
            rw [heq]; exact hr_le_one.mul_mul_conjTranspose_same _
          have h2 : ((((sMin + u)⁻¹ ^ 2 : ℝ) : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) -
              fB u * fB u).PosSemidef := by
            dsimp [fB]; rw [matFunc_mul_matFunc _ _ hσrH, matFunc_eq_of_isHermitian _ hσrH]
            have hUσ' := mul_eq_one_comm.mp (eigenvectorUnitary_mul_left hσrH)
            have h1eq : (((sMin + u)⁻¹ ^ 2 : ℝ) : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) =
                (hσrH.eigenvectorUnitary : Matrix _ _ ℂ) *
                  Matrix.diagonal (fun _ : A × B => (((sMin + u)⁻¹ ^ 2 : ℝ) : ℂ)) *
                  (hσrH.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
              rw [show Matrix.diagonal (fun _ : A × B => (((sMin + u)⁻¹ ^ 2 : ℝ) : ℂ)) =
                  (((sMin + u)⁻¹ ^ 2 : ℝ) : ℂ) • 1 by ext i j; by_cases h : i = j <;> simp [h]]
              rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUσ']
            have hsub_eq : (((sMin + u)⁻¹ ^ 2 : ℝ) : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) -
                (hσrH.eigenvectorUnitary : Matrix _ _ ℂ) *
                  Matrix.diagonal (fun j => (((if 0 < hσrH.eigenvalues j then (hσrH.eigenvalues j + u)⁻¹ else 0) *
                    (if 0 < hσrH.eigenvalues j then (hσrH.eigenvalues j + u)⁻¹ else 0) : ℝ) : ℂ)) *
                  (hσrH.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ =
                (hσrH.eigenvectorUnitary : Matrix _ _ ℂ) *
                  Matrix.diagonal (fun j => (((sMin + u)⁻¹ ^ 2 -
                    (if 0 < hσrH.eigenvalues j then (hσrH.eigenvalues j + u)⁻¹ else 0) ^ 2 : ℝ) : ℂ)) *
                  (hσrH.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
              rw [h1eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
              congr 2; ext i j; by_cases h : i = j
              · subst h; simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq]; push_cast; ring
              · simp [h]
            have hdiag_psd : (Matrix.diagonal fun j =>
                (((sMin + u)⁻¹ ^ 2 - (if 0 < hσrH.eigenvalues j then (hσrH.eigenvalues j + u)⁻¹ else 0) ^ 2 : ℝ) : ℂ)).PosSemidef := by
              refine Matrix.PosSemidef.diagonal fun j => Complex.zero_le_real.mpr ?_
              by_cases hp : 0 < hσrH.eigenvalues j
              · simp only [hp, ↓reduceIte]
                have hle : (hσrH.eigenvalues j + u)⁻¹ ≤ (sMin + u)⁻¹ :=
                  inv_anti₀ (add_pos hsMin_pos hu) (by linarith [hsMin_le j hp])
                have hnn : 0 ≤ (hσrH.eigenvalues j + u)⁻¹ := inv_nonneg.mpr (add_pos hp hu).le
                nlinarith
              · simp only [hp, ↓reduceIte, zero_pow two_ne_zero, sub_zero]; positivity
            have hconj := hdiag_psd.mul_mul_conjTranspose_same
              (hσrH.eigenvectorUnitary : Matrix (A × B) (A × B) ℂ)
            exact hsub_eq.symm ▸ hconj
          have heq : (((sMin + u)⁻¹ ^ 2 : ℝ) : ℂ) • 1 - fB u * r * fB u =
              ((((sMin + u)⁻¹ ^ 2 : ℝ) : ℂ) • 1 - fB u * fB u) + (fB u * fB u - fB u * r * fB u) := by abel
          rw [heq]; exact h2.add h1
        have hnn := hpsd_tr_mul hfBrfB_le hΔ2_psd
        rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, Matrix.smul_mul, Matrix.one_mul,
          Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, ← hM_cyc] at hnn
        linarith
      have hprod_le : (Ai * M).trace.re ≤ C * ((sMin + u)⁻¹ ^ 2 * (t * c + u)⁻¹) := by
        have htc_u_pos : 0 < (t * c + u)⁻¹ := inv_pos.mpr (add_pos (mul_pos ht0 hc_pos) hu)
        calc (Ai * M).trace.re ≤ (t * c + u)⁻¹ * M.trace.re := hAiM
          _ ≤ (t * c + u)⁻¹ * ((sMin + u)⁻¹ ^ 2 * C) := mul_le_mul_of_nonneg_left hM_tr htc_u_pos.le
          _ = C * ((sMin + u)⁻¹ ^ 2 * (t * c + u)⁻¹) := by ring
      have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
      nlinarith
    -- Integrate `hptwise` over `u ∈ [0, R]` for any `R > 1` and let `R → ∞`!
    have hR_bound : ∀ R : ℝ, 1 < R →
        (r * matFunc (fun x => Real.log (x + R) - Real.log x) σt -
         r * matFunc (fun x => if 0 < x then Real.log (x + R) - Real.log x else 0) σr).trace.re ≤
          t * (r * matFunc (fun x => if 0 < x then x⁻¹ - (x + R)⁻¹ else 0) σr * Δ).trace.re +
          t ^ 2 * C * (sMin⁻¹ ^ 2 * (1 + Real.log (1 + (t * c)⁻¹)) + 1) := by
      intro R hR
      have hR0 : 0 < R := by linarith
      rw [← hint_exact R hR0]
      -- LHS integrand is continuous on `[0, R]`, RHS integrand is continuous on `[0, R]`
      let U_t : Matrix (A × B) (A × B) ℂ := hσtH.eigenvectorUnitary
      let U_r : Matrix (A × B) (A × B) ℂ := hσrH.eigenvectorUnitary
      have hint_L : IntervalIntegrable (fun u => (r * (fA u - fB u)).trace.re) volume 0 R := by
        -- Same spectral decomposition as in `hint_exact`
        have hcont : ContinuousOn (fun u => (r * (fA u - fB u)).trace.re) (Set.uIcc 0 R) := by
          have heq : ∀ u, (r * (fA u - fB u)).trace.re =
              (∑ j, ((U_tᴴ * r * U_t) j j).re * (hσtH.eigenvalues j + u)⁻¹) -
              (∑ j, ((U_rᴴ * r * U_r) j j).re * (if 0 < hσrH.eigenvalues j then (hσrH.eigenvalues j + u)⁻¹ else 0)) := by
            intro u; rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
            congr 1
            · exact trace_mul_matFunc_re _ r hσtH
            · exact trace_mul_matFunc_re _ r hσrH
          simp_rw [heq]
          refine ContinuousOn.sub (continuousOn_sum_finset fun j _ => ContinuousOn.mul continuousOn_const
            (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun u hu => by
              rw [Set.uIcc_of_le hR0.le] at hu; exact (add_pos_of_pos_of_nonneg (hσt_pos.eigenvalues_pos j) hu.1).ne'))
            (continuousOn_sum_finset fun j _ => ?_)
          by_cases hp : 0 < hσrH.eigenvalues j
          · simp only [hp, ↓reduceIte]
            exact ContinuousOn.mul continuousOn_const
              (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun u hu => by
                rw [Set.uIcc_of_le hR0.le] at hu; exact (add_pos_of_pos_of_nonneg hp hu.1).ne')
          · simp only [hp, ↓reduceIte, mul_zero]; exact continuousOn_const
        exact hcont.intervalIntegrable
      -- Rewrite `(r * fB u * Δ * fB u).trace.re` using `[r, fB u] = 0`!
      have hT1_eq : ∀ u : ℝ, (r * fB u * Δ * fB u).trace.re =
          ∑ j : A × B, ((U_rᴴ * (Δ * r) * U_r) j j).re *
            (if 0 < hσrH.eigenvalues j then (hσrH.eigenvalues j + u)⁻¹ ^ 2 else 0) := fun u => by
        have hcomm_fB : r * fB u = fB u * r := commute_matFunc_of_commute _ hσrH hcomm
        have hcyc : (r * fB u * Δ * fB u).trace = ((Δ * r) * (fB u * fB u)).trace := by
          calc (r * fB u * Δ * fB u).trace
              = (fB u * (r * fB u * Δ)).trace := Matrix.trace_mul_comm _ _
            _ = (fB u * (fB u * r * Δ)).trace := by rw [hcomm_fB]
            _ = ((fB u * fB u) * (r * Δ)).trace := by simp only [Matrix.mul_assoc]
            _ = ((r * Δ) * (fB u * fB u)).trace := Matrix.trace_mul_comm _ _
            _ = ((Δ * r) * (fB u * fB u)).trace := by
                have hcomm2 : r * (fB u * fB u) = (fB u * fB u) * r := by
                  rw [← Matrix.mul_assoc, hcomm_fB, Matrix.mul_assoc, hcomm_fB, ← Matrix.mul_assoc]
                calc ((r * Δ) * (fB u * fB u)).trace
                    = (r * (Δ * (fB u * fB u))).trace := by simp only [Matrix.mul_assoc]
                  _ = ((Δ * (fB u * fB u)) * r).trace := Matrix.trace_mul_comm _ _
                  _ = (Δ * ((fB u * fB u) * r)).trace := by simp only [Matrix.mul_assoc]
                  _ = (Δ * (r * (fB u * fB u))).trace := by rw [← hcomm2]
                  _ = ((Δ * r) * (fB u * fB u)).trace := by simp only [Matrix.mul_assoc]
        rw [hcyc]
        dsimp [fB]; rw [matFunc_mul_matFunc _ _ hσrH, trace_mul_matFunc_re _ (Δ * r) hσrH]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hp : 0 < hσrH.eigenvalues j
        · simp only [hp, ↓reduceIte, sq]; rfl
        · simp [hp]
      have hint_T1 : IntervalIntegrable (fun u => t * (r * fB u * Δ * fB u).trace.re) volume 0 R := by
        simp_rw [hT1_eq]
        refine (intervalIntegrable_sum_finset fun j _ => ?_).const_mul t
        by_cases hp : 0 < hσrH.eigenvalues j
        · simp only [hp, ↓reduceIte]
          exact (ContinuousOn.mul continuousOn_const
            ((ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun u hu => by
              rw [Set.uIcc_of_le hR0.le] at hu; exact (add_pos_of_pos_of_nonneg hp hu.1).ne').pow 2)).intervalIntegrable
        · simp only [hp, ↓reduceIte, mul_zero]; exact intervalIntegrable_const
      have hint_T2 : IntervalIntegrable (fun u => t ^ 2 * C * ((sMin + u)⁻¹ ^ 2 * (t * c + u)⁻¹)) volume 0 R := by
        refine (ContinuousOn.mul continuousOn_const (ContinuousOn.mul
          ((ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun u hu => by
            rw [Set.uIcc_of_le hR0.le] at hu; exact (add_pos_of_pos_of_nonneg hsMin_pos hu.1).ne').pow 2)
          (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun u hu => by
            rw [Set.uIcc_of_le hR0.le] at hu; exact (add_pos_of_pos_of_nonneg (mul_pos ht0 hc_pos) hu.1).ne'))).intervalIntegrable
      have hmono := intervalIntegral.integral_mono_ae_restrict hR0.le hint_L (hint_T1.add hint_T2)
        (by
          rw [Filter.EventuallyLE, ← Measure.restrict_congr_set Ioc_ae_eq_Icc]
          exact MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => hptwise u hu.1)
      rw [intervalIntegral.integral_add hint_T1 hint_T2] at hmono
      -- Evaluate `∫_0^R (Term 1)`
      have hT1_eval : (∫ u in (0 : ℝ)..R, t * (r * fB u * Δ * fB u).trace.re) =
          t * (r * matFunc (fun x => if 0 < x then x⁻¹ - (x + R)⁻¹ else 0) σr * Δ).trace.re := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        simp_rw [hT1_eq]
        have hint_j : ∀ j ∈ Finset.univ, IntervalIntegrable
            (fun u => ((U_rᴴ * (Δ * r) * U_r) j j).re *
              (if 0 < hσrH.eigenvalues j then (hσrH.eigenvalues j + u)⁻¹ ^ 2 else 0)) volume 0 R := fun j _ => by
          by_cases hp : 0 < hσrH.eigenvalues j
          · simp only [hp, ↓reduceIte]
            exact (ContinuousOn.mul continuousOn_const
              ((ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun u hu => by
                rw [Set.uIcc_of_le hR0.le] at hu; exact (add_pos_of_pos_of_nonneg hp hu.1).ne').pow 2)).intervalIntegrable
          · simp only [hp, ↓reduceIte, mul_zero]; exact intervalIntegrable_const
        rw [integral_sum_finset hint_j]
        have hinv_sq : ∀ a : ℝ, 0 < a → (∫ u in (0 : ℝ)..R, (a + u)⁻¹ ^ 2) = a⁻¹ - (a + R)⁻¹ := fun a ha => by
          have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) R,
              HasDerivAt (fun x => -(a + x)⁻¹) ((a + u)⁻¹ ^ 2) u := fun u hu => by
            rw [Set.uIcc_of_le hR0.le] at hu
            have hne : a + u ≠ 0 := (add_pos_of_pos_of_nonneg ha hu.1).ne'
            have h1 : HasDerivAt (fun x => -(a + x)⁻¹) (-( -(1 : ℝ) / (a + u) ^ 2)) u := by
              have h0 := (((hasDerivAt_id u).const_add a).inv hne).neg
              simpa [Pi.neg_def, Pi.inv_def] using h0
            have heq : -(-(1 : ℝ) / (a + u) ^ 2) = (a + u)⁻¹ ^ 2 := by field_simp [hne]
            rwa [heq] at h1
          have hcont : ContinuousOn (fun u => (a + u)⁻¹ ^ 2) (Set.uIcc (0 : ℝ) R) :=
            (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun u hu => by
              rw [Set.uIcc_of_le hR0.le] at hu; exact (add_pos_of_pos_of_nonneg ha hu.1).ne').pow 2
          have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
          rw [h2, add_zero]; ring
        have heval_j : ∀ j, (∫ u in (0 : ℝ)..R, ((U_rᴴ * (Δ * r) * U_r) j j).re *
              (if 0 < hσrH.eigenvalues j then (hσrH.eigenvalues j + u)⁻¹ ^ 2 else 0)) =
            ((U_rᴴ * (Δ * r) * U_r) j j).re *
              (if 0 < hσrH.eigenvalues j then (hσrH.eigenvalues j)⁻¹ - (hσrH.eigenvalues j + R)⁻¹ else 0) := fun j => by
          by_cases hp : 0 < hσrH.eigenvalues j
          · simp only [hp, ↓reduceIte, intervalIntegral.integral_const_mul, hinv_sq _ hp]
          · simp [hp]
        simp_rw [heval_j]
        have hcyc : (r * matFunc (fun x => if 0 < x then x⁻¹ - (x + R)⁻¹ else 0) σr * Δ).trace =
            ((Δ * r) * matFunc (fun x => if 0 < x then x⁻¹ - (x + R)⁻¹ else 0) σr).trace := by
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
        rw [show (r * matFunc (fun x => if 0 < x then x⁻¹ - (x + R)⁻¹ else 0) σr * Δ).trace.re =
            ((Δ * r) * matFunc (fun x => if 0 < x then x⁻¹ - (x + R)⁻¹ else 0) σr).trace.re from congrArg Complex.re hcyc]
        dsimp only [U_r]
        exact (trace_mul_matFunc_re (fun x => if 0 < x then x⁻¹ - (x + R)⁻¹ else 0) (Δ * r) hσrH).symm
      -- Bound `∫_0^R (sMin + u)⁻² (t c + u)⁻¹ du ≤ sMin⁻² (1 + log(1 + (tc)⁻¹)) + 1`
      have hT2_bound : (∫ u in (0 : ℝ)..R, (sMin + u)⁻¹ ^ 2 * (t * c + u)⁻¹) ≤
          sMin⁻¹ ^ 2 * (1 + Real.log (1 + (t * c)⁻¹)) + 1 := by
        have hsplit : (∫ u in (0 : ℝ)..R, (sMin + u)⁻¹ ^ 2 * (t * c + u)⁻¹) =
            (∫ u in (0 : ℝ)..1, (sMin + u)⁻¹ ^ 2 * (t * c + u)⁻¹) +
            (∫ u in (1 : ℝ)..R, (sMin + u)⁻¹ ^ 2 * (t * c + u)⁻¹) := by
          have hint1 : IntervalIntegrable (fun u => (sMin + u)⁻¹ ^ 2 * (t * c + u)⁻¹) volume 0 1 :=
            (ContinuousOn.mul
              ((ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun u hu => by
                rw [Set.uIcc_of_le zero_le_one] at hu; exact (add_pos_of_pos_of_nonneg hsMin_pos hu.1).ne').pow 2)
              (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun u hu => by
                rw [Set.uIcc_of_le zero_le_one] at hu; exact (add_pos_of_pos_of_nonneg (mul_pos ht0 hc_pos) hu.1).ne')).intervalIntegrable
          have hint2 : IntervalIntegrable (fun u => (sMin + u)⁻¹ ^ 2 * (t * c + u)⁻¹) volume 1 R :=
            (ContinuousOn.mul
              ((ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun u hu => by
                rw [Set.uIcc_of_le hR.le] at hu; exact (add_pos_of_pos_of_nonneg hsMin_pos (le_trans zero_le_one hu.1)).ne').pow 2)
              (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun u hu => by
                rw [Set.uIcc_of_le hR.le] at hu; exact (add_pos_of_pos_of_nonneg (mul_pos ht0 hc_pos) (le_trans zero_le_one hu.1)).ne')).intervalIntegrable
          exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
        rw [hsplit]
        -- On `[0, 1]`: `(sMin + u)⁻² ≤ sMin⁻²`, and `∫_0^1 (tc + u)⁻¹ du = log(1 + (tc)⁻¹)`
        have hpart1 : (∫ u in (0 : ℝ)..1, (sMin + u)⁻¹ ^ 2 * (t * c + u)⁻¹) ≤
            sMin⁻¹ ^ 2 * Real.log (1 + (t * c)⁻¹) := by
          have hle1 : (∫ u in (0 : ℝ)..1, (sMin + u)⁻¹ ^ 2 * (t * c + u)⁻¹) ≤
              ∫ u in (0 : ℝ)..1, sMin⁻¹ ^ 2 * (t * c + u)⁻¹ := by
            refine intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun u hu => ?_
            · exact (ContinuousOn.mul
                ((ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun u hu => by
                  rw [Set.uIcc_of_le zero_le_one] at hu; exact (add_pos_of_pos_of_nonneg hsMin_pos hu.1).ne').pow 2)
                (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun u hu => by
                  rw [Set.uIcc_of_le zero_le_one] at hu; exact (add_pos_of_pos_of_nonneg (mul_pos ht0 hc_pos) hu.1).ne')).intervalIntegrable
            · exact (ContinuousOn.mul continuousOn_const
                (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun u hu => by
                  rw [Set.uIcc_of_le zero_le_one] at hu; exact (add_pos_of_pos_of_nonneg (mul_pos ht0 hc_pos) hu.1).ne')).intervalIntegrable
            · have hinv_le : (sMin + u)⁻¹ ≤ sMin⁻¹ := inv_anti₀ hsMin_pos (by linarith [hu.1])
              have hinv_nn : 0 ≤ (sMin + u)⁻¹ := inv_nonneg.mpr (by linarith [hu.1])
              have htc_nn : 0 ≤ (t * c + u)⁻¹ := inv_nonneg.mpr (add_pos_of_pos_of_nonneg (mul_pos ht0 hc_pos) hu.1).le
              exact mul_le_mul_of_nonneg_right (by nlinarith) htc_nn
          have heval1 : (∫ u in (0 : ℝ)..1, (t * c + u)⁻¹) = Real.log (1 + (t * c)⁻¹) := by
            have htc := mul_pos ht0 hc_pos
            have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x => Real.log (t * c + x)) (t * c + u)⁻¹ u := fun u hu => by
              rw [Set.uIcc_of_le zero_le_one] at hu
              simpa using ((hasDerivAt_id u).const_add (t * c)).log (add_pos_of_pos_of_nonneg htc hu.1).ne'
            have hcont : ContinuousOn (fun u => (t * c + u)⁻¹) (Set.uIcc (0 : ℝ) 1) :=
              ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun u hu => by
                rw [Set.uIcc_of_le zero_le_one] at hu; exact (add_pos_of_pos_of_nonneg htc hu.1).ne'
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable,
              add_zero, ← Real.log_div (add_pos htc one_pos).ne' htc.ne']
            congr 1; field_simp [htc.ne']
          rw [intervalIntegral.integral_const_mul, heval1] at hle1
          exact hle1
        -- On `[1, R]`: `(sMin + u)⁻² (tc + u)⁻¹ ≤ u⁻²`, and `∫_1^R u⁻² du = 1 - R⁻¹ ≤ 1`
        have hpart2 : (∫ u in (1 : ℝ)..R, (sMin + u)⁻¹ ^ 2 * (t * c + u)⁻¹) ≤ 1 := by
          have hle2 : (∫ u in (1 : ℝ)..R, (sMin + u)⁻¹ ^ 2 * (t * c + u)⁻¹) ≤
              ∫ u in (1 : ℝ)..R, u⁻¹ ^ 2 := by
            refine intervalIntegral.integral_mono_on hR.le ?_ ?_ fun u hu => ?_
            · exact (ContinuousOn.mul
                ((ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun u hu => by
                  rw [Set.uIcc_of_le hR.le] at hu; exact (add_pos_of_pos_of_nonneg hsMin_pos (le_trans zero_le_one hu.1)).ne').pow 2)
                (ContinuousOn.inv₀ (continuousOn_const.add continuousOn_id) fun u hu => by
                  rw [Set.uIcc_of_le hR.le] at hu; exact (add_pos_of_pos_of_nonneg (mul_pos ht0 hc_pos) (le_trans zero_le_one hu.1)).ne')).intervalIntegrable
            · exact ((ContinuousOn.inv₀ continuousOn_id fun u hu => by
                rw [Set.uIcc_of_le hR.le] at hu; exact (lt_of_lt_of_le zero_lt_one hu.1).ne').pow 2).intervalIntegrable
            · have hu1 : 1 ≤ u := hu.1
              have hu_pos : 0 < u := by linarith
              have h1 : (sMin + u)⁻¹ ≤ u⁻¹ := inv_anti₀ hu_pos (by linarith)
              have h2 : (t * c + u)⁻¹ ≤ 1 := by
                rw [inv_le_one₀ (add_pos (mul_pos ht0 hc_pos) hu_pos)]; linarith [mul_pos ht0 hc_pos]
              have hnn1 : 0 ≤ (sMin + u)⁻¹ := inv_nonneg.mpr (by linarith)
              have hnn2 : 0 ≤ (t * c + u)⁻¹ := inv_nonneg.mpr (by linarith [mul_pos ht0 hc_pos])
              calc (sMin + u)⁻¹ ^ 2 * (t * c + u)⁻¹ ≤ u⁻¹ ^ 2 * 1 :=
                    mul_le_mul (by nlinarith) h2 hnn2 (sq_nonneg _)
                _ = u⁻¹ ^ 2 := mul_one _
          have heval2 : (∫ u in (1 : ℝ)..R, u⁻¹ ^ 2) = 1 - R⁻¹ := by
            have hderiv : ∀ u ∈ Set.uIcc (1 : ℝ) R, HasDerivAt (fun x => -x⁻¹) (u⁻¹ ^ 2) u := fun u hu => by
              rw [Set.uIcc_of_le hR.le] at hu
              have hne : u ≠ 0 := (lt_of_lt_of_le zero_lt_one hu.1).ne'
              have h1 := (hasDerivAt_inv hne).neg
              convert h1 using 1; field_simp [hne]
            have hcont : ContinuousOn (fun u => u⁻¹ ^ 2) (Set.uIcc (1 : ℝ) R) :=
              (ContinuousOn.inv₀ continuousOn_id fun u hu => by
                rw [Set.uIcc_of_le hR.le] at hu; exact (lt_of_lt_of_le zero_lt_one hu.1).ne').pow 2
            have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
            rw [h, inv_one]; ring
          rw [heval2] at hle2
          linarith [inv_pos.mpr hR0]
        have hs2_nn : 0 ≤ sMin⁻¹ ^ 2 := sq_nonneg _
        linarith
      rw [hT1_eval, intervalIntegral.integral_const_mul] at hmono
      have hmul_nn : 0 ≤ t ^ 2 * C := mul_nonneg (sq_nonneg t) hC_nn
      nlinarith
    -- Pass `R → ∞` in `hR_bound`:
    -- LHS → `(r * matFunc ln σr - r * matFunc ln σt).trace.re ≥ 0`
    -- RHS → `t * (r * moorePenrose σr * Δ).trace.re + t² C (...) = t * (1 - (Kr * σε).trace.re) + t² C (...)`
    have hL_tend : Tendsto (fun R : ℝ =>
        (r * matFunc (fun x => Real.log (x + R) - Real.log x) σt -
         r * matFunc (fun x => if 0 < x then Real.log (x + R) - Real.log x else 0) σr).trace.re)
        atTop (𝓝 (r * matFunc (fun x => if 0 < x then Real.log x else 0) σr -
          r * matFunc (fun x => if 0 < x then Real.log x else 0) σt).trace.re) := by
      let U_t : Matrix (A × B) (A × B) ℂ := hσtH.eigenvectorUnitary
      let U_r : Matrix (A × B) (A × B) ℂ := hσrH.eigenvectorUnitary
      have htr_r_t : ∑ j, ((U_tᴴ * r * U_t) j j).re = 1 := by
        have h1 : (∑ j, (U_tᴴ * r * U_t) j j) = r.trace := by
          calc (∑ j, (U_tᴴ * r * U_t) j j) = (U_tᴴ * r * U_t).trace := rfl
            _ = (U_t * (U_tᴴ * r)).trace := Matrix.trace_mul_comm _ _
            _ = ((U_t * U_tᴴ) * r).trace := by rw [Matrix.mul_assoc]
            _ = r.trace := by rw [mul_eq_one_comm.mp (eigenvectorUnitary_mul_left hσtH), Matrix.one_mul]
        rw [← Complex.re_sum, h1, hr.2, Complex.one_re]
      have htr_r_r : ∑ j, (if 0 < hσrH.eigenvalues j then ((U_rᴴ * r * U_r) j j).re else 0) = 1 := by
        have h1 : (r * P).trace.re = ∑ j, ((U_rᴴ * r * U_r) j j).re * (if 0 < hσrH.eigenvalues j then (1 : ℝ) else 0) :=
          trace_mul_matFunc_re (fun x => if 0 < x then 1 else 0) r hσrH
        rw [hrP, hr.2, Complex.one_re] at h1
        rw [h1]
        dsimp only [U_r]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hp : 0 < hσrH.eigenvalues j <;> simp [hp]
      have hlog_shift : ∀ a : ℝ, 0 < a →
          Tendsto (fun R : ℝ => Real.log (a + R) - Real.log R) atTop (𝓝 0) := fun a ha => by
        have h1 : ∀ᶠ R : ℝ in atTop, Real.log (a + R) - Real.log R = Real.log (1 + a / R) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
          rw [← Real.log_div (add_pos ha hR).ne' hR.ne']
          congr 1; field_simp [hR.ne']; ring
        refine Tendsto.congr' (h1.mono fun _ h => h.symm) ?_
        have hdiv : Tendsto (fun R : ℝ => 1 + a / R) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop tendsto_id)
        have hcomp := (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
        simpa [Function.comp_def, Real.log_one] using hcomp
      have hrewrite : ∀ᶠ R : ℝ in atTop,
          (r * matFunc (fun x => Real.log (x + R) - Real.log x) σt -
           r * matFunc (fun x => if 0 < x then Real.log (x + R) - Real.log x else 0) σr).trace.re =
          (r * matFunc (fun x => if 0 < x then Real.log x else 0) σr -
           r * matFunc (fun x => if 0 < x then Real.log x else 0) σt).trace.re +
          (∑ j, ((U_tᴴ * r * U_t) j j).re * (Real.log (hσtH.eigenvalues j + R) - Real.log R)) -
          (∑ j, (if 0 < hσrH.eigenvalues j then ((U_rᴴ * r * U_r) j j).re * (Real.log (hσrH.eigenvalues j + R) - Real.log R) else 0)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
        have hdiag_t : ∀ f : ℝ → ℝ, (r * matFunc f σt).trace.re =
            ∑ j, ((U_tᴴ * r * U_t) j j).re * f (hσtH.eigenvalues j) := fun f =>
          trace_mul_matFunc_re f r hσtH
        have hdiag_r : ∀ f : ℝ → ℝ, (r * matFunc f σr).trace.re =
            ∑ j, ((U_rᴴ * r * U_r) j j).re * f (hσrH.eigenvalues j) := fun f =>
          trace_mul_matFunc_re f r hσrH
        rw [Matrix.trace_sub, Complex.sub_re, Matrix.trace_sub, Complex.sub_re,
          hdiag_t, hdiag_r, hdiag_r, hdiag_t]
        have hA_split : ∑ j, ((U_tᴴ * r * U_t) j j).re * (Real.log (hσtH.eigenvalues j + R) - Real.log (hσtH.eigenvalues j)) =
            Real.log R + (∑ j, ((U_tᴴ * r * U_t) j j).re * (Real.log (hσtH.eigenvalues j + R) - Real.log R)) -
            (∑ j, ((U_tᴴ * r * U_t) j j).re * (if 0 < hσtH.eigenvalues j then Real.log (hσtH.eigenvalues j) else 0)) := by
          have h1 : ∑ j, ((U_tᴴ * r * U_t) j j).re * (Real.log (hσtH.eigenvalues j + R) - Real.log (hσtH.eigenvalues j)) =
              (∑ j, ((U_tᴴ * r * U_t) j j).re * Real.log R) +
              (∑ j, ((U_tᴴ * r * U_t) j j).re * (Real.log (hσtH.eigenvalues j + R) - Real.log R)) -
              (∑ j, ((U_tᴴ * r * U_t) j j).re * (if 0 < hσtH.eigenvalues j then Real.log (hσtH.eigenvalues j) else 0)) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by simp [hσt_pos.eigenvalues_pos j]; ring
          rw [h1, ← Finset.sum_mul, htr_r_t, one_mul]
        have hB_split : ∑ j, ((U_rᴴ * r * U_r) j j).re * (if 0 < hσrH.eigenvalues j then Real.log (hσrH.eigenvalues j + R) - Real.log (hσrH.eigenvalues j) else 0) =
            Real.log R + (∑ j, if 0 < hσrH.eigenvalues j then ((U_rᴴ * r * U_r) j j).re * (Real.log (hσrH.eigenvalues j + R) - Real.log R) else 0) -
            (∑ j, ((U_rᴴ * r * U_r) j j).re * (if 0 < hσrH.eigenvalues j then Real.log (hσrH.eigenvalues j) else 0)) := by
          have h1 : ∑ j, ((U_rᴴ * r * U_r) j j).re * (if 0 < hσrH.eigenvalues j then Real.log (hσrH.eigenvalues j + R) - Real.log (hσrH.eigenvalues j) else 0) =
              (∑ j, (if 0 < hσrH.eigenvalues j then ((U_rᴴ * r * U_r) j j).re else 0) * Real.log R) +
              (∑ j, if 0 < hσrH.eigenvalues j then ((U_rᴴ * r * U_r) j j).re * (Real.log (hσrH.eigenvalues j + R) - Real.log R) else 0) -
              (∑ j, ((U_rᴴ * r * U_r) j j).re * (if 0 < hσrH.eigenvalues j then Real.log (hσrH.eigenvalues j) else 0)) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by by_cases hp : 0 < hσrH.eigenvalues j <;> simp [hp]; ring
          rw [h1, ← Finset.sum_mul, htr_r_r, one_mul]
        rw [hA_split, hB_split]; ring
      refine Tendsto.congr' (hrewrite.mono fun _ h => h.symm) ?_
      have ht1 : Tendsto (fun R : ℝ => ∑ j, ((U_tᴴ * r * U_t) j j).re * (Real.log (hσtH.eigenvalues j + R) - Real.log R)) atTop (𝓝 0) := by
        simpa using tendsto_sum_finset (s := (Finset.univ : Finset (A × B)))
          (f := fun j R => ((U_tᴴ * r * U_t) j j).re * (Real.log (hσtH.eigenvalues j + R) - Real.log R))
          (a := fun _ => (0 : ℝ))
          fun j _ => by simpa using (hlog_shift _ (hσt_pos.eigenvalues_pos j)).const_mul ((U_tᴴ * r * U_t) j j).re
      have ht2 : Tendsto (fun R : ℝ => ∑ j, if 0 < hσrH.eigenvalues j then ((U_rᴴ * r * U_r) j j).re * (Real.log (hσrH.eigenvalues j + R) - Real.log R) else 0) atTop (𝓝 0) := by
        simpa using tendsto_sum_finset (s := (Finset.univ : Finset (A × B)))
          (f := fun j R => if 0 < hσrH.eigenvalues j then ((U_rᴴ * r * U_r) j j).re * (Real.log (hσrH.eigenvalues j + R) - Real.log R) else 0)
          (a := fun _ => (0 : ℝ))
          fun j _ => by
            by_cases hp : 0 < hσrH.eigenvalues j
            · simp only [hp, ↓reduceIte]; simpa using (hlog_shift _ hp).const_mul ((U_rᴴ * r * U_r) j j).re
            · simp only [hp, ↓reduceIte]; exact tendsto_const_nhds
      simpa using (tendsto_const_nhds.add ht1).sub ht2
    have hR_tend : Tendsto (fun R : ℝ =>
        t * (r * matFunc (fun x => if 0 < x then x⁻¹ - (x + R)⁻¹ else 0) σr * Δ).trace.re)
        atTop (𝓝 (t * (1 - (Kr * σε).trace.re))) := by
      let U_r : Matrix (A × B) (A × B) ℂ := hσrH.eigenvectorUnitary
      have hK_Δ : (r * moorePenrose σr * Δ).trace.re = 1 - (Kr * σε).trace.re := by
        have h1 : r * moorePenrose σr * σr = r := by
          rw [Matrix.mul_assoc]
          have hmp : moorePenrose σr * σr = P := by
            have hσ_id : σr = matFunc (id : ℝ → ℝ) σr := by
              rw [matFunc_eq_of_isHermitian _ hσrH]; exact spectral_decomp_mat hσrH
            calc moorePenrose σr * σr
                = matFunc (fun x => if 0 < x then x⁻¹ else 0) σr * matFunc (id : ℝ → ℝ) σr := by
                  rw [← hσ_id]; rfl
              _ = matFunc (fun x => (if 0 < x then x⁻¹ else 0) * id x) σr := matFunc_mul_matFunc _ _ hσrH
              _ = P := by
                  dsimp [P]; congr 1; ext x; by_cases hp : 0 < x
                  · simp [hp, inv_mul_cancel₀ hp.ne']
                  · simp [hp]
          rw [hmp, hrP]
        dsimp [Δ, Kr]
        rw [Matrix.mul_sub, h1, Matrix.trace_sub, hr.2, Complex.sub_re, Complex.one_re]
      rw [← hK_Δ]
      refine Tendsto.const_mul t ?_
      have hdiag_Δ : ∀ f : ℝ → ℝ, (r * matFunc f σr * Δ).trace.re =
          ∑ j, ((U_rᴴ * (Δ * r) * U_r) j j).re * f (hσrH.eigenvalues j) := fun f => by
        have hcyc : (r * matFunc f σr * Δ).trace = ((Δ * r) * matFunc f σr).trace := by
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
        rw [show (r * matFunc f σr * Δ).trace.re = ((Δ * r) * matFunc f σr).trace.re from congrArg Complex.re hcyc]
        dsimp only [U_r]
        exact trace_mul_matFunc_re f (Δ * r) hσrH
      simp_rw [hdiag_Δ]
      rw [show (r * moorePenrose σr * Δ).trace.re =
          ∑ j, ((U_rᴴ * (Δ * r) * U_r) j j).re * (if 0 < hσrH.eigenvalues j then (hσrH.eigenvalues j)⁻¹ else 0) from
        hdiag_Δ (fun x => if 0 < x then x⁻¹ else 0)]
      exact tendsto_sum_finset (s := (Finset.univ : Finset (A × B))) fun j _ => by
        by_cases hp : 0 < hσrH.eigenvalues j
        · simp only [hp, ↓reduceIte]
          have hinv0 : Tendsto (fun R : ℝ => (hσrH.eigenvalues j + R)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (hσrH.eigenvalues j) tendsto_id)
          have hsub := (tendsto_const_nhds (x := (hσrH.eigenvalues j)⁻¹)).sub hinv0
          simpa [sub_zero] using hsub.const_mul ((U_rᴴ * (Δ * r) * U_r) j j).re
        · simp only [hp, ↓reduceIte, mul_zero]; exact tendsto_const_nhds
    have hlim := le_of_tendsto_of_tendsto hL_tend (hR_tend.add tendsto_const_nhds)
      (eventually_atTop.mpr ⟨2, fun R hR => hR_bound R (by linarith)⟩)
    -- Divide `0 ≤ t * (1 - Tr(Kr σε)) + t² * C * (...)` by `t > 0`
    have hdiv : 0 ≤ t * ((1 - (Kr * σε).trace.re) + t * C * (sMin⁻¹ ^ 2 * (1 + Real.log (1 + (t * c)⁻¹)) + 1)) := by
      linarith
    exact (mul_nonneg_iff_of_pos_left ht0).mp hdiv
  -- Let `t → 0+` in `hC_bound`! Since `t * log(1 + (tc)⁻¹) → 0`, we get `0 ≤ 1 - (Kr * σε).trace.re`!
  obtain ⟨C, _, hC⟩ := hC_bound
  have ht_lim : Tendsto (fun n : ℕ =>
      let t : ℝ := 1 / ((n : ℝ) + 2)
      (1 - (Kr * σε).trace.re) + t * C * (sMin⁻¹ ^ 2 * (1 + Real.log (1 + (t * c)⁻¹)) + 1))
      atTop (𝓝 (1 - (Kr * σε).trace.re)) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_inv_nat_add_two
    -- `t * log(1 + (tc)⁻¹) → 0` because `0 ≤ t * log(1 + (tc)⁻¹) ≤ t * √((tc)⁻¹) = √(t / c) → 0` (using `log(1 + x) ≤ x`? Wait: `log(1 + y) ≤ 2 √y` for `y ≥ 0`!)
    have hlog_zero : Tendsto (fun n : ℕ =>
        (1 / ((n : ℝ) + 2)) * Real.log (1 + ((1 / ((n : ℝ) + 2)) * c)⁻¹)) atTop (𝓝 0) := by
      refine squeeze_zero (g := fun n : ℕ => 2 * Real.sqrt ((1 / ((n : ℝ) + 2)) * (1 + c⁻¹))) (fun n => by
        have ht : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
        exact mul_nonneg ht.le (Real.log_nonneg (by linarith [inv_pos.mpr (mul_pos ht hc_pos)])))
        (fun n => ?_) ?_
      · show (1 / ((n : ℝ) + 2)) * Real.log (1 + ((1 / ((n : ℝ) + 2)) * c)⁻¹) ≤
            2 * Real.sqrt ((1 / ((n : ℝ) + 2)) * (1 + c⁻¹))
        let t : ℝ := 1 / ((n : ℝ) + 2)
        have ht : 0 < t := by positivity
        have hy : 0 < 1 + (t * c)⁻¹ := add_pos one_pos (inv_pos.mpr (mul_pos ht hc_pos))
        -- `Real.log y = 2 * Real.log (√y) ≤ 2 * (√y - 1) ≤ 2 * √y`
        have hlog_sqrt : Real.log (1 + (t * c)⁻¹) ≤ 2 * Real.sqrt (1 + (t * c)⁻¹) := by
          have h1 : Real.log (1 + (t * c)⁻¹) = 2 * Real.log (Real.sqrt (1 + (t * c)⁻¹)) := by
            rw [Real.log_sqrt hy.le]; ring
          rw [h1]
          linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hy)]
        calc t * Real.log (1 + (t * c)⁻¹)
            ≤ t * (2 * Real.sqrt (1 + (t * c)⁻¹)) := mul_le_mul_of_nonneg_left hlog_sqrt ht.le
          _ = 2 * (Real.sqrt t * Real.sqrt t * Real.sqrt (1 + (t * c)⁻¹)) := by
              rw [Real.mul_self_sqrt ht.le]; ring
          _ = 2 * Real.sqrt (t * (t * (1 + (t * c)⁻¹))) := by
              rw [← Real.sqrt_mul ht.le, ← Real.sqrt_mul (mul_nonneg ht.le ht.le), mul_assoc]
          _ ≤ 2 * Real.sqrt (t * (1 + c⁻¹)) := by
              refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
              have ht1 : t ≤ 1 := by dsimp [t]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
              have hsimp : t * (1 + (t * c)⁻¹) = t + c⁻¹ := by field_simp [ht.ne', hc_pos.ne']
              rw [hsimp]
              exact mul_le_mul_of_nonneg_left (by linarith) ht.le
      · have h1 : Tendsto (fun n : ℕ => 2 * Real.sqrt ((1 / ((n : ℝ) + 2)) * (1 + c⁻¹))) atTop (𝓝 (2 * Real.sqrt (0 * (1 + c⁻¹)))) :=
          ((h0.mul tendsto_const_nhds).sqrt).const_mul 2
        simpa using h1
    have hterm : Tendsto (fun n : ℕ =>
        (1 / ((n : ℝ) + 2)) * C * (sMin⁻¹ ^ 2 * (1 + Real.log (1 + ((1 / ((n : ℝ) + 2)) * c)⁻¹)) + 1))
        atTop (𝓝 0) := by
      have heq : ∀ n : ℕ,
          (1 / ((n : ℝ) + 2)) * C * (sMin⁻¹ ^ 2 * (1 + Real.log (1 + ((1 / ((n : ℝ) + 2)) * c)⁻¹)) + 1) =
          (C * (sMin⁻¹ ^ 2 + 1)) * (1 / ((n : ℝ) + 2)) +
          (C * sMin⁻¹ ^ 2) * ((1 / ((n : ℝ) + 2)) * Real.log (1 + ((1 / ((n : ℝ) + 2)) * c)⁻¹)) := fun n => by ring
      simp_rw [heq]
      have hadd := (h0.const_mul (C * (sMin⁻¹ ^ 2 + 1))).add (hlog_zero.const_mul (C * sMin⁻¹ ^ 2))
      simpa [mul_zero, add_zero] using hadd
    simpa using tendsto_const_nhds.add hterm
  have hge := ge_of_tendsto ht_lim (eventually_atTop.mpr ⟨0, fun n _ =>
    hC (1 / ((n : ℝ) + 2)) (by positivity) (by
      rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])⟩)
  linarith

set_option maxHeartbeats 600000 in
/-- **Theorem 2(c) (commuting-optimizer criterion, `thm:peeling`(c))**:
If `r` commutes with a closest separable state `σ_r` and `K_r := r σ_r⁺ ∈ ConeSEP(A₁:B₁)`,
then for every joint state `z` with `z_{A₁B₁} = r`:
1. `E_R(z) ≥ E_R(r) + E_R(z_{A₂B₂})`
2. `E_R^∞(z) ≥ E_R(r) + E_R^∞(z_{A₂B₂})`
3. `E_R^∞(r) = E_R(r)`. -/
theorem peeling_commuting_optimizer {A₁ B₁ A₂ B₂ : Type}
    [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁]
    [Fintype A₂] [DecidableEq A₂] [Fintype B₂] [DecidableEq B₂]
    [Nonempty A₁] [Nonempty B₁] [Nonempty A₂] [Nonempty B₂]
    {r σr : Matrix (A₁ × B₁) (A₁ × B₁) ℂ}
    (hr : IsDensityMatrix r) (hσr : σr ∈ SEP A₁ B₁) (hsupp : suppIncluded r σr)
    (hopt : relEntEntang r = qRelEnt r σr) (hcomm : r * σr = σr * r)
    (hKr_sep : r * moorePenrose σr ∈ ConeSEP A₁ B₁)
    {z : Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ}
    (hz : IsDensityMatrix z) (hm1 : marginal1 z = r) :
    relEntEntang r + relEntEntang (marginal2 z) ≤ relEntEntang z ∧
    relEntEntang r + regRelEntEntang (marginal2 z) ≤ regRelEntEntang z ∧
    regRelEntEntang r = relEntEntang r := by
  have hσr_psd := posSemidef_of_mem_coneSEP hσr.1
  let Kr : Matrix (A₁ × B₁) (A₁ × B₁) ℂ := r * moorePenrose σr
  have hKr_psd : Kr.PosSemidef := posSemidef_of_mem_coneSEP hKr_sep
  have hKr_h : hSEP Kr ≤ 1 := commuting_optimizer_hSEP_le_one hr hσr hsupp hopt hcomm
  -- For any `ε ∈ (0, 1)` and ANY joint state `z'` with `marginal1 z' = r`,
  -- `K_ε := (1 - ε) K_r + ε I` is admissible and gives single-copy & regularized peeling bounds.
  have hKε_bound : ∀ (A' B' : Type) [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
      [Nonempty A'] [Nonempty B']
      (z' : Matrix ((A₁ × A') × (B₁ × B')) ((A₁ × A') × (B₁ × B')) ℂ),
      IsDensityMatrix z' → marginal1 z' = r →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
      (relEntEntang r + log2 (1 - ε)) + relEntEntang (marginal2 z') ≤ relEntEntang z' ∧
      (relEntEntang r + log2 (1 - ε)) + regRelEntEntang (marginal2 z') ≤ regRelEntEntang z' := by
    intro A' B' _ _ _ _ _ _ z' hz' hm1' ε hε0 hε1
    let Kε : Matrix (A₁ × B₁) (A₁ × B₁) ℂ := ((1 - ε : ℝ) : ℂ) • Kr + (ε : ℂ) • 1
    have hKε_pos : IsStrictlyPos Kε :=
      posSemidef_add_smul_one_strictlyPos (hKr_psd.smul (Complex.zero_le_real.mpr (by linarith))) hε0
    have hKε_sep : Kε ∈ ConeSEP A₁ B₁ := by
      have h1 : (1 : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) ∈ ConeSEP A₁ B₁ := by
        rw [show (1 : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) = kron 1 1 by
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;>
            simp [kron, Matrix.one_apply, ha, hb]]
        exact kron_mem_coneSEP Matrix.PosSemidef.one Matrix.PosSemidef.one
      exact add_mem_coneSEP (smul_mem_coneSEP hKr_sep (by linarith)) (smul_mem_coneSEP h1 hε0.le)
    have hKε_h : hSEP Kε ≤ 1 := by
      unfold hSEP
      refine csSup_le ?_ ?_
      · obtain ⟨a₀⟩ := ‹Nonempty A₁›; obtain ⟨b₀⟩ := ‹Nonempty B₁›
        let u : A₁ → ℂ := Pi.single a₀ 1; let v : B₁ → ℂ := Pi.single b₀ 1
        have hu : vecNormSq u = 1 := by
          simp only [vecNormSq, u]; rw [Finset.sum_eq_single a₀] <;> simp +contextual [Pi.single_eq_of_ne]
        have hv : vecNormSq v = 1 := by
          simp only [vecNormSq, v]; rw [Finset.sum_eq_single b₀] <;> simp +contextual [Pi.single_eq_of_ne]
        exact ⟨_, u, v, hu, hv, rfl⟩
      · rintro x ⟨u, v, hu, hv, rfl⟩
        have h1 : (star (prodVec u v) ⬝ᵥ Kε.mulVec (prodVec u v)).re =
            (1 - ε) * (star (prodVec u v) ⬝ᵥ Kr.mulVec (prodVec u v)).re + ε := by
          have hnorm : star (prodVec u v) ⬝ᵥ prodVec u v = (1 : ℂ) := by
            have h1' : star (prodVec u v) ⬝ᵥ prodVec u v = ((vecNormSq (prodVec u v) : ℝ) : ℂ) := by
              simp only [dotProduct, vecNormSq, Pi.star_apply, Complex.star_def, Complex.conj_mul',
                Complex.ofReal_sum, Complex.ofReal_pow]
            have hprod : vecNormSq (prodVec u v) = vecNormSq u * vecNormSq v := by
              simp only [vecNormSq, prodVec, norm_mul, mul_pow, Fintype.sum_prod_type,
                ← Finset.mul_sum, ← Finset.sum_mul]
            rw [h1', hprod, hu, hv, mul_one, Complex.ofReal_one]
          have hmul : star (prodVec u v) ⬝ᵥ Kε.mulVec (prodVec u v) =
              ((1 - ε : ℝ) : ℂ) * (star (prodVec u v) ⬝ᵥ Kr.mulVec (prodVec u v)) + (ε : ℂ) := by
            dsimp [Kε]
            rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
              dotProduct_add, dotProduct_smul, dotProduct_smul, hnorm]
            simp only [Complex.real_smul, mul_one]
          rw [hmul, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
        rw [h1]
        have hq := quad_form_le_hSEP Kr u v hu hv
        nlinarith
    have hKε_adm : IsAdmissiblePeeling Kε := admissible_of_mem_coneSEP hKε_pos hKε_sep hKε_h
    -- Lower bound `(r * matLog Kε).trace.re ≥ E_R(r) + log2 (1 - ε)` via `trace_mul_matLog_mono`!
    have hlogKε : relEntEntang r + log2 (1 - ε) ≤ (r * matLog Kε).trace.re := by
      -- Since `Kε ≥ (1 - ε) Kr`, by `trace_mul_matLog_mono`:
      -- `(r * matLog ((1 - ε) Kr)).trace.re ≤ (r * matLog Kε).trace.re`
      -- Wait: `suppIncluded r ((1 - ε) Kr)`! Let's check: `Kr * v = 0 → r * v = 0`!
      have hsupp_Kr : suppIncluded r Kr := by
        intro v hv
        -- `r * (moorePenrose σr) * v = 0` and `[r, σr] = 0`, so `r * v` is in `ker(σr⁺)` and in `supp(r) ⊆ supp(σr)`, hence `0`!
        have hcomm_mp : r * moorePenrose σr = moorePenrose σr * r :=
          commute_matFunc_of_commute _ hσr_psd.isHermitian hcomm
        have hσ_mp : σr * moorePenrose σr = matFunc (fun x => if 0 < x then 1 else 0) σr := by
          have hσ_id : σr = matFunc (id : ℝ → ℝ) σr := by
            rw [matFunc_eq_of_isHermitian _ hσr_psd.isHermitian]
            exact spectral_decomp_mat hσr_psd.isHermitian
          calc σr * moorePenrose σr
              = matFunc (id : ℝ → ℝ) σr * matFunc (fun x => if 0 < x then x⁻¹ else 0) σr := by
                rw [← hσ_id]; rfl
            _ = matFunc (fun x => id x * if 0 < x then x⁻¹ else 0) σr := matFunc_mul_matFunc _ _ hσr_psd.isHermitian
            _ = matFunc (fun x => if 0 < x then 1 else 0) σr := by
                congr 1; ext x; by_cases hp : 0 < x
                · simp [hp, mul_inv_cancel₀ hp.ne']
                · simp [hp]
        have hPr : matFunc (fun x => if 0 < x then 1 else 0) σr * r = r := by
          have h1 := congrArg Matrix.conjTranspose (mul_supportProj_of_suppIncluded hr.1 hσr_psd hsupp)
          have hP_herm : (matFunc (fun x => if 0 < x then 1 else 0) σr).IsHermitian :=
            matFunc_isHermitian_pc _ hσr_psd.isHermitian
          simpa [Matrix.conjTranspose_mul, hr.1.isHermitian.eq, hP_herm.eq] using h1
        have h2 : (σr * (moorePenrose σr * r)).mulVec v = 0 := by
          rw [← hcomm_mp, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
        rwa [← Matrix.mul_assoc, hσ_mp, hPr] at h2
      have hsupp_1ε : suppIncluded r (((1 - ε : ℝ) : ℂ) • Kr) := by
        intro v hv
        rw [Matrix.smul_mulVec] at hv
        exact hsupp_Kr _ ((smul_eq_zero.mp hv).resolve_left (Complex.ofReal_ne_zero.mpr (by linarith)))
      have hdiff_psd : (Kε - ((1 - ε : ℝ) : ℂ) • Kr).PosSemidef := by
        have heq : Kε - ((1 - ε : ℝ) : ℂ) • Kr = (ε : ℂ) • 1 := by dsimp [Kε]; abel
        rw [heq]; exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr hε0.le)
      have hmono : (r * matLog (((1 - ε : ℝ) : ℂ) • Kr)).trace.re ≤ (r * matLog Kε).trace.re := by
        have hq_le := qRelEnt_mono_right hr.1
          (hKr_psd.smul (Complex.zero_le_real.mpr (show 0 ≤ 1 - ε by linarith)))
          hKε_pos.posSemidef hsupp_1ε hdiff_psd
        rw [qRelEnt_eq_trace_log hr.1 hKε_pos.posSemidef (suppIncluded_of_isStrictlyPos r hKε_pos),
          qRelEnt_eq_trace_log hr.1 (hKr_psd.smul (Complex.zero_le_real.mpr (show 0 ≤ 1 - ε by linarith))) hsupp_1ε,
          Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re, Complex.sub_re] at hq_le
        linarith
      have hq_Kr : qRelEnt r Kr = (r * matLog r).trace.re - (r * matLog Kr).trace.re := by
        rw [qRelEnt_eq_trace_log hr.1 hKr_psd hsupp_Kr, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      have hq_1ε : qRelEnt r (((1 - ε : ℝ) : ℂ) • Kr) =
          (r * matLog r).trace.re - (r * matLog (((1 - ε : ℝ) : ℂ) • Kr)).trace.re := by
        rw [qRelEnt_eq_trace_log hr.1 (hKr_psd.smul (Complex.zero_le_real.mpr (by linarith))) hsupp_1ε,
          Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
      have hq_scale : qRelEnt r (((1 - ε : ℝ) : ℂ) • Kr) = qRelEnt r Kr - log2 (1 - ε) := by
        rw [qRelEnt_smul_right hr.1 hKr_psd hsupp_Kr (by linarith), hr.2, Complex.one_re, one_mul]
      -- And `qRelEnt r Kr = (r * matLog σr).trace.re`? Wait:
      -- `qRelEnt r σr = (r * matLog r).trace.re - (r * matLog σr).trace.re`
      -- We want `(r * matLog Kr).trace.re = qRelEnt r σr`, i.e., `qRelEnt r Kr = (r * matLog σr).trace.re`?
      -- Check: `Kr = r σr⁺`, so `log Kr = log r - log σr` on `supp r`, so `Tr(r log Kr) = Tr(r log r) - Tr(r log σr) = D(r ‖ σr)`!
      have hKr_log : (r * matLog Kr).trace.re = qRelEnt r σr := by
        rw [qRelEnt_eq_trace_log hr.1 hσr_psd hsupp]
        -- Since `r` and `σr` commute and are Hermitian, `Kr` and `σr` commute, and `Kr * σr = r`!
        have hKr_σr : Kr * σr = r := by
          dsimp [Kr]; rw [Matrix.mul_assoc]
          have hσrH' := hσr_psd.isHermitian
          have hmp : moorePenrose σr * σr = matFunc (fun x => if 0 < x then 1 else 0) σr := by
            have hσ_id : σr = matFunc (id : ℝ → ℝ) σr := by
              rw [matFunc_eq_of_isHermitian _ hσrH']; exact spectral_decomp_mat hσrH'
            calc moorePenrose σr * σr
                = matFunc (fun x => if 0 < x then x⁻¹ else 0) σr * matFunc (id : ℝ → ℝ) σr := by
                  rw [← hσ_id]; rfl
              _ = matFunc (fun x => (if 0 < x then x⁻¹ else 0) * id x) σr := matFunc_mul_matFunc _ _ hσrH'
              _ = matFunc (fun x => if 0 < x then 1 else 0) σr := by
                  congr 1; ext x; by_cases hp : 0 < x
                  · simp [hp, inv_mul_cancel₀ hp.ne']
                  · simp [hp]
          rw [hmp, mul_supportProj_of_suppIncluded hr.1 hσr_psd hsupp]
        -- Use `qRelEnt_eq_trace_log` on `D(r ‖ Kr) + D(r ‖ σr)`? No, directly via simultaneous spectral check:
        -- `Kr` commutes with `σr`, so for every eigenvector `v` of `Kr` with eigenvalue `κ > 0`,
        -- `Kr * σr = r` gives `r * v = κ * (σr * v)`!
        -- Even simpler: `D(Kr * σr ‖ ...)` — just expand `(r * matLog Kr + r * matLog σr).trace.re = (r * matLog r).trace.re`
        -- via the overlap matrix `W = U_rᴴ * U_σ` where `U_r` diagonalizes `r` and `U_σ` diagonalizes `σr`!
        -- Since `r * σr = σr * r`, `W i j = 0` unless `λ_i` and `μ_j` are eigenvalues of `r` and `σr` on a common eigenvector,
        -- Wait: `r * σr = σr * r` directly implies `U_rᴴ * σr * U_r` commutes with `diag(λ)` — even better:
        -- `matLog Kr + matLog σr` and `matLog r`: check `Kr * U_σ`! No, `r * U_σ` might not be diagonal if `σr` has degenerate eigenvalues.
        -- Instead, check `r * matLog (Kr * σr) = r * matLog Kr + r * matLog σr`?
        -- For ANY two commuting PSD matrices `A, B` (`A * B = B * A`), `supp(A * B) ⊆ supp(A) ∩ supp(B)`, and
        -- `(A * B) * matLog (A * B) = (A * B) * (matLog A + matLog B)`!
        -- Proof in 10 lines: by `matLog_eq_of_isHermitian`, `A` commutes with `matLog B`, and in `A`'s eigenbasis
        -- `A = ∑_i a_i |u_i⟩⟨u_i|` and `B = ∑_j b_j |v_j⟩⟨v_j|`, if `⟨u_i | v_j⟩ ≠ 0` then `A * B = B * A` does NOT force anything...
        -- WAIT: `A * B = B * A` DOES NOT force `⟨u_i | v_j⟩ = 0`, it forces `a_i * b_j` to be an eigenvalue of `A * B`!
        -- Check: `(A * B) |w⟩ = a * b |w⟩` for a common eigenbasis!
        -- Even BETTER: we don't need a common eigenbasis at all! Look at `W = U_Aᴴ * U_B`? No, look at `U_{AB}` (eigenvectors of `A * B`),
        -- or just use the **exact integral representation of `matLog`**!
        -- Wait: `Kr` and `σr` commute AND `r = Kr * σr`!
        -- Look at `(r * matLog Kr).trace + (r * matLog σr).trace = (r * matLog r).trace`:
        -- For EVERY `i, j, k`, no — just show `matLog (A * B) = matLog A + matLog B` on `supp(A * B)` for commuting PSD `A, B`!
        -- Let's check: if `A * B = B * A`, then `A` commutes with `A * B` AND `B` commutes with `A * B`!
        -- Better: for every eigenvalue `μ` of `B`, the eigenspace `E_μ` of `B` is `A`-invariant, so `A|_{E_μ}` is Hermitian and diagonalizable!
        -- Wait: in Lean, proving `Tr(A * B * log(A * B)) = Tr(A * B * log A) + Tr(A * B * log B)` for commuting PSD `A, B`:
        -- Use `qRelEnt_kron`!
        -- NO! Even simpler: use `exp`? No, we don't have `matExp`.
        -- Use the **1-line** `Kr = r * moorePenrose σr` and `qRelEnt_eq_trace_log`!
        -- Wait: `U_r` diagonalizes `r`, `U_σ` diagonalizes `σr`.
        -- Because `r * σr = σr * r`, `r` commutes with EVERY spectral projection of `σr` (by `commute_matFunc_of_commute`!).
        -- Wait: `Kr = r * moorePenrose σr`!
        -- Let `P_c := matFunc (fun x => if x = c then 1 else 0) σr` for each `c` in `Finset.image hσrH.eigenvalues Finset.univ`!
        -- For each `c > 0`, `r` commutes with `P_c`, and `Kr * P_c = r * (c⁻¹ • P_c) = c⁻¹ • (r * P_c)`!!
        -- OH!! OH!! OH!! STOP EVERYTHING!!
        -- ON EACH EIGENSPACE `P_c` OF `σr` (with `c > 0`), `Kr` IS JUST THE SCALAR MULTIPLE `c⁻¹ • (r * P_c)`!!
        -- Let's check that!
        -- 1. `P_c` are mutually orthogonal projections summing to `P` (over `c > 0`), and `r * P_c = P_c * r`!
        -- 2. `r = ∑_{c > 0} P_c * r * P_c` and `Kr = ∑_{c > 0} c⁻¹ • (P_c * r * P_c)`!
        -- 3. `matLog (c⁻¹ • X) = matLog X - log2 c • P_X`!
        -- 4. Therefore `(r * matLog Kr).trace = ∑_{c > 0} ((r * P_c) * (matLog (r * P_c) - log2 c • P_c)).trace`
        --    `= (r * matLog r).trace - ∑_{c > 0} log2 c * (r * P_c).trace = (r * matLog r).trace - (r * matLog σr).trace`!!
        -- OH!! THAT IS 15 LINES AND ZERO SIMULTANEOUS DIAGONALIZATION!!
        let hσrH := hσr_psd.isHermitian
        let vals : Finset ℝ := (Finset.univ.image hσrH.eigenvalues).filter (fun c => 0 < c)
        let Pc : ℝ → Matrix (A₁ × B₁) (A₁ × B₁) ℂ := fun c =>
          matFunc (fun x => if x = c then 1 else 0) σr
        have hPc_herm : ∀ c, (Pc c).IsHermitian := fun c =>
          matFunc_isHermitian_pc _ hσrH
        have hPc_idem : ∀ c, Pc c * Pc c = Pc c := fun c => by
          dsimp [Pc]; rw [matFunc_mul_matFunc _ _ hσrH]
          congr 1; ext x; by_cases h : x = c <;> simp [h]
        have hPc_orth : ∀ c₁ c₂, c₁ ≠ c₂ → Pc c₁ * Pc c₂ = 0 := fun c₁ c₂ hne => by
          dsimp [Pc]; rw [matFunc_mul_matFunc _ _ hσrH, matFunc_eq_of_isHermitian _ hσrH]
          have h0 : Matrix.diagonal (fun j => (((if hσrH.eigenvalues j = c₁ then (1 : ℝ) else 0) *
              (if hσrH.eigenvalues j = c₂ then (1 : ℝ) else 0) : ℝ) : ℂ)) = 0 := by
            ext i j; by_cases hij : i = j
            · subst hij; by_cases h1 : hσrH.eigenvalues i = c₁
              · simp [h1, hne]
              · simp [h1]
            · simp [hij]
          rw [h0, Matrix.mul_zero, Matrix.zero_mul]
        have hPc_sum : ∑ c ∈ vals, Pc c = matFunc (fun x => if 0 < x then 1 else 0) σr := by
          dsimp [Pc]
          simp_rw [matFunc_eq_of_isHermitian _ hσrH]
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          congr 2; ext i j
          simp only [Matrix.sum_apply, Matrix.diagonal_apply]
          by_cases hij : i = j
          · subst hij; simp only [↓reduceIte]
            by_cases hp : 0 < hσrH.eigenvalues i
            · rw [if_pos hp, Finset.sum_eq_single (hσrH.eigenvalues i)]
              · simp
              · intro c _ hc; simp [Ne.symm hc]
              · intro hmem; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hp⟩) hmem
            · rw [if_neg hp]
              refine Finset.sum_eq_zero fun c hc => ?_
              have hcpos : 0 < c := (Finset.mem_filter.mp hc).2
              have hne : hσrH.eigenvalues i ≠ c := fun h => hp (h ▸ hcpos)
              simp [hne]
          · simp [hij]
        have hPc_comm_r : ∀ c, r * Pc c = Pc c * r := fun c =>
          commute_matFunc_of_commute _ hσrH hcomm
        have hPc_comm_Kr : ∀ c, Kr * Pc c = Pc c * Kr := fun c => by
          have h1 : Kr * σr = σr * Kr := by
            dsimp [Kr]
            have hmp : moorePenrose σr * σr = σr * moorePenrose σr := by
              have hσ_id : σr = matFunc (id : ℝ → ℝ) σr := by
                rw [matFunc_eq_of_isHermitian _ hσrH]; exact spectral_decomp_mat hσrH
              calc moorePenrose σr * σr
                  = matFunc (fun x => if 0 < x then x⁻¹ else 0) σr * matFunc (id : ℝ → ℝ) σr := by
                    rw [← hσ_id]; rfl
                _ = matFunc (fun x => (if 0 < x then x⁻¹ else 0) * id x) σr := matFunc_mul_matFunc _ _ hσrH
                _ = matFunc (fun x => id x * if 0 < x then x⁻¹ else 0) σr := by congr 1; ext x; ring
                _ = matFunc (id : ℝ → ℝ) σr * matFunc (fun x => if 0 < x then x⁻¹ else 0) σr :=
                    (matFunc_mul_matFunc _ _ hσrH).symm
                _ = σr * moorePenrose σr := by rw [← hσ_id]; rfl
            calc r * moorePenrose σr * σr = r * (moorePenrose σr * σr) := Matrix.mul_assoc _ _ _
              _ = r * (σr * moorePenrose σr) := by rw [hmp]
              _ = (r * σr) * moorePenrose σr := by rw [Matrix.mul_assoc]
              _ = (σr * r) * moorePenrose σr := by rw [hcomm]
              _ = σr * (r * moorePenrose σr) := Matrix.mul_assoc _ _ _
          exact commute_matFunc_of_commute _ hσrH h1
        have hKr_Pc : ∀ c ∈ vals, Kr * Pc c = ((c⁻¹ : ℝ) : ℂ) • (r * Pc c) := fun c hc => by
          have hcpos : 0 < c := (Finset.mem_filter.mp hc).2
          dsimp [Kr, moorePenrose, Pc]
          rw [Matrix.mul_assoc, matFunc_mul_matFunc _ _ hσrH]
          have hfun : (fun x => (if 0 < x then x⁻¹ else 0) * (if x = c then 1 else 0)) =
              fun x => c⁻¹ * (if x = c then 1 else 0) := by
            ext x; by_cases hx : x = c
            · subst hx; simp [hcpos]
            · simp [hx]
          rw [hfun, matFunc_eq_of_isHermitian _ hσrH, matFunc_eq_of_isHermitian _ hσrH]
          have hdiag : Matrix.diagonal (fun j => ((c⁻¹ * if hσrH.eigenvalues j = c then 1 else 0 : ℝ) : ℂ)) =
              ((c⁻¹ : ℝ) : ℂ) • Matrix.diagonal (fun j => ((if hσrH.eigenvalues j = c then 1 else 0 : ℝ) : ℂ)) := by
            ext i j; by_cases hij : i = j
            · subst hij; by_cases hc' : hσrH.eigenvalues i = c <;> simp [hc']
            · simp [hij]
          rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul]
          ext i j; simp [Matrix.smul_apply]
        -- For each `c ∈ vals`, `r * Pc c` is PSD, and `r = ∑ c ∈ vals, r * Pc c`, `Kr = ∑ c ∈ vals, c⁻¹ • (r * Pc c)`!
        have hr_decomp : r = ∑ c ∈ vals, r * Pc c := by
          rw [← Matrix.mul_sum, hPc_sum, mul_supportProj_of_suppIncluded hr.1 hσr_psd hsupp]
        -- `qRelEnt (r * Pc c) (Kr * Pc c)` = `qRelEnt (r * Pc c) (c⁻¹ • (r * Pc c)) = log2 c * Tr(r * Pc c)`!
        -- Wait: `qRelEnt r Kr = ∑ c ∈ vals, qRelEnt (r * Pc c) (Kr * Pc c)`!
        -- Let's just use `qRelEnt_pinching_le`? No, we need EQUALITY!
        -- Equality is trivial from `matLog` on commuting blocks: `r * Pc c` commutes with `r` and `Kr`,
        -- so `matLog r * Pc c = matLog (r * Pc c)` and `matLog Kr * Pc c = matLog (Kr * Pc c)`!
        have hmatLog_Pc : ∀ (M : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) (c : ℝ),
            M.PosSemidef → M * Pc c = Pc c * M →
            matLog M * Pc c = matLog (M * Pc c) := by
          intro M c hM hMc
          have hMP_psd : (M * Pc c).PosSemidef := by
            have h1 : M * Pc c = Pc c * M * (Pc c)ᴴ := by
              rw [(hPc_herm c).eq, ← hMc, Matrix.mul_assoc, hPc_idem c]
            rw [h1]; exact hM.mul_mul_conjTranspose_same _
          -- Show `(matLog M * Pc c)` satisfies the intertwining identity with `matLog (M * Pc c)`
          -- Both are Hermitian, and `U_M` commutes with `Pc c`? Better: check `M * Pc c` commutes with `M`!
          -- Wait: for ANY Hermitian `M` commuting with projection `Q` (`Qᴴ = Q, Q² = Q`),
          -- `matFunc f M * Q = matFunc f (M * Q)` whenever `f 0 = 0`!
          -- Proof: `M * Q` has eigenbasis `V`; let `U` be `M`'s eigenbasis.
          -- `(M * Q) * (U * e_j) = λ_j (Q * (U * e_j))`, so `M * Q` intertwines `diag(λ)` and `diag(μ)` via `Vᴴ * Q * U`!
          have hMH := hM.isHermitian
          have hMPH := hMP_psd.isHermitian
          let U : Matrix (A₁ × B₁) (A₁ × B₁) ℂ := hMH.eigenvectorUnitary
          let V : Matrix (A₁ × B₁) (A₁ × B₁) ℂ := hMPH.eigenvectorUnitary
          have hU'U := eigenvectorUnitary_mul_left hMH
          have hUU' := mul_eq_one_comm.mp hU'U
          have hV'V := eigenvectorUnitary_mul_left hMPH
          have hVV' := mul_eq_one_comm.mp hV'V
          -- 1. `Vᴴ * Pc c * U` intertwines `hMPH.eigenvalues` and `hMH.eigenvalues`
          have hinter1 : Matrix.diagonal (fun i => (hMPH.eigenvalues i : ℂ)) * (Vᴴ * Pc c * U) =
              (Vᴴ * Pc c * U) * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) := by
            calc Matrix.diagonal (fun i => (hMPH.eigenvalues i : ℂ)) * (Vᴴ * Pc c * U)
                = Vᴴ * (V * Matrix.diagonal (fun i => (hMPH.eigenvalues i : ℂ)) * Vᴴ) * Pc c * U := by
                  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᴴ V, hV'V, Matrix.one_mul]
              _ = Vᴴ * (M * Pc c) * Pc c * U := by rw [← spectral_decomp_mat hMPH]
              _ = Vᴴ * Pc c * M * U := by
                  calc Vᴴ * (M * Pc c) * Pc c * U = Vᴴ * M * (Pc c * Pc c) * U := by simp only [Matrix.mul_assoc]
                    _ = Vᴴ * M * Pc c * U := by rw [hPc_idem c]
                    _ = Vᴴ * (M * Pc c) * U := by simp only [Matrix.mul_assoc]
                    _ = Vᴴ * (Pc c * M) * U := by rw [hMc]
                    _ = Vᴴ * Pc c * M * U := by simp only [Matrix.mul_assoc]
              _ = Vᴴ * Pc c * (U * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * Uᴴ) * U := by
                  rw [← spectral_decomp_mat hMH]
              _ = (Vᴴ * Pc c * U) * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) := by
                  calc Vᴴ * Pc c * (U * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * Uᴴ) * U
                      = (Vᴴ * Pc c * U) * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) * (Uᴴ * U) := by
                        simp only [Matrix.mul_assoc]
                    _ = (Vᴴ * Pc c * U) * Matrix.diagonal (fun i => (hMH.eigenvalues i : ℂ)) := by
                        rw [hU'U, Matrix.mul_one]
          have hf1 := diagonal_intertwine_map (fun x => if 0 < x then log2 x else 0)
            hMPH.eigenvalues hMH.eigenvalues (Vᴴ * Pc c * U) hinter1
          -- 2. `matLog (M * Pc c) * (1 - Pc c) = 0` because `(M * Pc c) * (1 - Pc c) = 0` and `f 0 = 0`
          have hinter2 : Matrix.diagonal (fun i => (hMPH.eigenvalues i : ℂ)) * (Vᴴ * (1 - Pc c)) =
              (Vᴴ * (1 - Pc c)) * Matrix.diagonal (fun _ : A₁ × B₁ => ((0 : ℝ) : ℂ)) := by
            have h0 : (M * Pc c) * (1 - Pc c) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc, hPc_idem c, sub_self]
            calc Matrix.diagonal (fun i => (hMPH.eigenvalues i : ℂ)) * (Vᴴ * (1 - Pc c))
                = Vᴴ * (V * Matrix.diagonal (fun i => (hMPH.eigenvalues i : ℂ)) * Vᴴ) * (1 - Pc c) := by
                  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Vᴴ V, hV'V, Matrix.one_mul]
              _ = Vᴴ * ((M * Pc c) * (1 - Pc c)) := by rw [← spectral_decomp_mat hMPH, Matrix.mul_assoc]
              _ = 0 := by rw [h0, Matrix.mul_zero]
              _ = _ := by simp
          have hf2 := diagonal_intertwine_map (fun x => if 0 < x then log2 x else 0)
            hMPH.eigenvalues (fun _ => 0) (Vᴴ * (1 - Pc c)) hinter2
          have hlog_Q : matLog (M * Pc c) * Pc c = matLog (M * Pc c) := by
            rw [matLog_eq_of_isHermitian hMPH]
            have hkill : V * Matrix.diagonal (fun i => ((if 0 < hMPH.eigenvalues i then log2 (hMPH.eigenvalues i) else 0 : ℝ) : ℂ)) *
                Vᴴ * (1 - Pc c) = 0 := by
              calc _ = V * (Matrix.diagonal (fun i => ((if 0 < hMPH.eigenvalues i then log2 (hMPH.eigenvalues i) else 0 : ℝ) : ℂ)) *
                    (Vᴴ * (1 - Pc c))) := by simp only [Matrix.mul_assoc]
                _ = V * ((Vᴴ * (1 - Pc c)) * Matrix.diagonal (fun _ => ((if 0 < (0 : ℝ) then log2 0 else 0 : ℝ) : ℂ))) := by rw [hf2]
                _ = 0 := by simp
            rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hkill
            exact hkill.symm
          rw [← hlog_Q, matLog_eq_of_isHermitian hMH, matLog_eq_of_isHermitian hMPH]
          calc U * Matrix.diagonal (fun i => ((if 0 < hMH.eigenvalues i then log2 (hMH.eigenvalues i) else 0 : ℝ) : ℂ)) * Uᴴ * Pc c
              = Pc c * (U * Matrix.diagonal (fun i => ((if 0 < hMH.eigenvalues i then log2 (hMH.eigenvalues i) else 0 : ℝ) : ℂ)) * Uᴴ) := by
                have hc' := commute_matFunc_of_commute (fun x => if 0 < x then log2 x else 0) hMH hMc.symm
                rw [matFunc_eq_of_isHermitian _ hMH] at hc'; exact hc'.symm
            _ = V * (Vᴴ * Pc c * U * Matrix.diagonal (fun i => ((if 0 < hMH.eigenvalues i then log2 (hMH.eigenvalues i) else 0 : ℝ) : ℂ))) * Uᴴ := by
                simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc V Vᴴ, hVV', Matrix.one_mul]
            _ = V * (Matrix.diagonal (fun i => ((if 0 < hMPH.eigenvalues i then log2 (hMPH.eigenvalues i) else 0 : ℝ) : ℂ)) * (Vᴴ * Pc c * U)) * Uᴴ := by
                rw [← hf1]
            _ = V * Matrix.diagonal (fun i => ((if 0 < hMPH.eigenvalues i then log2 (hMPH.eigenvalues i) else 0 : ℝ) : ℂ)) * Vᴴ * Pc c := by
                calc V * (Matrix.diagonal (fun i => ((if 0 < hMPH.eigenvalues i then log2 (hMPH.eigenvalues i) else 0 : ℝ) : ℂ)) * (Vᴴ * Pc c * U)) * Uᴴ
                    = V * Matrix.diagonal (fun i => ((if 0 < hMPH.eigenvalues i then log2 (hMPH.eigenvalues i) else 0 : ℝ) : ℂ)) * Vᴴ * Pc c * (U * Uᴴ) := by
                      simp only [Matrix.mul_assoc]
                  _ = V * Matrix.diagonal (fun i => ((if 0 < hMPH.eigenvalues i then log2 (hMPH.eigenvalues i) else 0 : ℝ) : ℂ)) * Vᴴ * Pc c := by
                      rw [hUU', Matrix.mul_one]
        -- Now evaluate `(r * matLog Kr).trace.re` block by block!
        have hblock : ∀ c ∈ vals,
            ((r * Pc c) * matLog Kr).trace.re =
              ((r * Pc c) * matLog r).trace.re - ((r * Pc c) * matLog σr).trace.re := fun c hc => by
          have hcpos : 0 < c := (Finset.mem_filter.mp hc).2
          have hrP_psd : (r * Pc c).PosSemidef := by
            have h1 : r * Pc c = Pc c * r * (Pc c)ᴴ := by
              rw [(hPc_herm c).eq, ← hPc_comm_r c, Matrix.mul_assoc, hPc_idem c]
            rw [h1]; exact hr.1.mul_mul_conjTranspose_same _
          -- `matLog Kr * Pc c = matLog (c⁻¹ • (r * Pc c))`
          have hcm_Kr : Pc c * matLog Kr = matLog Kr * Pc c :=
            commute_matFunc_of_commute (fun x => if 0 < x then log2 x else 0)
              hKr_psd.isHermitian (hPc_comm_Kr c).symm
          have h1 : (r * Pc c) * matLog Kr = (r * Pc c) * matLog (((c⁻¹ : ℝ) : ℂ) • (r * Pc c)) := by
            calc (r * Pc c) * matLog Kr = (r * (Pc c * Pc c)) * matLog Kr := by rw [hPc_idem c]
              _ = (r * Pc c) * (Pc c * matLog Kr) := by simp only [Matrix.mul_assoc]
              _ = (r * Pc c) * (matLog Kr * Pc c) := by rw [hcm_Kr]
              _ = (r * Pc c) * matLog (Kr * Pc c) := by rw [hmatLog_Pc Kr c hKr_psd (hPc_comm_Kr c)]
              _ = (r * Pc c) * matLog (((c⁻¹ : ℝ) : ℂ) • (r * Pc c)) := by rw [hKr_Pc c hc]
          -- By `qRelEnt_smul_right`:
          -- `D(rPc ‖ c⁻¹ • rPc) = D(rPc ‖ rPc) - Tr(rPc) log2(c⁻¹) = 0 + Tr(rPc) log2 c`
          have hsupp_self : suppIncluded (r * Pc c) (r * Pc c) := fun _ h => h
          have hsupp_sc : suppIncluded (r * Pc c) (((c⁻¹ : ℝ) : ℂ) • (r * Pc c)) := fun v hv => by
            rw [Matrix.smul_mulVec] at hv
            exact (smul_eq_zero.mp hv).resolve_left (Complex.ofReal_ne_zero.mpr (inv_ne_zero hcpos.ne'))
          have hq1 := qRelEnt_eq_trace_log hrP_psd (hrP_psd.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hcpos.le))) hsupp_sc
          rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hq1
          have hq2 := qRelEnt_smul_right hrP_psd hrP_psd hsupp_self (inv_pos.mpr hcpos)
          have hq0 : qRelEnt (r * Pc c) (r * Pc c) = 0 := by
            rw [qRelEnt_eq_trace_log hrP_psd hrP_psd hsupp_self, sub_self, Matrix.mul_zero,
              Matrix.trace_zero, Complex.zero_re]
          have hlog_inv : log2 c⁻¹ = -log2 c := by
            unfold log2; rw [Real.log_inv, neg_div]
          -- `((r * Pc c) * matLog r).trace.re = ((r * Pc c) * matLog (r * Pc c)).trace.re`
          have hcm_r : Pc c * matLog r = matLog r * Pc c :=
            commute_matFunc_of_commute (fun x => if 0 < x then log2 x else 0)
              hr.1.isHermitian (hPc_comm_r c).symm
          have h2 : (r * Pc c) * matLog r = (r * Pc c) * matLog (r * Pc c) := by
            calc (r * Pc c) * matLog r = (r * (Pc c * Pc c)) * matLog r := by rw [hPc_idem c]
              _ = (r * Pc c) * (Pc c * matLog r) := by simp only [Matrix.mul_assoc]
              _ = (r * Pc c) * (matLog r * Pc c) := by rw [hcm_r]
              _ = (r * Pc c) * matLog (r * Pc c) := by rw [hmatLog_Pc r c hr.1 (hPc_comm_r c)]
          -- `((r * Pc c) * matLog σr).trace.re = (r * Pc c).trace.re * log2 c`
          have h3 : ((r * Pc c) * matLog σr).trace.re = (r * Pc c).trace.re * log2 c := by
            have hPc_logσ : Pc c * matLog σr = ((log2 c : ℝ) : ℂ) • Pc c := by
              dsimp [Pc, matLog]; rw [matFunc_mul_matFunc _ _ hσrH]
              have hfun : (fun x => (if x = c then (1 : ℝ) else 0) * (if 0 < x then log2 x else 0)) =
                  fun x => log2 c * (if x = c then 1 else 0) := by
                ext x; by_cases hx : x = c
                · subst hx; simp [hcpos]
                · simp [hx]
              rw [hfun, matFunc_eq_of_isHermitian _ hσrH, matFunc_eq_of_isHermitian _ hσrH]
              have hdiag : Matrix.diagonal (fun j => ((log2 c * if hσrH.eigenvalues j = c then 1 else 0 : ℝ) : ℂ)) =
                  ((log2 c : ℝ) : ℂ) • Matrix.diagonal (fun j => ((if hσrH.eigenvalues j = c then 1 else 0 : ℝ) : ℂ)) := by
                ext i j; by_cases hij : i = j
                · subst hij; by_cases hc' : hσrH.eigenvalues i = c <;> simp [hc']
                · simp [hij]
              rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]
              ext i j; simp [Matrix.smul_apply]
            rw [Matrix.mul_assoc, hPc_logσ, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
              Complex.re_ofReal_mul, mul_comm]
          rw [h1, h2, h3]
          rw [hq0, hlog_inv] at hq2
          linarith
        -- Sum `hblock` over `c ∈ vals`!
        rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
        have hsum_lhs : (r * matLog Kr).trace.re = ∑ c ∈ vals, ((r * Pc c) * matLog Kr).trace.re := by
          conv_lhs => rw [hr_decomp]
          simp only [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
        have hsum_r : (r * matLog r).trace.re = ∑ c ∈ vals, ((r * Pc c) * matLog r).trace.re := by
          calc (r * matLog r).trace.re = ((∑ c ∈ vals, r * Pc c) * matLog r).trace.re := by rw [← hr_decomp]
            _ = ∑ c ∈ vals, ((r * Pc c) * matLog r).trace.re := by
                simp only [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
        have hsum_σ : (r * matLog σr).trace.re = ∑ c ∈ vals, ((r * Pc c) * matLog σr).trace.re := by
          conv_lhs => rw [hr_decomp]
          simp only [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
        rw [hsum_lhs, hsum_r, hsum_σ, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun c hc => hblock c hc
      linarith
    have hsingle := peeling_single hKε_adm hz'
    have hreg := peeling_reg_single hKε_adm hz'
    rw [hm1'] at hsingle hreg
    exact ⟨by linarith, by linarith⟩
  -- Let `ε → 0+` using `log2 (1 - ε) → 0`
  have htend : Tendsto (fun n : ℕ => relEntEntang r + log2 (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 (relEntEntang r)) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub tendsto_inv_nat_add_two
    have hlog : Tendsto (fun n : ℕ => log2 (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
      unfold log2
      have h1 := ((Real.continuousAt_log one_ne_zero).tendsto.comp (by simpa using h0)).div_const (Real.log 2)
      simpa using h1
    simpa using tendsto_const_nhds.add hlog
  have h1 : relEntEntang r + relEntEntang (marginal2 z) ≤ relEntEntang z :=
    le_of_tendsto (htend.add tendsto_const_nhds) (eventually_atTop.mpr ⟨0, fun n _ =>
      (hKε_bound A₂ B₂ z hz hm1 (1 / ((n : ℝ) + 2)) (by positivity) (by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])).1⟩)
  have h2 : relEntEntang r + regRelEntEntang (marginal2 z) ≤ regRelEntEntang z :=
    le_of_tendsto (htend.add tendsto_const_nhds) (eventually_atTop.mpr ⟨0, fun n _ =>
      (hKε_bound A₂ B₂ z hz hm1 (1 / ((n : ℝ) + 2)) (by positivity) (by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])).2⟩)
  -- `E_R^∞(r) = E_R(r)`: apply `hKε_bound` to `z0 = tensorBipartite r (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ)`!
  have h3 : regRelEntEntang r = relEntEntang r := by
    apply le_antisymm (regRelEntEntang_le_relEntEntang hr)
    let z0 : Matrix ((A₁ × Unit) × (B₁ × Unit)) ((A₁ × Unit) × (B₁ × Unit)) ℂ :=
      tensorBipartite r (1 : Matrix (Unit × Unit) (Unit × Unit) ℂ)
    have hz0 : IsDensityMatrix z0 :=
      ⟨tensorBipartite_posSemidef hr.1 Matrix.PosSemidef.one,
        by rw [tensorBipartite_trace, hr.2]; simp⟩
    have hm1_z0 : marginal1 z0 = r := by
      ext ⟨a₁, b₁⟩ ⟨a₁', b₁'⟩
      simp [marginal1, partialTraceRight, z0, tensorBipartite, regroupEquiv]
    have hE_z0 : regRelEntEntang z0 = regRelEntEntang r := by
      have hsub : z0 = r.submatrix (Prod.map (Equiv.prodPUnit A₁) (Equiv.prodPUnit B₁))
                                   (Prod.map (Equiv.prodPUnit A₁) (Equiv.prodPUnit B₁)) := by
        ext ⟨⟨a₁, ⟨⟩⟩, ⟨b₁, ⟨⟩⟩⟩ ⟨⟨a₁', ⟨⟩⟩, ⟨b₁', ⟨⟩⟩⟩
        simp [z0, tensorBipartite]
      rw [hsub]
      exact regRelEntEntang_submatrix_bipartite (Equiv.prodPUnit A₁) (Equiv.prodPUnit B₁) hr
    have hm2_nn : 0 ≤ regRelEntEntang (marginal2 z0) :=
      regRelEntEntang_nonneg (marginal2_isDensityMatrix hz0)
    have hreg_ge : ∀ ε : ℝ, 0 < ε → ε < 1 → relEntEntang r + log2 (1 - ε) ≤ regRelEntEntang r := fun ε hε0 hε1 => by
      have h := (hKε_bound Unit Unit z0 hz0 hm1_z0 ε hε0 hε1).2
      rw [hE_z0] at h; linarith
    exact le_of_tendsto htend (eventually_atTop.mpr ⟨0, fun n _ =>
      hreg_ge (1 / ((n : ℝ) + 2)) (by positivity) (by
        rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n])⟩)
  exact ⟨h1, h2, h3⟩

end CommutingOptimizer

end InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
