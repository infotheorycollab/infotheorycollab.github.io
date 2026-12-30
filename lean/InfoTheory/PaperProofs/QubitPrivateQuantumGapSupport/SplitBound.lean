import InfoTheory.PaperProofs.QubitPrivateQuantumGapSupport.Split

/-! The fixed-observable bound on the extension cost. -/

noncomputable section
namespace InfoTheory.PaperProofs.QubitPrivateQuantumGap
open Matrix InfoTheory.PaperProofs.SuperactivationQubitChannels
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped Matrix ComplexOrder ComplexConjugate Kronecker

lemma col_sum {P N : Type} [Fintype N] (X : Matrix P N ℂ) :
    X * Xᴴ = ∑ j, projector (fun i => X i j) := by
  ext a b
  simp [Matrix.mul_apply, projector, Matrix.sum_apply]

lemma proj_gram {P : Type} [Fintype P] (O : Matrix P P ℂ) {N : Type} [Fintype N]
    (X : Matrix P N ℂ) (j : N) :
    (O * projector (fun i => X i j)).trace = (Xᴴ * O * X) j j := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, projector, Matrix.of_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul, Complex.star_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma proj_trace {P : Type} [Fintype P] [DecidableEq P] {N : Type} [Fintype N]
    (X : Matrix P N ℂ) (j : N) :
    (projector (fun i => X i j)).trace = (Xᴴ * X) j j := by
  have := proj_gram (1 : Matrix P P ℂ) X j
  rwa [Matrix.one_mul, Matrix.mul_one] at this

/-- The receiver observable that projects on the first column of `U`. -/
def obs (U : Op Qb) : Joint :=
  (1 : Op Qb) ⊗ₖ (Matrix.of fun b c => U b 0 * conj (U c 0))

lemma obs_herm (U : Op Qb) : (obs U).IsHermitian := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [obs, Matrix.conjTranspose_apply, kroneckerMap_apply, Matrix.of_apply,
    Matrix.one_apply, Complex.star_def, map_mul, Complex.conj_conj]
  by_cases h : a = c
  · subst h; simp [mul_comm]
  · simp [h, Ne.symm h]

lemma obs_trace (U : Op Qb) (J : Joint) :
    (obs U * J).trace = (Uᴴ * trL J * U) 0 0 := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, obs, kroneckerMap_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply, trL,
    Matrix.conjTranspose_apply, Complex.star_def]
  simp
  ring

/-- Pinching in the eigenbasis of `ρ`: a state with the same first diagonal entry has at most
the entropy of `ρ`. -/
lemma pinch {ρ τ : Op Qb} (h : IsState ρ) (k : IsState τ) {U : Op Qb}
    (hU : Uᴴ * U = 1) {d : Qb → ℝ} (hd : ρ = U * Matrix.diagonal (fun i => (d i:ℂ)) * Uᴴ)
    (he : (Uᴴ * τ * U) 0 0 = (Uᴴ * ρ * U) 0 0) : S τ ≤ S ρ := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hdet (μ : Op Qb) : (Uᴴ * μ * U).det = μ.det := Matrix.det_conj_of_mul_eq_one hU hU'
  have hst {μ : Op Qb} (hμ : IsState μ) : IsState (Uᴴ * μ * U) := by
    have := hμ.conj (V := Uᴴ) (by rw [Matrix.conjTranspose_conjTranspose, hU'])
    rwa [Matrix.conjTranspose_conjTranspose] at this
  have hoff : (Uᴴ * ρ * U) 0 1 = 0 := by
    have : Uᴴ * ρ * U = Matrix.diagonal (fun i => (d i:ℂ)) := by
      rw [hd]
      have h2 : Uᴴ * (U * Matrix.diagonal (fun i => (d i:ℂ)) * Uᴴ) * U =
          (Uᴴ * U) * Matrix.diagonal (fun i => (d i:ℂ)) * (Uᴴ * U) := by
        simp only [Matrix.mul_assoc]
      rw [h2, hU, Matrix.one_mul, Matrix.mul_one]
    rw [this]; simp
  have h1 := (qubit_entries (hst h)).1
  have h2 := (qubit_entries (hst k)).1
  rw [hdet, hoff, map_zero, sub_zero] at h1
  rw [hdet, he] at h2
  rw [S_qubit h, S_qubit k]
  refine phi_mono (by linarith [det_nonneg k]) ?_
  have := Complex.normSq_nonneg ((Uᴴ * τ * U) 0 1)
  linarith

/-- A rank-two factor with weighted columns `a` and `x`. -/
def pairM (a x : Qb × Qb → ℂ) (s r : ℝ) : Matrix (Qb × Qb) Qb ℂ := Matrix.of fun i k =>
  if k = 0 then ((Real.sqrt s : ℝ):ℂ) * a i else ((Real.sqrt r : ℝ):ℂ) * x i

lemma sqrt_sq_c {s : ℝ} (hs : 0 ≤ s) :
    ((Real.sqrt s : ℝ):ℂ) * ((Real.sqrt s : ℝ):ℂ) = ((s : ℝ):ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hs]

lemma pairM_mul (a x : Qb × Qb → ℂ) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    pairM a x s r * (pairM a x s r)ᴴ = ((s:ℝ):ℂ) • projector a + ((r:ℝ):ℂ) • projector x := by
  ext i j
  simp only [pairM, projector, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.conjTranspose_apply, if_true, one_ne_zero, if_false, Complex.star_def, map_mul,
    Complex.conj_ofReal, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← sqrt_sq_c hs, ← sqrt_sq_c hr]; ring

lemma pairM_gram {a x : Qb × Qb → ℂ} {s r l t : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (ha : ∑ i, star (a i) * a i = 1) (hx : ∑ i, star (x i) * x i = (l:ℂ))
    (h : ∑ i, star (a i) * x i = 0) (ht : r * l = t) :
    (pairM a x s r)ᴴ * pairM a x s r =
      Matrix.diagonal (fun k : Qb => ((if k = 0 then s else t : ℝ):ℂ)) := by
  have h' : ∑ i, star (x i) * a i = 0 := by
    have := congrArg star h
    simpa [mul_comm] using this
  have pull (c d : ℝ) (f g : Qb × Qb → ℂ) :
      ∑ i, star ((c:ℂ) * f i) * ((d:ℂ) * g i) = (c:ℂ) * (d:ℂ) * ∑ i, star (f i) * g i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [Complex.star_def, map_mul, Complex.conj_ofReal]; ring
  have e00 : ((pairM a x s r)ᴴ * pairM a x s r) 0 0 = (s:ℂ) := by
    change ∑ i, star (((Real.sqrt s : ℝ):ℂ) * a i) * (((Real.sqrt s : ℝ):ℂ) * a i) = _
    rw [pull, ha, mul_one, sqrt_sq_c hs]
  have e01 : ((pairM a x s r)ᴴ * pairM a x s r) 0 1 = 0 := by
    change ∑ i, star (((Real.sqrt s : ℝ):ℂ) * a i) * (((Real.sqrt r : ℝ):ℂ) * x i) = _
    rw [pull, h, mul_zero]
  have e10 : ((pairM a x s r)ᴴ * pairM a x s r) 1 0 = 0 := by
    change ∑ i, star (((Real.sqrt r : ℝ):ℂ) * x i) * (((Real.sqrt s : ℝ):ℂ) * a i) = _
    rw [pull, h', mul_zero]
  have e11 : ((pairM a x s r)ᴴ * pairM a x s r) 1 1 = (t:ℂ) := by
    change ∑ i, star (((Real.sqrt r : ℝ):ℂ) * x i) * (((Real.sqrt r : ℝ):ℂ) * x i) = _
    rw [pull, hx, sqrt_sq_c hr, ← Complex.ofReal_mul, ht]
  ext k l
  fin_cases k <;> fin_cases l
  · exact e00.trans (by simp)
  · exact e01.trans (by simp)
  · exact e10.trans (by simp)
  · exact e11.trans (by simp)

lemma pairM_state {M : Matrix (Qb × Qb) Qb ℂ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : s + t = 1)
    (hg : Mᴴ * M = Matrix.diagonal (fun k : Qb => ((if k = 0 then s else t : ℝ):ℂ))) :
    IsState (M * Mᴴ) ∧ S (M * Mᴴ) = hb t := by
  refine ⟨⟨Matrix.posSemidef_self_mul_conjTranspose _, ?_⟩, ?_⟩
  · rw [Matrix.trace_mul_comm, hg, Matrix.trace_diagonal, Fin.sum_univ_two]
    simp only [if_true, one_ne_zero, if_false]
    rw [← Complex.ofReal_add, h, Complex.ofReal_one]
  · obtain rfl : s = 1 - t := by linarith
    rw [S_cycle, hg, S_diag, Fin.sum_univ_two, hb_eq ht (by linarith)]
    simp only [if_true, one_ne_zero, if_false, Complex.ofReal_re]
    ring

variable {V : Frame} {w : Fin 4 → ℝ}

/-- Lemma (fixed observable): the extension cost is at most the positive part of the
receiver entropy minus the binary entropy of the total weight below the top eigenvector. -/
theorem piece_split (chen : ChenCriterion) (hV : Vᴴ * V = 1)
    (h0 : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) :
    Piece (mixJ V w) (max (S (trL (mixJ V w)) - hb (1 - w 0)) 0) := by
  have hJ := mix_state hV h0 h1
  have hB := hJ.right
  let U : Op Qb := hB.1.isHermitian.eigenvectorUnitary
  let d := hB.1.isHermitian.eigenvalues
  have hU : Uᴴ * U = 1 := hB.1.isHermitian.eigenvectorUnitary.property.1
  have hspec : trL (mixJ V w) = U * Matrix.diagonal (fun i => (d i : ℂ)) * Uᴴ :=
    spectral_decomp_mat hB.1.isHermitian
  have hw1 : w 0 ≤ 1 := by
    rw [← h1]; exact Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ 0)
  set t := 1 - w 0 with ht
  have ht0 : 0 ≤ t := by linarith
  -- the lower part of the spectrum
  let v : Fin 4 → ℝ := fun i => if i = 0 then 0 else w i
  have hv0 (i) : 0 ≤ v i := by simp only [v]; split_ifs <;> [rfl; exact h0 i]
  have hvs : ∑ i, v i = t := by
    have : ∑ i, w i = w 0 + ∑ i, v i := by
      simp [v, Fin.sum_univ_four]; ring
    linarith
  let W : Frame := V * Matrix.diagonal (fun i => ((Real.sqrt (v i) : ℝ) : ℂ))
  have hW : W * Wᴴ = mixJ V v := by
    simp only [W, mixJ, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    congr 3
    funext i
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hv0 i)]
  have hWt : (W * Wᴴ).trace = (t:ℂ) := by
    rw [hW, mixJ, trace_mul_cycle, hV, Matrix.one_mul, Matrix.trace_diagonal,
      ← Complex.ofReal_sum, hvs]
  let P0 : Joint := projector (fun i => V i 0)
  have hsplit : mixJ V w = ((w 0 : ℝ):ℂ) • P0 + W * Wᴴ := by
    rw [hW]
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, mixJ, mixJ, diag_entry, diag_entry]
    simp [P0, projector, v, Fin.sum_univ_four]
    ring
  rcases ht0.eq_or_lt with htz | htp
  · -- pure state
    have hw0 : w 0 = 1 := by linarith
    have hWz : W = 0 := by
      have hz : ∀ i, v i = 0 := by
        intro i
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hv0 i)).mp (hvs.trans htz.symm) i
          (Finset.mem_univ i)
      ext i j; simp [W, Matrix.mul_diagonal, hz]
    let M : Matrix (Qb × Qb) Qb ℂ := Matrix.of fun i k => if k = 0 then V i 0 else 0
    have hM : mixJ V w = M * Mᴴ := by
      rw [hsplit, hWz, hw0]
      ext i j
      simp [M, P0, projector, Matrix.mul_apply, Fin.sum_univ_two]
    have hs : S (mixJ V w) = 0 := by
      rw [mix_S hV]
      have hz : ∀ i, i ≠ 0 → w i = 0 := by
        intro i hi
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hv0 i)).mp (hvs.trans htz.symm) i
          (Finset.mem_univ i)
        simpa [v, hi] using this
      rw [Fin.sum_univ_four, hw0, hz 1 (by decide), hz 2 (by decide), hz 3 (by decide)]
      simp [negPLogP, log2]
    have hp := piece_rank_two chen M (hM ▸ hJ)
    rw [← hM] at hp
    refine hp.mono (max_le_max ?_ le_rfl)
    rw [conditional, hs, ← htz]
    simp [hb]
  -- mixed state
  let o : ℝ := ((obs U * (W * Wᴴ)).trace).re / t
  have hreal : (obs U * (W * Wᴴ)).trace = ((o * t : ℝ) : ℂ) := by
    have hi : ((obs U * (W * Wᴴ)).trace).im = 0 := by
      have h2 : star ((obs U * (W * Wᴴ)).trace) = (obs U * (W * Wᴴ)).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (obs_herm U).eq,
          (Matrix.isHermitian_mul_conjTranspose_self W).eq, Matrix.trace_mul_comm]
      have := congrArg Complex.im h2
      simp at this; linarith
    apply Complex.ext
    · rw [Complex.ofReal_re, div_mul_cancel₀ _ htp.ne']
    · rw [Complex.ofReal_im, hi]
  obtain ⟨X, hX, hflat⟩ := flat_factor W (obs U) (obs_herm U) o (by
    rw [hreal, hWt]; push_cast; ring)
  let al : Fin 4 → ℝ := fun j => ((Xᴴ * X) j j).re
  have hal (j) : (Xᴴ * X) j j = (al j : ℂ) := by
    have hp := (Matrix.posSemidef_conjTranspose_mul_self X).diag_nonneg (i := j)
    exact Complex.ext rfl (by simpa using (Complex.nonneg_iff.mp hp).2.symm)
  have hal0 (j) : 0 ≤ al j :=
    (Complex.nonneg_iff.mp ((Matrix.posSemidef_conjTranspose_mul_self X).diag_nonneg (i := j))).1
  have hals : ∑ j, al j = t := by
    have h2 : (Xᴴ * X).trace = (t:ℂ) := by rw [Matrix.trace_mul_comm, hX, hWt]
    have := congrArg Complex.re h2
    simpa [Matrix.trace, al] using this
  -- the columns of `X` are orthogonal to the top eigenvector
  have hVW : (fun i => star (V i 0)) ᵥ* X = 0 := by
    have hz : (fun i => star (V i 0)) ᵥ* (X * Xᴴ) = 0 := by
      rw [hX]
      simp only [W, Matrix.mul_assoc, ← Matrix.vecMul_vecMul]
      have : (fun i => star (V i 0)) ᵥ* V = Pi.single 0 1 := by
        funext j
        have := congrFun (congrFun hV 0) j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at this
        simp only [Matrix.vecMul, dotProduct]
        rw [this]; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
      rw [this]
      have h3 : (Pi.single 0 1 : Fin 4 → ℂ) ᵥ*
          Matrix.diagonal (fun i => ((Real.sqrt (v i) : ℝ) : ℂ)) = 0 := by
        funext j
        rw [Matrix.vecMul_diagonal]
        by_cases hj : j = 0 <;> simp [hj, v]
      rw [h3, Matrix.zero_vecMul]
    exact (Matrix.vecMul_self_mul_conjTranspose_eq_zero X _).mp hz
  let M (j : Fin 4) := pairM (fun i => V i 0) (fun i => X i j) (w 0) (t / al j)
  have hMM (j) : M j * (M j)ᴴ = ((w 0 : ℝ):ℂ) • P0 +
      ((t / al j : ℝ):ℂ) • projector (fun i => X i j) :=
    pairM_mul _ _ (h0 0) (div_nonneg ht0 (hal0 j))
  have hsum : mixJ V w = ∑ j, ((al j / t : ℝ):ℂ) • (M j * (M j)ᴴ) := by
    have h3 : ∑ j, ((al j / t : ℝ):ℂ) = 1 := by
      rw [← Complex.ofReal_sum, ← Finset.sum_div, hals, div_self htp.ne', Complex.ofReal_one]
    simp only [hMM, smul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_smul, h3, one_smul, hsplit, ← hX, col_sum X]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, ← Complex.ofReal_mul]
    rcases (hal0 j).eq_or_lt with h | h
    · have hz : (fun i => X i j) = 0 := by
        have h4 := hal j
        rw [← h] at h4
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h4
        have h5 : ∑ i, Complex.normSq (X i j) = 0 := by
          have := congrArg Complex.re h4
          simpa [Complex.normSq_apply, Complex.mul_re] using this
        funext i
        exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => Complex.normSq_nonneg _)).mp h5 i (Finset.mem_univ i))
      have hp : projector (fun i => X i j) = 0 := by
        rw [hz]; ext a b; simp [projector]
      rw [hp, smul_zero]
    · rw [show al j / t * (t / al j) = 1 by field_simp, Complex.ofReal_one, one_smul]
  have hcost : max (S (trL (mixJ V w)) - hb t) 0 =
      ∑ j, al j / t * max (S (trL (mixJ V w)) - hb t) 0 := by
    rw [← Finset.sum_mul, ← Finset.sum_div, hals, div_self htp.ne', one_mul]
  have goal : Piece (∑ j, ((al j / t : ℝ):ℂ) • (M j * (M j)ᴴ))
      (∑ j, al j / t * max (S (trL (mixJ V w)) - hb t) 0) := by
    refine Piece.sum Finset.univ Finset.univ_nonempty fun j _ => ?_
    rcases (hal0 j).eq_or_lt with h | h
    · rw [← h]; simpa using piece_zero
    refine Piece.scale ?_ (div_nonneg h.le ht0)
    -- a normalized rank-two component
    have hx : ∑ i, star (X i j) * X i j = (al j:ℂ) := by
      rw [← hal]; simp [Matrix.mul_apply]
    have hn : ∑ i, star (V i 0) * V i 0 = 1 := by
      have := congrFun (congrFun hV 0) 0
      simpa [Matrix.mul_apply] using this
    have hgram := pairM_gram (h0 0) (div_nonneg ht0 (hal0 j)) hn hx (congrFun hVW j)
      (div_mul_cancel₀ t h.ne')
    obtain ⟨hst, hent⟩ := pairM_state (h0 0) ht0 (by rw [ht]; ring) hgram
    refine (piece_rank_two chen (M j) hst).mono (max_le_max ?_ le_rfl)
    have hobs : (obs U * (M j * (M j)ᴴ)).trace = (obs U * mixJ V w).trace := by
      have e1 : (obs U * projector (fun i => X i j)).trace = ((o * al j : ℝ):ℂ) := by
        rw [proj_gram, hflat, hal, Complex.ofReal_mul]
      have e2 : t / al j * (o * al j) = o * t := by
        have := h.ne'
        field_simp
      rw [hMM, hsplit, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add,
        Matrix.mul_smul (obs U) ((t / al j : ℝ):ℂ), Matrix.trace_smul (_ : ℂ) (obs U * projector _),
        e1, hreal, smul_eq_mul, ← Complex.ofReal_mul, e2]
    have hp := pinch hB hst.right hU hspec (by rw [← obs_trace, ← obs_trace]; exact hobs)
    have hc : conditional (M j * (M j)ᴴ) = S (trL (M j * (M j)ᴴ)) - hb t := by
      rw [conditional]; exact congrArg _ hent
    rw [hc]
    exact sub_le_sub_right hp _
  rw [← hsum] at goal; rw [hcost]
  exact goal

end InfoTheory.PaperProofs.QubitPrivateQuantumGap
