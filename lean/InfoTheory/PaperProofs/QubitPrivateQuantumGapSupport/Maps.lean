import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.ConditionalDPI
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Flags
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Mutual

/-! Linear maps, purifications and data processing for unnormalized operators. -/

noncomputable section
namespace InfoTheory.PaperProofs.QubitPrivateQuantumGap
open Matrix InfoTheory.PaperProofs.SuperactivationQubitChannels
open InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate Kronecker

variable {A B C E F G R X Y : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype E] [Fintype F]
  [Fintype G] [Fintype R] [Fintype X] [Fintype Y]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq E] [DecidableEq F] [DecidableEq G]
  [DecidableEq R] [DecidableEq X] [DecidableEq Y]

lemma trR_sum {J : Type} [Fintype J] (T : J → Op (A × B)) : trR (∑ j, T j) = ∑ j, trR (T j) := by
  ext i k; simp only [trR, Matrix.of_apply, Matrix.sum_apply]; exact Finset.sum_comm

lemma trL_sum {J : Type} [Fintype J] (T : J → Op (A × B)) : trL (∑ j, T j) = ∑ j, trL (T j) := by
  ext i k; simp only [trL, Matrix.of_apply, Matrix.sum_apply]; exact Finset.sum_comm

lemma trR_pos {ρ : Op (A × B)} (h : ρ.PosSemidef) : (trR ρ).PosSemidef := by
  have hs : trR ρ = ∑ b, ρ.submatrix (fun a => (a,b)) (fun a => (a,b)) := by
    ext i k; simp [trR, Matrix.sum_apply]
  rw [hs]; exact posSemidef_sum _ fun b _ => h.submatrix _

lemma trL_pos {ρ : Op (A × B)} (h : ρ.PosSemidef) : (trL ρ).PosSemidef := by
  have hs : trL ρ = ∑ a, ρ.submatrix (fun b => (a,b)) (fun b => (a,b)) := by
    ext i k; simp [trL, Matrix.sum_apply]
  rw [hs]; exact posSemidef_sum _ fun b _ => h.submatrix _

lemma out_pos (N : Chan X B E) {ρ : Op X} (h : ρ.PosSemidef) : (N.out ρ).PosSemidef :=
  trR_pos (h.mul_mul_conjTranspose_same _)

lemma env_pos (N : Chan X B E) {ρ : Op X} (h : ρ.PosSemidef) : (N.env ρ).PosSemidef :=
  trL_pos (h.mul_mul_conjTranspose_same _)

lemma env_sum (N : Chan X B E) {J : Type} [Fintype J] (T : J → Op X) :
    N.env (∑ j, T j) = ∑ j, N.env (T j) := by
  simp only [Chan.env, Matrix.mul_sum, Matrix.sum_mul, trL_sum]

lemma out_trace (N : Chan X B E) (ρ : Op X) : (N.out ρ).trace = ρ.trace := by
  rw [Chan.out, trace_trR, trace_mul_cycle, N.iso, Matrix.one_mul]

lemma env_trace (N : Chan X B E) (ρ : Op X) : (N.env ρ).trace = ρ.trace := by
  rw [Chan.env, trace_trL, trace_mul_cycle, N.iso, Matrix.one_mul]

lemma env_smul (N : Chan X B E) (z : ℂ) (ρ : Op X) : N.env (z • ρ) = z • N.env ρ := by
  ext i j
  simp [Chan.env, trL, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum]

/-- Every positive semidefinite operator has a square factor. -/
lemma exists_factor {ρ : Op X} (h : ρ.PosSemidef) : ∃ M : Op X, M * Mᴴ = ρ := by
  refine ⟨CFC.sqrt ρ, ?_⟩
  have hh : (CFC.sqrt ρ).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  rw [hh.isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self ρ h.nonneg

lemma jointR_apply (Z : Matrix (B × E) R ℂ) (r s : R) (b c : B) :
    jointR Z (r,b) (s,c) = trR (Z * Matrix.single r s (1:ℂ) * Zᴴ) b c := by
  simp only [jointR, trR, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro e _
  rw [Matrix.mul_apply, Finset.sum_eq_single s]
  · simp
  · intro t _ ht; simp [Matrix.mul_single_apply_of_ne, ht]
  · simp

lemma jointR_flip_apply (Z : Matrix (B × E) R ℂ) (r s : R) (e f : E) :
    jointR (flipBC Z) (r,e) (s,f) = trL (Z * Matrix.single r s (1:ℂ) * Zᴴ) e f := by
  rw [jointR_apply]
  have h : flipBC Z * Matrix.single r s (1:ℂ) * (flipBC Z)ᴴ =
      (Z * Matrix.single r s (1:ℂ) * Zᴴ).submatrix Prod.swap Prod.swap := by
    ext i j; simp [flipBC, Matrix.mul_apply]
  rw [h]; rfl

lemma jointR_pos (Z : Matrix (B × E) R ℂ) : (jointR Z).PosSemidef := by
  let W : Matrix (R × B) E ℂ := Matrix.of fun i e => Z (i.2,e) i.1
  have h : jointR Z = W * Wᴴ := by
    ext i j; simp [jointR, W, Matrix.mul_apply]
  rw [h]; exact posSemidef_self_mul_conjTranspose _

lemma S_env_rhoE (N : Chan X B E) (M : Matrix X R ℂ) : N.env (M * Mᴴ) = rhoE (N.V * M) := by
  simp only [Chan.env, rhoE, Matrix.conjTranspose_mul, Matrix.mul_assoc]

lemma S_out_rhoB (N : Chan X B E) (M : Matrix X R ℂ) : N.out (M * Mᴴ) = rhoB (N.V * M) := by
  simp only [Chan.out, rhoB, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The entropy of the environment depends only on the channel map, not on its dilation. -/
lemma env_entropy (N : Chan X B E) (L : Chan X B F) (h : ∀ σ, N.out σ = L.out σ)
    {ρ : Op X} (hρ : ρ.PosSemidef) : S (N.env ρ) = S (L.env ρ) := by
  obtain ⟨M, rfl⟩ := exists_factor hρ
  rw [S_env_rhoE, S_env_rhoE, ← S_jointR, ← S_jointR]
  congr 1
  ext ⟨r,b⟩ ⟨s,c⟩
  rw [jointR_apply, jointR_apply]
  have hs (K : Matrix X (X) ℂ) (P : Op X) {Z : Type} [Fintype Z] (V : Matrix (B × Z) X ℂ) :
      V * K * P * (V * K)ᴴ = V * (K * P * Kᴴ) * Vᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hs, hs]
  exact congrFun (congrFun (h _) b) c

lemma S_equiv (e : A ≃ B) (ρ : Op B) : S (ρ.submatrix e e) = S ρ := by
  unfold S
  rw [show (ρ.submatrix e e).charpoly = ρ.charpoly from Matrix.charpoly_reindex e.symm ρ]

/-- Data processing for the conditional entropy, for unnormalized operators. -/
lemma cond_dpi (D : Chan B E G) {ρ : Op (R × B)} (h : ρ.PosSemidef) :
    conditional (D.refOut ρ) ≤ conditional ρ := by
  have href (z : ℂ) (τ : Op (R × B)) : D.refOut (z • τ) = z • D.refOut τ := by
    rw [← Block.carry_out, ← Block.carry_out, Block.out_smul]
  have hr0 : 0 ≤ ρ.trace.re := (Complex.nonneg_iff.mp h.trace_nonneg).1
  have hrt : ρ.trace = (ρ.trace.re : ℂ) :=
    Complex.ext rfl (by simpa using (Complex.nonneg_iff.mp h.trace_nonneg).2.symm)
  rcases hr0.eq_or_lt with h0 | hpos
  · have hz : ρ = 0 := h.trace_eq_zero_iff.mp (by rw [hrt, ← h0]; simp)
    have hk : D.refOut ρ = 0 := by
      have := href 0 ρ
      simpa [hz] using this
    have ht {Z : Type} [Fintype Z] [DecidableEq Z] : trL (0 : Op (R × Z)) = 0 := by
      ext i j; simp [trL]
    rw [hk, hz, conditional, conditional, ht, ht, S_zero, S_zero, S_zero, S_zero]
  set t := ρ.trace.re with htdef
  let τ : Op (R × B) := ((t⁻¹ : ℝ) : ℂ) • ρ
  have hτ : IsState τ := by
    refine ⟨h.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hpos.le)), ?_⟩
    simp only [τ, Matrix.trace_smul, smul_eq_mul]
    rw [hrt, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
  have hρ : ρ = ((t:ℝ):ℂ) • τ := by
    simp only [τ, smul_smul]
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_smul]
  have hne : Nonempty (R × B) := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    have := hτ.2
    simp [Matrix.trace] at this
  obtain ⟨r0, b0⟩ := hne
  haveI : Nonempty G := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    have := congrFun (congrFun D.iso b0) b0
    simp [Matrix.mul_apply] at this
  haveI : NeZero (Fintype.card R) := ⟨(Fintype.card_pos_iff.mpr ⟨r0⟩).ne'⟩
  let e : Fin (Fintype.card R) ≃ R := (Fintype.equivFin R).symm
  have hcond {Z : Type} [Fintype Z] [DecidableEq Z] (μ : Op (R × Z)) :
      conditional (μ.submatrix (Equiv.prodCongr e (Equiv.refl Z)) (Equiv.prodCongr e (Equiv.refl Z)))
        = conditional μ := by
    rw [conditional, S_equiv, conditional]
    congr 2
    ext i j
    simp only [trL, Matrix.of_apply, Matrix.submatrix_apply]
    exact e.sum_comp (fun a => μ (a,i) (a,j))
  have hstate : IsState (τ.submatrix (Equiv.prodCongr e (Equiv.refl B))
      (Equiv.prodCongr e (Equiv.refl B))) := by
    refine ⟨hτ.1.submatrix _, ?_⟩
    rw [← hτ.2]
    exact (Equiv.prodCongr e (Equiv.refl B)).sum_comp (fun i => τ i i)
  have hd := conditional_dpi D hstate
  have hre : D.refOut (τ.submatrix (Equiv.prodCongr e (Equiv.refl B))
      (Equiv.prodCongr e (Equiv.refl B))) =
      (D.refOut τ).submatrix (Equiv.prodCongr e (Equiv.refl E)) (Equiv.prodCongr e (Equiv.refl E)) := rfl
  rw [hre, hcond, hcond] at hd
  have hrp : (D.refOut τ).PosSemidef := by
    rw [← Block.carry_out]; exact out_pos _ hτ.1
  rw [hρ, href, cond_smul hrp hpos.le, cond_smul hτ.1 hpos.le]
  exact mul_le_mul_of_nonneg_left hd hpos.le

end InfoTheory.PaperProofs.QubitPrivateQuantumGap
