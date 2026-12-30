import InfoTheory.PaperProofs.QubitPrivateQuantumGapSupport.Maps
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.Private

/-! Degradable covers of a channel. A cover has the original channel as a marginal of its
output. Its coherent information bounds the private information of every ensemble. -/

noncomputable section
namespace InfoTheory.PaperProofs.QubitPrivateQuantumGap
open Matrix InfoTheory.PaperProofs.SuperactivationQubitChannels
open scoped Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C E F G R X Y : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype E] [Fintype F]
  [Fintype G] [Fintype R] [Fintype X] [Fintype Y]
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq E] [DecidableEq F] [DecidableEq G]
  [DecidableEq R] [DecidableEq X] [DecidableEq Y]

/-- A channel on the receiver's system reproduces the environment, for every input operator. -/
def Degr (Z : Matrix (B × E) R ℂ) : Prop :=
  ∃ (G : Type) (_ : Fintype G) (_ : DecidableEq G) (D : Chan B E G),
    ∀ σ : Op R, D.out (trR (Z * σ * Zᴴ)) = trL (Z * σ * Zᴴ)

lemma Degr.mul {Z : Matrix (B × E) R ℂ} (h : Degr Z) (K : Matrix R A ℂ) : Degr (Z * K) := by
  obtain ⟨G, _, _, D, hD⟩ := h
  refine ⟨G, _, inferInstance, D, fun σ => ?_⟩
  have hs : Z * K * σ * (Z * K)ᴴ = Z * (K * σ * Kᴴ) * Zᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hs, hD]

lemma Degr.coh_nonneg {Z : Matrix (B × E) R ℂ} (h : Degr Z) : 0 ≤ coh Z := by
  obtain ⟨G, _, _, D, hD⟩ := h
  have hr : D.refOut (jointR Z) = jointR (flipBC Z) := by
    ext ⟨r,e⟩ ⟨s,f⟩
    rw [jointR_flip_apply, ← hD]
    simp only [Chan.refOut, extend, Matrix.of_apply]
    congr 2
    ext b c
    exact jointR_apply Z r s b c
  have hd := cond_dpi D (jointR_pos Z)
  have h1 : conditional (jointR Z) = coh Z := (coh_jointR Z).symm
  have h2 : conditional (jointR (flipBC Z)) = - coh Z := by
    rw [← coh_flip]; exact (coh_jointR _).symm
  rw [hr, h1, h2] at hd
  linarith

/-- Regard part of the receiver's output as environment. -/
def dropF (Z : Matrix ((B × F) × E) R ℂ) : Matrix (B × (F × E)) R ℂ :=
  Z.submatrix (Equiv.prodAssoc B F E).symm id

lemma dropF_joint (Z : Matrix ((B × F) × E) R ℂ) (σ : Op R) :
    dropF Z * σ * (dropF Z)ᴴ =
      (Z * σ * Zᴴ).submatrix (Equiv.prodAssoc B F E).symm (Equiv.prodAssoc B F E).symm := by
  ext i j; simp [dropF, Matrix.mul_apply]

lemma dropF_trR (Z : Matrix ((B × F) × E) R ℂ) (σ : Op R) :
    trR (dropF Z * σ * (dropF Z)ᴴ) = trR (trR (Z * σ * Zᴴ)) := by
  rw [dropF_joint]
  ext i j
  simp [trR, Fintype.sum_prod_type]

lemma dropF_trL (Z : Matrix ((B × F) × E) R ℂ) (σ : Op R) :
    trL (trL (dropF Z * σ * (dropF Z)ᴴ)) = trL (Z * σ * Zᴴ) := by
  rw [dropF_joint]
  ext i j
  simp only [trL, Matrix.of_apply, Matrix.submatrix_apply, Fintype.sum_prod_type,
    Equiv.prodAssoc_symm_apply]
  exact Finset.sum_comm

def Chan.drop (H : Chan X (B × F) E) : Chan X B (F × E) where
  V := dropF H.V
  iso := by
    rw [← H.iso]
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dropF, Matrix.submatrix_apply, id_eq]
    exact (Equiv.prodAssoc B F E).symm.sum_comp (fun z => star (H.V z i) * H.V z j)

/-- `N` has a degradable cover whose coherent information at `ρ` is at most `c`. -/
def Bd (N : Chan X B E) (ρ : Op X) (c : ℝ) : Prop :=
  ∃ (F E' : Type) (_ : Fintype F) (_ : DecidableEq F) (_ : Nonempty F)
    (_ : Fintype E') (_ : DecidableEq E') (_ : Nonempty E') (H : Chan X (B × F) E'),
    Degr H.V ∧ (∀ σ, trR (H.out σ) = N.out σ) ∧ H.ic ρ ≤ c

lemma ic_nonneg {H : Chan X B E} (h : Degr H.V) {ρ : Op X} (hρ : ρ.PosSemidef) : 0 ≤ H.ic ρ := by
  obtain ⟨M, rfl⟩ := exists_factor hρ
  rw [Chan.coherent]
  exact (h.mul M).coh_nonneg

/-- The private information of an unnormalized ensemble is at most the cover cost. -/
theorem Bd.cone {N : Chan X B E} {ρ : Op X} {c : ℝ} (h : Bd N ρ c)
    {J : Type} [Fintype J] (T : J → Op X) (hT : ∀ j, (T j).PosSemidef) (hs : ∑ j, T j = ρ) :
    (S (N.out ρ) - ∑ j, S (N.out (T j))) - (S (N.env ρ) - ∑ j, S (N.env (T j))) ≤ c := by
  obtain ⟨F, E', _, _, _, _, _, _, H, hD, hm, hc⟩ := h
  have hρ : ρ.PosSemidef := hs ▸ posSemidef_sum _ fun j _ => hT j
  have hdrop (σ : Op X) : N.out σ = (Chan.drop H).out σ := by
    rw [← hm]; exact (dropF_trR H.V σ).symm
  have hB := subadd (ρ := fun j => H.out (T j)) (fun j => out_pos H (hT j))
  rw [← out_sum, hs, hm, Finset.sum_sub_distrib] at hB
  simp only [hm] at hB
  have hE := conditional_sum (ρ := fun j => (Chan.drop H).env (T j))
    (fun j => env_pos _ (hT j))
  have hl (σ : Op X) : trL ((Chan.drop H).env σ) = H.env σ := dropF_trL H.V σ
  rw [← env_sum, hs] at hE
  simp only [conditional, hl, Finset.sum_sub_distrib] at hE
  rw [← env_entropy N _ hdrop hρ] at hE
  simp only [fun j => (env_entropy N _ hdrop (hT j)).symm] at hE
  have hi : 0 ≤ ∑ j, H.ic (T j) := Finset.sum_nonneg fun j _ => ic_nonneg hD (hT j)
  simp only [Chan.ic, Finset.sum_sub_distrib] at hi hc
  linarith

def Ensemble.avg (s : Ensemble X) : Op X := ∑ i, (s.p.pmf i : ℂ) • s.ρ i

lemma Ensemble.avg_state (s : Ensemble X) : IsState (Ensemble.avg s) := by
  refine ⟨posSemidef_sum _ fun i _ =>
    (s.state i).1.smul (Complex.zero_le_real.mpr (s.p.nonneg i)), ?_⟩
  simp only [Ensemble.avg, Matrix.trace_sum, Matrix.trace_smul, fun i => (s.state i).2,
    smul_eq_mul, mul_one]
  rw [← Complex.ofReal_sum, s.p.sum_one, Complex.ofReal_one]

theorem Bd.gain {N : Chan X B E} {c : ℝ} (s : Ensemble X) (h : Bd N (Ensemble.avg s) c) :
    s.gain N ≤ c := by
  have hd := h.cone (fun i => (s.p.pmf i : ℂ) • s.ρ i)
    (fun i => (s.state i).1.smul (Complex.zero_le_real.mpr (s.p.nonneg i))) rfl
  have ho (i) : S (N.out ((s.p.pmf i : ℂ) • s.ρ i)) =
      s.p.pmf i * S (N.out (s.ρ i)) + negPLogP (s.p.pmf i) := by
    rw [Block.out_smul, S_smul (out_pos N (s.state i).1) (s.p.nonneg i), out_trace, (s.state i).2]
    simp
  have he (i) : S (N.env ((s.p.pmf i : ℂ) • s.ρ i)) =
      s.p.pmf i * S (N.env (s.ρ i)) + negPLogP (s.p.pmf i) := by
    rw [env_smul, S_smul (env_pos N (s.state i).1) (s.p.nonneg i), env_trace, (s.state i).2]
    simp
  simp only [ho, he, Finset.sum_add_distrib] at hd
  have h1 : N.out (Ensemble.avg s) = ∑ i, (s.p.pmf i : ℂ) • N.out (s.ρ i) := by
    simp only [Ensemble.avg, out_sum, Block.out_smul]
  have h2 : N.env (Ensemble.avg s) = ∑ i, (s.p.pmf i : ℂ) • N.env (s.ρ i) := by
    simp only [Ensemble.avg, env_sum, env_smul]
  rw [h1, h2] at hd
  unfold Ensemble.gain Ensemble.holevo
  linarith

end InfoTheory.PaperProofs.QubitPrivateQuantumGap
