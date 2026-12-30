import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.BinaryReduction
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.Lemma2States

/-!
# POVM Quantum–Classical Channels, `n`-Fold Percolation, and Classical Channels (Theorem 1(1))

This module closes **Handover Item 5** (Theorem 1(1)):
1. **POVM quantum–classical channels** (`povmChannel`, `povmChannel_isQCChannel`):
   Constructs `M(ρ) = ∑_x Tr(E_x ρ) |x⟩⟨x|` for any finite-outcome POVM `{E_x}` (`E_x ≥ 0`,
   `∑_x E_x = I`) and proves `IsQCChannel (povmChannel E hE_psd hE_sum)`.
2. **Permutation invariance and `n`-fold QC–quantum percolation**
   (`etaD_eq_of_unitary_intertwine`, `umegaki_qc_power_percolation`):
   `η_D(M^{⊗ n} ⊗ N) ≤ 1 - (1 - η_D(M))^n (1 - η_D(N))` for any QC channel `M`, any channel `N`,
   and any `n : ℕ`.
3. **Embedded classical channels** (`embeddedClassicalChannel`, `etaKL`,
   `embeddedClassical_etaD_eq_etaKL`, `umegaki_classical_quantum_percolation`):
   Proves `η_D(W) = η_KL(W)` for every classical stochastic matrix `W` embedded as a quantum
   channel and deduces `η_D(W^{⊗ n} ⊗ N) ≤ 1 - (1 - η_KL(W))^n (1 - η_D(N))`.
-/

open scoped Matrix BigOperators Topology ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

/-! ### 1. POVM Quantum–Classical Channels (`povmChannel`, `povmChannel_isQCChannel`) -/

/-- Spectral vector `v_{x,j} = √(λ_j(E_x)) · u_{x,j}` for a PSD POVM element `E_x`. -/
private def povmVec {d : ℕ} (E : Matrix (Fin d) (Fin d) ℂ) (hE : E.PosSemidef)
    (j : Fin d) : Fin d → ℂ :=
  fun b => (Real.sqrt (hE.isHermitian.eigenvalues j) : ℂ) * hermEigUnitary hE.isHermitian b j

private lemma povmVec_outer_sum {d : ℕ} (E : Matrix (Fin d) (Fin d) ℂ) (hE : E.PosSemidef) :
    ∑ j : Fin d, Matrix.of (fun a b => povmVec E hE j a * star (povmVec E hE j b)) = E := by
  have hspec := hermEig_spectral hE.isHermitian
  ext a b
  rw [Matrix.sum_apply]
  conv_rhs => rw [hspec]
  simp only [Matrix.of_apply, povmVec, Matrix.mul_apply, Matrix.diagonal_apply,
    Matrix.conjTranspose_apply, map_mul, Complex.star_def, Complex.conj_ofReal]
  have h1 : ∀ j : Fin d,
      (∑ x : Fin d, hermEigUnitary hE.isHermitian a x *
        if x = j then (hE.isHermitian.eigenvalues x : ℂ) else 0) =
      hermEigUnitary hE.isHermitian a j * (hE.isHermitian.eigenvalues j : ℂ) := fun j => by
    rw [Finset.sum_eq_single j (fun x _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ j) h)]
    simp
  simp_rw [h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hnn : 0 ≤ hE.isHermitian.eigenvalues j := hE.eigenvalues_nonneg j
  have hsq : (Real.sqrt (hE.isHermitian.eigenvalues j) : ℂ) * (Real.sqrt (hE.isHermitian.eigenvalues j) : ℂ) =
      (hE.isHermitian.eigenvalues j : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
  calc (Real.sqrt (hE.isHermitian.eigenvalues j) : ℂ) * hermEigUnitary hE.isHermitian a j *
        ((Real.sqrt (hE.isHermitian.eigenvalues j) : ℂ) * starRingEnd ℂ (hermEigUnitary hE.isHermitian b j))
      = ((Real.sqrt (hE.isHermitian.eigenvalues j) : ℂ) * (Real.sqrt (hE.isHermitian.eigenvalues j) : ℂ)) *
        (hermEigUnitary hE.isHermitian a j * starRingEnd ℂ (hermEigUnitary hE.isHermitian b j)) := by ring
    _ = hermEigUnitary hE.isHermitian a j * (hE.isHermitian.eigenvalues j : ℂ) *
        starRingEnd ℂ (hermEigUnitary hE.isHermitian b j) := by rw [hsq]; ring

/-- Quantum–classical (measurement) channel induced by a finite-outcome POVM `{E_x}_{x ∈ Fin k}`
with `E_x ≥ 0` and `∑_x E_x = I`: `M(ρ) = ∑_x Tr(E_x ρ) |x⟩⟨x|`. -/
def povmChannel {d k : ℕ} (E : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hE_psd : ∀ x, (E x).PosSemidef) (hE_sum : ∑ x : Fin k, E x = 1) :
    QuantumChannel d k where
  numKraus := k * d
  kraus idx :=
    let x := (finProdFinEquiv.symm idx).1
    let j := (finProdFinEquiv.symm idx).2
    Matrix.of fun a b => if a = x then star (povmVec (E x) (hE_psd x) j b) else 0
  tracePreserving := by
    rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun p : Fin k × Fin d =>
      (Matrix.of fun (a : Fin k) (b : Fin d) => if a = p.1 then star (povmVec (E p.1) (hE_psd p.1) p.2 b) else 0)ᴴ *
      (Matrix.of fun (a : Fin k) (b : Fin d) => if a = p.1 then star (povmVec (E p.1) (hE_psd p.1) p.2 b) else 0))
      (fun _ => rfl), Fintype.sum_prod_type]
    have hinner : ∀ x : Fin k,
        (∑ j : Fin d,
          (Matrix.of fun (a : Fin k) (b : Fin d) => if a = x then star (povmVec (E x) (hE_psd x) j b) else 0)ᴴ *
          (Matrix.of fun (a : Fin k) (b : Fin d) => if a = x then star (povmVec (E x) (hE_psd x) j b) else 0)) =
        E x := fun x => by
      conv_rhs => rw [← povmVec_outer_sum (E x) (hE_psd x)]
      refine Finset.sum_congr rfl fun j _ => ?_
      ext a b
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single x (fun c _ hc => by simp [hc]) (fun h => absurd (Finset.mem_univ x) h)]
      simp
    simp_rw [hinner, hE_sum]

lemma povmChannel_applyMat {d k : ℕ} (E : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hE_psd : ∀ x, (E x).PosSemidef) (hE_sum : ∑ x : Fin k, E x = 1)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    (povmChannel E hE_psd hE_sum).applyMat X =
      Matrix.diagonal (fun x : Fin k => (E x * X).trace) := by
  unfold QuantumChannel.applyMat povmChannel
  dsimp only
  rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun p : Fin k × Fin d =>
    (Matrix.of fun (a : Fin k) (b : Fin d) => if a = p.1 then star (povmVec (E p.1) (hE_psd p.1) p.2 b) else 0) *
    X *
    (Matrix.of fun (a : Fin k) (b : Fin d) => if a = p.1 then star (povmVec (E p.1) (hE_psd p.1) p.2 b) else 0)ᴴ)
    (fun _ => rfl), Fintype.sum_prod_type]
  ext a b
  rw [Matrix.sum_apply]
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases hab : a = b
  · subst hab
    simp only [Matrix.diagonal_apply_eq]
    rw [Finset.sum_eq_single a (fun x _ hx => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun c _ => by simp [Ne.symm hx]) (fun h => absurd (Finset.mem_univ a) h)]
    have hsum : (∑ j : Fin d, ∑ c : Fin d, (∑ r : Fin d,
        star (povmVec (E a) (hE_psd a) j r) * X r c) * povmVec (E a) (hE_psd a) j c) =
        ∑ c : Fin d, ∑ r : Fin d,
          (∑ j : Fin d, povmVec (E a) (hE_psd a) j c * star (povmVec (E a) (hE_psd a) j r)) * X r c := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      refine Finset.sum_congr rfl fun j _ => by ring
    simp only [↓reduceIte, star_star]
    rw [hsum]
    have hE := povmVec_outer_sum (E a) (hE_psd a)
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => ?_
    have hcr := congrFun (congrFun hE c) r
    simp only [Matrix.sum_apply, Matrix.of_apply] at hcr
    rw [hcr]
  · rw [Matrix.diagonal_apply_ne _ hab]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun c _ => ?_
    by_cases hax : a = x
    · subst hax; simp [Ne.symm hab]
    · simp [hax]

/-- Every finite-outcome POVM channel `povmChannel E hE_psd hE_sum` satisfies `IsQCChannel`
(Theorem 1(1), proving `IsQCChannel` covers all quantum–classical measurement channels). -/
theorem povmChannel_isQCChannel {d k : ℕ} (E : Fin k → Matrix (Fin d) (Fin d) ℂ)
    (hE_psd : ∀ x, (E x).PosSemidef) (hE_sum : ∑ x : Fin k, E x = 1) :
    IsQCChannel (povmChannel E hE_psd hE_sum) := by
  intro d₂ ρ
  have hd₂ : 0 < d₂ := by
    by_contra h0
    have hd20 : d₂ = 0 := by omega
    subst hd20
    have htr := ρ.trace_one
    simp [Matrix.trace] at htr
  let M := povmChannel E hE_psd hE_sum
  -- Unnormalized conditional block on system B for outcome `x`:
  let Bx : Fin k → Matrix (Fin d₂) (Fin d₂) ℂ := fun x =>
    ∑ j : Fin d,
      (Matrix.of fun (i : Fin d₂) (r : Fin (d * d₂)) =>
        if (finProdFinEquiv.symm r).2 = i then star (povmVec (E x) (hE_psd x) j (finProdFinEquiv.symm r).1) else 0) *
      ρ.mat *
      (Matrix.of fun (i : Fin d₂) (r : Fin (d * d₂)) =>
        if (finProdFinEquiv.symm r).2 = i then star (povmVec (E x) (hE_psd x) j (finProdFinEquiv.symm r).1) else 0)ᴴ
  have hBx_psd : ∀ x, (Bx x).PosSemidef := fun x =>
    Finset.sum_induction _ (fun M : Matrix (Fin d₂) (Fin d₂) ℂ => M.PosSemidef)
      (fun _ _ hA hB => hA.add hB) Matrix.PosSemidef.zero
      fun j _ => by
        let K : Matrix (Fin d₂) (Fin (d * d₂)) ℂ := Matrix.of fun i r =>
          if (finProdFinEquiv.symm r).2 = i then star (povmVec (E x) (hE_psd x) j (finProdFinEquiv.symm r).1) else 0
        have hK := posSemidef_conj ρ.posSemidef Kᴴ
        simpa only [K, Matrix.conjTranspose_conjTranspose] using hK
  have hBx_entry : ∀ x i₁ i₂, Bx x i₁ i₂ =
      ∑ a : Fin d, ∑ b : Fin d, E x b a * ρ.mat (finProdFinEquiv (a, i₁)) (finProdFinEquiv (b, i₂)) := by
    intro x i₁ i₂
    simp only [Bx, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    have hterm : ∀ j : Fin d,
        (∑ r : Fin (d * d₂),
          (∑ s : Fin (d * d₂),
            (if (finProdFinEquiv.symm s).2 = i₁ then star (povmVec (E x) (hE_psd x) j (finProdFinEquiv.symm s).1) else 0) *
            ρ.mat s r) *
          star (if (finProdFinEquiv.symm r).2 = i₂ then star (povmVec (E x) (hE_psd x) j (finProdFinEquiv.symm r).1) else 0)) =
        ∑ a : Fin d, ∑ b : Fin d,
          (povmVec (E x) (hE_psd x) j b * star (povmVec (E x) (hE_psd x) j a)) *
          ρ.mat (finProdFinEquiv (a, i₁)) (finProdFinEquiv (b, i₂)) := fun j => by
      rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun q : Fin d × Fin d₂ =>
        (∑ s : Fin (d * d₂),
          (if (finProdFinEquiv.symm s).2 = i₁ then star (povmVec (E x) (hE_psd x) j (finProdFinEquiv.symm s).1) else 0) *
          ρ.mat s (finProdFinEquiv q)) *
        star (if q.2 = i₂ then star (povmVec (E x) (hE_psd x) j q.1) else 0)) (fun r => by simp only [Equiv.apply_symm_apply]),
        Fintype.sum_prod_type]
      have hinner : ∀ b : Fin d,
          (∑ c : Fin d₂,
            (∑ s : Fin (d * d₂),
              (if (finProdFinEquiv.symm s).2 = i₁ then star (povmVec (E x) (hE_psd x) j (finProdFinEquiv.symm s).1) else 0) *
              ρ.mat s (finProdFinEquiv (b, c))) *
            star (if c = i₂ then star (povmVec (E x) (hE_psd x) j b) else 0)) =
          ∑ a : Fin d,
            (povmVec (E x) (hE_psd x) j b * star (povmVec (E x) (hE_psd x) j a)) *
            ρ.mat (finProdFinEquiv (a, i₁)) (finProdFinEquiv (b, i₂)) := fun b => by
        rw [Finset.sum_eq_single i₂ (fun c _ hc => by simp [hc]) (fun h => absurd (Finset.mem_univ i₂) h)]
        simp only [↓reduceIte, star_star]
        rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun q : Fin d × Fin d₂ =>
          (if q.2 = i₁ then star (povmVec (E x) (hE_psd x) j q.1) else 0) *
          ρ.mat (finProdFinEquiv q) (finProdFinEquiv (b, i₂))) (fun s => by simp only [Equiv.apply_symm_apply]),
          Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single i₁ (fun c _ hc => by simp [hc]) (fun h => absurd (Finset.mem_univ i₁) h)]
        simp only [↓reduceIte]; ring
      simp_rw [hinner]
      exact Finset.sum_comm
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_mul]
    have hE := congrFun (congrFun (povmVec_outer_sum (E x) (hE_psd x)) b) a
    simp only [Matrix.sum_apply, Matrix.of_apply] at hE
    rw [hE]
  have hBx_trace : ∀ x, (Bx x).trace = (E x * partialTraceB (dA := d) (dB := d₂) ρ.mat).trace := fun x => by
    simp only [Matrix.trace, Matrix.diag_apply, hBx_entry, Matrix.mul_apply, partialTraceB]
    rw [Finset.sum_comm]
    calc (∑ a : Fin d, ∑ i : Fin d₂, ∑ b : Fin d,
            E x b a * ρ.mat (finProdFinEquiv (a, i)) (finProdFinEquiv (b, i)))
        = ∑ a : Fin d, ∑ b : Fin d, ∑ i : Fin d₂,
            E x b a * ρ.mat (finProdFinEquiv (a, i)) (finProdFinEquiv (b, i)) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ b : Fin d, ∑ a : Fin d, ∑ i : Fin d₂,
            E x b a * ρ.mat (finProdFinEquiv (a, i)) (finProdFinEquiv (b, i)) := Finset.sum_comm
      _ = ∑ b : Fin d, ∑ a : Fin d,
            E x b a * ∑ i : Fin d₂, ρ.mat (finProdFinEquiv (a, i)) (finProdFinEquiv (b, i)) :=
          Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ b : Fin d, ∑ a : Fin d,
            E x b a * (Matrix.of fun a₁ a₂ => ∑ i : Fin d₂, ρ.mat ⟨a₁.val * d₂ + i.val, by nlinarith [a₁.isLt, i.isLt]⟩
              ⟨a₂.val * d₂ + i.val, by nlinarith [a₂.isLt, i.isLt]⟩) a b := by
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
          congr 1
          simp only [Matrix.of_apply]
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1 <;> exact Fin.ext (by simp [finProdFinEquiv, Nat.mul_comm, Nat.add_comm])
  let p : Fin k → ℝ := fun x => (Bx x).trace.re
  have hp0 : ∀ x, 0 ≤ p x := fun x => by
    have hre : (Bx x).trace.re = ∑ i : Fin d₂, (Bx x i i).re := by
      simp [Matrix.trace, Complex.re_sum]
    rw [show p x = (Bx x).trace.re from rfl, hre]
    exact Finset.sum_nonneg fun i _ => (posSemidef_diag_entry (hBx_psd x) i).1
  have hBx_tr_im : ∀ x, (Bx x).trace.im = 0 := fun x => by
    simp only [Matrix.trace, Matrix.diag_apply, Complex.im_sum]
    exact Finset.sum_eq_zero fun i _ => (posSemidef_diag_entry (hBx_psd x) i).2
  have hBx_tr_real : ∀ x, (Bx x).trace = (p x : ℂ) := fun x => Complex.ext rfl (hBx_tr_im x)
  have hp1 : ∑ x : Fin k, p x = 1 := by
    have hsum : (∑ x : Fin k, (Bx x).trace) = 1 := by
      simp_rw [hBx_trace, ← Matrix.trace_sum, ← Finset.sum_mul, hE_sum, Matrix.one_mul,
        partialTraceB_trace, ρ.trace_one]
    have := congrArg Complex.re hsum
    simpa [Complex.re_sum, p] using this
  let ρs : Fin k → DensityMatrix d₂ := fun x =>
    if hpx : 0 < p x then
      { mat := (((p x)⁻¹ : ℝ) : ℂ) • Bx x
        posSemidef := (hBx_psd x).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hpx.le))
        trace_one := by
          rw [Matrix.trace_smul, hBx_tr_real, smul_eq_mul,
            ← Complex.ofReal_mul, inv_mul_cancel₀ hpx.ne', Complex.ofReal_one] }
    else pureState (Pi.single ⟨0, hd₂⟩ (1 : ℂ)) (stdBasis_norm_sq ⟨0, hd₂⟩)
  have hpx_mul : ∀ x, ((p x : ℂ) • (ρs x).mat) = Bx x := fun x => by
    by_cases hpx : 0 < p x
    · simp only [ρs, dif_pos hpx, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ hpx.ne', Complex.ofReal_one, one_smul]
    · have hpz : p x = 0 := le_antisymm (not_lt.mp hpx) (hp0 x)
      have hBx0 : Bx x = 0 := by
        have htr0 : ∑ i : Fin d₂, (hBx_psd x).isHermitian.eigenvalues i = 0 := by
          have h1 : (Bx x).trace = ∑ i : Fin d₂, ((hBx_psd x).isHermitian.eigenvalues i : ℂ) := by
            conv_lhs => rw [hermEig_spectral (hBx_psd x).isHermitian]
            rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hermEigUnitary_mul_self, Matrix.one_mul,
              Matrix.trace_diagonal]
          have h2 := congrArg Complex.re h1
          simp only [Complex.re_sum, Complex.ofReal_re] at h2
          rw [← h2, hBx_tr_real x, Complex.ofReal_re, hpz]
        have hev0 : ∀ i : Fin d₂, (hBx_psd x).isHermitian.eigenvalues i = 0 := fun i =>
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (hBx_psd x).eigenvalues_nonneg j)).mp htr0 i (Finset.mem_univ i)
        rw [hermEig_spectral (hBx_psd x).isHermitian]
        have hd0 : Matrix.diagonal (fun i : Fin d₂ => ((hBx_psd x).isHermitian.eigenvalues i : ℂ)) = 0 := by
          ext i j; simp [Matrix.diagonal_apply, hev0]
        rw [hd0, Matrix.mul_zero, Matrix.zero_mul]
      simp [hpz, hBx0]
  refine ⟨p, ρs, hp0, hp1, ?_, ?_⟩
  · -- `(M ⊗ id)(ρ) = cqBlockMat p (fun x => (ρs x).mat)`:
    change (channelTensor M (idQuantumChannel d₂)).applyMat ρ.mat = _
    rw [channelTensor_applyMat_eq]
    unfold tensorChannelApply M povmChannel idQuantumChannel
    dsimp only
    simp_rw [Fin.sum_univ_one]
    rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun q : Fin k × Fin d =>
      kronMat (Matrix.of fun (a : Fin k) (b : Fin d) => if a = q.1 then star (povmVec (E q.1) (hE_psd q.1) q.2 b) else 0) (1 : Matrix (Fin d₂) (Fin d₂) ℂ) *
      ρ.mat *
      (kronMat (Matrix.of fun (a : Fin k) (b : Fin d) => if a = q.1 then star (povmVec (E q.1) (hE_psd q.1) q.2 b) else 0) (1 : Matrix (Fin d₂) (Fin d₂) ℂ))ᴴ)
      (fun _ => rfl), Fintype.sum_prod_type]
    ext r s
    obtain ⟨⟨r₁, r₂⟩, rfl⟩ := finProdFinEquiv.surjective r
    obtain ⟨⟨s₁, s₂⟩, rfl⟩ := finProdFinEquiv.surjective s
    rw [cqBlockMat, Matrix.of_apply]
    simp only [Equiv.symm_apply_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    by_cases h1 : r₁ = s₁
    · subst h1
      simp only [↓reduceIte]
      have hmul_eq : (p r₁ : ℂ) * (ρs r₁).mat r₂ s₂ = Bx r₁ r₂ s₂ := by
        have := congrFun (congrFun (hpx_mul r₁) r₂) s₂
        simpa [Matrix.smul_apply] using this
      rw [hmul_eq, hBx_entry, Finset.sum_eq_single r₁
        (fun x _ hx => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun u _ => by
          rw [Finset.sum_eq_zero fun v _ => by
            obtain ⟨⟨v₁, v₂⟩, rfl⟩ := finProdFinEquiv.surjective v
            rw [kronMat_finProdFinEquiv]; simp [Matrix.of_apply, Ne.symm hx], zero_mul])
        (fun h => absurd (Finset.mem_univ r₁) h)]
      have hj_eq : ∀ j : Fin d,
          (∑ u : Fin (d * d₂), (∑ v : Fin (d * d₂),
            kronMat (Matrix.of fun (a : Fin k) (b : Fin d) => if a = r₁ then star (povmVec (E r₁) (hE_psd r₁) j b) else 0) (1 : Matrix (Fin d₂) (Fin d₂) ℂ)
              (finProdFinEquiv (r₁, r₂)) v * ρ.mat v u) *
            star (kronMat (Matrix.of fun (a : Fin k) (b : Fin d) => if a = r₁ then star (povmVec (E r₁) (hE_psd r₁) j b) else 0) (1 : Matrix (Fin d₂) (Fin d₂) ℂ)
              (finProdFinEquiv (r₁, s₂)) u)) =
          ∑ a : Fin d, ∑ b : Fin d,
            (povmVec (E r₁) (hE_psd r₁) j b * star (povmVec (E r₁) (hE_psd r₁) j a)) *
            ρ.mat (finProdFinEquiv (a, r₂)) (finProdFinEquiv (b, s₂)) := fun j => by
        rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun q : Fin d × Fin d₂ =>
          (∑ v : Fin (d * d₂),
            kronMat (Matrix.of fun (a : Fin k) (b : Fin d) => if a = r₁ then star (povmVec (E r₁) (hE_psd r₁) j b) else 0) (1 : Matrix (Fin d₂) (Fin d₂) ℂ)
              (finProdFinEquiv (r₁, r₂)) v * ρ.mat v (finProdFinEquiv q)) *
          star (kronMat (Matrix.of fun (a : Fin k) (b : Fin d) => if a = r₁ then star (povmVec (E r₁) (hE_psd r₁) j b) else 0) (1 : Matrix (Fin d₂) (Fin d₂) ℂ)
            (finProdFinEquiv (r₁, s₂)) (finProdFinEquiv q))) (fun u => by simp only [Equiv.apply_symm_apply]),
          Fintype.sum_prod_type]
        have hinner : ∀ b : Fin d,
            (∑ c : Fin d₂,
              (∑ v : Fin (d * d₂),
                kronMat (Matrix.of fun (a : Fin k) (b : Fin d) => if a = r₁ then star (povmVec (E r₁) (hE_psd r₁) j b) else 0) (1 : Matrix (Fin d₂) (Fin d₂) ℂ)
                  (finProdFinEquiv (r₁, r₂)) v * ρ.mat v (finProdFinEquiv (b, c))) *
              star (kronMat (Matrix.of fun (a : Fin k) (b : Fin d) => if a = r₁ then star (povmVec (E r₁) (hE_psd r₁) j b) else 0) (1 : Matrix (Fin d₂) (Fin d₂) ℂ)
                (finProdFinEquiv (r₁, s₂)) (finProdFinEquiv (b, c)))) =
            ∑ a : Fin d,
              (povmVec (E r₁) (hE_psd r₁) j b * star (povmVec (E r₁) (hE_psd r₁) j a)) *
              ρ.mat (finProdFinEquiv (a, r₂)) (finProdFinEquiv (b, s₂)) := fun b => by
          rw [Finset.sum_eq_single s₂ (fun c _ hc => by
            rw [kronMat_finProdFinEquiv]; simp [Matrix.one_apply, Ne.symm hc])
            (fun h => absurd (Finset.mem_univ s₂) h)]
          rw [kronMat_finProdFinEquiv]
          simp only [Matrix.of_apply, ↓reduceIte, Matrix.one_apply_eq, mul_one, star_star]
          rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun q : Fin d × Fin d₂ =>
            kronMat (Matrix.of fun (a : Fin k) (b : Fin d) => if a = r₁ then star (povmVec (E r₁) (hE_psd r₁) j b) else 0) (1 : Matrix (Fin d₂) (Fin d₂) ℂ)
              (finProdFinEquiv (r₁, r₂)) (finProdFinEquiv q) * ρ.mat (finProdFinEquiv q) (finProdFinEquiv (b, s₂)))
            (fun v => by simp only [Equiv.apply_symm_apply]), Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single r₂ (fun c _ hc => by
            rw [kronMat_finProdFinEquiv]; simp [Matrix.one_apply, Ne.symm hc])
            (fun h => absurd (Finset.mem_univ r₂) h)]
          rw [kronMat_finProdFinEquiv]
          simp only [Matrix.of_apply, ↓reduceIte, Matrix.one_apply_eq, mul_one]; ring
        simp_rw [hinner]; exact Finset.sum_comm
      simp_rw [hj_eq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.sum_mul]
      have hE := congrFun (congrFun (povmVec_outer_sum (E r₁) (hE_psd r₁)) b) a
      simp only [Matrix.sum_apply, Matrix.of_apply] at hE
      rw [hE]
    · simp only [h1, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun u _ => ?_
      by_cases hrx : r₁ = x
      · subst hrx
        obtain ⟨⟨u₁, u₂⟩, rfl⟩ := finProdFinEquiv.surjective u
        rw [kronMat_finProdFinEquiv]
        simp [Matrix.of_apply, Ne.symm h1]
      · rw [Finset.sum_eq_zero fun v _ => ?_, zero_mul]
        obtain ⟨⟨v₁, v₂⟩, rfl⟩ := finProdFinEquiv.surjective v
        rw [kronMat_finProdFinEquiv]
        simp [Matrix.of_apply, hrx]
  · -- `M(Tr_B ρ) = diagProbMat p`:
    rw [povmChannel_applyMat]
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [diagProbMat, Matrix.diagonal_apply_eq, ← hBx_trace, hBx_tr_real]
    · simp only [diagProbMat, Matrix.diagonal_apply_ne _ hab]

/-! ### 2. Unitary Equivariance and `n`-Fold QC–Quantum Percolation -/

/-- If two channels are intertwined by unitaries `U₁, U₂`, they have the same `η_D`. -/
lemma etaD_eq_of_unitary_intertwine {d₁ d₂ d₁' d₂' : ℕ}
    (Φ : QuantumChannel d₁ d₂) (Ψ : QuantumChannel d₁' d₂')
    (U₁ : Matrix (Fin d₁') (Fin d₁) ℂ) (hU₁_l : U₁ᴴ * U₁ = 1) (hU₁_r : U₁ * U₁ᴴ = 1)
    (U₂ : Matrix (Fin d₂') (Fin d₂) ℂ) (hU₂_l : U₂ᴴ * U₂ = 1)
    (hinter : ∀ X : Matrix (Fin d₁) (Fin d₁) ℂ,
      U₂ * Φ.applyMat X * U₂ᴴ = Ψ.applyMat (U₁ * X * U₁ᴴ)) :
    etaD umegakiRelEntropy Φ = etaD umegakiRelEntropy Ψ := by
  let conjIn : DensityMatrix d₁ → DensityMatrix d₁' := fun ρ =>
    { mat := U₁ * ρ.mat * U₁ᴴ
      posSemidef := by simpa [Matrix.conjTranspose_conjTranspose] using posSemidef_conj ρ.posSemidef U₁ᴴ
      trace_one := by
        calc (U₁ * ρ.mat * U₁ᴴ).trace = (U₁ᴴ * (U₁ * ρ.mat)).trace := Matrix.trace_mul_comm _ _
          _ = ((U₁ᴴ * U₁) * ρ.mat).trace := by rw [Matrix.mul_assoc]
          _ = 1 := by rw [hU₁_l, Matrix.one_mul, ρ.trace_one] }
  let conjInInv : DensityMatrix d₁' → DensityMatrix d₁ := fun ρ' =>
    { mat := U₁ᴴ * ρ'.mat * U₁
      posSemidef := posSemidef_conj ρ'.posSemidef U₁
      trace_one := by
        calc (U₁ᴴ * ρ'.mat * U₁).trace = (U₁ * (U₁ᴴ * ρ'.mat)).trace := Matrix.trace_mul_comm _ _
          _ = ((U₁ * U₁ᴴ) * ρ'.mat).trace := by rw [Matrix.mul_assoc]
          _ = 1 := by rw [hU₁_r, Matrix.one_mul, ρ'.trace_one] }
  have hinv_r : ∀ ρ' : DensityMatrix d₁', conjIn (conjInInv ρ') = ρ' := fun ρ' => by
    refine densityMatrix_ext ?_
    change U₁ * (U₁ᴴ * ρ'.mat * U₁) * U₁ᴴ = ρ'.mat
    calc U₁ * (U₁ᴴ * ρ'.mat * U₁) * U₁ᴴ = (U₁ * U₁ᴴ) * ρ'.mat * (U₁ * U₁ᴴ) := by simp only [Matrix.mul_assoc]
      _ = ρ'.mat := by rw [hU₁_r, Matrix.one_mul, Matrix.mul_one]
  unfold etaD
  congr 1; ext r; constructor
  · rintro ⟨ρ, σ, hpos, hfin, rfl⟩
    refine ⟨conjIn ρ, conjIn σ, ?_, ?_, ?_⟩
    · have hD := umegakiD_isometry_eq U₁ hU₁_l ρ σ (conjIn ρ) (conjIn σ) rfl rfl
      change 0 < umegakiD _ _; rw [hD]; exact hpos
    · have hD := umegakiD_isometry_eq U₁ hU₁_l ρ σ (conjIn ρ) (conjIn σ) rfl rfl
      change umegakiD _ _ < ⊤; rw [hD]; exact hfin
    · have hD1 := umegakiD_isometry_eq U₁ hU₁_l ρ σ (conjIn ρ) (conjIn σ) rfl rfl
      have hD2 := umegakiD_isometry_eq U₂ hU₂_l (applyDensity Φ ρ) (applyDensity Φ σ)
        (applyDensity Ψ (conjIn ρ)) (applyDensity Ψ (conjIn σ)) (hinter ρ.mat).symm (hinter σ.mat).symm
      change _ = (umegakiD _ _).toReal / (umegakiD _ _).toReal
      rw [hD1, hD2]; rfl
  · rintro ⟨ρ', σ', hpos, hfin, rfl⟩
    refine ⟨conjInInv ρ', conjInInv σ', ?_, ?_, ?_⟩
    · have hD := umegakiD_isometry_eq U₁ hU₁_l (conjInInv ρ') (conjInInv σ') ρ' σ'
        (congrArg DensityMatrix.mat (hinv_r ρ')).symm (congrArg DensityMatrix.mat (hinv_r σ')).symm
      change 0 < umegakiD _ _; rw [← hD]; exact hpos
    · have hD := umegakiD_isometry_eq U₁ hU₁_l (conjInInv ρ') (conjInInv σ') ρ' σ'
        (congrArg DensityMatrix.mat (hinv_r ρ')).symm (congrArg DensityMatrix.mat (hinv_r σ')).symm
      change umegakiD _ _ < ⊤; rw [← hD]; exact hfin
    · have hD1 := umegakiD_isometry_eq U₁ hU₁_l (conjInInv ρ') (conjInInv σ') ρ' σ'
        (congrArg DensityMatrix.mat (hinv_r ρ')).symm (congrArg DensityMatrix.mat (hinv_r σ')).symm
      have h2ρ : (applyDensity Ψ ρ').mat = U₂ * (applyDensity Φ (conjInInv ρ')).mat * U₂ᴴ := by
        have h1 : U₁ * (conjInInv ρ').mat * U₁ᴴ = ρ'.mat := congrArg DensityMatrix.mat (hinv_r ρ')
        have h2 := hinter (conjInInv ρ').mat
        rw [h1] at h2
        exact h2.symm
      have h2σ : (applyDensity Ψ σ').mat = U₂ * (applyDensity Φ (conjInInv σ')).mat * U₂ᴴ := by
        have h1 : U₁ * (conjInInv σ').mat * U₁ᴴ = σ'.mat := congrArg DensityMatrix.mat (hinv_r σ')
        have h2 := hinter (conjInInv σ').mat
        rw [h1] at h2
        exact h2.symm
      have hD2 := umegakiD_isometry_eq U₂ hU₂_l
        (applyDensity Φ (conjInInv ρ')) (applyDensity Φ (conjInInv σ'))
        (applyDensity Ψ ρ') (applyDensity Ψ σ') h2ρ h2σ
      change (umegakiD _ _).toReal / (umegakiD _ _).toReal = (umegakiD _ _).toReal / (umegakiD _ _).toReal
      rw [hD1, hD2]

private def permUnitary {m n : ℕ} (e : Fin m ≃ Fin n) : Matrix (Fin n) (Fin m) ℂ :=
  Matrix.of fun i j => if e j = i then 1 else 0

private lemma permUnitary_mul_self {m n : ℕ} (e : Fin m ≃ Fin n) :
    (permUnitary e)ᴴ * permUnitary e = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permUnitary, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (e i) (fun k _ hk => by simp [Ne.symm hk]) (fun h => absurd (Finset.mem_univ _) h)]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, e.injective.ne (Ne.symm hij)]

private lemma permUnitary_self_mul {m n : ℕ} (e : Fin m ≃ Fin n) :
    permUnitary e * (permUnitary e)ᴴ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permUnitary, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm i) (fun k _ hk => by
    have : e k ≠ i := fun h => hk (by rw [← h, e.symm_apply_apply])
    simp [this]) (fun h => absurd (Finset.mem_univ _) h)]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma permUnitary_conj_apply {m n : ℕ} (e : Fin m ≃ Fin n)
    (A : Matrix (Fin m) (Fin m) ℂ) (i j : Fin n) :
    (permUnitary e * A * (permUnitary e)ᴴ) i j = A (e.symm i) (e.symm j) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permUnitary, Matrix.of_apply]
  rw [Finset.sum_eq_single (e.symm j) (fun k _ hk => by
    have : e k ≠ j := fun h => hk (by rw [← h, e.symm_apply_apply])
    simp [this]) (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single (e.symm i) (fun k _ hk => by
    have : e k ≠ i := fun h => hk (by rw [← h, e.symm_apply_apply])
    simp [this]) (fun h => absurd (Finset.mem_univ _) h)]
  simp

private lemma etaD_channelTensor_reassoc {a₁ a₂ b₁ b₂ c₁ c₂ : ℕ}
    (A : QuantumChannel a₁ a₂) (B : QuantumChannel b₁ b₂) (C : QuantumChannel c₁ c₂) :
    etaD umegakiRelEntropy (channelTensor (channelTensor A B) C) =
      etaD umegakiRelEntropy (channelTensor B (channelTensor A C)) := by
  -- Explicit equivalence `(a, b), c ↦ b, (a, c)`:
  let e1 : Fin ((a₁ * b₁) * c₁) ≃ Fin (b₁ * (a₁ * c₁)) :=
    { toFun := fun x =>
        let p := finProdFinEquiv.symm x
        let ab := finProdFinEquiv.symm p.1
        finProdFinEquiv (ab.2, finProdFinEquiv (ab.1, p.2))
      invFun := fun y =>
        let q := finProdFinEquiv.symm y
        let ac := finProdFinEquiv.symm q.2
        finProdFinEquiv (finProdFinEquiv (ac.1, q.1), ac.2)
      left_inv := fun x => by simp only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv := fun y => by simp only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply] }
  let e2 : Fin ((a₂ * b₂) * c₂) ≃ Fin (b₂ * (a₂ * c₂)) :=
    { toFun := fun x =>
        let p := finProdFinEquiv.symm x
        let ab := finProdFinEquiv.symm p.1
        finProdFinEquiv (ab.2, finProdFinEquiv (ab.1, p.2))
      invFun := fun y =>
        let q := finProdFinEquiv.symm y
        let ac := finProdFinEquiv.symm q.2
        finProdFinEquiv (finProdFinEquiv (ac.1, q.1), ac.2)
      left_inv := fun x => by simp only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv := fun y => by simp only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply] }
  refine etaD_eq_of_unitary_intertwine _ _ (permUnitary e1) (permUnitary_mul_self e1)
    (permUnitary_self_mul e1) (permUnitary e2) (permUnitary_mul_self e2) fun X => ?_
  -- Expand both sides as sums over `Fin A.numKraus × Fin B.numKraus × Fin C.numKraus`:
  rw [channelTensor_applyMat_eq, channelTensor_applyMat_eq]
  unfold tensorChannelApply channelTensor
  dsimp only
  have hK : ∀ (i : Fin A.numKraus) (j : Fin B.numKraus) (k : Fin C.numKraus),
      permUnitary e2 * kronMat (kronMat (A.kraus i) (B.kraus j)) (C.kraus k) * (permUnitary e1)ᴴ =
      kronMat (B.kraus j) (kronMat (A.kraus i) (C.kraus k)) := fun i j k => by
    ext r s
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permUnitary, Matrix.of_apply]
    rw [Finset.sum_eq_single (e1.symm s) (fun u _ hu => by
      have : e1 u ≠ s := fun h => hu (by rw [← h, e1.symm_apply_apply])
      simp [this]) (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single (e2.symm r) (fun u _ hu => by
      have : e2 u ≠ r := fun h => hu (by rw [← h, e2.symm_apply_apply])
      simp [this]) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [e1.apply_symm_apply, e2.apply_symm_apply, ↓reduceIte, one_mul, mul_one, star_one]
    simp only [e1, e2, Equiv.coe_fn_symm_mk]
    have hr : r = finProdFinEquiv ((finProdFinEquiv.symm r).1,
        finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm r).2).1,
          (finProdFinEquiv.symm (finProdFinEquiv.symm r).2).2)) := by
      simp only [Prod.mk.eta, Equiv.apply_symm_apply]
    have hs : s = finProdFinEquiv ((finProdFinEquiv.symm s).1,
        finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm s).2).1,
          (finProdFinEquiv.symm (finProdFinEquiv.symm s).2).2)) := by
      simp only [Prod.mk.eta, Equiv.apply_symm_apply]
    conv_rhs => rw [hr, hs]
    simp only [kronMat_finProdFinEquiv]; ring
  rw [Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [Matrix.mul_sum, Matrix.sum_mul]
  rw [← Fintype.sum_prod_type']
  have hlhs : (∑ x : Fin (A.numKraus * B.numKraus) × Fin C.numKraus,
      permUnitary e2 * (kronMat (kronMat (A.kraus (finProdFinEquiv.symm x.1).1) (B.kraus (finProdFinEquiv.symm x.1).2)) (C.kraus x.2) * X *
        (kronMat (kronMat (A.kraus (finProdFinEquiv.symm x.1).1) (B.kraus (finProdFinEquiv.symm x.1).2)) (C.kraus x.2))ᴴ) * (permUnitary e2)ᴴ) =
      ∑ p : (Fin A.numKraus × Fin B.numKraus) × Fin C.numKraus,
        permUnitary e2 * (kronMat (kronMat (A.kraus p.1.1) (B.kraus p.1.2)) (C.kraus p.2) * X *
          (kronMat (kronMat (A.kraus p.1.1) (B.kraus p.1.2)) (C.kraus p.2))ᴴ) * (permUnitary e2)ᴴ :=
    Fintype.sum_equiv (finProdFinEquiv.symm.prodCongr (Equiv.refl _)) _ _ (fun _ => rfl)
  rw [hlhs]
  have hrhs : (∑ b : Fin B.numKraus, ∑ ac : Fin (A.numKraus * C.numKraus),
      kronMat (B.kraus b) (kronMat (A.kraus (finProdFinEquiv.symm ac).1) (C.kraus (finProdFinEquiv.symm ac).2)) *
        (permUnitary e1 * X * (permUnitary e1)ᴴ) *
      (kronMat (B.kraus b) (kronMat (A.kraus (finProdFinEquiv.symm ac).1) (C.kraus (finProdFinEquiv.symm ac).2)))ᴴ) =
      ∑ p : (Fin A.numKraus × Fin B.numKraus) × Fin C.numKraus,
        kronMat (B.kraus p.1.2) (kronMat (A.kraus p.1.1) (C.kraus p.2)) *
          (permUnitary e1 * X * (permUnitary e1)ᴴ) *
        (kronMat (B.kraus p.1.2) (kronMat (A.kraus p.1.1) (C.kraus p.2)))ᴴ := by
    rw [← Fintype.sum_prod_type']
    let eK : Fin B.numKraus × Fin (A.numKraus * C.numKraus) ≃ (Fin A.numKraus × Fin B.numKraus) × Fin C.numKraus :=
      { toFun := fun q => (((finProdFinEquiv.symm q.2).1, q.1), (finProdFinEquiv.symm q.2).2)
        invFun := fun p => (p.1.2, finProdFinEquiv (p.1.1, p.2))
        left_inv := fun q => by simp only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply]
        right_inv := fun p => by simp only [Equiv.symm_apply_apply, Prod.mk.eta, Equiv.apply_symm_apply] }
    exact Fintype.sum_equiv eK _ _ (fun q => by simp [eK])
  rw [hrhs]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← hK p.1.1 p.1.2 p.2, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (permUnitary e1)ᴴ (permUnitary e1), permUnitary_mul_self, Matrix.one_mul]
  rw [← Matrix.mul_assoc (permUnitary e1)ᴴ (permUnitary e1), permUnitary_mul_self, Matrix.one_mul]

theorem etaD_nonneg_all {a b : ℕ} (N : QuantumChannel a b) :
    0 ≤ etaD umegakiRelEntropy N := by
  apply Real.sSup_nonneg
  rintro _ ⟨ρ,σ,_,_,rfl⟩
  exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem etaD_le_one_all {a b : ℕ} (N : QuantumChannel a b) :
    etaD umegakiRelEntropy N ≤ 1 := by
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨ρ,σ,hp,hf,rfl⟩
  exact etaD_ratio_le_one _ N ρ σ hp hf

/-- Theorem 1(1), including trivial factors. -/
theorem umegaki_qc_percolation_all {a b d e : ℕ}
    (M : QuantumChannel a b) (hM : IsQCChannel M) (N : QuantumChannel d e) :
    etaD umegakiRelEntropy (channelTensor M N) ≤
      1 - (1 - etaD umegakiRelEntropy M) * (1 - etaD umegakiRelEntropy N) := by
  refine Real.sSup_le ?_ ?_
  · rintro _ ⟨ρ,σ,hp,hf,rfl⟩
    exact (div_le_iff₀ (ENNReal.toReal_pos hp.ne' hf.ne)).mpr
      (umegaki_qc_quantum_percolation_pointwise M hM N (etaD_le_one_all N) ρ σ hf)
  · nlinarith [etaD_nonneg_all M, etaD_nonneg_all N, etaD_le_one_all N]

/-- **Theorem 1(1) (`n`-fold QC–quantum percolation):**
For any quantum–classical channel `M : QuantumChannel d₁ k`, any channel `N : QuantumChannel d₂ d₂'`
and any `n : ℕ`:
`η_D(M^{⊗ n} ⊗ N) ≤ 1 - (1 - η_D(M))^n (1 - η_D(N))`. -/
theorem umegaki_qc_power_percolation {d₁ k d₂ d₂' : ℕ}
    (M : QuantumChannel d₁ k) (hM : IsQCChannel M) (N : QuantumChannel d₂ d₂') :
    ∀ n : ℕ,
      etaD umegakiRelEntropy (channelTensor (channelPower M n) N) ≤
        1 - (1 - etaD umegakiRelEntropy M) ^ n * (1 - etaD umegakiRelEntropy N)
  | 0 => by
    have heq : etaD umegakiRelEntropy (channelTensor (channelPower M 0) N) =
        etaD umegakiRelEntropy N := by
      let e1 : Fin (1 * d₂) ≃ Fin d₂ :=
        { toFun := fun x => (finProdFinEquiv.symm x).2
          invFun := fun y => finProdFinEquiv (0, y)
          left_inv := fun x => by
            have h0 : (finProdFinEquiv.symm x).1 = 0 := Subsingleton.elim _ _
            conv_rhs => rw [← finProdFinEquiv.apply_symm_apply x]
            rw [← h0]
          right_inv := fun y => by simp }
      let e2 : Fin (1 * d₂') ≃ Fin d₂' :=
        { toFun := fun x => (finProdFinEquiv.symm x).2
          invFun := fun y => finProdFinEquiv (0, y)
          left_inv := fun x => by
            have h0 : (finProdFinEquiv.symm x).1 = 0 := Subsingleton.elim _ _
            conv_rhs => rw [← finProdFinEquiv.apply_symm_apply x]
            rw [← h0]
          right_inv := fun y => by simp }
      refine etaD_eq_of_unitary_intertwine (channelTensor (idQuantumChannel 1) N) N
        (permUnitary e1) (permUnitary_mul_self e1)
        (permUnitary_self_mul e1) (permUnitary e2) (permUnitary_mul_self e2) fun X => ?_
      rw [channelTensor_applyMat_eq]
      unfold tensorChannelApply idQuantumChannel QuantumChannel.applyMat
      dsimp only
      rw [Fin.sum_univ_one, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hK : permUnitary e2 * kronMat (1 : Matrix (Fin 1) (Fin 1) ℂ) (N.kraus j) * (permUnitary e1)ᴴ = N.kraus j := by
        ext r s
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, permUnitary, Matrix.of_apply]
        rw [Finset.sum_eq_single (e1.symm s) (fun u _ hu => by
          have : e1 u ≠ s := fun h => hu (by rw [← h, e1.symm_apply_apply])
          simp [this]) (fun h => absurd (Finset.mem_univ _) h)]
        rw [Finset.sum_eq_single (e2.symm r) (fun u _ hu => by
          have : e2 u ≠ r := fun h => hu (by rw [← h, e2.symm_apply_apply])
          simp [this]) (fun h => absurd (Finset.mem_univ _) h)]
        simp only [e1, e2, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Equiv.symm_apply_apply,
          ↓reduceIte, one_mul, mul_one, star_one, kronMat_finProdFinEquiv, Matrix.one_apply_eq]
      conv_rhs => rw [← hK]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (permUnitary e1)ᴴ (permUnitary e1), permUnitary_mul_self, Matrix.one_mul]
      rw [← Matrix.mul_assoc (permUnitary e1)ᴴ (permUnitary e1), permUnitary_mul_self, Matrix.one_mul]
    rw [heq]; ring_nf; exact le_rfl
  | n + 1 => by
    have ih := umegaki_qc_power_percolation M hM N n
    change etaD umegakiRelEntropy (channelTensor (channelTensor (channelPower M n) M) N) ≤ _
    rw [etaD_channelTensor_reassoc]
    have hstep := umegaki_qc_percolation_all M hM (channelTensor (channelPower M n) N)
    have hM_le1 := etaD_le_one_all M
    have h1mM : 0 ≤ 1 - etaD umegakiRelEntropy M := sub_nonneg.mpr hM_le1
    have hprod_le : (1 - etaD umegakiRelEntropy M) ^ n * (1 - etaD umegakiRelEntropy N) ≤
        1 - etaD umegakiRelEntropy (channelTensor (channelPower M n) N) := by linarith
    have hmul : (1 - etaD umegakiRelEntropy M) * ((1 - etaD umegakiRelEntropy M) ^ n * (1 - etaD umegakiRelEntropy N)) ≤
        (1 - etaD umegakiRelEntropy M) * (1 - etaD umegakiRelEntropy (channelTensor (channelPower M n) N)) :=
      mul_le_mul_of_nonneg_left hprod_le h1mM
    rw [pow_succ']
    linarith

/-! ### 3. Embedded Classical Channels and `η_D(W) = η_KL(W)` -/

/-- Classical KL contraction coefficient `η_KL(W)` of a stochastic matrix `W : Fin k → Fin m → ℝ`. -/
def etaKL {k m : ℕ} (W : Fin k → Fin m → ℝ) : ℝ :=
  sSup { r : ℝ | ∃ p q : Fin k → ℝ,
    (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧
    (∀ x, 0 ≤ q x) ∧ (∑ x, q x = 1) ∧
    0 < klDivENN p q ∧ klDivENN p q < ⊤ ∧
    r = (klDivENN (fun y => ∑ x, p x * W x y) (fun y => ∑ x, q x * W x y)).toReal /
        (klDivENN p q).toReal }

/-- Embedding of a classical stochastic matrix `W : Fin k → Fin m → ℝ` (`0 ≤ W x y`,
`∑ y, W x y = 1`) as a quantum–classical channel `W(ρ) = ∑_y (∑_x ρ_{xx} W(x, y)) |y⟩⟨y|`. -/
def embeddedClassicalChannel {k m : ℕ} (W : Fin k → Fin m → ℝ)
    (hW_nn : ∀ x y, 0 ≤ W x y) (hW_sum : ∀ x, ∑ y : Fin m, W x y = 1) :
    QuantumChannel k m :=
  povmChannel (fun y => Matrix.diagonal (fun x : Fin k => (W x y : ℂ)))
    (fun y => Matrix.PosSemidef.diagonal fun x => Complex.zero_le_real.mpr (hW_nn x y))
    (by
      ext a b
      rw [Matrix.sum_apply]
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_sum, hW_sum,
          Complex.ofReal_one]
      · simp [Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab])

theorem embeddedClassicalChannel_isQCChannel {k m : ℕ} (W : Fin k → Fin m → ℝ)
    (hW_nn : ∀ x y, 0 ≤ W x y) (hW_sum : ∀ x, ∑ y : Fin m, W x y = 1) :
    IsQCChannel (embeddedClassicalChannel W hW_nn hW_sum) :=
  povmChannel_isQCChannel _ _ _

lemma embeddedClassicalChannel_applyMat {k m : ℕ} (W : Fin k → Fin m → ℝ)
    (hW_nn : ∀ x y, 0 ≤ W x y) (hW_sum : ∀ x, ∑ y : Fin m, W x y = 1)
    (X : Matrix (Fin k) (Fin k) ℂ) :
    (embeddedClassicalChannel W hW_nn hW_sum).applyMat X =
      Matrix.diagonal (fun y : Fin m => ∑ x : Fin k, (W x y : ℂ) * X x x) := by
  unfold embeddedClassicalChannel
  rw [povmChannel_applyMat]
  congr 1; funext y
  simp [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]

/-- Diagonal classical inputs already suffice for the lower bound. -/
lemma embeddedClassical_etaKL_le_commuting {k m : ℕ} (W : Fin k → Fin m → ℝ)
    (hW_nn : ∀ x y, 0 ≤ W x y) (hW_sum : ∀ x, ∑ y : Fin m, W x y = 1) :
    etaKL W ≤ commutingEtaD umegakiRelEntropy (embeddedClassicalChannel W hW_nn hW_sum) := by
  let M := embeddedClassicalChannel W hW_nn hW_sum
  refine Real.sSup_le ?_ ?_
  swap
  · refine Real.sSup_nonneg ?_
    rintro _ ⟨_,_,_,_,_,rfl⟩
    exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rintro r ⟨p, q, hp0, hp1, hq0, hq1, hpos, hfin, rfl⟩
  let ρ : DensityMatrix k :=
    { mat := diagProbMat p
      posSemidef := Matrix.PosSemidef.diagonal fun x => Complex.zero_le_real.mpr (hp0 x)
      trace_one := by simp [diagProbMat, Matrix.trace_diagonal, ← Complex.ofReal_sum, hp1] }
  let σ : DensityMatrix k :=
    { mat := diagProbMat q
      posSemidef := Matrix.PosSemidef.diagonal fun x => Complex.zero_le_real.mpr (hq0 x)
      trace_one := by simp [diagProbMat, Matrix.trace_diagonal, ← Complex.ofReal_sum, hq1] }
  have hD_in : umegakiRelEntropy.D ρ σ = klDivENN p q :=
    umegakiRelEntropy.diag_eq_kl p q ρ σ rfl rfl
  have hMρ : (applyDensity M ρ).mat = diagProbMat (fun y => ∑ x, p x * W x y) := by
    change M.applyMat ρ.mat = _; rw [embeddedClassicalChannel_applyMat]
    ext a b; by_cases hab : a = b
    · subst hab; simp [diagProbMat, ρ, Complex.ofReal_sum, mul_comm]
    · simp [diagProbMat, hab]
  have hMσ : (applyDensity M σ).mat = diagProbMat (fun y => ∑ x, q x * W x y) := by
    change M.applyMat σ.mat = _; rw [embeddedClassicalChannel_applyMat]
    ext a b; by_cases hab : a = b
    · subst hab; simp [diagProbMat, σ, Complex.ofReal_sum, mul_comm]
    · simp [diagProbMat, hab]
  have hD_out : umegakiRelEntropy.D (applyDensity M ρ) (applyDensity M σ) =
      klDivENN (fun y => ∑ x, p x * W x y) (fun y => ∑ x, q x * W x y) :=
    umegakiRelEntropy.diag_eq_kl _ _ _ _ hMρ hMσ
  rw [← hD_in, ← hD_out]
  have hcomm : ρ.mat * σ.mat = σ.mat * ρ.mat := by
    simp [ρ,σ,diagProbMat,Matrix.diagonal_mul_diagonal,mul_comm]
  refine le_csSup ⟨1,?_⟩ ⟨ρ,σ,hcomm,hD_in ▸ hpos,hD_in ▸ hfin,rfl⟩
  rintro _ ⟨a,b,_,hp,hf,rfl⟩
  exact etaD_ratio_le_one _ M a b hp hf

/-- **Theorem 1(1) (classical embedding):** For every classical channel `W`,
`η_D(W) = η_KL(W)`. -/
theorem embeddedClassical_etaD_eq_etaKL {k m : ℕ} (W : Fin k → Fin m → ℝ)
    (hW_nn : ∀ x y, 0 ≤ W x y) (hW_sum : ∀ x, ∑ y : Fin m, W x y = 1) :
    etaD umegakiRelEntropy (embeddedClassicalChannel W hW_nn hW_sum) = etaKL W := by
  let M := embeddedClassicalChannel W hW_nn hW_sum
  have hS_bdd : BddAbove { r : ℝ | ∃ p q : Fin k → ℝ,
      (∀ x, 0 ≤ p x) ∧ (∑ x, p x = 1) ∧ (∀ x, 0 ≤ q x) ∧ (∑ x, q x = 1) ∧
      0 < klDivENN p q ∧ klDivENN p q < ⊤ ∧
      r = (klDivENN (fun y => ∑ x, p x * W x y) (fun y => ∑ x, q x * W x y)).toReal /
          (klDivENN p q).toReal } := by
    refine ⟨1, ?_⟩
    rintro r ⟨p, q, hp0, hp1, hq0, hq1, hpos, hfin, rfl⟩
    let ρ : DensityMatrix k :=
      { mat := diagProbMat p
        posSemidef := Matrix.PosSemidef.diagonal fun x => Complex.zero_le_real.mpr (hp0 x)
        trace_one := by simp [diagProbMat, Matrix.trace_diagonal, ← Complex.ofReal_sum, hp1] }
    let σ : DensityMatrix k :=
      { mat := diagProbMat q
        posSemidef := Matrix.PosSemidef.diagonal fun x => Complex.zero_le_real.mpr (hq0 x)
        trace_one := by simp [diagProbMat, Matrix.trace_diagonal, ← Complex.ofReal_sum, hq1] }
    have hD_in : umegakiRelEntropy.D ρ σ = klDivENN p q :=
      umegakiRelEntropy.diag_eq_kl p q ρ σ rfl rfl
    have hMρ : (applyDensity M ρ).mat = diagProbMat (fun y => ∑ x, p x * W x y) := by
      change M.applyMat ρ.mat = _; rw [embeddedClassicalChannel_applyMat]
      ext a b; by_cases hab : a = b
      · subst hab; simp [diagProbMat, ρ, Complex.ofReal_sum, mul_comm]
      · simp [diagProbMat, hab]
    have hMσ : (applyDensity M σ).mat = diagProbMat (fun y => ∑ x, q x * W x y) := by
      change M.applyMat σ.mat = _; rw [embeddedClassicalChannel_applyMat]
      ext a b; by_cases hab : a = b
      · subst hab; simp [diagProbMat, σ, Complex.ofReal_sum, mul_comm]
      · simp [diagProbMat, hab]
    have hD_out : umegakiRelEntropy.D (applyDensity M ρ) (applyDensity M σ) =
        klDivENN (fun y => ∑ x, p x * W x y) (fun y => ∑ x, q x * W x y) :=
      umegakiRelEntropy.diag_eq_kl _ _ _ _ hMρ hMσ
    rw [← hD_in, ← hD_out]
    exact etaD_ratio_le_one umegakiRelEntropy M ρ σ (hD_in ▸ hpos) (hD_in ▸ hfin)
  have hKL : 0 ≤ etaKL W := by
    apply Real.sSup_nonneg
    rintro _ ⟨_,_,_,_,_,_,_,_,rfl⟩
    exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  refine le_antisymm ?_ ?_
  · refine Real.sSup_le ?_ hKL
    rintro r ⟨ρ, σ, hpos, hfin, rfl⟩
    let p : Fin k → ℝ := fun x => (ρ.mat x x).re
    let q : Fin k → ℝ := fun x => (σ.mat x x).re
    have hp0 : ∀ x, 0 ≤ p x := fun x => (posSemidef_diag_entry ρ.posSemidef x).1
    have hq0 : ∀ x, 0 ≤ q x := fun x => (posSemidef_diag_entry σ.posSemidef x).1
    have hp1 : ∑ x, p x = 1 := by
      have := congrArg Complex.re ρ.trace_one; simpa [Matrix.trace, Complex.re_sum, p] using this
    have hq1 : ∑ x, q x = 1 := by
      have := congrArg Complex.re σ.trace_one; simpa [Matrix.trace, Complex.re_sum, q] using this
    have hdeph_ρ : (applyDensity (dephasingChannel k) ρ).mat = diagProbMat p := by
      change (dephasingChannel k).applyMat ρ.mat = _; rw [dephasingChannel_applyMat]
      ext a b; by_cases hab : a = b
      · subst hab; simp only [diagProbMat, Matrix.diagonal_apply_eq]
        exact Complex.ext rfl (posSemidef_diag_entry ρ.posSemidef a).2
      · simp [diagProbMat, hab]
    have hdeph_σ : (applyDensity (dephasingChannel k) σ).mat = diagProbMat q := by
      change (dephasingChannel k).applyMat σ.mat = _; rw [dephasingChannel_applyMat]
      ext a b; by_cases hab : a = b
      · subst hab; simp only [diagProbMat, Matrix.diagonal_apply_eq]
        exact Complex.ext rfl (posSemidef_diag_entry σ.posSemidef a).2
      · simp [diagProbMat, hab]
    have hdeph := umegakiD_dpi (dephasingChannel k) ρ σ
    have hkl_deph : umegakiRelEntropy.D (applyDensity (dephasingChannel k) ρ)
        (applyDensity (dephasingChannel k) σ) = klDivENN p q :=
      umegakiRelEntropy.diag_eq_kl p q _ _ hdeph_ρ hdeph_σ
    have hkl_le : klDivENN p q ≤ umegakiRelEntropy.D ρ σ := hkl_deph ▸ hdeph
    have hkl_fin : klDivENN p q < ⊤ := lt_of_le_of_lt hkl_le hfin
    have hMρ : (applyDensity M ρ).mat = diagProbMat (fun y => ∑ x, p x * W x y) := by
      change M.applyMat ρ.mat = _; rw [embeddedClassicalChannel_applyMat]
      ext a b; by_cases hab : a = b
      · subst hab; simp only [diagProbMat, Matrix.diagonal_apply_eq, Complex.ofReal_sum, Complex.ofReal_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hx : ρ.mat x x = (p x : ℂ) := Complex.ext rfl (posSemidef_diag_entry ρ.posSemidef x).2
        rw [hx, mul_comm]
      · simp [diagProbMat, hab]
    have hMσ : (applyDensity M σ).mat = diagProbMat (fun y => ∑ x, q x * W x y) := by
      change M.applyMat σ.mat = _; rw [embeddedClassicalChannel_applyMat]
      ext a b; by_cases hab : a = b
      · subst hab; simp only [diagProbMat, Matrix.diagonal_apply_eq, Complex.ofReal_sum, Complex.ofReal_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hx : σ.mat x x = (q x : ℂ) := Complex.ext rfl (posSemidef_diag_entry σ.posSemidef x).2
        rw [hx, mul_comm]
      · simp [diagProbMat, hab]
    have hD_out : umegakiRelEntropy.D (applyDensity M ρ) (applyDensity M σ) =
        klDivENN (fun y => ∑ x, p x * W x y) (fun y => ∑ x, q x * W x y) :=
      umegakiRelEntropy.diag_eq_kl _ _ _ _ hMρ hMσ
    by_cases hkl0 : klDivENN p q = 0
    · have hdeph_eq : applyDensity (dephasingChannel k) ρ = applyDensity (dephasingChannel k) σ :=
        (umegakiRelEntropy.eq_zero_iff _ _).mp (hkl_deph.trans hkl0)
      have hpq : p = q := funext fun x => by
        have h := congrFun (congrFun (congrArg DensityMatrix.mat hdeph_eq) x) x
        rw [hdeph_ρ, hdeph_σ] at h
        simpa [diagProbMat] using congrArg Complex.re h
      have hM_eq : applyDensity M ρ = applyDensity M σ :=
        densityMatrix_ext (by rw [hMρ, hMσ, hpq])
      rw [hM_eq, (umegakiRelEntropy.eq_zero_iff _ _).mpr rfl, ENNReal.toReal_zero, zero_div]
      exact hKL
    · have hkl_pos : 0 < klDivENN p q := pos_iff_ne_zero.mpr hkl0
      have hkl_toReal_pos : 0 < (klDivENN p q).toReal := ENNReal.toReal_pos hkl_pos.ne' hkl_fin.ne
      have hden_le : (klDivENN p q).toReal ≤ (umegakiRelEntropy.D ρ σ).toReal :=
        ENNReal.toReal_mono hfin.ne hkl_le
      rw [hD_out]
      exact (div_le_div_of_nonneg_left ENNReal.toReal_nonneg hkl_toReal_pos hden_le).trans
        (le_csSup hS_bdd ⟨p, q, hp0, hp1, hq0, hq1, hkl_pos, hkl_fin, rfl⟩)
  · refine le_trans (embeddedClassical_etaKL_le_commuting W hW_nn hW_sum) ?_
    refine Real.sSup_le ?_ (etaD_nonneg_all M)
    rintro _ ⟨a,b,_,hp,hf,rfl⟩
    exact le_csSup (etaD_bddAbove _ M) ⟨a,b,hp,hf,rfl⟩

/-- **Theorem 1(1) (classical–quantum percolation):**
For any classical channel `W`, any quantum channel `N`, and any `n : ℕ`:
`η_D(W^{⊗ n} ⊗ N) ≤ 1 - (1 - η_KL(W))^n (1 - η_D(N))`. -/
theorem umegaki_classical_quantum_percolation {k m d₂ d₂' : ℕ}
    (W : Fin k → Fin m → ℝ) (hW_nn : ∀ x y, 0 ≤ W x y) (hW_sum : ∀ x, ∑ y : Fin m, W x y = 1)
    (N : QuantumChannel d₂ d₂') (n : ℕ) :
    etaD umegakiRelEntropy (channelTensor (channelPower (embeddedClassicalChannel W hW_nn hW_sum) n) N) ≤
      1 - (1 - etaKL W) ^ n * (1 - etaD umegakiRelEntropy N) := by
  have h := umegaki_qc_power_percolation
    (embeddedClassicalChannel W hW_nn hW_sum) (embeddedClassicalChannel_isQCChannel W hW_nn hW_sum) N n
  rwa [embeddedClassical_etaD_eq_etaKL W hW_nn hW_sum] at h

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries