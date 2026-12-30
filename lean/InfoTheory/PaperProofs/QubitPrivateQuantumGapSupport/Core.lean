import InfoTheory.PaperProofs.QubitPrivateQuantumGapSupport.Channel
import InfoTheory.PaperProofs.QuantumLePrivateCapacity

/-! The ceiling for the regularized capacities of a Kraus channel. -/

noncomputable section
namespace InfoTheory.PaperProofs.QubitPrivateQuantumGap
open Matrix InfoTheory.PaperProofs.SuperactivationQubitChannels
open scoped Matrix ComplexOrder ComplexConjugate

/-- The two definitions of von Neumann entropy agree on Hermitian matrices. -/
lemma matEntropy_eq_S {d : ℕ} {M : Matrix (Fin d) (Fin d) ℂ} (h : M.IsHermitian) :
    matEntropy M = S M := by
  unfold matEntropy S
  rw [dif_pos h, h.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  rfl

/-- Digits of a product index, in the order used by `kronPowerMat`. -/
def digits (d : ℕ) : (n : ℕ) → Fin (d ^ n) ≃ (Fin n → Fin d)
  | 0 => ⟨fun _ => Fin.elim0, fun _ => ⟨0, by simp⟩, fun i => by
      ext; have := i.2; simp only [pow_zero] at this; simp only; omega,
      fun _ => Subsingleton.elim _ _⟩
  | n + 1 => (finProdFinEquiv.symm.trans
      ((digits d n).prodCongr (Equiv.refl _))).trans
      ((Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ : Fin (n+1) => Fin d)))

lemma digits_last {d n : ℕ} (i : Fin (d ^ (n+1))) :
    digits d (n+1) i (Fin.last n) = Fin.modNat (m := d ^ n) (n := d) i := by
  change Fin.snoc (α := fun _ => Fin d) (digits d n (Fin.divNat (m := d ^ n) (n := d) i))
    (Fin.modNat (m := d ^ n) (n := d) i) (Fin.last n) = _
  exact Fin.snoc_last _ _

lemma digits_castSucc {d n : ℕ} (i : Fin (d ^ (n+1))) (a : Fin n) :
    digits d (n+1) i a.castSucc = digits d n (Fin.divNat (m := d ^ n) (n := d) i) a := by
  change Fin.snoc (α := fun _ => Fin d) (digits d n (Fin.divNat (m := d ^ n) (n := d) i))
    (Fin.modNat (m := d ^ n) (n := d) i) a.castSucc = _
  exact Fin.snoc_castSucc (α := fun _ => Fin d) _ _ _

lemma kronPower_entry {d₁ d₂ : ℕ} : (n : ℕ) → (f : Fin n → Matrix (Fin d₂) (Fin d₁) ℂ) →
    (i : Fin (d₂ ^ n)) → (j : Fin (d₁ ^ n)) →
    kronPowerMat n f i j = ∏ a, f a (digits d₂ n i a) (digits d₁ n j a)
  | 0, f, i, j => by rw [Fin.prod_univ_zero]; rfl
  | n + 1, f, i, j => by
    have h : ∏ a, f a (digits d₂ (n+1) i a) (digits d₁ (n+1) j a) =
        kronPowerMat n (fun a => f a.castSucc) (Fin.divNat (m := d₂ ^ n) (n := d₂) i)
          (Fin.divNat (m := d₁ ^ n) (n := d₁) j) *
        f (Fin.last n) (Fin.modNat (m := d₂ ^ n) (n := d₂) i)
          (Fin.modNat (m := d₁ ^ n) (n := d₁) j) := by
      rw [Fin.prod_univ_castSucc, digits_last, digits_last, kronPower_entry n]
      simp only [digits_castSucc]
    rw [h]
    rfl

/-- The isometry with the Kraus index as environment. -/
def ofKraus {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) :
    Chan (Fin d₁) (Fin d₂) (Fin N.numKraus) where
  V := Matrix.of fun i a => N.kraus i.2 i.1 a
  iso := by
    rw [← N.tracePreserving]
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type, Matrix.sum_apply]
    exact Finset.sum_comm

section Power
variable {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (n : ℕ)

/-- An `n`-letter input written on strings. -/
def onStrings {d n : ℕ} (ρ : Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ) : Op (Fin n → Fin d) :=
  ρ.submatrix (digits d n).symm (digits d n).symm

lemma power_entry (b : Fin (d₂ ^ n)) (e : Fin n → Fin N.numKraus) (a : Fin (d₁ ^ n)) :
    ((ofKraus N).power n).V (digits d₂ n b, e) (digits d₁ n a) =
      kronPowerMat n (fun i => N.kraus (e i)) b a := by
  rw [kronPower_entry]; rfl

lemma sandwich {I J K : Type} [Fintype K] (A : Matrix I K ℂ) (B : Matrix J K ℂ)
    (ρ : Matrix K K ℂ) (i : I) (j : J) :
    (A * ρ * Bᴴ) i j = ∑ k, ∑ l, A i k * ρ k l * conj (B j l) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Complex.star_def]
  exact Finset.sum_comm

lemma power_sandwich (ρ : Matrix (Fin (d₁ ^ n)) (Fin (d₁ ^ n)) ℂ)
    (b c : Fin (d₂ ^ n)) (e f : Fin n → Fin N.numKraus) :
    (((ofKraus N).power n).V * onStrings ρ * ((ofKraus N).power n).Vᴴ)
      (digits d₂ n b, e) (digits d₂ n c, f) =
    (kronPowerMat n (fun i => N.kraus (e i)) * ρ *
      (kronPowerMat n (fun i => N.kraus (f i)))ᴴ) b c := by
  rw [sandwich, sandwich, ← (digits d₁ n).sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← (digits d₁ n).sum_comp]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [power_entry, power_entry]
  simp [onStrings]

lemma out_power (ρ : Matrix (Fin (d₁ ^ n)) (Fin (d₁ ^ n)) ℂ) :
    channelPowerApply N n ρ =
      (((ofKraus N).power n).out (onStrings ρ)).submatrix (digits d₂ n) (digits d₂ n) := by
  ext b c
  simp only [channelPowerApply, Matrix.sum_apply, Matrix.submatrix_apply, Chan.out, trR,
    Matrix.of_apply, power_sandwich]

lemma env_power (ρ : Matrix (Fin (d₁ ^ n)) (Fin (d₁ ^ n)) ℂ) :
    channelPowerCompApply N n ρ =
      (((ofKraus N).power n).env (onStrings ρ)).submatrix
        finFunctionFinEquiv.symm finFunctionFinEquiv.symm := by
  ext e f
  rw [QuantumLePrivateCapacity.channelPowerCompApply_apply]
  simp only [Matrix.submatrix_apply, Chan.env, trL, Matrix.of_apply, Matrix.trace, Matrix.diag]
  rw [← (digits d₂ n).sum_comp]
  exact Finset.sum_congr rfl fun b _ => (power_sandwich N n ρ b b _ _).symm

lemma onStrings_state {d n : ℕ} (ρ : DensityMatrix (d ^ n)) : IsState (onStrings ρ.mat) :=
  state_submatrix ⟨ρ.posSemidef, ρ.trace_one⟩ _

lemma entropy_out {ρ : Matrix (Fin (d₁ ^ n)) (Fin (d₁ ^ n)) ℂ} (h : ρ.PosSemidef) :
    matEntropy (channelPowerApply N n ρ) = S (((ofKraus N).power n).out (onStrings ρ)) := by
  rw [matEntropy_eq_S (Bridge.channelPowerApply_posSemidef N n h).isHermitian, out_power, S_equiv]

lemma entropy_env {ρ : Matrix (Fin (d₁ ^ n)) (Fin (d₁ ^ n)) ℂ} (h : ρ.PosSemidef) :
    matEntropy (channelPowerCompApply N n ρ) = S (((ofKraus N).power n).env (onStrings ρ)) := by
  rw [matEntropy_eq_S (Bridge.channelPowerCompApply_posSemidef N n h).isHermitian, env_power,
    S_equiv]

/-- Core coherent information is the coherent information of the isometric extension. -/
theorem coherent_eq (ρ : DensityMatrix (d₁ ^ n)) :
    coherentInfoN N n ρ = ((ofKraus N).power n).ic (onStrings ρ.mat) := by
  rw [coherentInfoN, entropy_out N n ρ.posSemidef, entropy_env N n ρ.posSemidef]; rfl

lemma onStrings_sum {d n m : ℕ} (c : Fin m → ℂ)
    (A : Fin m → Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ) :
    onStrings (∑ x, c x • A x) = ∑ x, c x • onStrings (A x) := by
  ext i j
  simp only [onStrings, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply]

end Power

/-- The set of single-letter coherent informations is bounded. -/
lemma coherent_le_reg {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (ρ : DensityMatrix (d₁ ^ 1)) :
    coherentInfoN N 1 ρ ≤ coherentInfoRegN N 1 := by
  refine le_csSup ⟨log2 d₂, ?_⟩ ⟨ρ, by simp⟩
  rintro _ ⟨τ, rfl⟩
  simpa using Bridge.coherentInfoN_le N 1 τ

/-- The single-letter optimum of the isometric extension is at most the Core one. -/
lemma Q1_le_core {d₁ d₂ : ℕ} [Nonempty (Fin d₁)] (N : QuantumChannel d₁ d₂) :
    (ofKraus N).Q1 ≤ coherentInfoRegN N 1 := by
  refine csSup_le ?_ ?_
  · obtain ⟨i⟩ := ‹Nonempty (Fin d₁)›
    refine ⟨_, Matrix.single i i 1, ⟨?_, by simp⟩, rfl⟩
    have : Matrix.single i i (1:ℂ) = Matrix.diagonal (Pi.single i 1) := by
      rw [Matrix.diagonal_single]
    rw [this]
    refine Matrix.PosSemidef.diagonal fun j => ?_
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  · rintro _ ⟨ρ, hρ, rfl⟩
    let u : (Fin 1 → Fin d₁) ≃ Fin d₁ := Equiv.funUnique (Fin 1) _
    let e : Fin (d₁ ^ 1) ≃ Fin d₁ := (digits d₁ 1).trans u
    have hs := state_submatrix hρ e
    let τ : DensityMatrix (d₁ ^ 1) := ⟨ρ.submatrix e e, hs.1, hs.2⟩
    have h1 := coherent_le_reg N τ
    rw [coherent_eq] at h1
    refine le_trans (le_of_eq ?_) h1
    have h2 : onStrings τ.mat = ρ.submatrix u u := by
      ext i j; simp [onStrings, τ, e]
    have h3 : ((ofKraus N).power 1) = relabel (ofKraus N) u (Equiv.funUnique (Fin 1) (Fin d₂))
        (Equiv.funUnique (Fin 1) (Fin N.numKraus)) := by
      have : ((ofKraus N).power 1).V = (relabel (ofKraus N) u (Equiv.funUnique (Fin 1) (Fin d₂))
        (Equiv.funUnique (Fin 1) (Fin N.numKraus))).V := by
        ext i j; simp [Chan.power, relabel, u]; rfl
      cases h : (ofKraus N).power 1
      cases h' : relabel (ofKraus N) u (Equiv.funUnique (Fin 1) (Fin d₂))
        (Equiv.funUnique (Fin 1) (Fin N.numKraus))
      rw [h, h'] at this
      simp only at this
      subst this; rfl
    rw [h2, h3, relabel_ic]
    congr 1
lemma reg_one_le_capacity {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) :
    coherentInfoRegN N 1 ≤ quantumCapacity N := by
  refine le_csSup ⟨max (log2 d₂) 0, ?_⟩ ⟨1, one_pos, rfl⟩
  rintro _ ⟨n, hn, rfl⟩
  refine Real.sSup_le ?_ (le_max_right _ _)
  rintro _ ⟨ρ, rfl⟩
  refine le_trans ?_ (le_max_left _ _)
  rw [div_le_iff₀ (by exact_mod_cast hn), mul_comm]
  exact Bridge.coherentInfoN_le N n ρ

/-- Theorem 1 for capacities: `P(N) ≤ Q⁽¹⁾(N) + C` for every qubit channel `N`. -/
theorem capacity_ceiling (chen : ChenCriterion) (N : QuantumChannel 2 2) :
    privateCapacity N ≤ coherentInfoRegN N 1 + Cstar := by
  have h0 : 0 ≤ (ofKraus N).Q1 := Chan.Q1_nonneg _
  have hq := Q1_le_core N
  have hC : 0 ≤ Cstar := scalar_bound.1
  refine Real.sSup_le ?_ (by linarith)
  rintro r ⟨n, m, P, σ, hn, rfl⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let s : Ensemble (Fin n → Qb) := ⟨m, P, fun x => onStrings (σ x).mat, fun x => onStrings_state _⟩
  have h := ceiling_block chen (fun _ : Fin n => ofKraus N) s
  rw [prodChan_const] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hpos : (∑ x, (P.pmf x : ℂ) • (σ x).mat).PosSemidef :=
    Matrix.posSemidef_sum _ fun x _ => (σ x).posSemidef.smul (by exact_mod_cast P.nonneg x)
  have hB : matEntropy (∑ x, (P.pmf x : ℂ) • channelPowerApply N n (σ x).mat) =
      S (∑ x, (P.pmf x : ℂ) • ((ofKraus N).power n).out (onStrings (σ x).mat)) := by
    rw [← QuantumLePrivateCapacity.channelPowerApply_sum_smul, entropy_out N n hpos,
      onStrings_sum, out_sum]
    simp only [Block.out_smul]
  have hE : matEntropy (∑ x, (P.pmf x : ℂ) • channelPowerCompApply N n (σ x).mat) =
      S (∑ x, (P.pmf x : ℂ) • ((ofKraus N).power n).env (onStrings (σ x).mat)) := by
    rw [← QuantumLePrivateCapacity.channelPowerCompApply_sum_smul, entropy_env N n hpos,
      onStrings_sum, env_sum]
    simp only [env_smul]
  rw [div_le_iff₀ hn']
  calc _ = s.gain ((ofKraus N).power n) := by
        simp only [Ensemble.gain, Ensemble.holevo, s]
        rw [hB, hE]
        simp only [entropy_out N n (σ _).posSemidef, entropy_env N n (σ _).posSemidef]
    _ ≤ n * ((ofKraus N).Q1 + Cstar) := h
    _ ≤ (coherentInfoRegN N 1 + Cstar) * n := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) hn'.le

/-- `P(N) ≤ Q(N) + C`. -/
theorem private_le_quantum (chen : ChenCriterion) (N : QuantumChannel 2 2) :
    privateCapacity N ≤ quantumCapacity N + Cstar :=
  (capacity_ceiling chen N).trans (add_le_add (reg_one_le_capacity N) le_rfl)

/-- Regularization raises the coherent information of a qubit channel by at most `C`. -/
theorem quantum_nonadditivity (chen : ChenCriterion) (N : QuantumChannel 2 2) :
    quantumCapacity N ≤ coherentInfoRegN N 1 + Cstar :=
  (QuantumLePrivateCapacity.quantumCapacity_le_privateCapacity N).trans (capacity_ceiling chen N)

/-- A qubit channel without quantum capacity has private capacity at most `C`. -/
theorem zero_quantum (chen : ChenCriterion) (N : QuantumChannel 2 2) (h : quantumCapacity N = 0) :
    privateCapacity N ≤ Cstar := by
  simpa [h] using private_le_quantum chen N

end InfoTheory.PaperProofs.QubitPrivateQuantumGap
