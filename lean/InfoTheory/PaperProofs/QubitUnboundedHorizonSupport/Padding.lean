import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.JointState
import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.CitedInputs

/-!
# Lemma 4: dimension padding

For a qubit channel `𝒩`, `d₁ ≥ 2`, and an isometry `V : ℂ² → ℂ^{d₂}`, the padded channel is
`𝒩̂(ρ) = V 𝒩(ℛ(ρ)) Vᴴ` with the retraction `ℛ(ρ) = Π ρ Πᴴ + Tr((I - P₂)ρ) |0⟩⟨0|`, whose Kraus
operators are `Π` (projection onto the first two levels) and `|0⟩⟨j|` for `2 ≤ j < d₁`.

* `coherentInfoN_padCh_embed` — `I_c(ρ̃, 𝒩̂^{⊗n}) = I_c(ρ, 𝒩^{⊗n})` for the embedded input;
* `coherentInfoN_padCh_le` — `I_c(ρ̃, 𝒩̂^{⊗n}) ≤ Q^{(n)}(𝒩)` for every input, from concavity of
  conditional entropy (the cited input);
* `coherentInfoRegN_padCh`, `quantumCapacity_padCh` — Lemma 4.
-/

open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace InfoTheory.PaperProofs.QubitUnboundedHorizon

open Known.Certificates.QuantumCapacitySingleLetter (kronPowerMat_mul kronPowerMat_conjTranspose
  kronPowerMat_one sum_kronPowerMat kronPowerMat_succ coherentInfoRegN_bddAbove
  le_coherentInfoRegN)

/-! ### The embedding and the retraction -/

/-- The canonical isometry `ℂ² → ℂ^d` onto the first two basis vectors. -/
def embV (d : ℕ) : Matrix (Fin d) (Fin 2) ℂ := Matrix.of fun i l => if i.val = l.val then 1 else 0

theorem embV_conj_mul {d : ℕ} (hd : 2 ≤ d) : (embV d)ᴴ * embV d = 1 := by
  ext l l'
  simp only [Matrix.mul_apply, conjTranspose_apply, embV, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ⟨l.val, by omega⟩]
  · by_cases h : l = l'
    · subst h; simp
    · have : l.val ≠ l'.val := fun e => h (Fin.ext e)
      simp [h, this]
  · intro i _ hi
    have : i.val ≠ l.val := fun e => hi (Fin.ext e)
    simp [this]
  · simp

/-- Kraus operators of the retraction `ℛ : M_d → M_2`: `Π` at `j = 0`, `|0⟩⟨j|` for `j ≥ 2`, and
`0` at `j = 1`. -/
def retr (d : ℕ) (j : Fin d) : Matrix (Fin 2) (Fin d) ℂ :=
  Matrix.of fun i l =>
    if (j.val = 0 ∧ i.val = l.val) ∨ (2 ≤ j.val ∧ i.val = 0 ∧ l = j) then 1 else 0

theorem sum_retr {d : ℕ} : ∑ j, (retr d j)ᴴ * retr d j = 1 := by
  ext l l'
  simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, retr, Matrix.of_apply,
    Matrix.one_apply]
  by_cases hl : l.val < 2
  · have hd : 0 < d := by have := l.2; omega
    rw [Finset.sum_eq_single ⟨0, hd⟩]
    · rw [Finset.sum_eq_single ⟨l.val, hl⟩]
      · by_cases h : l = l'
        · subst h; simp
        · have : l.val ≠ l'.val := fun e => h (Fin.ext e)
          simp [h, this]
      · intro i _ hi
        have : i.val ≠ l.val := fun e => hi (Fin.ext e)
        simp [this]
      · simp
    · intro j _ hj
      have hj0 : j.val ≠ 0 := fun e => hj (Fin.ext e)
      refine Finset.sum_eq_zero fun i _ => ?_
      have : ¬ ((j.val = 0 ∧ i.val = l.val) ∨ (2 ≤ j.val ∧ i.val = 0 ∧ l = j)) := by
        rintro (⟨h1, _⟩ | ⟨h1, _, rfl⟩)
        · exact hj0 h1
        · omega
      rw [if_neg this, star_zero, zero_mul]
    · simp
  · rw [Finset.sum_eq_single l]
    · rw [Finset.sum_eq_single ⟨0, by norm_num⟩]
      · have hl2 : 2 ≤ l.val := by omega
        by_cases h : l = l'
        · subst h; simp [hl2]
        · have h' : l' ≠ l := fun e => h e.symm
          have : ¬ l.val = 0 := by omega
          simp [h, h', hl2, this]
      · intro i _ hi
        have hi0 : i.val ≠ 0 := fun e => hi (Fin.ext e)
        have : ¬ ((l.val = 0 ∧ i.val = l.val) ∨ (2 ≤ l.val ∧ i.val = 0 ∧ l = l)) := by
          rintro (⟨h1, _⟩ | ⟨_, h2, _⟩)
          · omega
          · exact hi0 h2
        rw [if_neg this, star_zero, zero_mul]
      · simp
    · intro j _ hj
      refine Finset.sum_eq_zero fun i _ => ?_
      have : ¬ ((j.val = 0 ∧ i.val = l.val) ∨ (2 ≤ j.val ∧ i.val = 0 ∧ l = j)) := by
        rintro (⟨_, h2⟩ | ⟨_, _, h3⟩)
        · have := i.2; omega
        · exact hj h3.symm
      rw [if_neg this, star_zero, zero_mul]
    · simp

/-- The Kraus index of `Π`. -/
def j₀ {d : ℕ} (hd : 2 ≤ d) : Fin d := ⟨0, by omega⟩

theorem retr_j₀_apply {d : ℕ} (hd : 2 ≤ d) (i : Fin 2) (l : Fin d) :
    retr d (j₀ hd) i l = if i.val = l.val then 1 else 0 := by
  simp [retr, j₀]

theorem retr_apply_small {d : ℕ} (j : Fin d) (i : Fin 2) (l : Fin d) (hl : l.val < 2) :
    retr d j i l = if j.val = 0 ∧ i.val = l.val then 1 else 0 := by
  unfold retr
  rw [Matrix.of_apply]
  congr 1
  apply propext
  constructor
  · rintro (h | ⟨h1, _, rfl⟩)
    · exact h
    · omega
  · exact Or.inl

theorem retr_mul_retr₀ {d : ℕ} (hd : 2 ≤ d) (j : Fin d) :
    retr d j * (retr d (j₀ hd))ᴴ = if j = j₀ hd then 1 else 0 := by
  ext i i'
  simp only [Matrix.mul_apply, conjTranspose_apply, retr_j₀_apply]
  rw [Finset.sum_eq_single ⟨i'.val, by have := i'.2; omega⟩]
  · rw [retr_apply_small j i _ (by show i'.val < 2; exact i'.2)]
    by_cases hj : j = j₀ hd
    · rw [if_pos hj, hj]
      by_cases h : i = i'
      · subst h; simp [j₀]
      · have : i.val ≠ i'.val := fun e => h (Fin.ext e)
        simp [j₀, h, this]
    · have hj0 : j.val ≠ 0 := fun e => hj (Fin.ext e)
      rw [if_neg hj, Matrix.zero_apply]
      simp [hj0]
  · intro l _ hl
    have : i'.val ≠ l.val := fun e => hl (Fin.ext e.symm)
    simp [this]
  · simp

theorem kronPowerMat_eq_zero {a b : ℕ} : ∀ (n : ℕ) (f : Fin n → Matrix (Fin a) (Fin b) ℂ)
    (i : Fin n), f i = 0 → kronPowerMat n f = 0
  | 0, _, i, _ => Fin.elim0 i
  | n + 1, f, i, hi => by
    rw [kronPowerMat_succ]
    by_cases hl : i = Fin.last n
    · subst hl
      rw [hi]
      ext x y
      (simp [kronMat]) <;> rfl
    · obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 hl
      rw [kronPowerMat_eq_zero n (fun i => f i.castSucc) i' hi]
      ext x y
      (simp [kronMat]) <;> rfl

/-! ### The padded channel -/

theorem padKraus_complete {d₁ d₂ : ℕ} (V : Matrix (Fin d₂) (Fin 2) ℂ) (hV : Vᴴ * V = 1)
    (N : QuantumChannel 2 2) :
    ∑ idx : Fin (N.numKraus * d₁),
      (V * N.kraus (finProdFinEquiv.symm idx).1 * retr d₁ (finProdFinEquiv.symm idx).2)ᴴ *
        (V * N.kraus (finProdFinEquiv.symm idx).1 * retr d₁ (finProdFinEquiv.symm idx).2) = 1 := by
  rw [← finProdFinEquiv.sum_comp (fun idx =>
    (V * N.kraus (finProdFinEquiv.symm idx).1 * retr d₁ (finProdFinEquiv.symm idx).2)ᴴ *
      (V * N.kraus (finProdFinEquiv.symm idx).1 * retr d₁ (finProdFinEquiv.symm idx).2))]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type]
  have h1 : ∀ (a : Fin N.numKraus) (j : Fin d₁),
      (V * N.kraus a * retr d₁ j)ᴴ * (V * N.kraus a * retr d₁ j) =
        (retr d₁ j)ᴴ * ((N.kraus a)ᴴ * N.kraus a) * retr d₁ j := by
    intro a j
    simp only [conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
  have h2 : ∀ j : Fin d₁, ∑ a, (retr d₁ j)ᴴ * ((N.kraus a)ᴴ * N.kraus a) * retr d₁ j =
      (retr d₁ j)ᴴ * retr d₁ j := by
    intro j
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, N.tracePreserving, Matrix.mul_one]
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [h2]
  exact sum_retr

/-- The padded channel `𝒩̂ = V ∘ 𝒩 ∘ ℛ : M_{d₁} → M_{d₂}`. -/
def padCh {d₁ d₂ : ℕ} (V : Matrix (Fin d₂) (Fin 2) ℂ) (hV : Vᴴ * V = 1)
    (N : QuantumChannel 2 2) : QuantumChannel d₁ d₂ where
  numKraus := N.numKraus * d₁
  kraus idx := V * N.kraus (finProdFinEquiv.symm idx).1 * retr d₁ (finProdFinEquiv.symm idx).2
  tracePreserving := padKraus_complete V hV N

/-- Kraus strings of `𝒩̂^{⊗n}` as pairs of strings. -/
def strEquiv (n m d : ℕ) : (Fin n → Fin m) × (Fin n → Fin d) ≃ (Fin n → Fin (m * d)) where
  toFun p i := finProdFinEquiv (p.1 i, p.2 i)
  invFun s := (fun i => (finProdFinEquiv.symm (s i)).1, fun i => (finProdFinEquiv.symm (s i)).2)
  left_inv p := by
    refine Prod.ext ?_ ?_ <;> funext i <;> simp
  right_inv s := by
    funext i; exact finProdFinEquiv.apply_symm_apply (s i)

theorem strEquiv_apply (n m d : ℕ) (p : (Fin n → Fin m) × (Fin n → Fin d)) (i : Fin n) :
    strEquiv n m d p i = finProdFinEquiv (p.1 i, p.2 i) := rfl

section Padded

variable {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (V : Matrix (Fin d₂) (Fin 2) ℂ) (hV : Vᴴ * V = 1)
  (N : QuantumChannel 2 2) (n : ℕ)

/-- `V^{⊗n}`. -/
def powV : Matrix (Fin (d₂ ^ n)) (Fin (2 ^ n)) ℂ := kronPowerMat n (fun _ => V)

/-- `ℛ_J = ⊗_i R_{J_i}`. -/
def powR (J : Fin n → Fin d₁) : Matrix (Fin (2 ^ n)) (Fin (d₁ ^ n)) ℂ :=
  kronPowerMat n (fun i => retr d₁ (J i))

include hV in
theorem powV_conj_mul : (powV V n)ᴴ * powV V n = 1 := by
  unfold powV
  rw [kronPowerMat_conjTranspose, kronPowerMat_mul]
  simp_rw [hV]
  exact kronPowerMat_one n

theorem sum_powR : ∑ J, (powR n J)ᴴ * powR n J = (1 : Matrix (Fin (d₁ ^ n)) (Fin (d₁ ^ n)) ℂ) := by
  unfold powR
  simp_rw [kronPowerMat_conjTranspose, kronPowerMat_mul]
  rw [sum_kronPowerMat (fun j => (retr d₁ j)ᴴ * retr d₁ j) n, sum_retr]
  exact kronPowerMat_one n

/-- `strEquiv` with the codomain of `𝒩̂`'s Kraus strings. -/
def padStr : (Fin n → Fin N.numKraus) × (Fin n → Fin d₁) ≃
    (Fin n → Fin (padCh (d₁ := d₁) V hV N).numKraus) :=
  strEquiv n N.numKraus d₁

theorem krausN_padCh (p : (Fin n → Fin N.numKraus) × (Fin n → Fin d₁)) :
    krausN (padCh V hV N) n (padStr V hV N n p) =
      (powV V n * krausN N n p.1) * powR n p.2 := by
  unfold krausN powV powR
  rw [kronPowerMat_mul, kronPowerMat_mul]
  congr 1
  funext i
  show V * N.kraus (finProdFinEquiv.symm (finProdFinEquiv (p.1 i, p.2 i))).1 *
      retr d₁ (finProdFinEquiv.symm (finProdFinEquiv (p.1 i, p.2 i))).2 = _
  rw [Equiv.symm_apply_apply]

/-- The joint state of `𝒩̂^{⊗n}` splits over the retraction strings. -/
theorem jointState_padCh {c : ℕ} (X : Matrix (Fin (d₁ ^ n)) (Fin c) ℂ) :
    jointState (krausN (padCh V hV N) n) X =
      ∑ J : Fin n → Fin d₁, jointState (fun α => powV V n * krausN N n α) (powR n J * X) := by
  rw [← jointState_comp (krausN (padCh V hV N) n) X (padStr V hV N n)]
  unfold jointState
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [krausN_padCh, Matrix.mul_assoc]

include hV in
theorem krausV_complete :
    ∑ α, (powV V n * krausN N n α)ᴴ * (powV V n * krausN N n α) = 1 := by
  simp_rw [conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [← Matrix.mul_assoc (powV V n)ᴴ, powV_conj_mul V hV n, Matrix.one_mul]
  exact krausN_complete N n

/-! ### The embedded input (the inequality `Q^{(n)}(𝒩̂) ≥ Q^{(n)}(𝒩)`) -/

/-- `P = (Πᴴ)^{⊗n}`, the embedding of `n` qubits. -/
def powP : Matrix (Fin (d₁ ^ n)) (Fin (2 ^ n)) ℂ := kronPowerMat n (fun _ => (retr d₁ (j₀ hd₁))ᴴ)

theorem powR_mul_powP (J : Fin n → Fin d₁) :
    powR n J * powP hd₁ n = if J = (fun _ => j₀ hd₁) then 1 else 0 := by
  unfold powR powP
  rw [kronPowerMat_mul]
  simp_rw [retr_mul_retr₀ hd₁]
  split_ifs with h
  · subst h; simp only [if_true]; exact kronPowerMat_one n
  · obtain ⟨i, hi⟩ : ∃ i, J i ≠ j₀ hd₁ := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact kronPowerMat_eq_zero n _ i (by simp [hi])

theorem powP_conj_mul : (powP hd₁ n)ᴴ * powP hd₁ n = 1 := by
  have h := powR_mul_powP hd₁ n (fun _ => j₀ hd₁)
  simp only [if_true] at h
  unfold powP
  rw [kronPowerMat_conjTranspose]
  simp only [conjTranspose_conjTranspose]
  exact h

/-- The embedded input `ρ̃ = P ρ Pᴴ`. -/
noncomputable def embedState (ρ : DensityMatrix (2 ^ n)) : DensityMatrix (d₁ ^ n) where
  mat := powP hd₁ n * ρ.mat * (powP hd₁ n)ᴴ
  posSemidef := ρ.posSemidef.mul_mul_conjTranspose_same _
  trace_one := by
    rw [Matrix.trace_mul_cycle, powP_conj_mul, Matrix.one_mul, ρ.trace_one]

theorem coherentInfoN_padCh_embed (ρ : DensityMatrix (2 ^ n)) :
    coherentInfoN (padCh V hV N) n (embedState hd₁ n ρ) = coherentInfoN N n ρ := by
  set T := rootFactor ρ
  have hT : ρ.mat = T * Tᴴ := rootFactor_spec ρ
  have hX : (embedState hd₁ n ρ).mat = (powP hd₁ n * T) * (powP hd₁ n * T)ᴴ := by
    show powP hd₁ n * ρ.mat * (powP hd₁ n)ᴴ = _
    rw [hT, conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [coherentInfoN_eq_famInfo _ n _ _ hX, coherentInfoN_eq_famInfo N n ρ T hT]
  have hJ : jointState (krausN (padCh V hV N) n)
      (powP hd₁ n * T : Matrix (Fin (d₁ ^ n)) (Fin (2 ^ n)) ℂ) =
      jointState (fun α => powV V n * krausN N n α) T := by
    rw [jointState_padCh]
    rw [Finset.sum_eq_single (fun _ => j₀ hd₁)]
    · rw [← Matrix.mul_assoc (powR n fun _ => j₀ hd₁) (powP hd₁ n) T, powR_mul_powP]
      simp
    · intro J _ hJ
      rw [← Matrix.mul_assoc (powR n J) (powP hd₁ n) T, powR_mul_powP, if_neg hJ,
        Matrix.zero_mul, jointState_zero]
    · simp
  unfold famInfo
  rw [hJ]
  exact famInfo_isometry (powV V n) (powV_conj_mul V hV n) (krausN N n) T

/-! ### Every input (the inequality `Q^{(n)}(𝒩̂) ≤ Q^{(n)}(𝒩)`) -/

/-- A fixed unit-norm factor (used for zero-weight retraction strings). -/
def unitFactor {m p : ℕ} (hm : 0 < m) (hp : 0 < p) : Matrix (Fin m) (Fin p) ℂ :=
  Matrix.of fun i j => if i.val = 0 ∧ j.val = 0 then 1 else 0

theorem unitFactor_norm {m p : ℕ} (hm : 0 < m) (hp : 0 < p) :
    ∑ i, ∑ j, ‖unitFactor hm hp i j‖ ^ 2 = 1 := by
  rw [Finset.sum_eq_single ⟨0, hm⟩, Finset.sum_eq_single ⟨0, hp⟩]
  · simp [unitFactor]
  · intro j _ hj
    have : j.val ≠ 0 := fun e => hj (Fin.ext e)
    simp [unitFactor, this]
  · simp
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ => ?_
    have : i.val ≠ 0 := fun e => hi (Fin.ext e)
    simp [unitFactor, this]
  · simp

theorem norm_sq_sum_smul {m p : ℕ} (t : ℝ) (Y : Matrix (Fin m) (Fin p) ℂ) :
    ∑ i, ∑ j, ‖((((t : ℝ) : ℂ) • Y) i j)‖ ^ 2 = t ^ 2 * ∑ i, ∑ j, ‖Y i j‖ ^ 2 := by
  simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, Finset.mul_sum]

include hd₁ in
theorem coherentInfoN_padCh_le (hcite : ConditionalEntropyConcave) (hn : 0 < n)
    (ρ : DensityMatrix (d₁ ^ n)) :
    coherentInfoN (padCh V hV N) n ρ ≤ n * coherentInfoRegN N n := by
  set X := rootFactor ρ
  have hX := rootFactor_spec ρ
  set Y : (Fin n → Fin d₁) → Matrix (Fin (2 ^ n)) (Fin (d₁ ^ n)) ℂ := fun J => powR n J * X
  set w : (Fin n → Fin d₁) → ℝ := fun J => ∑ i, ∑ j, ‖Y J i j‖ ^ 2 with hw_def
  have hw0 : ∀ J, 0 ≤ w J := fun J => by positivity
  have hw1 : ∑ J, w J = 1 := by
    have h : ((∑ J, w J : ℝ) : ℂ) = 1 := by
      push_cast
      simp_rw [hw_def]
      have : ∀ J : Fin n → Fin d₁, ((∑ i, ∑ j, ‖Y J i j‖ ^ 2 : ℝ) : ℂ) =
          (Y J * (Y J)ᴴ).trace := fun J =>
        (trace_mul_conjTranspose_eq (Y J)).symm
      simp_rw [this]
      rw [← Matrix.trace_sum]
      have : ∑ J : Fin n → Fin d₁, Y J * (Y J)ᴴ =
          ∑ J : Fin n → Fin d₁, powR n J * (X * Xᴴ) * (powR n J)ᴴ := by
        refine Finset.sum_congr rfl fun J _ => ?_
        simp only [Y, conjTranspose_mul, Matrix.mul_assoc]
      rw [this, Matrix.trace_sum]
      simp_rw [Matrix.trace_mul_cycle _ (X * Xᴴ)]
      rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_powR, Matrix.one_mul, ← hX, ρ.trace_one]
    exact_mod_cast h
  have hY0 : ∀ J, w J = 0 → Y J = 0 := by
    intro J hJ
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 hJ
    ext i j
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1
      (h1 i (Finset.mem_univ _)) j (Finset.mem_univ _)
    simpa using h2
  have h2n : 0 < 2 ^ n := by positivity
  have hdn : 0 < d₁ ^ n := pow_pos (by omega) n
  set U : (Fin n → Fin d₁) → Matrix (Fin (2 ^ n)) (Fin (d₁ ^ n)) ℂ := fun J =>
    if 0 < w J then (((Real.sqrt (w J))⁻¹ : ℝ) : ℂ) • Y J else unitFactor h2n hdn with hU_def
  have hU : ∀ J, ∑ i, ∑ j, ‖U J i j‖ ^ 2 = 1 := by
    intro J
    by_cases hJ : 0 < w J
    · simp only [hU_def, if_pos hJ]
      rw [norm_sq_sum_smul, inv_pow, Real.sq_sqrt hJ.le]
      exact inv_mul_cancel₀ hJ.ne'
    · simp only [hU_def, if_neg hJ]
      exact unitFactor_norm h2n hdn
  set KV := fun α => powV V n * krausN N n α
  set ω := fun J => jointState KV (U J)
  have hωpsd : ∀ J, (ω J).PosSemidef := fun J => jointState_posSemidef KV (U J)
  have hωtr : ∀ J, (ω J).trace = 1 := by
    intro J
    rw [jointState_trace KV (U J) (krausV_complete V hV N n), trace_mul_conjTranspose_eq, hU J]
    simp
  have hmix : ∑ J, ((w J : ℝ) : ℂ) • ω J = jointState (krausN (padCh V hV N) n) X := by
    rw [jointState_padCh]
    refine Finset.sum_congr rfl fun J _ => ?_
    by_cases hJ : 0 < w J
    · simp only [ω, hU_def, if_pos hJ]
      rw [jointState_smul, smul_smul, inv_pow, Real.sq_sqrt hJ.le]
      rw [show ((w J : ℝ) : ℂ) * (((w J)⁻¹ : ℝ) : ℂ) = 1 by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hJ.ne', Complex.ofReal_one], one_smul]
    · have hJ0 : w J = 0 := le_antisymm (not_lt.1 hJ) (hw0 J)
      show ((w J : ℝ) : ℂ) • ω J = jointState KV (Y J)
      rw [hY0 J hJ0, hJ0, jointState_zero]
      simp
  have hc := hcite (Fin n → Fin d₁) (d₁ ^ n) (d₂ ^ n) w ω hw0 hw1 hωpsd hωtr
  rw [hmix] at hc
  have hI : coherentInfoN (padCh V hV N) n ρ = famInfo (krausN (padCh V hV N) n) X :=
    coherentInfoN_eq_famInfo _ n ρ X hX
  have hterm : ∀ J, matEntropy (partialTraceA (ω J)) - matEntropy (ω J) ≤
      n * coherentInfoRegN N n := by
    intro J
    have e1 : matEntropy (partialTraceA (ω J)) - matEntropy (ω J) = famInfo KV (U J) := rfl
    rw [e1, famInfo_isometry (powV V n) (powV_conj_mul V hV n) (krausN N n) (U J),
      ← coherentInfoN_eq_famInfo N n (factorState (U J) (hU J)) (U J) rfl]
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have := le_coherentInfoRegN N hn (factorState (U J) (hU J))
    rw [div_le_iff₀ hnR] at this
    linarith
  calc coherentInfoN (padCh V hV N) n ρ
      = famInfo (krausN (padCh V hV N) n) X := hI
    _ ≤ ∑ J, w J * (matEntropy (partialTraceA (ω J)) - matEntropy (ω J)) := by
        unfold famInfo
        have : ∑ J, w J * (matEntropy (partialTraceA (ω J)) - matEntropy (ω J)) =
            -∑ J, w J * (matEntropy (ω J) - matEntropy (partialTraceA (ω J))) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun J _ => by ring
        rw [this]
        linarith
    _ ≤ ∑ J, w J * (n * coherentInfoRegN N n) :=
        Finset.sum_le_sum fun J _ => mul_le_mul_of_nonneg_left (hterm J) (hw0 J)
    _ = n * coherentInfoRegN N n := by rw [← Finset.sum_mul, hw1, one_mul]

/-! ### Lemma 4 -/

include hd₁ in
/-- **Lemma 4** (dimension padding): `Q^{(n)}(𝒩̂)/n = Q^{(n)}(𝒩)/n` for every `n ≥ 1`. -/
theorem coherentInfoRegN_padCh (hcite : ConditionalEntropyConcave) (hn : 0 < n) :
    coherentInfoRegN (padCh (d₁ := d₁) V hV N) n = coherentInfoRegN N n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdn : 0 < d₁ ^ n := pow_pos (by omega) n
  apply le_antisymm
  · unfold coherentInfoRegN
    refine csSup_le ⟨_, Bridge.maxMixedState (d₁ ^ n) hdn, rfl⟩ ?_
    rintro r ⟨ρ, rfl⟩
    rw [div_le_iff₀ hnR, mul_comm]
    exact coherentInfoN_padCh_le hd₁ V hV N n hcite hn ρ
  · unfold coherentInfoRegN
    refine csSup_le ⟨_, Bridge.maxMixedState (2 ^ n) (by positivity), rfl⟩ ?_
    rintro r ⟨ρ, rfl⟩
    rw [← coherentInfoN_padCh_embed hd₁ V hV N n ρ]
    exact le_coherentInfoRegN _ hn _

include hd₁ in
/-- **Lemma 4**, capacity form: `Q(𝒩̂) = Q(𝒩)`. -/
theorem quantumCapacity_padCh (hcite : ConditionalEntropyConcave) :
    quantumCapacity (padCh (d₁ := d₁) V hV N) = quantumCapacity N := by
  unfold quantumCapacity
  congr 1
  ext r
  constructor <;> rintro ⟨m, hm, rfl⟩ <;>
    exact ⟨m, hm, by rw [coherentInfoRegN_padCh hd₁ V hV N m hcite hm]⟩

end Padded

end InfoTheory.PaperProofs.QubitUnboundedHorizon
