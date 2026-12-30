import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.PetzChiSq

/-! Tensor-product channels `N₁ ⊗ N₂`, tensor powers `N^{⊗ n}`, and the complete
Theorem 4(2)–(3): universal `n`-copy amplitude-damping coherence lower bound
(eq. (23)), global product-reference failure for SLD (eqs. (19)–(20)), and
fixed-product-reference failure for Wigner-Yanase (eqs. (21)–(22)). -/

open scoped Matrix BigOperators Topology ComplexOrder
open Filter InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QuantumSdpiProductBoundaries

noncomputable section

/-- Tensor product of two Kraus-represented quantum channels `N₁ ⊗ N₂`. -/
def channelTensor {d₁ d₂ e₁ e₂ : ℕ}
    (N₁ : QuantumChannel d₁ d₂) (N₂ : QuantumChannel e₁ e₂) :
    QuantumChannel (d₁ * e₁) (d₂ * e₂) where
  numKraus := N₁.numKraus * N₂.numKraus
  kraus k :=
    let p := finProdFinEquiv.symm k
    kronMat (N₁.kraus p.1) (N₂.kraus p.2)
  tracePreserving := by
    have h1 : ∑ k : Fin (N₁.numKraus * N₂.numKraus),
        (kronMat (N₁.kraus (finProdFinEquiv.symm k).1) (N₂.kraus (finProdFinEquiv.symm k).2))ᴴ *
        kronMat (N₁.kraus (finProdFinEquiv.symm k).1) (N₂.kraus (finProdFinEquiv.symm k).2) =
        ∑ a : Fin N₁.numKraus, ∑ b : Fin N₂.numKraus,
          (kronMat (N₁.kraus a) (N₂.kraus b))ᴴ * kronMat (N₁.kraus a) (N₂.kraus b) := by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)
    dsimp only
    rw [h1]
    have hmul : ∀ (a : Fin N₁.numKraus) (b : Fin N₂.numKraus),
        (kronMat (N₁.kraus a) (N₂.kraus b))ᴴ * kronMat (N₁.kraus a) (N₂.kraus b) =
        kronMat ((N₁.kraus a)ᴴ * N₁.kraus a) ((N₂.kraus b)ᴴ * N₂.kraus b) := by
      intro a b
      rw [kronMat_conjTranspose, kronMat_mul]
    simp_rw [hmul]
    have hkr_sum_r : ∀ (A : Matrix (Fin d₁) (Fin d₁) ℂ) (g : Fin N₂.numKraus → Matrix (Fin e₁) (Fin e₁) ℂ),
        ∑ b : Fin N₂.numKraus, kronMat A (g b) = kronMat A (∑ b : Fin N₂.numKraus, g b) := by
      intro A g; ext i j; simp [kronMat, Finset.mul_sum]
    have hkr_sum_l : ∀ (f : Fin N₁.numKraus → Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin e₁) (Fin e₁) ℂ),
        ∑ a : Fin N₁.numKraus, kronMat (f a) B = kronMat (∑ a : Fin N₁.numKraus, f a) B := by
      intro f B; ext i j; simp [kronMat, Finset.sum_mul]
    simp_rw [hkr_sum_r, N₂.tracePreserving, hkr_sum_l, N₁.tracePreserving, kronMat_one]

theorem channelTensor_applyMat_eq {d₁ d₂ e₁ e₂ : ℕ}
    (N₁ : QuantumChannel d₁ d₂) (N₂ : QuantumChannel e₁ e₂)
    (X : Matrix (Fin (d₁ * e₁)) (Fin (d₁ * e₁)) ℂ) :
    (channelTensor N₁ N₂).applyMat X = tensorChannelApply N₁ N₂ X := by
  unfold QuantumChannel.applyMat tensorChannelApply channelTensor
  dsimp only
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ (fun _ => rfl)

theorem channelTensor_applyMat_kron {d₁ d₂ e₁ e₂ : ℕ}
    (N₁ : QuantumChannel d₁ d₂) (N₂ : QuantumChannel e₁ e₂)
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (B : Matrix (Fin e₁) (Fin e₁) ℂ) :
    (channelTensor N₁ N₂).applyMat (kronMat A B) = kronMat (N₁.applyMat A) (N₂.applyMat B) := by
  rw [channelTensor_applyMat_eq]
  unfold tensorChannelApply QuantumChannel.applyMat
  have hterm : ∀ (a : Fin N₁.numKraus) (b : Fin N₂.numKraus),
      kronMat (N₁.kraus a) (N₂.kraus b) * kronMat A B * (kronMat (N₁.kraus a) (N₂.kraus b))ᴴ =
      kronMat (N₁.kraus a * A * (N₁.kraus a)ᴴ) (N₂.kraus b * B * (N₂.kraus b)ᴴ) := by
    intro a b
    rw [kronMat_conjTranspose, kronMat_mul, kronMat_mul]
  simp_rw [hterm]
  have hkr_sum_r : ∀ (M : Matrix (Fin d₂) (Fin d₂) ℂ) (g : Fin N₂.numKraus → Matrix (Fin e₂) (Fin e₂) ℂ),
      ∑ b : Fin N₂.numKraus, kronMat M (g b) = kronMat M (∑ b : Fin N₂.numKraus, g b) := by
    intro M g; ext i j; simp [kronMat, Finset.mul_sum]
  have hkr_sum_l : ∀ (f : Fin N₁.numKraus → Matrix (Fin d₂) (Fin d₂) ℂ) (M : Matrix (Fin e₂) (Fin e₂) ℂ),
      ∑ a : Fin N₁.numKraus, kronMat (f a) M = kronMat (∑ a : Fin N₁.numKraus, f a) M := by
    intro f M; ext i j; simp [kronMat, Finset.sum_mul]
  simp_rw [hkr_sum_r, hkr_sum_l]

/-- Inductive `n`-fold tensor power of a quantum channel `N^{⊗ n}`. -/
def channelPower {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) :
    (n : ℕ) → QuantumChannel (d₁ ^ n) (d₂ ^ n)
  | 0 => idQuantumChannel 1
  | n + 1 => channelTensor (channelPower N n) N

/-- `n`-fold Kronecker power of a single matrix `A^{⊗ n}`. -/
def matKronPower {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : (n : ℕ) → Matrix (Fin (d ^ n)) (Fin (d ^ n)) ℂ
  | 0 => 1
  | n + 1 => kronMat (matKronPower A n) A

theorem channelPower_applyMat_kronPower {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) :
    ∀ n : ℕ, (channelPower N n).applyMat (matKronPower A n) = matKronPower (N.applyMat A) n
  | 0 => idQuantumChannel_applyMat 1 1
  | n + 1 =>
      (channelTensor_applyMat_kron (channelPower N n) N (matKronPower A n) A).trans
        (by rw [channelPower_applyMat_kronPower N A n]; rfl)

/-- Eigenvalue function of `diag(1 - p, p)^{⊗ n}` on `Fin (2 ^ n)`. -/
def diagQubitPowerEv (p : ℝ) : (n : ℕ) → Fin (2 ^ n) → ℝ
  | 0 => fun _ => 1
  | n + 1 => fun i =>
      diagQubitPowerEv p n ⟨i.1 / 2, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact i.2)⟩ *
        (if i.1 % 2 = 0 then 1 - p else p)

theorem matKronPower_diagQubit (p : ℝ) :
    ∀ n : ℕ, matKronPower (diagQubit p) n =
      Matrix.diagonal (fun i : Fin (2 ^ n) => (diagQubitPowerEv p n i : ℂ))
  | 0 => by
      ext i j; fin_cases i; fin_cases j
      simp [matKronPower, diagQubitPowerEv, Matrix.one_apply, Matrix.diagonal_apply]
  | n + 1 => by
      change kronMat (matKronPower (diagQubit p) n) (diagQubit p) = _
      rw [matKronPower_diagQubit p n]
      ext i j
      change (if (⟨i.1 / 2, Nat.div_lt_of_lt_mul (by have := i.2; nlinarith)⟩ : Fin (2 ^ n)) =
            ⟨j.1 / 2, Nat.div_lt_of_lt_mul (by have := j.2; nlinarith)⟩
          then (diagQubitPowerEv p n ⟨i.1 / 2, Nat.div_lt_of_lt_mul (by have := i.2; nlinarith)⟩ : ℂ) else 0) *
        (if (⟨i.1 % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = ⟨j.1 % 2, Nat.mod_lt _ (by norm_num)⟩
          then ((if (⟨i.1 % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = 0 then 1 - p else p : ℝ) : ℂ) else 0) =
        if i = j then ((diagQubitPowerEv p n ⟨i.1 / 2, Nat.div_lt_of_lt_mul (by have := i.2; omega)⟩ *
          (if i.1 % 2 = 0 then 1 - p else p) : ℝ) : ℂ) else 0
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, Complex.ofReal_mul]
        congr 1
        by_cases hm : i.1 % 2 = 0
        · have h0 : (⟨i.1 % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = 0 := Fin.ext hm
          rw [if_pos hm, if_pos h0]
        · have hne : (⟨i.1 % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) ≠ 0 :=
            fun h => hm (congrArg Fin.val h)
          rw [ite_eq_right_iff.mpr (fun h => absurd h hm),
            ite_eq_right_iff.mpr (fun h => absurd h hne)]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hij)]
        by_cases hdiv : i.1 / 2 = j.1 / 2
        · have hmod_ne : i.1 % 2 ≠ j.1 % 2 := by
            intro hm
            apply hij
            ext
            have h1 := Nat.div_add_mod i.1 2
            have h2 := Nat.div_add_mod j.1 2
            omega
          have hfin_ne : (⟨i.1 % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) ≠
              ⟨j.1 % 2, Nat.mod_lt _ (by norm_num)⟩ := by
            intro h; exact hmod_ne (congrArg Fin.val h)
          rw [ite_eq_right_iff.mpr (fun h => absurd h hfin_ne), mul_zero]
        · have hfin_ne : (⟨i.1 / 2, Nat.div_lt_of_lt_mul (by have := i.2; nlinarith)⟩ : Fin (2 ^ n)) ≠
              ⟨j.1 / 2, Nat.div_lt_of_lt_mul (by have := j.2; nlinarith)⟩ := by
            intro h; exact hdiv (congrArg Fin.val h)
          rw [ite_eq_right_iff.mpr (fun h => absurd h hfin_ne), zero_mul]

theorem diagQubitPowerEv_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ (n : ℕ) (i : Fin (2 ^ n)), 0 < diagQubitPowerEv p n i
  | 0, _ => by simp [diagQubitPowerEv]
  | n + 1, i => by
      simp only [diagQubitPowerEv]
      refine mul_pos (diagQubitPowerEv_pos hp0 hp1 n _) ?_
      split_ifs
      · exact sub_pos.mpr hp1
      · exact hp0

theorem diagQubitPowerEv_zero (p : ℝ) :
    ∀ n : ℕ, diagQubitPowerEv p n ⟨0, pow_pos (by norm_num) n⟩ = (1 - p) ^ n
  | 0 => by simp [diagQubitPowerEv]
  | n + 1 => by
      simp only [diagQubitPowerEv, Nat.zero_div, Nat.zero_mod, ↓reduceIte, pow_succ]
      rw [diagQubitPowerEv_zero p n]

theorem diagQubitPowerEv_last (p : ℝ) :
    ∀ n : ℕ, diagQubitPowerEv p n ⟨2 ^ n - 1, Nat.sub_lt (pow_pos (by norm_num) n) zero_lt_one⟩ = p ^ n
  | 0 => by simp [diagQubitPowerEv]
  | n + 1 => by
      simp only [diagQubitPowerEv, pow_succ]
      have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
      have hdiv : (2 ^ n * 2 - 1) / 2 = 2 ^ n - 1 := by omega
      have hmod : (2 ^ n * 2 - 1) % 2 = 1 := by omega
      simp only [hmod, one_ne_zero, ↓reduceIte]
      have heq : (⟨(2 ^ n * 2 - 1) / 2, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact Nat.sub_lt (by omega) zero_lt_one)⟩ : Fin (2 ^ n)) =
          ⟨2 ^ n - 1, Nat.sub_lt hpos zero_lt_one⟩ := by
        ext; exact hdiv
      rw [heq, diagQubitPowerEv_last p n]

theorem matKronPower_diagQubit_posDef {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (n : ℕ) :
    (matKronPower (diagQubit p) n).PosDef := by
  rw [matKronPower_diagQubit, Matrix.posDef_diagonal_iff]
  intro i
  exact Complex.zero_lt_real.mpr (diagQubitPowerEv_pos hp0 hp1 n i)

/-- Single-qubit upper-right coherence `|0⟩⟨1|`. -/
def e01 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- Single-qubit lower-left coherence `|1⟩⟨0|`. -/
def e10' : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

theorem damp_e01 (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (damp γ hγ0 hγ1).applyMat e01 = (Real.sqrt (1 - γ) : ℂ) • e01 := by
  rw [damp_apply_mat]
  ext i j; fin_cases i <;> fin_cases j <;> simp [e01]

theorem damp_e10' (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (damp γ hγ0 hγ1).applyMat e10' = (Real.sqrt (1 - γ) : ℂ) • e10' := by
  rw [damp_apply_mat]
  ext i j; fin_cases i <;> fin_cases j <;> simp [e10']

theorem matKronPower_smul {d : ℕ} (c : ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    ∀ n : ℕ, matKronPower (c • A) n = (c ^ n) • matKronPower A n
  | 0 => by
      change (1 : Matrix (Fin 1) (Fin 1) ℂ) = (1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)
      rw [one_smul]
  | n + 1 => by
      change kronMat (matKronPower (c • A) n) (c • A) = (c ^ (n + 1)) • kronMat (matKronPower A n) A
      rw [matKronPower_smul c A n]
      ext i j
      change (c ^ n * matKronPower A n ⟨i.1 / d, _⟩ ⟨j.1 / d, _⟩) * (c * A ⟨i.1 % d, _⟩ ⟨j.1 % d, _⟩) =
        c ^ (n + 1) * (matKronPower A n ⟨i.1 / d, _⟩ ⟨j.1 / d, _⟩ * A ⟨i.1 % d, _⟩ ⟨j.1 % d, _⟩)
      rw [pow_succ]; ring

theorem matKronPower_e01_apply :
    ∀ (n : ℕ) (i j : Fin (2 ^ n)),
      matKronPower e01 n i j = if i.1 = 0 ∧ j.1 = 2 ^ n - 1 then 1 else 0
  | 0, i, j => by fin_cases i; fin_cases j; simp [matKronPower]
  | n + 1, i, j => by
      change kronMat (matKronPower e01 n) e01 i j = _
      have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
      have hhi : i.1 < 2 ^ n * 2 := by simpa [pow_succ] using i.2
      have hhj : j.1 < 2 ^ n * 2 := by simpa [pow_succ] using j.2
      change matKronPower e01 n ⟨i.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
          ⟨j.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩ *
        e01 ⟨i.1 % 2, Nat.mod_lt _ (by norm_num)⟩ ⟨j.1 % 2, Nat.mod_lt _ (by norm_num)⟩ = _
      rw [matKronPower_e01_apply n]
      have he01 : ∀ a b : Fin 2, e01 a b = if a.1 = 0 ∧ b.1 = 1 then 1 else 0 := by
        intro a b; fin_cases a <;> fin_cases b <;> simp [e01]
      rw [he01]
      by_cases h : i.1 = 0 ∧ j.1 = 2 ^ (n + 1) - 1
      · rcases h with ⟨hi, hj⟩
        have hj' : j.1 = 2 ^ n * 2 - 1 := by simpa [pow_succ] using hj
        have h1 : i.1 / 2 = 0 ∧ j.1 / 2 = 2 ^ n - 1 := by omega
        have h2 : i.1 % 2 = 0 ∧ j.1 % 2 = 1 := by omega
        rw [if_pos h1, if_pos h2, if_pos ⟨hi, hj⟩, mul_one]
      · rw [ite_eq_right_iff.mpr (fun hh => absurd hh h)]
        by_cases h1 : i.1 / 2 = 0 ∧ j.1 / 2 = 2 ^ n - 1
        · have h2 : ¬ (i.1 % 2 = 0 ∧ j.1 % 2 = 1) := by
            intro ⟨hm1, hm2⟩
            apply h
            refine ⟨by omega, ?_⟩
            have hp2 : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n; omega
          rw [if_pos h1, ite_eq_right_iff.mpr (fun hh => absurd hh h2), mul_zero]
        · rw [ite_eq_right_iff.mpr (fun hh => absurd hh h1), zero_mul]

theorem matKronPower_e10'_apply :
    ∀ (n : ℕ) (i j : Fin (2 ^ n)),
      matKronPower e10' n i j = if i.1 = 2 ^ n - 1 ∧ j.1 = 0 then 1 else 0
  | 0, i, j => by fin_cases i; fin_cases j; simp [matKronPower]
  | n + 1, i, j => by
      change kronMat (matKronPower e10' n) e10' i j = _
      have hpos : 0 < 2 ^ n := pow_pos (by norm_num) n
      have hhi : i.1 < 2 ^ n * 2 := by simpa [pow_succ] using i.2
      have hhj : j.1 < 2 ^ n * 2 := by simpa [pow_succ] using j.2
      change matKronPower e10' n ⟨i.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩
          ⟨j.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩ *
        e10' ⟨i.1 % 2, Nat.mod_lt _ (by norm_num)⟩ ⟨j.1 % 2, Nat.mod_lt _ (by norm_num)⟩ = _
      rw [matKronPower_e10'_apply n]
      have he10 : ∀ a b : Fin 2, e10' a b = if a.1 = 1 ∧ b.1 = 0 then 1 else 0 := by
        intro a b; fin_cases a <;> fin_cases b <;> simp [e10']
      rw [he10]
      by_cases h : i.1 = 2 ^ (n + 1) - 1 ∧ j.1 = 0
      · rcases h with ⟨hi, hj⟩
        have hi' : i.1 = 2 ^ n * 2 - 1 := by simpa [pow_succ] using hi
        have h1 : i.1 / 2 = 2 ^ n - 1 ∧ j.1 / 2 = 0 := by omega
        have h2 : i.1 % 2 = 1 ∧ j.1 % 2 = 0 := by omega
        rw [if_pos h1, if_pos h2, if_pos ⟨hi, hj⟩, mul_one]
      · rw [ite_eq_right_iff.mpr (fun hh => absurd hh h)]
        by_cases h1 : i.1 / 2 = 2 ^ n - 1 ∧ j.1 / 2 = 0
        · have h2 : ¬ (i.1 % 2 = 1 ∧ j.1 % 2 = 0) := by
            intro ⟨hm1, hm2⟩
            apply h
            refine ⟨?_, by omega⟩
            have hp2 : 2 ^ (n + 1) = 2 ^ n * 2 := pow_succ 2 n; omega
          rw [if_pos h1, ite_eq_right_iff.mpr (fun hh => absurd hh h2), mul_zero]
        · rw [ite_eq_right_iff.mpr (fun hh => absurd hh h1), zero_mul]

/-- The `n`-copy coherence test matrix `X_n = |0^n⟩⟨1^n| + |1^n⟩⟨0^n|`. -/
def coherenceWitness (n : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  matKronPower e01 n + matKronPower e10' n

theorem coherenceWitness_isHermitian (n : ℕ) : (coherenceWitness n).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, coherenceWitness, Matrix.add_apply,
    matKronPower_e01_apply, matKronPower_e10'_apply, star_add]
  have hst (P : Prop) [Decidable P] : star (if P then (1 : ℂ) else 0) = if P then 1 else 0 := by
    split_ifs <;> simp
  rw [hst, hst, add_comm]
  congr 1
  · exact if_congr ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩ rfl rfl
  · exact if_congr ⟨fun ⟨a, b⟩ => ⟨b, a⟩, fun ⟨a, b⟩ => ⟨b, a⟩⟩ rfl rfl

theorem coherenceWitness_trace {n : ℕ} (hn : 1 ≤ n) : (coherenceWitness n).trace = 0 := by
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  simp only [Matrix.trace, Matrix.diag_apply, coherenceWitness, Matrix.add_apply,
    matKronPower_e01_apply, matKronPower_e10'_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h1 : ¬ (i.1 = 0 ∧ i.1 = 2 ^ n - 1) := by omega
  have h2 : ¬ (i.1 = 2 ^ n - 1 ∧ i.1 = 0) := by omega
  rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
    ite_eq_right_iff.mpr (fun h => absurd h h2), add_zero]

theorem coherenceWitness_ne_zero {n : ℕ} (hn : 1 ≤ n) : coherenceWitness n ≠ 0 := by
  intro h
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  let i0 : Fin (2 ^ n) := ⟨0, by omega⟩
  let i1 : Fin (2 ^ n) := ⟨2 ^ n - 1, by omega⟩
  have h01 := congrFun (congrFun h i0) i1
  simp only [coherenceWitness, Matrix.add_apply, matKronPower_e01_apply, matKronPower_e10'_apply,
    Matrix.zero_apply, i0, i1] at h01
  have hnot : ¬ (0 = 2 ^ n - 1 ∧ 2 ^ n - 1 = 0) := by omega
  simp [hnot] at h01

theorem dampPower_coherenceWitness {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (n : ℕ) :
    (channelPower (damp γ hγ0 hγ1) n).applyMat (coherenceWitness n) =
      ((Real.sqrt (1 - γ) : ℂ) ^ n) • coherenceWitness n := by
  unfold coherenceWitness
  have hadd : ∀ (N : QuantumChannel (2 ^ n) (2 ^ n)) (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
      N.applyMat (A + B) = N.applyMat A + N.applyMat B := by
    intro N A B
    simp [QuantumChannel.applyMat, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  rw [hadd, channelPower_applyMat_kronPower, channelPower_applyMat_kronPower,
    damp_e01, damp_e10', matKronPower_smul, matKronPower_smul, smul_add]

theorem petzPrimalNormSq_coherenceWitness (M : PetzMean) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    petzPrimalNormSq M (matKronPower (diagQubit p) n) (matKronPower_diagQubit_posDef hp0 hp1 n)
      (coherenceWitness n) = 2 / M.m ((1 - p) ^ n) (p ^ n) := by
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  let i0 : Fin (2 ^ n) := ⟨0, by omega⟩
  let i1 : Fin (2 ^ n) := ⟨2 ^ n - 1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hdiag := matKronPower_diagQubit p n
  have hpos' : (Matrix.diagonal (fun i : Fin (2 ^ n) => (diagQubitPowerEv p n i : ℂ))).PosDef := by
    rw [← hdiag]; exact matKronPower_diagQubit_posDef hp0 hp1 n
  have heq : petzPrimalNormSq M (matKronPower (diagQubit p) n) (matKronPower_diagQubit_posDef hp0 hp1 n)
      (coherenceWitness n) =
      petzPrimalNormSq M (Matrix.diagonal (fun i : Fin (2 ^ n) => (diagQubitPowerEv p n i : ℂ)))
        hpos' (coherenceWitness n) := by
    congr 1
  rw [heq, petzPrimalNormSq_diag]
  unfold weightedMatrixForm
  have hentry (i j : Fin (2 ^ n)) :
      Complex.normSq (coherenceWitness n i j) =
        if (i = i0 ∧ j = i1) ∨ (i = i1 ∧ j = i0) then 1 else 0 := by
    simp only [coherenceWitness, Matrix.add_apply, matKronPower_e01_apply, matKronPower_e10'_apply]
    by_cases h1 : i = i0 ∧ j = i1
    · rcases h1 with ⟨rfl, rfl⟩
      have hnot : ¬ (0 = 2 ^ n - 1 ∧ 2 ^ n - 1 = 0) := by omega
      simp [i0, i1, hnot]
    · by_cases h2 : i = i1 ∧ j = i0
      · rcases h2 with ⟨rfl, rfl⟩
        have hnot : ¬ (2 ^ n - 1 = 0 ∧ 0 = 2 ^ n - 1) := by omega
        simp [i0, i1, hnot]
      · have h1' : ¬ (i.1 = 0 ∧ j.1 = 2 ^ n - 1) := fun ⟨a, b⟩ => h1 ⟨Fin.ext a, Fin.ext b⟩
        have h2' : ¬ (i.1 = 2 ^ n - 1 ∧ j.1 = 0) := fun ⟨a, b⟩ => h2 ⟨Fin.ext a, Fin.ext b⟩
        rw [ite_eq_right_iff.mpr (fun hh => absurd hh h1'),
          ite_eq_right_iff.mpr (fun hh => absurd hh h2'),
          ite_eq_right_iff.mpr (fun hh => absurd hh (not_or.mpr ⟨h1, h2⟩))]
        simp
  simp_rw [hentry]
  have hsum_i (i : Fin (2 ^ n)) :
      ∑ j : Fin (2 ^ n), (M.m (diagQubitPowerEv p n i) (diagQubitPowerEv p n j))⁻¹ *
        (if (i = i0 ∧ j = i1) ∨ (i = i1 ∧ j = i0) then (1 : ℝ) else 0) =
      if i = i0 then (M.m (diagQubitPowerEv p n i0) (diagQubitPowerEv p n i1))⁻¹
      else if i = i1 then (M.m (diagQubitPowerEv p n i1) (diagQubitPowerEv p n i0))⁻¹
      else 0 := by
    by_cases hi0 : i = i0
    · subst hi0
      simp only [↓reduceIte, true_and, hi01, false_and, or_false]
      rw [Finset.sum_eq_single i1]
      · simp
      · intro j _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ i1) h
    · by_cases hi1 : i = i1
      · subst hi1
        simp only [hi0, ↓reduceIte, false_and, true_and, false_or]
        rw [Finset.sum_eq_single i0]
        · simp
        · intro j _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ i0) h
      · simp [hi0, hi1]
  simp_rw [hsum_i]
  have hsplit : ∀ i : Fin (2 ^ n),
      (if i = i0 then (M.m (diagQubitPowerEv p n i0) (diagQubitPowerEv p n i1))⁻¹
       else if i = i1 then (M.m (diagQubitPowerEv p n i1) (diagQubitPowerEv p n i0))⁻¹
       else 0) =
      (if i = i0 then (M.m (diagQubitPowerEv p n i0) (diagQubitPowerEv p n i1))⁻¹ else 0) +
      (if i = i1 then (M.m (diagQubitPowerEv p n i1) (diagQubitPowerEv p n i0))⁻¹ else 0) := by
    intro i
    by_cases h0 : i = i0
    · subst h0; simp [hi01]
    · by_cases h1 : i = i1
      · subst h1; simp [h0]
      · simp [h0, h1]
  simp_rw [hsplit, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hev0 : diagQubitPowerEv p n i0 = (1 - p) ^ n := diagQubitPowerEv_zero p n
  have hev1 : diagQubitPowerEv p n i1 = p ^ n := diagQubitPowerEv_last p n
  rw [hev0, hev1, M.symm (p ^ n) ((1 - p) ^ n)]
  ring

/-- Universal `n`-copy amplitude-damping coherence lower bound (eq. (23)) for every
symmetric Petz mean `M`, `γ, p ∈ (0, 1)`, and `n ≥ 1`, assuming the ratio set is bounded above. -/
theorem dampPower_coherence_ratio_lb (M : PetzMean) {γ p : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 1 ≤ n)
    (hNσ : ((channelPower (damp γ hγ0.le hγ1.le) n).applyMat (matKronPower (diagQubit p) n)).PosDef)
    (hbdd : BddAbove { r : ℝ | ∃ X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      X.IsHermitian ∧ X.trace = 0 ∧ X ≠ 0 ∧
      r = petzPrimalNormSq M
            ((channelPower (damp γ hγ0.le hγ1.le) n).applyMat (matKronPower (diagQubit p) n)) hNσ
            ((channelPower (damp γ hγ0.le hγ1.le) n).applyMat X) /
          petzPrimalNormSq M (matKronPower (diagQubit p) n)
            (matKronPower_diagQubit_posDef hp0 hp1 n) X }) :
    (1 - γ) ^ n * (M.m ((1 - p) ^ n) (p ^ n) /
      M.m ((1 - (1 - γ) * p) ^ n) (((1 - γ) * p) ^ n)) ≤
    etaChiSq M (channelPower (damp γ hγ0.le hγ1.le) n)
      (matKronPower (diagQubit p) n) (matKronPower_diagQubit_posDef hp0 hp1 n) hNσ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hp'0 : 0 < (1 - γ) * p := mul_pos h1γ hp0
  have hp'1 : (1 - γ) * p < 1 := by nlinarith
  have hmem :
      petzPrimalNormSq M
        ((channelPower (damp γ hγ0.le hγ1.le) n).applyMat (matKronPower (diagQubit p) n)) hNσ
        ((channelPower (damp γ hγ0.le hγ1.le) n).applyMat (coherenceWitness n)) /
      petzPrimalNormSq M (matKronPower (diagQubit p) n)
        (matKronPower_diagQubit_posDef hp0 hp1 n) (coherenceWitness n) ∈
      { r : ℝ | ∃ X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
        X.IsHermitian ∧ X.trace = 0 ∧ X ≠ 0 ∧
        r = petzPrimalNormSq M
              ((channelPower (damp γ hγ0.le hγ1.le) n).applyMat (matKronPower (diagQubit p) n)) hNσ
              ((channelPower (damp γ hγ0.le hγ1.le) n).applyMat X) /
            petzPrimalNormSq M (matKronPower (diagQubit p) n)
              (matKronPower_diagQubit_posDef hp0 hp1 n) X } :=
    ⟨coherenceWitness n, coherenceWitness_isHermitian n, coherenceWitness_trace hn,
      coherenceWitness_ne_zero hn, rfl⟩
  have hle : _ ≤ etaChiSq M (channelPower (damp γ hγ0.le hγ1.le) n)
      (matKronPower (diagQubit p) n) (matKronPower_diagQubit_posDef hp0 hp1 n) hNσ :=
    le_csSup hbdd hmem
  refine le_trans ?_ hle
  -- Evaluate numerator and denominator on coherenceWitness n
  have hout_state : (channelPower (damp γ hγ0.le hγ1.le) n).applyMat (matKronPower (diagQubit p) n) =
      matKronPower (diagQubit ((1 - γ) * p)) n := by
    rw [channelPower_applyMat_kronPower, damp_diagQubit]
  have hsmul_norm : ∀ {d : ℕ} (τ : Matrix (Fin d) (Fin d) ℂ) (hτ : τ.PosDef) (c : ℂ)
      (X : Matrix (Fin d) (Fin d) ℂ),
      petzPrimalNormSq M τ hτ (c • X) = Complex.normSq c * petzPrimalNormSq M τ hτ X := by
    intro d τ hτ c X
    unfold petzPrimalNormSq weightedMatrixForm
    rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.smul_apply, smul_eq_mul, map_mul]
    ring
  have hnum :
      petzPrimalNormSq M
        ((channelPower (damp γ hγ0.le hγ1.le) n).applyMat (matKronPower (diagQubit p) n)) hNσ
        ((channelPower (damp γ hγ0.le hγ1.le) n).applyMat (coherenceWitness n)) =
      (1 - γ) ^ n * (2 / M.m ((1 - (1 - γ) * p) ^ n) (((1 - γ) * p) ^ n)) := by
    rw [dampPower_coherenceWitness, hsmul_norm]
    have hnormc : Complex.normSq ((Real.sqrt (1 - γ) : ℂ) ^ n) = (1 - γ) ^ n := by
      rw [map_pow, Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt h1γ.le]
    rw [hnormc]
    congr 1
    have hpos' := matKronPower_diagQubit_posDef hp'0 hp'1 n
    have heq : petzPrimalNormSq M
        ((channelPower (damp γ hγ0.le hγ1.le) n).applyMat (matKronPower (diagQubit p) n)) hNσ
        (coherenceWitness n) =
        petzPrimalNormSq M (matKronPower (diagQubit ((1 - γ) * p)) n) hpos' (coherenceWitness n) := by
      congr 1
    rw [heq, petzPrimalNormSq_coherenceWitness M hp'0 hp'1 hn]
  rw [hnum, petzPrimalNormSq_coherenceWitness M hp0 hp1 hn]
  have hm1 := (M.pos (pow_pos (sub_pos.mpr hp1) n) (pow_pos hp0 n)).ne'
  have hm2 := (M.pos (pow_pos (sub_pos.mpr hp'1) n) (pow_pos hp'0 n)).ne'
  field_simp [hm1, hm2]
  exact le_rfl

/-- Theorem 4(2) (eq. (19)): `n`-copy SLD lower bound on `A_γ^{⊗ n}` at `σ_p^{⊗ n}`. -/
theorem etaChiSq_dampPower_sld_lb {γ p : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (hn : 1 ≤ n)
    (hNσ : ((channelPower (damp γ hγ0.le hγ1.le) n).applyMat (matKronPower (diagQubit p) n)).PosDef)
    (hbdd : BddAbove { r : ℝ | ∃ X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      X.IsHermitian ∧ X.trace = 0 ∧ X ≠ 0 ∧
      r = petzPrimalNormSq sldMean
            ((channelPower (damp γ hγ0.le hγ1.le) n).applyMat (matKronPower (diagQubit p) n)) hNσ
            ((channelPower (damp γ hγ0.le hγ1.le) n).applyMat X) /
          petzPrimalNormSq sldMean (matKronPower (diagQubit p) n)
            (matKronPower_diagQubit_posDef hp0 hp1 n) X }) :
    sldCoherenceRatio γ p n ≤
    etaChiSq sldMean (channelPower (damp γ hγ0.le hγ1.le) n)
      (matKronPower (diagQubit p) n) (matKronPower_diagQubit_posDef hp0 hp1 n) hNσ := by
  have h := dampPower_coherence_ratio_lb sldMean hγ0 hγ1 hp0 hp1 hn hNσ hbdd
  refine le_trans ?_ h
  unfold sldCoherenceRatio
  dsimp only [sldMean]
  have hden : ((1 - (1 - γ) * p) ^ n + ((1 - γ) * p) ^ n) ≠ 0 :=
    (add_pos (pow_pos (by nlinarith) n) (pow_pos (mul_pos (sub_pos.mpr hγ1) hp0) n)).ne'
  have hEq : (1 - γ) ^ n * (((1 - p) ^ n + p ^ n) / ((1 - (1 - γ) * p) ^ n + ((1 - γ) * p) ^ n)) =
      (1 - γ) ^ n * (((1 - p) ^ n + p ^ n) / 2 / (((1 - (1 - γ) * p) ^ n + ((1 - γ) * p) ^ n) / 2)) := by
    field_simp [hden]
  exact hEq.le

/-- Theorem 4(3): Two-copy Wigner-Yanase lower bound `η_{χ²_{WY}}(A_γ^{⊗ 2}, σ_p^{⊗ 2}) ≥ (1 - γ)^2`
identically for ALL `p ∈ (0, 1)`. -/
theorem etaChiSq_dampPower_wy_twoCopy_lb {γ p : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hp0 : 0 < p) (hp1 : p < 1)
    (hNσ : ((channelPower (damp γ hγ0.le hγ1.le) 2).applyMat (matKronPower (diagQubit p) 2)).PosDef)
    (hbdd : BddAbove { r : ℝ | ∃ X : Matrix (Fin (2 ^ 2)) (Fin (2 ^ 2)) ℂ,
      X.IsHermitian ∧ X.trace = 0 ∧ X ≠ 0 ∧
      r = petzPrimalNormSq wyMean
            ((channelPower (damp γ hγ0.le hγ1.le) 2).applyMat (matKronPower (diagQubit p) 2)) hNσ
            ((channelPower (damp γ hγ0.le hγ1.le) 2).applyMat X) /
          petzPrimalNormSq wyMean (matKronPower (diagQubit p) 2)
            (matKronPower_diagQubit_posDef hp0 hp1 2) X }) :
    (1 - γ) ^ 2 ≤
    etaChiSq wyMean (channelPower (damp γ hγ0.le hγ1.le) 2)
      (matKronPower (diagQubit p) 2) (matKronPower_diagQubit_posDef hp0 hp1 2) hNσ := by
  have h := dampPower_coherence_ratio_lb wyMean hγ0 hγ1 hp0 hp1 (by norm_num) hNσ hbdd
  have hp'0 : 0 < (1 - γ) * p := mul_pos (sub_pos.mpr hγ1) hp0
  have hp'1 : (1 - γ) * p < 1 := by nlinarith
  rw [wy_twoCopy_exact_cancellation hp0 hp1, wy_twoCopy_exact_cancellation hp'0 hp'1,
    div_self (by norm_num), mul_one] at h
  exact h

/-- Theorem 4(3): For every `γ ∈ (0, 1/2)`, there exists `p ∈ (0, 1)` where single-copy
Wigner-Yanase contraction is strictly smaller than `(1 - γ)^2` (and hence smaller than the
two-copy contraction at `σ_p^{⊗ 2}`). -/
theorem wy_twoCopy_strict_violation_exists {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ wySingleCopy γ p < (1 - γ) ^ 2 := by
  have hlt := wy_twoCopy_boundary_strict γ hγ0 hγ1
  have htend := wySingleCopy_tendsto γ hγ0 (by linarith)
  have hev1 : ∀ᶠ p in 𝓝[<] (1 : ℝ), wySingleCopy γ p < (1 - γ) ^ 2 :=
    htend.eventually (Iio_mem_nhds hlt)
  have hev2 : ∀ᶠ p in 𝓝[<] (1 : ℝ), (0 : ℝ) < p :=
    eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds zero_lt_one)
  have hev := (hev1.and hev2).and self_mem_nhdsWithin
  rcases hev.exists with ⟨p, ⟨hwy, hp0⟩, hp1⟩
  exact ⟨p, hp0, hp1, hwy⟩

/-- Theorem 4(2): For every `γ ∈ (0, 1/2)` and `n ≥ 2`, there exists `p ∈ (0, 1)` where
`sldCoherenceRatio γ p n > 1 - γ = η_{χ²_{SLD}}(A_γ, σ)` (global product-reference SLD failure). -/
theorem sld_global_prodRef_strict_violation_exists {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ 1 - γ < sldCoherenceRatio γ p n := by
  have hlt := sldBoundaryRatio_strict γ hγ0 hγ1 hn
  have htend := sldCoherenceRatio_limit γ hγ0 (by linarith) (show n ≠ 0 by omega)
  have hev1 : ∀ᶠ p in 𝓝[<] (1 : ℝ), 1 - γ < sldCoherenceRatio γ p n :=
    htend.eventually (Ioi_mem_nhds hlt)
  have hev2 : ∀ᶠ p in 𝓝[<] (1 : ℝ), (0 : ℝ) < p :=
    eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds zero_lt_one)
  have hev := (hev1.and hev2).and self_mem_nhdsWithin
  rcases hev.exists with ⟨p, ⟨hsld, hp0⟩, hp1⟩
  exact ⟨p, hp0, hp1, hsld⟩

end

end InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
