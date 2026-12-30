import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.GadcChannel
import InfoTheory.PaperProofs.QubitUnboundedHorizonSupport.JointState
import InfoTheory.PaperProofs.QuantumSdpiProductBoundariesSupport.UmegakiDpi
import InfoTheory.Known.Certificates.QuantumCapacitySingleLetter

/-!
# Coherent Information Data Processing and GADC Antidegradability

Proves the quantum-channel foundations needed for finite-block thresholds of the
generalized amplitude damping channel (Item 1 of the verification handover):
1. `jointState_eq_idTensorChannel`: the reference-receiver joint state is `(id ⊗ N^{⊗ n})(|X⟩⟨X|)`.
2. `coherentInfoN_eq_of_applyMat_eq`: `coherentInfoN` depends only on `N.applyMat`.
3. `umegakiD_id_kron_marginal`: `D(ω_{RB} ‖ (I_R/d_R) ⊗ ω_B) = ln d_R + ln 2 · (S(ω_B) - S(ω_{RB}))`.
4. `coherentInfoN_comp_le`: output data processing `I_c(ρ, (Φ ∘ N)^{⊗ n}) ≤ I_c(ρ, N^{⊗ n})` from
   `UmegakiDpi.umegakiD_dpi`.
5. `coherentInfoN_pure_eq_zero`, `coherentInfoRegN_nonneg`, `quantumCapacity_nonneg`.
6. `complementaryChannel` and `coherentInfoN_antidegradable_le_zero`: antidegradable channels
   have `I_c(ρ, N^{⊗ n}) ≤ 0`.
7. Explicit antidegradability of `gadcChannel g p` for `1/2 ≤ g ≤ 1` (Khatri–Sharma–Wilde Prop. 2),
   yielding `coherentInfoRegN (gadcChannel g p) n = 0` and `quantumCapacity (gadcChannel g p) = 0`.
-/

open scoped BigOperators Matrix ComplexOrder Kronecker

namespace InfoTheory.PaperProofs.ThermalDampingSeparationSupport.QuantumDpi

open InfoTheory InfoTheory.Bridge
open InfoTheory.Known.Certificates.QuantumCapacitySingleLetter
  (kronPowerMat_mul kronPowerMat_conjTranspose kronPowerMat_one
   channelPowerApply_posSemidef channelPowerApply_trace
   channelPowerCompApply_posSemidef channelPowerCompApply_trace
   coherentInfoN_le coherentInfoRegN_bddAbove le_coherentInfoRegN
   coherentInfoRegN_le_quantumCapacity quantumCapacity_le_of_forall idCh coherentInfoRegN_idCh)
open InfoTheory.PaperProofs.QubitUnboundedHorizon
  (vecR jointState famInfo krausN coherentInfoN_eq_famInfo partialTraceA_jointState
   jointState_posSemidef jointState_trace krausN_complete famInfo_one_col
   exists_mul_conjTranspose)
open InfoTheory.PaperProofs.QuantumSdpiProductBoundaries
  (umegakiD umegakiDoubleSum umegakiD_eq_of_spectral umegakiDoubleSum_nonneg
   umegakiD_dpi hermEigUnitary hermEigUnitary_mul_self hermEigUnitary_self_mul
   hermEig_spectral SpectralSuppSub)
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.GadcChannel

/-! ### 1. Channel Composition, Tensor Power Channel, and `id ⊗ N` -/

/-- Composition of two quantum channels `(M ∘ N)(ρ) = M(N(ρ))`. -/
def channelComp {d₁ d₂ d₃ : ℕ} (M : QuantumChannel d₂ d₃) (N : QuantumChannel d₁ d₂) :
    QuantumChannel d₁ d₃ where
  numKraus := M.numKraus * N.numKraus
  kraus := fun idx =>
    let p := finProdFinEquiv.symm idx
    M.kraus p.1 * N.kraus p.2
  tracePreserving := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply, Matrix.conjTranspose_mul]
    calc ∑ a : Fin M.numKraus, ∑ b : Fin N.numKraus,
            (N.kraus b)ᴴ * (M.kraus a)ᴴ * (M.kraus a * N.kraus b)
        = ∑ b : Fin N.numKraus, (N.kraus b)ᴴ *
            (∑ a : Fin M.numKraus, (M.kraus a)ᴴ * M.kraus a) * N.kraus b := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [Matrix.mul_assoc]
      _ = ∑ b : Fin N.numKraus, (N.kraus b)ᴴ * N.kraus b := by
          rw [M.tracePreserving]; simp only [Matrix.mul_one]
      _ = 1 := N.tracePreserving

theorem channelComp_applyMat {d₁ d₂ d₃ : ℕ} (M : QuantumChannel d₂ d₃) (N : QuantumChannel d₁ d₂)
    (Y : Matrix (Fin d₁) (Fin d₁) ℂ) :
    (channelComp M N).applyMat Y = M.applyMat (N.applyMat Y) := by
  unfold QuantumChannel.applyMat channelComp
  dsimp only
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply, Matrix.conjTranspose_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Matrix.mul_assoc]

/-- The `n`-fold tensor power of a channel packaged as a `QuantumChannel (d₁^n) (d₂^n)`. -/
def channelPower {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (n : ℕ) :
    QuantumChannel (d₁ ^ n) (d₂ ^ n) where
  numKraus := N.numKraus ^ n
  kraus := fun idx => krausN N n (finFunctionFinEquiv.symm idx)
  tracePreserving := by
    rw [← finFunctionFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply]
    exact krausN_complete N n

theorem channelPower_applyMat {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (n : ℕ)
    (Y : Matrix (Fin (d₁ ^ n)) (Fin (d₁ ^ n)) ℂ) :
    (channelPower N n).applyMat Y = channelPowerApply N n Y := by
  unfold QuantumChannel.applyMat channelPower channelPowerApply krausN
  dsimp only
  rw [← finFunctionFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply]

/-- The channel `id_c ⊗ N` on `Fin (c * d₁) → Fin (c * d₂)`. -/
def idTensorChannel (c : ℕ) {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) :
    QuantumChannel (c * d₁) (c * d₂) where
  numKraus := N.numKraus
  kraus := fun a => kronMat (1 : Matrix (Fin c) (Fin c) ℂ) (N.kraus a)
  tracePreserving := by
    simp_rw [kronMat_conjTranspose, kronMat_mul, Matrix.conjTranspose_one, Matrix.one_mul]
    rw [← Known.Certificates.QuantumCapacitySingleLetter.kronMat_sum_right, N.tracePreserving,
      kronMat_one]

/-- Block `(r₁, r₂)` of a bipartite `c × d` matrix. -/
def matBlock {c d : ℕ} (Y : Matrix (Fin (c * d)) (Fin (c * d)) ℂ) (r₁ r₂ : Fin c) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun a₁ a₂ => Y (finProdFinEquiv (r₁, a₁)) (finProdFinEquiv (r₂, a₂))

theorem idTensorChannel_applyMat_block (c : ℕ) {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    (Y : Matrix (Fin (c * d₁)) (Fin (c * d₁)) ℂ) (r₁ r₂ : Fin c) (b₁ b₂ : Fin d₂) :
    (idTensorChannel c N).applyMat Y (finProdFinEquiv (r₁, b₁)) (finProdFinEquiv (r₂, b₂)) =
      N.applyMat (matBlock Y r₁ r₂) b₁ b₂ := by
  unfold QuantumChannel.applyMat idTensorChannel
  dsimp only
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : ∀ (K : Matrix (Fin d₂) (Fin d₁) ℂ),
      (kronMat (1 : Matrix (Fin c) (Fin c) ℂ) K * Y *
        (kronMat (1 : Matrix (Fin c) (Fin c) ℂ) K)ᴴ)
        (finProdFinEquiv (r₁, b₁)) (finProdFinEquiv (r₂, b₂)) =
      (K * matBlock Y r₁ r₂ * Kᴴ) b₁ b₂ := by
    intro K
    rw [kronMat_conjTranspose, Matrix.conjTranspose_one]
    simp only [Matrix.mul_apply]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    have hinner : ∀ x : Fin c, ∀ y : Fin d₁,
        (∑ z : Fin (c * d₁),
          kronMat (1 : Matrix (Fin c) (Fin c) ℂ) K (finProdFinEquiv (r₁, b₁)) z *
            Y z (finProdFinEquiv (x, y))) *
        kronMat (1 : Matrix (Fin c) (Fin c) ℂ) Kᴴ (finProdFinEquiv (x, y)) (finProdFinEquiv (r₂, b₂)) =
        (∑ a₁ : Fin d₁, K b₁ a₁ * Y (finProdFinEquiv (r₁, a₁)) (finProdFinEquiv (x, y))) *
        ((if x = r₂ then (1 : ℂ) else 0) * Kᴴ y b₂) := by
      intro x y
      congr 1
      · rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
        simp only [Known.Certificates.QuantumCapacitySingleLetter.kronMat_eq_reindex,
          Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply]
        rw [Finset.sum_comm]
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      · simp only [Known.Certificates.QuantumCapacitySingleLetter.kronMat_eq_reindex,
          Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, matBlock, Matrix.of_apply]
  exact h1 (N.kraus k)

theorem idTensorChannel_applyMat_eq_of_applyMat_eq (c : ℕ) {d₁ d₂ : ℕ}
    {N₁ N₂ : QuantumChannel d₁ d₂} (h : ∀ Y, N₁.applyMat Y = N₂.applyMat Y)
    (Y : Matrix (Fin (c * d₁)) (Fin (c * d₁)) ℂ) :
    (idTensorChannel c N₁).applyMat Y = (idTensorChannel c N₂).applyMat Y := by
  ext i j
  obtain ⟨⟨r₁, b₁⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨r₂, b₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [idTensorChannel_applyMat_block, idTensorChannel_applyMat_block, h]

theorem idTensorChannel_comp (c : ℕ) {d₁ d₂ d₃ : ℕ}
    (M : QuantumChannel d₂ d₃) (N : QuantumChannel d₁ d₂)
    (Y : Matrix (Fin (c * d₁)) (Fin (c * d₁)) ℂ) :
    (idTensorChannel c (channelComp M N)).applyMat Y =
      (idTensorChannel c M).applyMat ((idTensorChannel c N).applyMat Y) := by
  ext i j
  obtain ⟨⟨r₁, b₁⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨r₂, b₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [idTensorChannel_applyMat_block, idTensorChannel_applyMat_block, channelComp_applyMat]
  congr 1
  ext a₁ a₂
  simp only [matBlock, Matrix.of_apply]
  exact (idTensorChannel_applyMat_block c N Y r₁ r₂ a₁ a₂).symm

/-- `jointState` for a channel `N` equals `(id_c ⊗ N)(|vecR X⟩⟨vecR X|)`. -/
theorem jointState_eq_idTensorChannel {d₁ d₂ c : ℕ} (N : QuantumChannel d₁ d₂)
    (X : Matrix (Fin d₁) (Fin c) ℂ) :
    jointState N.kraus X =
      (idTensorChannel c N).applyMat (Matrix.vecMulVec (vecR X) (star (vecR X))) := by
  ext i j
  obtain ⟨⟨r₁, b₁⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨r₂, b₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [idTensorChannel_applyMat_block]
  unfold jointState QuantumChannel.applyMat
  simp only [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, vecR, Equiv.symm_apply_apply,
    Matrix.mul_apply, matBlock, Matrix.of_apply, Matrix.conjTranspose_apply]
  rw [star_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun a₁ _ => ?_
  simp only [star_mul']
  ring

/-- `channelPowerApply` depends only on `N.applyMat`. -/
theorem channelPowerApply_eq_of_applyMat_eq {d₁ d₂ : ℕ} {N₁ N₂ : QuantumChannel d₁ d₂}
    (h : ∀ Y, N₁.applyMat Y = N₂.applyMat Y) :
    ∀ (n : ℕ) (Y : Matrix (Fin (d₁ ^ n)) (Fin (d₁ ^ n)) ℂ),
      channelPowerApply N₁ n Y = channelPowerApply N₂ n Y
  | 0, Y => by
    have h0 : ∀ (N : QuantumChannel d₁ d₂) (i j : Fin (d₂ ^ 0)),
        channelPowerApply N 0 Y i j = Y ⟨0, by simp⟩ ⟨0, by simp⟩ := fun N i j => by
      unfold channelPowerApply
      have hcard : (Finset.univ : Finset (Fin 0 → Fin N.numKraus)) = {fun k => Fin.elim0 k} := by
        ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact funext fun k => Fin.elim0 k
      simp only [Matrix.sum_apply, hcard, Finset.sum_singleton]
      have hfin1 : ∀ (a : ℕ) (x : Fin (a ^ 0)), x = ⟨0, by simp⟩ := fun a x => by
        ext
        have hx : x.1 < 1 := by simpa using x.2
        change x.1 = 0; omega
      simp only [Matrix.mul_apply, kronPowerMat, Matrix.conjTranspose_apply, Matrix.of_apply,
        star_one, mul_one, one_mul]
      have hsum1 : ∀ f : Fin (d₁ ^ 0) → ℂ, ∑ x : Fin (d₁ ^ 0), f x = f ⟨0, by simp⟩ := fun f => by
        have : (Finset.univ : Finset (Fin (d₁ ^ 0))) = {⟨0, by simp⟩} := by
          ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact hfin1 d₁ x
        rw [this, Finset.sum_singleton]
      rw [hsum1, hsum1]
    ext i j
    rw [h0 N₁, h0 N₂]
  | n + 1, Y => by
    let Y' : Matrix (Fin (d₁ ^ n * d₁)) (Fin (d₁ ^ n * d₁)) ℂ := Y
    have hstep : ∀ (N : QuantumChannel d₁ d₂),
        channelPowerApply N (n + 1) Y =
          (idTensorChannel (d₂ ^ n) N).applyMat
            (∑ s : Fin n → Fin N.numKraus,
              kronMat (krausN N n s) (1 : Matrix (Fin d₁) (Fin d₁) ℂ) * Y' *
                (kronMat (krausN N n s) (1 : Matrix (Fin d₁) (Fin d₁) ℂ))ᴴ) := fun N => by
      unfold channelPowerApply
      rw [← (Fin.snocEquiv fun _ => Fin N.numKraus).sum_comp, Fintype.sum_prod_type]
      simp only [Fin.snocEquiv_apply, kronPowerMat, Fin.snoc_castSucc, Fin.snoc_last]
      unfold QuantumChannel.applyMat idTensorChannel
      dsimp only
      simp_rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun s _ => ?_
      have hfac : kronMat (kronPowerMat n (fun i => N.kraus (s i))) (N.kraus a) =
          kronMat (1 : Matrix (Fin (d₂ ^ n)) (Fin (d₂ ^ n)) ℂ) (N.kraus a) *
            kronMat (kronPowerMat n (fun i => N.kraus (s i))) (1 : Matrix (Fin d₁) (Fin d₁) ℂ) := by
        rw [kronMat_mul, Matrix.one_mul, Matrix.mul_one]
      change kronMat (kronPowerMat n (fun i => N.kraus (s i))) (N.kraus a) * Y' *
          (kronMat (kronPowerMat n (fun i => N.kraus (s i))) (N.kraus a))ᴴ = _
      rw [hfac, Matrix.conjTranspose_mul]
      dsimp only [krausN, Y']
      set A := kronMat (1 : Matrix (Fin (d₂ ^ n)) (Fin (d₂ ^ n)) ℂ) (N.kraus a)
      set B := kronMat (kronPowerMat n (fun i => N.kraus (s i))) (1 : Matrix (Fin d₁) (Fin d₁) ℂ)
      change A * B * Y' * (Bᴴ * Aᴴ) = A * (B * Y' * Bᴴ) * Aᴴ
      simp only [Matrix.mul_assoc]
    have hleft : ∀ (N : QuantumChannel d₁ d₂),
        (∑ s : Fin n → Fin N.numKraus,
          kronMat (krausN N n s) (1 : Matrix (Fin d₁) (Fin d₁) ℂ) * Y' *
            (kronMat (krausN N n s) (1 : Matrix (Fin d₁) (Fin d₁) ℂ))ᴴ) =
        Matrix.of fun i j =>
          let pi := finProdFinEquiv.symm i
          let pj := finProdFinEquiv.symm j
          channelPowerApply N n (Matrix.of fun a₁ a₂ =>
            Y' (finProdFinEquiv (a₁, pi.2)) (finProdFinEquiv (a₂, pj.2))) pi.1 pj.1 := fun N => by
      ext i j
      obtain ⟨⟨b₁, c₁⟩, rfl⟩ := finProdFinEquiv.surjective i
      obtain ⟨⟨b₂, c₂⟩, rfl⟩ := finProdFinEquiv.surjective j
      simp only [Matrix.of_apply, Equiv.symm_apply_apply, Matrix.sum_apply, channelPowerApply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [kronMat_conjTranspose, Matrix.conjTranspose_one]
      simp only [Matrix.mul_apply, krausN]
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      have hinner : ∀ x : Fin (d₁ ^ n), ∀ y : Fin d₁,
          (∑ z : Fin (d₁ ^ n * d₁),
            kronMat (kronPowerMat n (fun i => N.kraus (s i))) (1 : Matrix (Fin d₁) (Fin d₁) ℂ)
              (finProdFinEquiv (b₁, c₁)) z * Y' z (finProdFinEquiv (x, y))) *
          kronMat (kronPowerMat n (fun i => N.kraus (s i)))ᴴ (1 : Matrix (Fin d₁) (Fin d₁) ℂ)
            (finProdFinEquiv (x, y)) (finProdFinEquiv (b₂, c₂)) =
          (∑ a₁ : Fin (d₁ ^ n),
            kronPowerMat n (fun i => N.kraus (s i)) b₁ a₁ *
              Y' (finProdFinEquiv (a₁, c₁)) (finProdFinEquiv (x, y))) *
          ((kronPowerMat n (fun i => N.kraus (s i)))ᴴ x b₂ * if y = c₂ then 1 else 0) := by
        intro x y
        congr 1
        · rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
          simp only [Known.Certificates.QuantumCapacitySingleLetter.kronMat_eq_reindex,
            Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
            Matrix.one_apply]
          rw [Finset.sum_comm]
          simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
          rw [Finset.sum_comm]
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        · simp only [Known.Certificates.QuantumCapacitySingleLetter.kronMat_eq_reindex,
            Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
            Matrix.one_apply]
      simp_rw [hinner]
      rw [Finset.sum_comm]
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.of_apply]
    rw [hstep N₁, hstep N₂, idTensorChannel_applyMat_eq_of_applyMat_eq _ h, hleft N₁, hleft N₂]
    congr 1
    ext i j
    simp only [Matrix.of_apply]
    rw [channelPowerApply_eq_of_applyMat_eq h n]

theorem channelPowerApply_comp {d₁ d₂ d₃ : ℕ} (M : QuantumChannel d₂ d₃) (N : QuantumChannel d₁ d₂)
    (n : ℕ) (Y : Matrix (Fin (d₁ ^ n)) (Fin (d₁ ^ n)) ℂ) :
    channelPowerApply (channelComp M N) n Y = channelPowerApply M n (channelPowerApply N n Y) := by
  unfold channelPowerApply
  simp_rw [Matrix.mul_sum, Matrix.sum_mul]
  let e : (Fin n → Fin (M.numKraus * N.numKraus)) ≃
      (Fin n → Fin M.numKraus) × (Fin n → Fin N.numKraus) :=
    (Equiv.arrowCongr (Equiv.refl (Fin n)) finProdFinEquiv.symm).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ fun s => ?_
  have hK : kronPowerMat n (fun i => (channelComp M N).kraus (s i)) =
      kronPowerMat n (fun i => M.kraus ((e s).1 i)) * kronPowerMat n (fun i => N.kraus ((e s).2 i)) := by
    rw [kronPowerMat_mul]; rfl
  rw [hK, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Coherent information `coherentInfoN` depends only on the channel's `applyMat`. -/
theorem coherentInfoN_eq_of_applyMat_eq {d₁ d₂ : ℕ} {N₁ N₂ : QuantumChannel d₁ d₂}
    (h : ∀ Y, N₁.applyMat Y = N₂.applyMat Y) (n : ℕ) (ρ : DensityMatrix (d₁ ^ n)) :
    coherentInfoN N₁ n ρ = coherentInfoN N₂ n ρ := by
  obtain ⟨X, hX⟩ := exists_mul_conjTranspose ρ.posSemidef
  rw [coherentInfoN_eq_famInfo N₁ n ρ X hX, coherentInfoN_eq_famInfo N₂ n ρ X hX]
  unfold famInfo
  have hj : jointState (krausN N₁ n) X = jointState (krausN N₂ n) X := by
    have h1 := QubitUnboundedHorizon.jointState_comp (krausN N₁ n) X finFunctionFinEquiv.symm
    have h2 := QubitUnboundedHorizon.jointState_comp (krausN N₂ n) X finFunctionFinEquiv.symm
    rw [← h1, ← h2]
    change jointState (channelPower N₁ n).kraus X = jointState (channelPower N₂ n).kraus X
    rw [jointState_eq_idTensorChannel, jointState_eq_idTensorChannel]
    exact idTensorChannel_applyMat_eq_of_applyMat_eq _ (fun Y => by
      rw [channelPower_applyMat, channelPower_applyMat, channelPowerApply_eq_of_applyMat_eq h]) _
  rw [hj]

/-! ### 2. Relative Entropy `D(ω_{RB} ‖ (I_R/d_R) ⊗ ω_B)` and Output Data Processing -/

/-- `KernelSub ω (I_R/d_R ⊗ ω_B)` always holds for any bipartite density matrix `ω`. -/
private lemma kernelSub_maxMixed_kron_marginal {dR dB : ℕ} (hdR : 0 < dR)
    (ω : DensityMatrix (dR * dB)) :
    let ωB : DensityMatrix dB :=
      ⟨partialTraceA ω.mat, partialTraceA_posSemidef ω.posSemidef,
        by rw [partialTraceA_trace, ω.trace_one]⟩
    QuantumSdpiProductBoundaries.KernelSub ω.mat (kronDensity (maxMixedState dR hdR) ωB).mat := by
  intro ωB v hv
  have hv_block : ∀ r : Fin dR, ωB.mat.mulVec (fun b => v (finProdFinEquiv (r, b))) = 0 := by
    intro r
    ext b
    have h0 := congrFun hv (finProdFinEquiv (r, b))
    simp only [Matrix.mulVec, dotProduct, kronDensity, maxMixedState, Pi.zero_apply] at h0 ⊢
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type] at h0
    simp only [Known.Certificates.QuantumCapacitySingleLetter.kronMat_eq_reindex,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h0
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte] at h0
    have hdR_ne : (((1 / (dR : ℝ) : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast (one_div_pos.mpr (Nat.cast_pos.mpr hdR)).ne'
    have hfac : (((1 / (dR : ℝ) : ℝ) : ℂ)) *
        ∑ b' : Fin dB, ωB.mat b b' * v (finProdFinEquiv (r, b')) = 0 := by
      rw [Finset.mul_sum]; simpa [mul_assoc] using h0
    exact (mul_eq_zero.mp hfac).resolve_left hdR_ne
  -- Show `star v ⬝ᵥ ω.mat.mulVec v = 0`, hence `ω.mat.mulVec v = 0` by PSD!
  -- Actually decompose `v = ∑_r e_r ⊗ v_r` and show `ω *ᵥ (e_r ⊗ v_r) = 0` for each `r`!
  have hpiece : ∀ r : Fin dR,
      let w : Fin (dR * dB) → ℂ := fun idx =>
        if (finProdFinEquiv.symm idx).1 = r then v idx else 0
      ω.mat.mulVec w = 0 := by
    intro r w
    have hq0 : star w ⬝ᵥ ω.mat.mulVec w = 0 := by
      have hge0 : (0 : ℂ) ≤ star w ⬝ᵥ ω.mat.mulVec w :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp ω.posSemidef).2 w
      -- Compare with `∑ r', star w_{r'} ⬝ᵥ ω *ᵥ w_{r'} = star v_r ⬝ᵥ ωB *ᵥ v_r = 0`!
      let w' : Fin dR → Fin (dR * dB) → ℂ := fun r' idx =>
        if (finProdFinEquiv.symm idx).1 = r' then v (finProdFinEquiv (r, (finProdFinEquiv.symm idx).2)) else 0
      have hsum_eq : ∑ r' : Fin dR, star (w' r') ⬝ᵥ ω.mat.mulVec (w' r') =
          star (fun b => v (finProdFinEquiv (r, b))) ⬝ᵥ
            ωB.mat.mulVec (fun b => v (finProdFinEquiv (r, b))) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, ωB, partialTraceA, Matrix.of_apply]
        have hterm : ∀ r' : Fin dR,
            ∑ i : Fin (dR * dB), star (w' r' i) * ∑ j : Fin (dR * dB), ω.mat i j * w' r' j =
            ∑ b₁ : Fin dB, ∑ b₂ : Fin dB,
              star (v (finProdFinEquiv (r, b₁))) *
                ω.mat (finProdFinEquiv (r', b₁)) (finProdFinEquiv (r', b₂)) *
                v (finProdFinEquiv (r, b₂)) := by
          intro r'
          rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
          have h1 : ∀ a₁ : Fin dR, ∀ b₁ : Fin dB,
              star (w' r' (finProdFinEquiv (a₁, b₁))) *
                ∑ j : Fin (dR * dB), ω.mat (finProdFinEquiv (a₁, b₁)) j * w' r' j =
              if a₁ = r' then
                ∑ b₂ : Fin dB,
                  star (v (finProdFinEquiv (r, b₁))) *
                    ω.mat (finProdFinEquiv (r', b₁)) (finProdFinEquiv (r', b₂)) *
                    v (finProdFinEquiv (r, b₂))
              else 0 := by
            intro a₁ b₁
            by_cases ha : a₁ = r'
            · subst ha
              dsimp only [w']
              rw [Equiv.symm_apply_apply]
              simp only [↓reduceIte]
              rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
              have hinner2 : ∀ a₂ : Fin dR,
                  star (v (finProdFinEquiv (r, b₁))) *
                    ∑ b₂ : Fin dB, ω.mat (finProdFinEquiv (a₁, b₁)) (finProdFinEquiv (a₂, b₂)) *
                      (if (finProdFinEquiv.symm (finProdFinEquiv (a₂, b₂))).1 = a₁ then
                        v (finProdFinEquiv (r, (finProdFinEquiv.symm (finProdFinEquiv (a₂, b₂))).2)) else 0) =
                  if a₂ = a₁ then
                    ∑ b₂ : Fin dB, star (v (finProdFinEquiv (r, b₁))) *
                      ω.mat (finProdFinEquiv (a₁, b₁)) (finProdFinEquiv (a₁, b₂)) *
                      v (finProdFinEquiv (r, b₂))
                  else 0 := fun a₂ => by
                by_cases ha2 : a₂ = a₁
                · subst ha2
                  simp only [Equiv.symm_apply_apply, ↓reduceIte, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun b₂ _ => by ring
                · simp only [Equiv.symm_apply_apply, ha2, ↓reduceIte, mul_zero,
                    Finset.sum_const_zero]
              simp_rw [hinner2]
              simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            · dsimp only [w']
              rw [Equiv.symm_apply_apply]
              simp only [ha, ↓reduceIte, star_zero, zero_mul]
          simp_rw [h1]
          rw [Finset.sum_comm]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        simp_rw [hterm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r' _ => ?_
        have hidx : ∀ b : Fin dB,
            (⟨r'.1 * dB + b.1, by
              calc r'.1 * dB + b.1 < r'.1 * dB + dB := Nat.add_lt_add_left b.2 _
                _ = (r'.1 + 1) * dB := by ring
                _ ≤ dR * dB := Nat.mul_le_mul_right dB r'.2⟩ : Fin (dR * dB)) =
            finProdFinEquiv (r', b) := fun b => by
          ext; simp [finProdFinEquiv_apply_val]; ring
        rw [hidx b₁, hidx b₂]; ring
      rw [hv_block r, dotProduct_zero] at hsum_eq
      have hle_sum : star (w' r) ⬝ᵥ ω.mat.mulVec (w' r) ≤
          ∑ r' : Fin dR, star (w' r') ⬝ᵥ ω.mat.mulVec (w' r') := by
        have hnn : ∀ r' : Fin dR, (0 : ℂ) ≤ star (w' r') ⬝ᵥ ω.mat.mulVec (w' r') :=
          fun r' => (Matrix.posSemidef_iff_dotProduct_mulVec.mp ω.posSemidef).2 (w' r')
        exact Finset.single_le_sum (fun r' _ => hnn r') (Finset.mem_univ r)
      have hwr : w' r = w := by
        funext idx; dsimp only [w', w]
        by_cases h : (finProdFinEquiv.symm idx).1 = r
        · rw [if_pos h, if_pos h]
          congr 1; apply finProdFinEquiv.symm.injective
          rw [Equiv.symm_apply_apply]; exact Prod.ext h.symm rfl
        · rw [if_neg h, if_neg h]
      rw [hwr, hsum_eq] at hle_sum
      exact le_antisymm hle_sum hge0
    -- From `star w ⬝ᵥ ω.mat.mulVec w = 0` and `ω.posSemidef`, deduce `ω.mat.mulVec w = 0`!
    obtain ⟨S, hS⟩ := exists_mul_conjTranspose ω.posSemidef
    have hSw : Sᴴ.mulVec w = 0 := by
      have h0 : ∑ i, star (Sᴴ.mulVec w i) * (Sᴴ.mulVec w i) = 0 := by
        calc ∑ i, star (Sᴴ.mulVec w i) * (Sᴴ.mulVec w i)
            = star w ⬝ᵥ (S * Sᴴ).mulVec w := by
              simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
                Pi.star_apply, star_sum, star_mul', star_star]
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = 0 := by rw [← hS]; exact hq0
      have hre : ∑ i, ‖Sᴴ.mulVec w i‖ ^ 2 = 0 := by
        have := congrArg Complex.re h0
        simp only [Complex.re_sum, Complex.zero_re] at this
        convert this using 1
        refine Finset.sum_congr rfl fun i _ => ?_
        set z := Sᴴ.mulVec w i
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      ext i
      have hi : ‖Sᴴ.mulVec w i‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hre i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    rw [hS, ← Matrix.mulVec_mulVec, hSw, Matrix.mulVec_zero]
  have hv_sum : v = ∑ r : Fin dR, fun idx : Fin (dR * dB) =>
      if (finProdFinEquiv.symm idx).1 = r then v idx else 0 := by
    funext idx; simp
  rw [hv_sum, Matrix.mulVec_sum]
  exact Finset.sum_eq_zero fun r _ => hpiece r

/-- Exact identity and nonnegativity:
`D(ω_{RB} ‖ (I_R/d_R) ⊗ ω_B) = ENNReal.ofReal (ln d_R + ln 2 · (S(ω_B) - S(ω_{RB})))`
and `0 ≤ ln d_R + ln 2 · (S(ω_B) - S(ω_{RB}))`. -/
theorem umegakiD_maxMixed_kron_marginal {dR dB : ℕ} (hdR : 0 < dR)
    (ω : DensityMatrix (dR * dB)) :
    let ωB : DensityMatrix dB :=
      ⟨partialTraceA ω.mat, partialTraceA_posSemidef ω.posSemidef,
        by rw [partialTraceA_trace, ω.trace_one]⟩
    umegakiD ω (kronDensity (maxMixedState dR hdR) ωB) =
      ENNReal.ofReal (Real.log (dR : ℝ) + Real.log 2 * (matEntropy ωB.mat - matEntropy ω.mat)) ∧
    0 ≤ Real.log (dR : ℝ) + Real.log 2 * (matEntropy ωB.mat - matEntropy ω.mat) := by
  intro ωB
  have hker := kernelSub_maxMixed_kron_marginal hdR ω
  let hωH := ω.posSemidef.isHermitian
  let hBH := ωB.posSemidef.isHermitian
  let U := hermEigUnitary hωH
  let V := hermEigUnitary hBH
  let lam := hωH.eigenvalues
  let mu := hBH.eigenvalues
  let W : Matrix (Fin (dR * dB)) (Fin (dR * dB)) ℂ := kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) V
  let b : Fin (dR * dB) → ℝ := fun idx => (1 / (dR : ℝ)) * mu (finProdFinEquiv.symm idx).2
  have hW_l : Wᴴ * W = 1 := by
    dsimp only [W]
    rw [kronMat_conjTranspose, kronMat_mul, Matrix.conjTranspose_one, Matrix.one_mul,
      hermEigUnitary_mul_self hBH, kronMat_one]
  have hW_r : W * Wᴴ = 1 := by
    dsimp only [W]
    rw [kronMat_conjTranspose, kronMat_mul, Matrix.conjTranspose_one, Matrix.one_mul,
      hermEigUnitary_self_mul hBH, kronMat_one]
  have hσ_spec : (kronDensity (maxMixedState dR hdR) ωB).mat =
      W * Matrix.diagonal (fun idx => (b idx : ℂ)) * Wᴴ := by
    have hdiag : Matrix.diagonal (fun idx : Fin (dR * dB) => (b idx : ℂ)) =
        kronMat (((1 / (dR : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin dR) (Fin dR) ℂ))
          (Matrix.diagonal (fun j : Fin dB => (mu j : ℂ))) := by
      ext i j
      obtain ⟨⟨r₁, j₁⟩, rfl⟩ := finProdFinEquiv.surjective i
      obtain ⟨⟨r₂, j₂⟩, rfl⟩ := finProdFinEquiv.surjective j
      simp only [Known.Certificates.QuantumCapacitySingleLetter.kronMat_eq_reindex,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
        Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, b]
      by_cases hr : r₁ = r₂ <;> by_cases hj : j₁ = j₂
      · subst hr; subst hj; simp
      · subst hr
        have hne : finProdFinEquiv (r₁, j₁) ≠ finProdFinEquiv (r₁, j₂) := fun h =>
          hj (congrArg Prod.snd (finProdFinEquiv.injective h))
        simp [hj, hne]
      · subst hj
        have hne : finProdFinEquiv (r₁, j₁) ≠ finProdFinEquiv (r₂, j₁) := fun h =>
          hr (congrArg Prod.fst (finProdFinEquiv.injective h))
        simp [hr, hne]
      · have hne : finProdFinEquiv (r₁, j₁) ≠ finProdFinEquiv (r₂, j₂) := fun h =>
          hr (congrArg Prod.fst (finProdFinEquiv.injective h))
        simp [hr, hj, hne]
    dsimp only [W, kronDensity, maxMixedState]
    rw [hdiag, kronMat_conjTranspose, Matrix.conjTranspose_one, kronMat_mul, kronMat_mul,
      Matrix.one_mul, Matrix.mul_one, ← hermEig_spectral hBH]
  have hU_l := hermEigUnitary_mul_self hωH
  have hU_r := hermEigUnitary_self_mul hωH
  have hlam0 : ∀ i, 0 ≤ lam i := fun i => ω.posSemidef.eigenvalues_nonneg i
  have hb0 : ∀ idx, 0 ≤ b idx := fun idx =>
    mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg dR)) (ωB.posSemidef.eigenvalues_nonneg _)
  have hsupp : SpectralSuppSub U W lam b :=
    (QuantumSdpiProductBoundaries.spectralSuppSub_iff_kernelSub hlam0 hb0 hU_l hU_r hW_l hW_r
      (hermEig_spectral hωH) hσ_spec).mpr hker
  have hsum_eq : umegakiDoubleSum U W lam b =
      Real.log (dR : ℝ) + Real.log 2 * (matEntropy ωB.mat - matEntropy ω.mat) := by
    unfold umegakiDoubleSum
    have hdR_pos : (0 : ℝ) < dR := Nat.cast_pos.mpr hdR
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsum_lam : ∑ i, lam i = 1 := by
      have htr := hωH.trace_eq_sum_eigenvalues
      rw [ω.trace_one] at htr
      have htr' : ((∑ i, lam i : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
        simpa [lam, Complex.ofReal_sum] using htr.symm
      exact Complex.ofReal_injective htr'
    have hsplit : ∀ i : Fin (dR * dB), ∀ idx : Fin (dR * dB),
        ‖(Uᴴ * W) i idx‖ ^ 2 * (lam i * (Real.log (lam i) - Real.log (b idx))) =
        ‖(Uᴴ * W) i idx‖ ^ 2 * (lam i * Real.log (lam i)) +
        ‖(Uᴴ * W) i idx‖ ^ 2 * (lam i * Real.log (dR : ℝ)) -
        ‖(Uᴴ * W) i idx‖ ^ 2 * (lam i * Real.log (mu (finProdFinEquiv.symm idx).2)) := by
      intro i idx
      by_cases hl : lam i = 0
      · simp [hl]
      · have hl_pos : 0 < lam i := lt_of_le_of_ne (hlam0 i) (Ne.symm hl)
        by_cases hov : (Uᴴ * W) i idx = 0
        · simp [hov]
        · have hov_pos : 0 < ‖(Uᴴ * W) i idx‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hov)
          have hb_pos : 0 < b idx := hsupp i idx hl_pos hov_pos
          have hmu_pos : 0 < mu (finProdFinEquiv.symm idx).2 := by
            dsimp only [b] at hb_pos
            exact pos_of_mul_pos_right hb_pos (one_div_nonneg.mpr hdR_pos.le)
          have hlogb : Real.log (b idx) = -Real.log (dR : ℝ) + Real.log (mu (finProdFinEquiv.symm idx).2) := by
            dsimp only [b]
            rw [Real.log_mul (one_div_ne_zero hdR_pos.ne') hmu_pos.ne', one_div, Real.log_inv]
          rw [hlogb]; ring
    have hsum_split :
        (∑ i : Fin (dR * dB), ∑ idx : Fin (dR * dB),
          ‖(Uᴴ * W) i idx‖ ^ 2 * (lam i * (Real.log (lam i) - Real.log (b idx)))) =
        (∑ i : Fin (dR * dB), ∑ idx : Fin (dR * dB),
          ‖(Uᴴ * W) i idx‖ ^ 2 * (lam i * Real.log (lam i))) +
        (∑ i : Fin (dR * dB), ∑ idx : Fin (dR * dB),
          ‖(Uᴴ * W) i idx‖ ^ 2 * (lam i * Real.log (dR : ℝ))) -
        (∑ i : Fin (dR * dB), ∑ idx : Fin (dR * dB),
          ‖(Uᴴ * W) i idx‖ ^ 2 * (lam i * Real.log (mu (finProdFinEquiv.symm idx).2))) := by
      have h1 : ∀ i : Fin (dR * dB),
          (∑ idx : Fin (dR * dB), ‖(Uᴴ * W) i idx‖ ^ 2 * (lam i * (Real.log (lam i) - Real.log (b idx)))) =
          (∑ idx : Fin (dR * dB), ‖(Uᴴ * W) i idx‖ ^ 2 * (lam i * Real.log (lam i))) +
          (∑ idx : Fin (dR * dB), ‖(Uᴴ * W) i idx‖ ^ 2 * (lam i * Real.log (dR : ℝ))) -
          (∑ idx : Fin (dR * dB), ‖(Uᴴ * W) i idx‖ ^ 2 * (lam i * Real.log (mu (finProdFinEquiv.symm idx).2))) := by
        intro i
        calc _ = ∑ idx : Fin (dR * dB),
              (‖(Uᴴ * W) i idx‖ ^ 2 * (lam i * Real.log (lam i)) +
               ‖(Uᴴ * W) i idx‖ ^ 2 * (lam i * Real.log (dR : ℝ)) -
               ‖(Uᴴ * W) i idx‖ ^ 2 * (lam i * Real.log (mu (finProdFinEquiv.symm idx).2))) :=
              Finset.sum_congr rfl fun idx _ => hsplit i idx
          _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      calc _ = ∑ i : Fin (dR * dB),
            ((∑ idx : Fin (dR * dB), ‖(Uᴴ * W) i idx‖ ^ 2 * (lam i * Real.log (lam i))) +
             (∑ idx : Fin (dR * dB), ‖(Uᴴ * W) i idx‖ ^ 2 * (lam i * Real.log (dR : ℝ))) -
             (∑ idx : Fin (dR * dB), ‖(Uᴴ * W) i idx‖ ^ 2 * (lam i * Real.log (mu (finProdFinEquiv.symm idx).2)))) :=
            Finset.sum_congr rfl fun i _ => h1 i
        _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hdrop_ite :
        (∑ i : Fin (dR * dB), ∑ j : Fin (dR * dB),
          ‖(Uᴴ * W) i j‖ ^ 2 *
            if 0 < lam i then lam i * (Real.log (lam i) - Real.log (b j)) else 0) =
        ∑ i : Fin (dR * dB), ∑ j : Fin (dR * dB),
          ‖(Uᴴ * W) i j‖ ^ 2 * (lam i * (Real.log (lam i) - Real.log (b j))) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : 0 < lam i
      · simp [hi]
      · have hi0 : lam i = 0 := le_antisymm (not_lt.mp hi) (hlam0 i)
        simp [hi, hi0]
    rw [hdrop_ite, hsum_split]
    have hrow : ∀ i : Fin (dR * dB), ∑ idx : Fin (dR * dB), ‖(Uᴴ * W) i idx‖ ^ 2 = 1 :=
      QuantumSdpiProductBoundaries.unitary_overlap_row_sum hU_l hW_r
    have hterm1 : ∑ i : Fin (dR * dB), ∑ idx : Fin (dR * dB),
        ‖(Uᴴ * W) i idx‖ ^ 2 * (lam i * Real.log (lam i)) = -(Real.log 2 * matEntropy ω.mat) := by
      have h1 : ∀ i, ∑ idx : Fin (dR * dB), ‖(Uᴴ * W) i idx‖ ^ 2 * (lam i * Real.log (lam i)) =
          lam i * Real.log (lam i) := fun i => by
        rw [← Finset.sum_mul, hrow i, one_mul]
      simp_rw [h1]
      unfold matEntropy
      rw [dif_pos hωH, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      change lam i * Real.log (lam i) = -(Real.log 2 * negPLogP (lam i))
      unfold negPLogP log2
      by_cases hi : lam i ≤ 0
      · have hi0 : lam i = 0 := le_antisymm hi (hlam0 i)
        simp [hi0]
      · rw [if_neg hi]; field_simp [hlog2_pos.ne']
    have hterm2 : ∑ i : Fin (dR * dB), ∑ idx : Fin (dR * dB),
        ‖(Uᴴ * W) i idx‖ ^ 2 * (lam i * Real.log (dR : ℝ)) = Real.log (dR : ℝ) := by
      have h1 : ∀ i, ∑ idx : Fin (dR * dB), ‖(Uᴴ * W) i idx‖ ^ 2 * (lam i * Real.log (dR : ℝ)) =
          lam i * Real.log (dR : ℝ) := fun i => by
        rw [← Finset.sum_mul, hrow i, one_mul]
      simp_rw [h1, ← Finset.sum_mul, hsum_lam, one_mul]
    have hterm3 : ∑ i : Fin (dR * dB), ∑ idx : Fin (dR * dB),
        ‖(Uᴴ * W) i idx‖ ^ 2 * (lam i * Real.log (mu (finProdFinEquiv.symm idx).2)) =
        -(Real.log 2 * matEntropy ωB.mat) := by
      rw [Finset.sum_comm, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Equiv.symm_apply_apply]
      have hmarg : ∀ j : Fin dB,
          ∑ r : Fin dR, ∑ i : Fin (dR * dB), ‖(Uᴴ * W) i (finProdFinEquiv (r, j))‖ ^ 2 * lam i = mu j := by
        intro j
        have hdiag_j : (Vᴴ * ωB.mat * V) j j = (mu j : ℂ) := by
          have hspec := hermEig_spectral hBH
          have h1 : Vᴴ * ωB.mat * V = Matrix.diagonal (fun k => (mu k : ℂ)) := by
            conv_lhs => rw [hspec]
            simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hermEigUnitary_mul_self hBH,
              Matrix.one_mul, Matrix.mul_one]
            rw [← Matrix.mul_assoc, hermEigUnitary_mul_self hBH, Matrix.one_mul, Matrix.mul_one]
          rw [h1]; simp
        have hLHS : ((Vᴴ * ωB.mat * V) j j) =
            ∑ r : Fin dR, (Wᴴ * ω.mat * W) (finProdFinEquiv (r, j)) (finProdFinEquiv (r, j)) := by
          have hWωW : ∀ r : Fin dR,
              (Wᴴ * ω.mat * W) (finProdFinEquiv (r, j)) (finProdFinEquiv (r, j)) =
              (Vᴴ * matBlock ω.mat r r * V) j j := by
            intro r
            dsimp only [W]
            rw [kronMat_conjTranspose, Matrix.conjTranspose_one]
            simp only [Matrix.mul_apply]
            rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
            have h1 : ∀ a : Fin dR, ∀ b : Fin dB,
                (∑ z : Fin (dR * dB),
                  kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) Vᴴ (finProdFinEquiv (r, j)) z *
                    ω.mat z (finProdFinEquiv (a, b))) *
                kronMat (1 : Matrix (Fin dR) (Fin dR) ℂ) V (finProdFinEquiv (a, b)) (finProdFinEquiv (r, j)) =
                if a = r then
                  (∑ b₁ : Fin dB, Vᴴ j b₁ * matBlock ω.mat r r b₁ b) * V b j
                else 0 := by
              intro a b
              by_cases ha : a = r
              · subst ha
                simp only [↓reduceIte, Known.Certificates.QuantumCapacitySingleLetter.kronMat_eq_reindex,
                  Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
                  Matrix.one_apply, one_mul]
                congr 1
                rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
                simp only [Known.Certificates.QuantumCapacitySingleLetter.kronMat_eq_reindex,
                  Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
                  Matrix.one_apply, ite_mul, one_mul, zero_mul, matBlock, Matrix.of_apply]
                rw [Finset.sum_comm]
                simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
              · simp [ha, Known.Certificates.QuantumCapacitySingleLetter.kronMat_eq_reindex,
                  Matrix.kroneckerMap_apply, Matrix.one_apply]
            simp_rw [h1]
            rw [Finset.sum_comm]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          simp_rw [hWωW]
          have hωB_eq : ωB.mat = ∑ r : Fin dR, matBlock ω.mat r r := by
            ext b₁ b₂
            simp only [ωB, partialTraceA, Matrix.of_apply, Matrix.sum_apply, matBlock]
            refine Finset.sum_congr rfl fun r _ => ?_
            congr 1 <;> (ext; simp [finProdFinEquiv_apply_val]; ring)
          rw [hωB_eq, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
        have hspec_diag : ∀ idx : Fin (dR * dB),
            (Wᴴ * ω.mat * W) idx idx =
              ((∑ i : Fin (dR * dB), ‖(Uᴴ * W) i idx‖ ^ 2 * lam i : ℝ) : ℂ) := by
          intro idx
          conv_lhs => rw [hermEig_spectral hωH]
          have hmul : Wᴴ * (U * Matrix.diagonal (fun i => (lam i : ℂ)) * Uᴴ) * W =
              (Uᴴ * W)ᴴ * Matrix.diagonal (fun i => (lam i : ℂ)) * (Uᴴ * W) := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
            simp only [Matrix.mul_assoc]
          rw [hmul]
          simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
            mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          push_cast
          refine Finset.sum_congr rfl fun i _ => ?_
          set z := ∑ j, star (U j i) * W j idx
          have hz : star z * z = (‖z‖ : ℂ) ^ 2 := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
              Complex.ofReal_pow]
          calc star z * (lam i : ℂ) * z = (star z * z) * (lam i : ℂ) := by ring
            _ = (‖z‖ : ℂ) ^ 2 * (lam i : ℂ) := by rw [hz]
        simp_rw [hspec_diag] at hLHS
        rw [hdiag_j, ← Complex.ofReal_sum] at hLHS
        exact_mod_cast hLHS.symm
      have hsum_j : ∀ j : Fin dB,
          ∑ r : Fin dR, ∑ i : Fin (dR * dB),
            ‖(Uᴴ * W) i (finProdFinEquiv (r, j))‖ ^ 2 * (lam i * Real.log (mu j)) =
          mu j * Real.log (mu j) := fun j => by
        have h1 : ∀ r : Fin dR, ∀ i : Fin (dR * dB),
            ‖(Uᴴ * W) i (finProdFinEquiv (r, j))‖ ^ 2 * (lam i * Real.log (mu j)) =
            (‖(Uᴴ * W) i (finProdFinEquiv (r, j))‖ ^ 2 * lam i) * Real.log (mu j) := fun r i => by ring
        simp_rw [h1, ← Finset.sum_mul, hmarg j]
      simp_rw [hsum_j]
      unfold matEntropy
      rw [dif_pos hBH, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      change mu j * Real.log (mu j) = -(Real.log 2 * negPLogP (mu j))
      unfold negPLogP log2
      by_cases hj : mu j ≤ 0
      · have hj0 : mu j = 0 := le_antisymm hj (ωB.posSemidef.eigenvalues_nonneg j)
        simp [hj0]
      · rw [if_neg hj]; field_simp [hlog2_pos.ne']
    rw [hterm1, hterm2, hterm3]; ring
  have hnn : 0 ≤ umegakiDoubleSum U W lam b :=
    umegakiDoubleSum_nonneg ω (kronDensity (maxMixedState dR hdR) ωB) hlam0 hb0
      hU_l hU_r hW_l hW_r (hermEig_spectral hωH) hσ_spec hsupp
  refine ⟨?_, hsum_eq ▸ hnn⟩
  rw [umegakiD_eq_of_spectral ω (kronDensity (maxMixedState dR hdR) ωB)
    hlam0 hb0 hU_l hU_r hW_l hW_r (hermEig_spectral hωH) hσ_spec, if_pos hsupp, hsum_eq]

/-- **Output data processing for conditional entropy (`id_R ⊗ Φ`):**
for any channel `Φ : dB₁ → dB₂` and bipartite density matrix `ω_{RB}` with `0 < dR`,
`S(Φ(ω_B)) - S((id_R ⊗ Φ)(ω_{RB})) ≤ S(ω_B) - S(ω_{RB})`. -/
theorem conditional_entropy_dpi {dR dB₁ dB₂ : ℕ} (hdR : 0 < dR)
    (Φ : QuantumChannel dB₁ dB₂) (ω : DensityMatrix (dR * dB₁)) :
    let ω' := (idTensorChannel dR Φ).applyMat ω.mat
    matEntropy (partialTraceA ω') - matEntropy ω' ≤
      matEntropy (partialTraceA ω.mat) - matEntropy ω.mat := by
  intro ω'
  let ωB : DensityMatrix dB₁ :=
    ⟨partialTraceA ω.mat, partialTraceA_posSemidef ω.posSemidef,
      by rw [partialTraceA_trace, ω.trace_one]⟩
  let ω'_d : DensityMatrix (dR * dB₂) := applyDensity (idTensorChannel dR Φ) ω
  let σ : DensityMatrix (dR * dB₁) := kronDensity (maxMixedState dR hdR) ωB
  let ω'B : DensityMatrix dB₂ :=
    ⟨partialTraceA ω'_d.mat, partialTraceA_posSemidef ω'_d.posSemidef,
      by rw [partialTraceA_trace, ω'_d.trace_one]⟩
  have hΦσ : (applyDensity (idTensorChannel dR Φ) σ).mat =
      (kronDensity (maxMixedState dR hdR) ω'B).mat := by
    have hmarg : Φ.applyMat ωB.mat = ω'B.mat := by
      ext b₁ b₂
      simp only [ω'B, ω'_d, applyDensity, partialTraceA, Matrix.of_apply]
      have hωB : ωB.mat = ∑ r : Fin dR, matBlock ω.mat r r := by
        ext a₁ a₂
        simp only [ωB, partialTraceA, Matrix.of_apply, Matrix.sum_apply, matBlock]
        refine Finset.sum_congr rfl fun r _ => ?_
        congr 1 <;> (ext; simp [finProdFinEquiv_apply_val]; ring)
      rw [hωB]
      have hlin : Φ.applyMat (∑ r : Fin dR, matBlock ω.mat r r) =
          ∑ r : Fin dR, Φ.applyMat (matBlock ω.mat r r) := by
        unfold QuantumChannel.applyMat
        simp_rw [Matrix.mul_sum, Matrix.sum_mul]
        exact Finset.sum_comm
      rw [hlin, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← idTensorChannel_applyMat_block dR Φ ω.mat r r b₁ b₂]
      congr 1 <;> (ext; simp [finProdFinEquiv_apply_val]; ring)
    ext i j
    obtain ⟨⟨r₁, b₁⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨r₂, b₂⟩, rfl⟩ := finProdFinEquiv.surjective j
    simp only [applyDensity]
    rw [idTensorChannel_applyMat_block]
    have hblk : matBlock σ.mat r₁ r₂ =
        if r₁ = r₂ then (((1 / (dR : ℝ) : ℝ) : ℂ)) • ωB.mat else 0 := by
      ext a₁ a₂
      simp only [matBlock, Matrix.of_apply, σ, kronDensity, maxMixedState,
        Known.Certificates.QuantumCapacitySingleLetter.kronMat_eq_reindex,
        Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases h : r₁ = r₂ <;> simp [h]
    rw [hblk]
    simp only [kronDensity, maxMixedState,
      Known.Certificates.QuantumCapacitySingleLetter.kronMat_eq_reindex,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : r₁ = r₂
    · subst h
      simp only [↓reduceIte, mul_one]
      have hsmul : Φ.applyMat ((((1 / (dR : ℝ) : ℝ) : ℂ)) • ωB.mat) =
          (((1 / (dR : ℝ) : ℝ) : ℂ)) • Φ.applyMat ωB.mat := by
        unfold QuantumChannel.applyMat
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ => by simp [Matrix.mul_smul, Matrix.smul_mul]
      rw [hsmul, hmarg]; simp
    · simp only [h, ↓reduceIte, mul_zero, zero_mul]
      unfold QuantumChannel.applyMat
      simp
  have hdpi := umegakiD_dpi (idTensorChannel dR Φ) ω σ
  have hσ_eq : applyDensity (idTensorChannel dR Φ) σ = kronDensity (maxMixedState dR hdR) ω'B := by
    have hext : ∀ {a b : DensityMatrix (dR * dB₂)}, a.mat = b.mat → a = b := fun {a} {b} h => by
      cases a; cases b; cases h; rfl
    exact hext hΦσ
  obtain ⟨hD1, hnn1⟩ := umegakiD_maxMixed_kron_marginal hdR ω
  obtain ⟨hD2, _⟩ := umegakiD_maxMixed_kron_marginal hdR ω'_d
  rw [hσ_eq, hD1, hD2] at hdpi
  have hle := (ENNReal.ofReal_le_ofReal_iff hnn1).mp hdpi
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  change matEntropy ω'B.mat - matEntropy ω'_d.mat ≤ matEntropy ωB.mat - matEntropy ω.mat
  nlinarith

/-- **Output data processing for `n`-use coherent information:**
`coherentInfoN (channelComp Φ N) n ρ ≤ coherentInfoN N n ρ`. -/
theorem coherentInfoN_comp_le {d₁ d₂ d₃ : ℕ} (Φ : QuantumChannel d₂ d₃) (N : QuantumChannel d₁ d₂)
    (n : ℕ) (ρ : DensityMatrix (d₁ ^ n)) :
    coherentInfoN (channelComp Φ N) n ρ ≤ coherentInfoN N n ρ := by
  have hd : 0 < d₁ ^ n := by
    by_contra h
    have h0 : d₁ ^ n = 0 := Nat.eq_zero_of_not_pos h
    haveI : IsEmpty (Fin (d₁ ^ n)) := by rw [h0]; infer_instance
    have htr := ρ.trace_one
    simp [Matrix.trace] at htr
  obtain ⟨X, hX⟩ := exists_mul_conjTranspose ρ.posSemidef
  rw [coherentInfoN_eq_famInfo (channelComp Φ N) n ρ X hX,
      coherentInfoN_eq_famInfo N n ρ X hX]
  unfold famInfo
  let ω : DensityMatrix (d₁ ^ n * d₂ ^ n) :=
    ⟨jointState (krausN N n) X, jointState_posSemidef _ _,
      by rw [jointState_trace _ _ (krausN_complete N n), ← hX, ρ.trace_one]⟩
  have hω_eq : jointState (krausN (channelComp Φ N) n) X =
      (idTensorChannel (d₁ ^ n) (channelPower Φ n)).applyMat ω.mat := by
    have h1 := QubitUnboundedHorizon.jointState_comp (krausN (channelComp Φ N) n) X
      finFunctionFinEquiv.symm
    have h2 := QubitUnboundedHorizon.jointState_comp (krausN N n) X finFunctionFinEquiv.symm
    rw [← h1]
    change jointState (channelPower (channelComp Φ N) n).kraus X = _
    rw [jointState_eq_idTensorChannel]
    have hpow : ∀ Y, (channelPower (channelComp Φ N) n).applyMat Y =
        (channelComp (channelPower Φ n) (channelPower N n)).applyMat Y := fun Y => by
      rw [channelPower_applyMat, channelComp_applyMat, channelPower_applyMat,
        channelPower_applyMat, channelPowerApply_comp]
    rw [idTensorChannel_applyMat_eq_of_applyMat_eq _ hpow, idTensorChannel_comp]
    congr 1
    rw [← jointState_eq_idTensorChannel]
    exact h2
  rw [hω_eq]
  exact conditional_entropy_dpi hd (channelPower Φ n) ω

/-- Output data processing for `coherentInfoRegN`. -/
theorem coherentInfoRegN_comp_le {d₁ d₂ d₃ : ℕ} (Φ : QuantumChannel d₂ d₃) (N : QuantumChannel d₁ d₂)
    {n : ℕ} (hn : 0 < n) (hd₁ : 0 < d₁) :
    coherentInfoRegN (channelComp Φ N) n ≤ coherentInfoRegN N n := by
  unfold coherentInfoRegN
  refine csSup_le ⟨_, maxMixedState (d₁ ^ n) (pow_pos hd₁ n), rfl⟩ ?_
  rintro r ⟨ρ, rfl⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact (div_le_div_of_nonneg_right (coherentInfoN_comp_le Φ N n ρ) hn'.le).trans
    (le_coherentInfoRegN N hn ρ)

/-- Output data processing for `quantumCapacity`. -/
theorem quantumCapacity_comp_le {d₁ d₂ d₃ : ℕ} (Φ : QuantumChannel d₂ d₃) (N : QuantumChannel d₁ d₂)
    (hd₁ : 0 < d₁) :
    quantumCapacity (channelComp Φ N) ≤ quantumCapacity N := by
  unfold quantumCapacity
  refine csSup_le ⟨_, 1, one_pos, rfl⟩ ?_
  rintro r ⟨n, hn, rfl⟩
  exact (coherentInfoRegN_comp_le Φ N hn hd₁).trans (coherentInfoRegN_le_quantumCapacity N hn)

/-! ### 3. Pure Inputs, Nonnegativity, and Antidegradability -/

/-- A pure input `|0⟩⟨0|` has coherent information `0`. -/
theorem coherentInfoN_pure0_eq_zero {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (N : QuantumChannel d₁ d₂) (n : ℕ) :
    let e0 : Fin (d₁ ^ n) → ℂ := fun i => if i = ⟨0, pow_pos hd₁ n⟩ then 1 else 0
    let he0 : ∑ i, ‖e0 i‖ ^ 2 = 1 := by
      have : ∀ i : Fin (d₁ ^ n), ‖e0 i‖ ^ 2 = if i = ⟨0, pow_pos hd₁ n⟩ then (1 : ℝ) else 0 := fun i => by
        by_cases h : i = ⟨0, pow_pos hd₁ n⟩ <;> simp [e0, h]
      simp [this]
    coherentInfoN N n (pureState e0 he0) = 0 := by
  intro e0 he0
  let X : Matrix (Fin (d₁ ^ n)) (Fin 1) ℂ := Matrix.of fun i _ => e0 i
  have hX : (pureState e0 he0).mat = X * Xᴴ := by
    ext i j
    simp [pureState, X, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [coherentInfoN_eq_famInfo N n (pureState e0 he0) X hX, famInfo_one_col]

theorem coherentInfoRegN_nonneg {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (N : QuantumChannel d₁ d₂)
    {n : ℕ} (hn : 0 < n) : 0 ≤ coherentInfoRegN N n := by
  let e0 : Fin (d₁ ^ n) → ℂ := fun i => if i = ⟨0, pow_pos hd₁ n⟩ then 1 else 0
  have he0 : ∑ i, ‖e0 i‖ ^ 2 = 1 := by
    have : ∀ i : Fin (d₁ ^ n), ‖e0 i‖ ^ 2 = if i = ⟨0, pow_pos hd₁ n⟩ then (1 : ℝ) else 0 := fun i => by
      by_cases h : i = ⟨0, pow_pos hd₁ n⟩ <;> simp [e0, h]
    simp [this]
  have h0 := coherentInfoN_pure0_eq_zero hd₁ N n
  have hle := le_coherentInfoRegN N hn (pureState e0 he0)
  rw [h0, zero_div] at hle
  exact hle

theorem quantumCapacity_nonneg {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (N : QuantumChannel d₁ d₂) :
    0 ≤ quantumCapacity N :=
  (coherentInfoRegN_nonneg hd₁ N one_pos).trans (coherentInfoRegN_le_quantumCapacity N one_pos)

/-- The complementary channel `N^c : d₁ → N.numKraus` packaged as a `QuantumChannel`. -/
def complementaryChannel {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) :
    QuantumChannel d₁ N.numKraus where
  numKraus := d₂
  kraus := fun β => Matrix.of fun a α => N.kraus a β α
  tracePreserving := by
    ext α₁ α₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_comm]
    have h := congrFun (congrFun N.tracePreserving α₁) α₂
    simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using h

theorem complementaryChannel_applyMat {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    (Y : Matrix (Fin d₁) (Fin d₁) ℂ) :
    (complementaryChannel N).applyMat Y = N.complementaryMat Y := by
  ext a b
  simp only [QuantumChannel.applyMat, QuantumChannel.complementaryMat, complementaryChannel,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.trace, Matrix.diag]
  rfl

/-- Big-endian equivalence `(Fin n → Fin d) ≃ Fin (d ^ n)` matching `kronPowerMat` indexing. -/
def bigEndianEquiv (d : ℕ) : (n : ℕ) → (Fin n → Fin d) ≃ Fin (d ^ n)
  | 0 =>
    { toFun := fun _ => ⟨0, by simp⟩
      invFun := fun _ i => Fin.elim0 i
      left_inv := fun f => funext fun i => Fin.elim0 i
      right_inv := fun x => by
        ext
        have hx : x.1 < 1 := by simpa using x.2
        change 0 = x.1; omega }
  | n + 1 =>
    (Fin.snocEquiv (fun _ => Fin d)).symm.trans
      ((Equiv.prodComm _ _).trans
        ((Equiv.prodCongr (bigEndianEquiv d n) (Equiv.refl (Fin d))).trans finProdFinEquiv))

theorem kronPowerMat_bigEndian {d₁ d₂ : ℕ} :
    ∀ (n : ℕ) (f : Fin n → Matrix (Fin d₂) (Fin d₁) ℂ) (β : Fin n → Fin d₂) (α : Fin n → Fin d₁),
      kronPowerMat n f (bigEndianEquiv d₂ n β) (bigEndianEquiv d₁ n α) =
        ∏ i : Fin n, f i (β i) (α i)
  | 0, f, β, α => by rfl
  | n + 1, f, β, α => by
    have hβ : bigEndianEquiv d₂ (n + 1) β =
        finProdFinEquiv (bigEndianEquiv d₂ n (fun i => β i.castSucc), β (Fin.last n)) := rfl
    have hα : bigEndianEquiv d₁ (n + 1) α =
        finProdFinEquiv (bigEndianEquiv d₁ n (fun i => α i.castSucc), α (Fin.last n)) := rfl
    rw [hβ, hα, kronPowerMat, Known.Certificates.QuantumCapacitySingleLetter.kronMat_eq_reindex,
      Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
      Matrix.kroneckerMap_apply, kronPowerMat_bigEndian n, Fin.prod_univ_castSucc]

/-- The `n`-fold complementary channel of `N` flips the sign of `coherentInfoN`. -/
theorem coherentInfoN_complementaryChannel {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂) (n : ℕ)
    (ρ : DensityMatrix (d₁ ^ n)) :
    coherentInfoN (complementaryChannel N) n ρ = -coherentInfoN N n ρ := by
  unfold coherentInfoN
  have h1 : matEntropy (channelPowerApply (complementaryChannel N) n ρ.mat) =
      matEntropy (channelPowerCompApply N n ρ.mat) := by
    let e : Fin (N.numKraus ^ n) ≃ Fin (N.numKraus ^ n) :=
      finFunctionFinEquiv.symm.trans (bigEndianEquiv N.numKraus n)
    have hsub : (channelPowerApply (complementaryChannel N) n ρ.mat).submatrix e e =
        channelPowerCompApply N n ρ.mat := by
      rw [Known.Certificates.QuantumCapacitySingleLetter.channelPowerCompApply_eq]
      ext i j
      simp only [Matrix.submatrix_apply, channelPowerApply, Matrix.sum_apply,
        Known.Certificates.QuantumCapacitySingleLetter.gramMat, Matrix.of_apply,
        Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Fintype.sum_equiv (bigEndianEquiv d₂ n) _ _ fun t => ?_
      refine Finset.sum_congr rfl fun α₂ _ => ?_
      congr 1
      · refine Finset.sum_congr rfl fun α₁ _ => ?_
        congr 1
        dsimp only [e]
        rw [Equiv.trans_apply, ← (bigEndianEquiv d₁ n).apply_symm_apply α₁,
          kronPowerMat_bigEndian, kronPowerMat_bigEndian]
        rfl
      · congr 1
        dsimp only [e]
        rw [Equiv.trans_apply, ← (bigEndianEquiv d₁ n).apply_symm_apply α₂,
          kronPowerMat_bigEndian, kronPowerMat_bigEndian]
        rfl
    rw [← hsub, matEntropy_submatrix_equiv]
  have h2 : matEntropy (channelPowerCompApply (complementaryChannel N) n ρ.mat) =
      matEntropy (channelPowerApply N n ρ.mat) := by
    let e : Fin (d₂ ^ n) ≃ Fin (d₂ ^ n) :=
      finFunctionFinEquiv.symm.trans (bigEndianEquiv d₂ n)
    have hsub : (channelPowerApply N n ρ.mat).submatrix e e =
        channelPowerCompApply (complementaryChannel N) n ρ.mat := by
      rw [Known.Certificates.QuantumCapacitySingleLetter.channelPowerCompApply_eq]
      ext i j
      simp only [Matrix.submatrix_apply, channelPowerApply, Matrix.sum_apply,
        Known.Certificates.QuantumCapacitySingleLetter.gramMat, Matrix.of_apply,
        Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      refine Fintype.sum_equiv (bigEndianEquiv N.numKraus n) _ _ fun s => ?_
      refine Finset.sum_congr rfl fun x _ => ?_
      congr 1
      · refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        dsimp only [e]
        rw [Equiv.trans_apply, ← (bigEndianEquiv d₁ n).apply_symm_apply y,
          kronPowerMat_bigEndian, kronPowerMat_bigEndian]
        rfl
      · congr 1
        dsimp only [e]
        rw [Equiv.trans_apply, ← (bigEndianEquiv d₁ n).apply_symm_apply x,
          kronPowerMat_bigEndian, kronPowerMat_bigEndian]
        rfl
    have h3 : matEntropy ((channelPowerApply N n ρ.mat).submatrix e e) =
        matEntropy (channelPowerApply N n ρ.mat) := matEntropy_submatrix_equiv e (channelPowerApply N n ρ.mat)
    rw [← h3]
    exact congrArg matEntropy hsub.symm
  rw [h1, h2]; ring

/-- If `N` is antidegradable (`N = D ∘ N^c` for some CPTP channel `D`), then
`coherentInfoN N n ρ ≤ 0` for every `n` and every input `ρ`. -/
theorem coherentInfoN_antidegradable_le_zero {d₁ d₂ : ℕ} (N : QuantumChannel d₁ d₂)
    (D : QuantumChannel N.numKraus d₂)
    (hantideg : ∀ Y, D.applyMat (N.complementaryMat Y) = N.applyMat Y)
    (n : ℕ) (ρ : DensityMatrix (d₁ ^ n)) :
    coherentInfoN N n ρ ≤ 0 := by
  have heq : ∀ Y, (channelComp D (complementaryChannel N)).applyMat Y = N.applyMat Y := fun Y => by
    rw [channelComp_applyMat, complementaryChannel_applyMat, hantideg]
  have h1 := coherentInfoN_eq_of_applyMat_eq heq n ρ
  have h2 := coherentInfoN_comp_le D (complementaryChannel N) n ρ
  rw [coherentInfoN_complementaryChannel] at h2
  linarith

/-! ### 4. Explicit Antidegradability of `gadcChannel g p` for `1/2 ≤ g ≤ 1` (KSW Prop. 2) -/

/-- Explicit antidegrading channel `𝒟_{g} : M_4 → M_2` for `g ∈ [1/2, 1]`, satisfying
`𝒟_g ∘ 𝒜_{g,p}^c = 𝒜_{g,p}` for every `p ∈ [0, 1]`. -/
noncomputable def gadcAntidegChannel (g : ℝ) (hg1 : 1 / 2 ≤ g) (hg2 : g ≤ 1) :
    QuantumChannel 4 2 where
  numKraus := 4
  kraus := fun k =>
    let r := Real.sqrt ((1 - g) / g)
    let s := Real.sqrt ((2 * g - 1) / g)
    match k with
    | ⟨0, _⟩ => !![1, 0, 0, 0; 0, (r : ℂ), 0, 0]
    | ⟨1, _⟩ => !![0, (s : ℂ), 0, 0; 0, 0, 0, 0]
    | ⟨2, _⟩ => !![0, 0, 0, (r : ℂ); 0, 0, 1, 0]
    | ⟨3, _⟩ => !![0, 0, 0, 0; 0, 0, 0, (s : ℂ)]
  tracePreserving := by
    have hg0 : 0 < g := by linarith
    have hr : (Real.sqrt ((1 - g) / g)) ^ 2 = (1 - g) / g := Real.sq_sqrt (div_nonneg (by linarith) hg0.le)
    have hs : (Real.sqrt ((2 * g - 1) / g)) ^ 2 = (2 * g - 1) / g := Real.sq_sqrt (div_nonneg (by linarith) hg0.le)
    have hsum : (1 - g) / g + (2 * g - 1) / g = 1 := by field_simp [hg0.ne']; ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_four, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · norm_cast; nlinarith [sq (Real.sqrt ((1 - g) / g)), sq (Real.sqrt ((2 * g - 1) / g))]
    · norm_cast; nlinarith [sq (Real.sqrt ((1 - g) / g)), sq (Real.sqrt ((2 * g - 1) / g))]

/-- **Khatri–Sharma–Wilde Prop. 2 (proved directly):** for `1/2 ≤ g ≤ 1` and `0 ≤ p ≤ 1`,
`𝒜_{g,p}` is antidegradable (`𝒟_g ∘ 𝒜_{g,p}^c = 𝒜_{g,p}`). -/
theorem gadc_antidegradable_of_ge_half {g p : ℝ} (hg1 : 1 / 2 ≤ g) (hg2 : g ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (gadcAntidegChannel g hg1 hg2).applyMat
      ((gadcChannel g p (by linarith) hg2 hp0 hp1).complementaryMat Y) =
    (gadcChannel g p (by linarith) hg2 hp0 hp1).applyMat Y := by
  have hg0 : 0 < g := by linarith
  have h1g : 0 ≤ 1 - g := by linarith
  have h1p : 0 ≤ 1 - p := by linarith
  have h2g1 : 0 ≤ 2 * g - 1 := by linarith
  have hr2 : ((Real.sqrt ((1 - g) / g) : ℝ) : ℂ) * ((Real.sqrt ((1 - g) / g) : ℝ) : ℂ) =
      (((1 - g) / g : ℝ) : ℂ) := by exact_mod_cast Real.mul_self_sqrt (div_nonneg h1g hg0.le)
  have hs2 : ((Real.sqrt ((2 * g - 1) / g) : ℝ) : ℂ) * ((Real.sqrt ((2 * g - 1) / g) : ℝ) : ℂ) =
      (((2 * g - 1) / g : ℝ) : ℂ) := by exact_mod_cast Real.mul_self_sqrt (div_nonneg h2g1 hg0.le)
  have hsp : ((Real.sqrt p : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) = (p : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hp0
  have hs1p : ((Real.sqrt (1 - p) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) = ((1 - p : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt h1p
  have hs1g : ((Real.sqrt (1 - g) : ℝ) : ℂ) * ((Real.sqrt (1 - g) : ℝ) : ℂ) = ((1 - g : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt h1g
  have hsgp : ((Real.sqrt (g * p) : ℝ) : ℂ) * ((Real.sqrt (g * p) : ℝ) : ℂ) = ((g * p : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (mul_nonneg hg0.le hp0)
  have hsg1p : ((Real.sqrt (g * (1 - p)) : ℝ) : ℂ) * ((Real.sqrt (g * (1 - p)) : ℝ) : ℂ) =
      ((g * (1 - p) : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (mul_nonneg hg0.le h1p)
  have hprod_p : Real.sqrt ((1 - g) / g) * Real.sqrt (g * p) * Real.sqrt p = p * Real.sqrt (1 - g) := by
    rw [← Real.sqrt_mul (div_nonneg h1g hg0.le), show (1 - g) / g * (g * p) = (1 - g) * p by field_simp [hg0.ne'],
      Real.sqrt_mul h1g p, mul_assoc, Real.mul_self_sqrt hp0, mul_comm]
  have hprod_1p : Real.sqrt ((1 - g) / g) * Real.sqrt (g * (1 - p)) * Real.sqrt (1 - p) =
      (1 - p) * Real.sqrt (1 - g) := by
    rw [← Real.sqrt_mul (div_nonneg h1g hg0.le),
      show (1 - g) / g * (g * (1 - p)) = (1 - g) * (1 - p) by field_simp [hg0.ne'],
      Real.sqrt_mul h1g (1 - p), mul_assoc, Real.mul_self_sqrt h1p, mul_comm]
  have hprod_pc : ((Real.sqrt ((1 - g) / g) : ℝ) : ℂ) * ((Real.sqrt (g * p) : ℝ) : ℂ) * ((Real.sqrt p : ℝ) : ℂ) =
      ((p * Real.sqrt (1 - g) : ℝ) : ℂ) := by exact_mod_cast hprod_p
  have hprod_1pc : ((Real.sqrt ((1 - g) / g) : ℝ) : ℂ) * ((Real.sqrt (g * (1 - p)) : ℝ) : ℂ) * ((Real.sqrt (1 - p) : ℝ) : ℂ) =
      (((1 - p) * Real.sqrt (1 - g) : ℝ) : ℂ) := by exact_mod_cast hprod_1p
  have hgc : (g : ℂ) ≠ 0 := by exact_mod_cast hg0.ne'
  rw [gadc_applyMat]
  unfold QuantumChannel.applyMat QuantumChannel.complementaryMat gadcAntidegChannel gadcChannel
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, gadcKraus, gadcE0, gadcE1, gadcE2, gadcE3,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  · push_cast at hr2 hs2 hs1p hs1g hsgp hsg1p ⊢
    have hA : (1 - (p : ℂ)) + (1 - (g : ℂ)) / (g : ℂ) * ((g : ℂ) * (p : ℂ)) = 1 - (g : ℂ) * (p : ℂ) := by
      field_simp [hgc]; ring
    have hB : (1 - (p : ℂ)) * (1 - (g : ℂ)) + (2 * (g : ℂ) - 1) / (g : ℂ) * ((g : ℂ) * (1 - (p : ℂ))) =
        (g : ℂ) * (1 - (p : ℂ)) := by field_simp [hgc]; ring
    linear_combination Y 0 0 * (hs1p + ((Real.sqrt ((1 - g) / g) : ℂ) ^ 2) * hsgp + ((g : ℂ) * (p : ℂ)) * hr2 + hA) +
      Y 1 1 * (((Real.sqrt (1 - g) : ℂ) ^ 2) * hs1p + (1 - (p : ℂ)) * hs1g +
        ((Real.sqrt ((2 * g - 1) / g) : ℂ) ^ 2) * hsg1p + ((g : ℂ) * (1 - (p : ℂ))) * hs2 + hB)
  · push_cast at hprod_pc hprod_1pc ⊢
    linear_combination Y 0 1 * (hprod_1pc + hprod_pc)
  · push_cast at hprod_pc hprod_1pc ⊢
    linear_combination Y 1 0 * (hprod_1pc + hprod_pc)
  · push_cast at hr2 hs2 hsp hs1g hsgp hsg1p ⊢
    have hA : (p : ℂ) * (1 - (g : ℂ)) + (2 * (g : ℂ) - 1) / (g : ℂ) * ((g : ℂ) * (p : ℂ)) =
        (g : ℂ) * (p : ℂ) := by field_simp [hgc]; ring
    have hB : (1 - (g : ℂ)) / (g : ℂ) * ((g : ℂ) * (1 - (p : ℂ))) + (p : ℂ) =
        1 - (g : ℂ) * (1 - (p : ℂ)) := by field_simp [hgc]; ring
    linear_combination Y 0 0 * (((Real.sqrt (1 - g) : ℂ) ^ 2) * hsp + (p : ℂ) * hs1g +
        ((Real.sqrt ((2 * g - 1) / g) : ℂ) ^ 2) * hsgp + ((g : ℂ) * (p : ℂ)) * hs2 + hA) +
      Y 1 1 * (((Real.sqrt ((1 - g) / g) : ℂ) ^ 2) * hsg1p + ((g : ℂ) * (1 - (p : ℂ))) * hr2 + hsp + hB)

/-- For `1/2 ≤ g ≤ 1`, `coherentInfoRegN (gadcChannel g p) n = 0` for every `n ≥ 1`. -/
theorem gadc_coherentInfoRegN_eq_zero_of_ge_half {g p : ℝ} (hg1 : 1 / 2 ≤ g) (hg2 : g ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {n : ℕ} (hn : 0 < n) :
    coherentInfoRegN (gadcChannel g p (by linarith) hg2 hp0 hp1) n = 0 := by
  refine le_antisymm ?_ (coherentInfoRegN_nonneg (by norm_num) _ hn)
  unfold coherentInfoRegN
  refine Real.sSup_le ?_ le_rfl
  rintro r ⟨ρ, rfl⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  exact div_nonpos_of_nonpos_of_nonneg
    (coherentInfoN_antidegradable_le_zero _ (gadcAntidegChannel g hg1 hg2)
      (gadc_antidegradable_of_ge_half hg1 hg2 hp0 hp1) n ρ) hn'.le

/-- For `1/2 ≤ g ≤ 1`, `quantumCapacity (gadcChannel g p) = 0`. -/
theorem gadc_quantumCapacity_eq_zero_of_ge_half {g p : ℝ} (hg1 : 1 / 2 ≤ g) (hg2 : g ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    quantumCapacity (gadcChannel g p (by linarith) hg2 hp0 hp1) = 0 := by
  refine le_antisymm ?_ (quantumCapacity_nonneg (by norm_num) _)
  refine quantumCapacity_le_of_forall _ le_rfl fun n _ ρ => ?_
  rw [mul_zero]
  exact coherentInfoN_antidegradable_le_zero _ (gadcAntidegChannel g hg1 hg2)
    (gadc_antidegradable_of_ge_half hg1 hg2 hp0 hp1) n ρ

end InfoTheory.PaperProofs.ThermalDampingSeparationSupport.QuantumDpi
