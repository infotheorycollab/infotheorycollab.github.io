import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.QuantumDpi
import InfoTheory.PaperProofs.ThermalDampingSeparationSupport.SpectralTools

/-!
# Finite-Block and Capacity Thresholds (`γ_n` and `γ*`) of the GAD Channel

Closes Handover Item 1:
- Defines `Qn n g p` and `Qcap g p` (in nats) directly from Core `coherentInfoRegN` and
  `quantumCapacity` of `gadcChannel`.
- Proves monotonicity in `g` by fixed-bath composition and output data processing.
- Proves `Qn n 0 p = ln 2` and `Qn n g p = 0`, `Qcap g p = 0` for `g ∈ [1/2, 1]`.
- Proves continuity of `(g, ρ) ↦ I_c(ρ, 𝒜_{g,p}^{⊗ n})`, attainment of the maximum `Qn n g p`
  by compactness, and continuity of `g ↦ Qn n g p` on `[0, 1]`.
- Defines `gammaN n p` and `gammaStar p`, proves attainment `Qn n (gammaN n p) p = 0`,
  `0 < gammaN n p ≤ 1/2`, `Qn n g p > 0 ↔ g < gammaN n p`, `gammaStar p = sup_{n ≥ 1} gammaN n p`,
  and `Qcap (gammaStar p) p = 0`.
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

namespace InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Thresholds

open InfoTheory InfoTheory.Bridge
open InfoTheory.Known.Certificates.QuantumCapacitySingleLetter
  (coherentInfoRegN_bddAbove le_coherentInfoRegN coherentInfoRegN_le_quantumCapacity
   quantumCapacity_bddAbove idCh coherentInfoRegN_idCh)
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.GadcChannel
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.QuantumDpi
open InfoTheory.PaperProofs.ThermalDampingSeparationSupport.SpectralTools

/-! ### 1. Total Clamped GADC Channel and Natural-Log Capacities `Q_n`, `Q` -/

/-- Clamped GADC channel for arbitrary real `g, p` (agrees with `gadcChannel` on `[0, 1] × [0, 1]`). -/
noncomputable def gadcCh (g p : ℝ) : QuantumChannel 2 2 :=
  gadcChannel (max 0 (min 1 g)) (max 0 (min 1 p))
    (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))
    (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))

theorem gadcCh_eq {g p : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    gadcCh g p = gadcChannel g p hg0 hg1 hp0 hp1 := by
  unfold gadcCh
  have hg : max 0 (min 1 g) = g := by rw [min_eq_right hg1, max_eq_right hg0]
  have hp : max 0 (min 1 p) = p := by rw [min_eq_right hp1, max_eq_right hp0]
  congr 1

/-- `n`-use regularized coherent information `Q_n(g, p)` in nats. -/
noncomputable def Qn (n : ℕ) (g p : ℝ) : ℝ :=
  Real.log 2 * coherentInfoRegN (gadcCh g p) n

/-- Quantum capacity `Q(g, p)` in nats. -/
noncomputable def Qcap (g p : ℝ) : ℝ :=
  Real.log 2 * quantumCapacity (gadcCh g p)

theorem Qn_eq_coherentInfoRegN {n : ℕ} {g p : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Qn n g p = Real.log 2 * coherentInfoRegN (gadcChannel g p hg0 hg1 hp0 hp1) n := by
  rw [Qn, gadcCh_eq hg0 hg1 hp0 hp1]

theorem Qcap_eq_quantumCapacity {g p : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Qcap g p = Real.log 2 * quantumCapacity (gadcChannel g p hg0 hg1 hp0 hp1) := by
  rw [Qcap, gadcCh_eq hg0 hg1 hp0 hp1]

theorem Qn_nonneg {n : ℕ} (hn : 0 < n) (g p : ℝ) : 0 ≤ Qn n g p :=
  mul_nonneg (Real.log_pos (by norm_num)).le (coherentInfoRegN_nonneg (by norm_num) _ hn)

theorem Qcap_nonneg (g p : ℝ) : 0 ≤ Qcap g p :=
  mul_nonneg (Real.log_pos (by norm_num)).le (quantumCapacity_nonneg (by norm_num) _)

theorem Qn_le_Qcap {n : ℕ} (hn : 0 < n) (g p : ℝ) : Qn n g p ≤ Qcap g p :=
  mul_le_mul_of_nonneg_left (coherentInfoRegN_le_quantumCapacity _ hn) (Real.log_pos (by norm_num)).le

theorem Qcap_eq_zero_iff_forall_Qn_eq_zero (g p : ℝ) :
    Qcap g p = 0 ↔ ∀ n : ℕ, 0 < n → Qn n g p = 0 := by
  constructor
  · intro h0 n hn
    exact le_antisymm ((Qn_le_Qcap hn g p).trans h0.le) (Qn_nonneg hn g p)
  · intro hall
    refine le_antisymm ?_ (Qcap_nonneg g p)
    unfold Qcap quantumCapacity
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    suffices h : sSup { r : ℝ | ∃ n : ℕ, 0 < n ∧ r = coherentInfoRegN (gadcCh g p) n } ≤ 0 by
      nlinarith
    refine Real.sSup_le ?_ le_rfl
    rintro r ⟨n, hn, rfl⟩
    have h1 := hall n hn
    unfold Qn at h1
    have h2 : coherentInfoRegN (gadcCh g p) n = 0 := (mul_eq_zero.mp h1).resolve_left hlog2.ne'
    linarith

theorem Qn_zero_eq_log2 {n : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Qn n 0 p = Real.log 2 := by
  rw [Qn_eq_coherentInfoRegN le_rfl zero_le_one hp0 hp1]
  have hid : ∀ Y, (gadcChannel 0 p le_rfl zero_le_one hp0 hp1).applyMat Y = (idCh 2).applyMat Y := by
    intro Y
    rw [gadc_applyMat]
    unfold QuantumChannel.applyMat idCh
    simp only [Fin.sum_univ_one, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hreg : coherentInfoRegN (gadcChannel 0 p le_rfl zero_le_one hp0 hp1) n =
      coherentInfoRegN (idCh 2) n := by
    unfold coherentInfoRegN
    congr 1; ext r
    simp only [Set.mem_setOf_eq]
    constructor <;> rintro ⟨ρ, rfl⟩ <;> exact ⟨ρ, by rw [coherentInfoN_eq_of_applyMat_eq hid]⟩
  rw [hreg, coherentInfoRegN_idCh 2 (by norm_num) hn]
  unfold log2
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  push_cast
  field_simp [hlog2]

theorem Qn_eq_zero_of_ge_half {n : ℕ} (hn : 0 < n) {g p : ℝ}
    (hg1 : 1 / 2 ≤ g) (hg2 : g ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Qn n g p = 0 := by
  rw [Qn_eq_coherentInfoRegN (by linarith) hg2 hp0 hp1,
    gadc_coherentInfoRegN_eq_zero_of_ge_half hg1 hg2 hp0 hp1 hn, mul_zero]

theorem Qcap_eq_zero_of_ge_half {g p : ℝ}
    (hg1 : 1 / 2 ≤ g) (hg2 : g ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Qcap g p = 0 := by
  rw [Qcap_eq_quantumCapacity (by linarith) hg2 hp0 hp1,
    gadc_quantumCapacity_eq_zero_of_ge_half hg1 hg2 hp0 hp1, mul_zero]

/-! ### 2. Monotonicity in `g` via Fixed-Bath Composition and Output DPI -/

theorem Qn_antitone_g {n : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {g₁ g₂ : ℝ} (hg10 : 0 ≤ g₁) (h12 : g₁ ≤ g₂) (hg21 : g₂ ≤ 1) :
    Qn n g₂ p ≤ Qn n g₁ p := by
  by_cases h1 : g₁ = 1
  · have h2 : g₂ = 1 := le_antisymm hg21 (h1 ▸ h12)
    subst h1; subst h2; exact le_rfl
  have h1g1_pos : 0 < 1 - g₁ := sub_pos.mpr (lt_of_le_of_ne (h12.trans hg21) h1)
  let t : ℝ := (g₂ - g₁) / (1 - g₁)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) h1g1_pos.le
  have ht1 : t ≤ 1 := (div_le_one h1g1_pos).mpr (by linarith)
  have hcomp_val : 1 - (1 - t) * (1 - g₁) = g₂ := by
    dsimp only [t]; field_simp [h1g1_pos.ne']; ring
  have hcomp : ∀ Y, (channelComp (gadcChannel t p ht0 ht1 hp0 hp1)
      (gadcChannel g₁ p hg10 (h12.trans hg21) hp0 hp1)).applyMat Y =
      (gadcChannel g₂ p (hg10.trans h12) hg21 hp0 hp1).applyMat Y := fun Y => by
    rw [channelComp_applyMat, gadc_comp_fixed_bath]
    congr 1; simp only [hcomp_val]
  rw [Qn_eq_coherentInfoRegN (hg10.trans h12) hg21 hp0 hp1,
      Qn_eq_coherentInfoRegN hg10 (h12.trans hg21) hp0 hp1]
  have hreg_eq : coherentInfoRegN (gadcChannel g₂ p (hg10.trans h12) hg21 hp0 hp1) n =
      coherentInfoRegN (channelComp (gadcChannel t p ht0 ht1 hp0 hp1)
        (gadcChannel g₁ p hg10 (h12.trans hg21) hp0 hp1)) n := by
    unfold coherentInfoRegN
    congr 1; ext r; simp only [Set.mem_setOf_eq]
    constructor <;> rintro ⟨ρ, rfl⟩ <;> exact ⟨ρ, by rw [coherentInfoN_eq_of_applyMat_eq hcomp]⟩
  rw [hreg_eq]
  exact mul_le_mul_of_nonneg_left
    (coherentInfoRegN_comp_le _ _ hn (by norm_num)) (Real.log_pos (by norm_num)).le

theorem Qcap_antitone_g {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {g₁ g₂ : ℝ} (hg10 : 0 ≤ g₁) (h12 : g₁ ≤ g₂) (hg21 : g₂ ≤ 1) :
    Qcap g₂ p ≤ Qcap g₁ p := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold Qcap quantumCapacity
  refine mul_le_mul_of_nonneg_left ?_ hlog2.le
  refine csSup_le ⟨_, 1, one_pos, rfl⟩ ?_
  rintro r ⟨n, hn, rfl⟩
  have h1 := Qn_antitone_g hn hp0 hp1 hg10 h12 hg21
  unfold Qn at h1
  have h2 : coherentInfoRegN (gadcCh g₂ p) n ≤ coherentInfoRegN (gadcCh g₁ p) n := by nlinarith
  exact h2.trans (coherentInfoRegN_le_quantumCapacity _ hn)

/-! ### 3. Continuity of `(g, M) ↦ I_c(M, 𝒜_{g,p}^{⊗ n})`, Attainment, and Continuity of `Q_n` -/

/-- The set of `d × d` density matrices as a subset of `Matrix (Fin d) (Fin d) ℂ`. -/
def densityMatSet (d : ℕ) : Set (Matrix (Fin d) (Fin d) ℂ) :=
  { M | M.PosSemidef ∧ M.trace = 1 }

/-- Raw coherent information on arbitrary matrices (equals `coherentInfoN` on `DensityMatrix`). -/
noncomputable def rawCoherentInfoN (n : ℕ) (g p : ℝ) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : ℝ :=
  matEntropy (channelPowerApply (gadcCh g p) n M) -
    matEntropy (channelPowerCompApply (gadcCh g p) n M)

private lemma continuous_gadcKraus_clamped (p : ℝ) (k : Fin 4) :
    Continuous (fun g : ℝ => gadcKraus (max 0 (min 1 g)) (max 0 (min 1 p)) k) := by
  have hcont_entry : ∀ i j : Fin 2,
      Continuous (fun g : ℝ => gadcKraus (max 0 (min 1 g)) (max 0 (min 1 p)) k i j) := by
    intro i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [gadcKraus, gadcE0, gadcE1, gadcE2, gadcE3] <;>
      fun_prop
  exact continuous_pi fun i => continuous_pi fun j => hcont_entry i j

private lemma continuous_kronPowerMat_gadc (p : ℝ) :
    ∀ (n : ℕ) (s : Fin n → Fin 4),
      Continuous (fun g : ℝ => kronPowerMat n (fun i => gadcKraus (max 0 (min 1 g)) (max 0 (min 1 p)) (s i)))
  | 0, _ => continuous_const
  | n + 1, s => by
    have h1 := continuous_kronPowerMat_gadc p n (fun i => s i.castSucc)
    have h2 := continuous_gadcKraus_clamped p (s (Fin.last n))
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [kronPowerMat, kronMat]
    have hc1 : Continuous (fun g : ℝ =>
        kronPowerMat n (fun k => gadcKraus (max 0 (min 1 g)) (max 0 (min 1 p)) (s k.castSucc))
          ⟨i.1 / 2, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ]; exact i.2)⟩
          ⟨j.1 / 2, Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_succ]; exact j.2)⟩) :=
      (continuous_apply _).comp ((continuous_apply _).comp h1)
    have hc2 : Continuous (fun g : ℝ =>
        gadcKraus (max 0 (min 1 g)) (max 0 (min 1 p)) (s (Fin.last n))
          ⟨i.1 % 2, Nat.mod_lt _ (by norm_num)⟩ ⟨j.1 % 2, Nat.mod_lt _ (by norm_num)⟩) :=
      (continuous_apply _).comp ((continuous_apply _).comp h2)
    exact hc1.mul hc2

private lemma continuous_sum_finset {α ι M : Type*} [TopologicalSpace α]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) (f : ι → α → M) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_mat_mul {a b c : ℕ} {α : Type*} [TopologicalSpace α]
    {f : α → Matrix (Fin a) (Fin b) ℂ} {g : α → Matrix (Fin b) (Fin c) ℂ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => f x * g x) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [Matrix.mul_apply]
  exact continuous_sum_finset Finset.univ _ fun k _ =>
    ((continuous_apply k).comp ((continuous_apply i).comp hf)).mul
      ((continuous_apply j).comp ((continuous_apply k).comp hg))

private lemma continuous_mat_conjTranspose {a b : ℕ} {α : Type*} [TopologicalSpace α]
    {f : α → Matrix (Fin a) (Fin b) ℂ} (hf : Continuous f) : Continuous (fun x => (f x)ᴴ) :=
  continuous_pi fun i => continuous_pi fun j =>
    continuous_star.comp ((continuous_apply i).comp ((continuous_apply j).comp hf))

theorem continuousOn_rawCoherentInfoN (n : ℕ) (p : ℝ) :
    ContinuousOn (fun x : ℝ × Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ => rawCoherentInfoN n x.1 p x.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ densityMatSet (2 ^ n)) := by
  let fB : ℝ × Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
    fun x => ∑ s : Fin n → Fin 4,
      let K := kronPowerMat n (fun i => gadcKraus (max 0 (min 1 x.1)) (max 0 (min 1 p)) (s i))
      K * x.2 * Kᴴ
  let fE : ℝ × Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ → Matrix (Fin (4 ^ n)) (Fin (4 ^ n)) ℂ :=
    fun x => Matrix.of fun idx₁ idx₂ =>
      let K₁ := kronPowerMat n (fun i => gadcKraus (max 0 (min 1 x.1)) (max 0 (min 1 p)) (finFunctionFinEquiv.symm idx₁ i))
      let K₂ := kronPowerMat n (fun i => gadcKraus (max 0 (min 1 x.1)) (max 0 (min 1 p)) (finFunctionFinEquiv.symm idx₂ i))
      (K₁ * x.2 * K₂ᴴ).trace
  have hB_eq : ∀ x, channelPowerApply (gadcCh x.1 p) n x.2 = fB x := fun _ => rfl
  have hE_eq : ∀ x, channelPowerCompApply (gadcCh x.1 p) n x.2 = fE x := fun x => by
    rw [Known.Certificates.QuantumCapacitySingleLetter.channelPowerCompApply_eq]; rfl
  have hraw_eq : (fun x : ℝ × Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ => rawCoherentInfoN n x.1 p x.2) =
      fun x => matEntropy (fB x) - matEntropy (fE x) := by
    funext x; unfold rawCoherentInfoN; rw [hB_eq, hE_eq]
    rfl
  rw [hraw_eq]
  have hB_cont : Continuous fB := by
    refine continuous_pi fun r => continuous_pi fun c => ?_
    simp only [fB, Matrix.sum_apply]
    exact continuous_sum_finset Finset.univ _ fun s _ =>
      (continuous_apply c).comp ((continuous_apply r).comp
        (continuous_mat_mul
          (continuous_mat_mul ((continuous_kronPowerMat_gadc p n s).comp continuous_fst) continuous_snd)
          (continuous_mat_conjTranspose ((continuous_kronPowerMat_gadc p n s).comp continuous_fst))))
  have hE_cont : Continuous fE := by
    refine continuous_pi fun idx₁ => continuous_pi fun idx₂ => ?_
    let s₁ : Fin n → Fin 4 := fun i => finFunctionFinEquiv.symm idx₁ i
    let s₂ : Fin n → Fin 4 := fun i => finFunctionFinEquiv.symm idx₂ i
    change Continuous fun x : ℝ × Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ =>
      ∑ k : Fin (2 ^ n),
        (kronPowerMat n (fun i => gadcKraus (max 0 (min 1 x.1)) (max 0 (min 1 p)) (s₁ i)) * x.2 *
          (kronPowerMat n (fun i => gadcKraus (max 0 (min 1 x.1)) (max 0 (min 1 p)) (s₂ i)))ᴴ) k k
    exact continuous_sum_finset Finset.univ _ fun k _ =>
      (continuous_apply k).comp ((continuous_apply k).comp
        (continuous_mat_mul
          (continuous_mat_mul ((continuous_kronPowerMat_gadc p n s₁).comp continuous_fst) continuous_snd)
          (continuous_mat_conjTranspose ((continuous_kronPowerMat_gadc p n s₂).comp continuous_fst))))
  have hB_herm : Set.MapsTo fB
      (Set.Icc (0 : ℝ) 1 ×ˢ densityMatSet (2 ^ n)) { M | M.IsHermitian } := fun x hx => by
    rw [← hB_eq x]; exact (channelPowerApply_posSemidef (gadcCh x.1 p) n hx.2.1).isHermitian
  have hE_herm : Set.MapsTo fE
      (Set.Icc (0 : ℝ) 1 ×ˢ densityMatSet (2 ^ n)) { M | M.IsHermitian } := fun x hx => by
    rw [← hE_eq x]; exact (channelPowerCompApply_posSemidef (gadcCh x.1 p) n hx.2.1).isHermitian
  exact ((continuousOn_matEntropy_hermitian _).comp hB_cont.continuousOn hB_herm).sub
    ((continuousOn_matEntropy_hermitian _).comp hE_cont.continuousOn hE_herm)

/-- For every `n ≥ 1`, `g ∈ [0, 1]`, `p ∈ [0, 1]`, `Q_n(g, p)` is attained by some `ρ`. -/
theorem exists_maximizer_Qn {n : ℕ} (hn : 0 < n) {g p : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    ∃ ρ : DensityMatrix (2 ^ n),
      Real.log 2 * (coherentInfoN (gadcCh g p) n ρ / (n : ℝ)) = Qn n g p := by
  have hcomp : IsCompact (densityMatSet (2 ^ n)) := isCompact_densityMatSet (2 ^ n)
  have hne : (densityMatSet (2 ^ n)).Nonempty :=
    ⟨(maxMixedState (2 ^ n) (by positivity)).mat,
      (maxMixedState (2 ^ n) (by positivity)).posSemidef,
      (maxMixedState (2 ^ n) (by positivity)).trace_one⟩
  have hcont : ContinuousOn (fun M => rawCoherentInfoN n g p M) (densityMatSet (2 ^ n)) := by
    have h1 := (continuousOn_rawCoherentInfoN n p).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun M hM => ⟨⟨hg0, hg1⟩, hM⟩)
    exact h1
  obtain ⟨M, hM, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  let ρ : DensityMatrix (2 ^ n) := ⟨M, hM.1, hM.2⟩
  refine ⟨ρ, ?_⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine le_antisymm ?_ ?_
  · unfold Qn
    exact mul_le_mul_of_nonneg_left (le_coherentInfoRegN (gadcCh g p) hn ρ) hlog2.le
  · unfold Qn coherentInfoRegN
    refine mul_le_mul_of_nonneg_left ?_ hlog2.le
    refine csSup_le ⟨_, ρ, rfl⟩ ?_
    rintro r ⟨σ, rfl⟩
    exact div_le_div_of_nonneg_right (hmax ⟨σ.posSemidef, σ.trace_one⟩) hn'.le

/-- `g ↦ Q_n(g, p)` is continuous on `[0, 1]`. -/
theorem continuousOn_Qn_g {n : ℕ} (hn : 0 < n) (p : ℝ) :
    ContinuousOn (fun g => Qn n g p) (Set.Icc (0 : ℝ) 1) := by
  intro g hg
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hε' : 0 < ε * (n : ℝ) / (2 * Real.log 2) := by positivity
  -- For each `M ∈ densityMatSet (2 ^ n)`, continuity of `rawCoherentInfoN` at `(g, M)` gives
  -- `δ_M > 0` and an open neighborhood `U_M` of `M` where `|f(g', M') - f(g, M)| < ε'`.
  have hloc : ∀ M ∈ densityMatSet (2 ^ n), ∃ δ > 0, ∃ U : Set (Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
      IsOpen U ∧ M ∈ U ∧
      ∀ g' ∈ Set.Icc (0 : ℝ) 1, ∀ M' ∈ densityMatSet (2 ^ n),
        dist g' g < δ → M' ∈ U →
        |rawCoherentInfoN n g' p M' - rawCoherentInfoN n g p M| < ε * (n : ℝ) / (2 * Real.log 2) := by
    intro M hM
    have hc := (continuousOn_rawCoherentInfoN n p) (g, M) ⟨hg, hM⟩
    rw [ContinuousWithinAt, Metric.tendsto_nhds] at hc
    have hmem := hc (ε * (n : ℝ) / (2 * Real.log 2)) hε'
    rw [Filter.Eventually, nhdsWithin, Filter.mem_inf_principal] at hmem
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    obtain ⟨V, hV, W, hW, hsub⟩ := hmem
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨U, hUW, hUopen, hMU⟩ := mem_nhds_iff.mp hW
    refine ⟨δ, hδ, U, hUopen, hMU, fun g' hg' M' hM' hd hM'U => ?_⟩
    have h := @hsub (g', M') ⟨hball (Metric.mem_ball.mpr hd), hUW hM'U⟩ ⟨hg', hM'⟩
    simpa [Real.dist_eq] using h
  choose δ hδ_pos U hU_open hMU hU_spec using fun (M : densityMatSet (2 ^ n)) => hloc M.1 M.2
  have hcov : densityMatSet (2 ^ n) ⊆ ⋃ M : densityMatSet (2 ^ n), U M := fun M hM =>
    Set.mem_iUnion.mpr ⟨⟨M, hM⟩, hMU ⟨M, hM⟩⟩
  obtain ⟨t, ht⟩ := (isCompact_densityMatSet (2 ^ n)).elim_finite_subcover U hU_open hcov
  have ht_ne : t.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    have hM0 : (maxMixedState (2 ^ n) (by positivity)).mat ∈ densityMatSet (2 ^ n) :=
      ⟨(maxMixedState (2 ^ n) (by positivity)).posSemidef,
        (maxMixedState (2 ^ n) (by positivity)).trace_one⟩
    have := ht hM0
    simp at this
  let δ_min : ℝ := t.inf' ht_ne δ
  have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff ht_ne).mpr fun M _ => hδ_pos M
  refine ⟨δ_min, hδ_min_pos, fun g' hg' hdist => ?_⟩
  rw [Real.dist_eq]
  obtain ⟨ρ, hρ⟩ := exists_maximizer_Qn hn hg.1 hg.2 (p := p)
  obtain ⟨ρ', hρ'⟩ := exists_maximizer_Qn hn hg'.1 hg'.2 (p := p)
  have hstep : ∀ σ : DensityMatrix (2 ^ n),
      |rawCoherentInfoN n g' p σ.mat - rawCoherentInfoN n g p σ.mat| < ε * (n : ℝ) / Real.log 2 := by
    intro σ
    have hmem := ht ⟨σ.posSemidef, σ.trace_one⟩
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨M, hMt, hσU⟩ := hmem
    have hδ_le : δ_min ≤ δ M := Finset.inf'_le δ hMt
    have h1 := hU_spec M g' hg' σ.mat ⟨σ.posSemidef, σ.trace_one⟩ (lt_of_lt_of_le hdist hδ_le) hσU
    have h2 := hU_spec M g hg σ.mat ⟨σ.posSemidef, σ.trace_one⟩ (by rw [dist_self]; exact hδ_pos M) hσU
    have htri : |rawCoherentInfoN n g' p σ.mat - rawCoherentInfoN n g p σ.mat| ≤
        |rawCoherentInfoN n g' p σ.mat - rawCoherentInfoN n g p M.1| +
        |rawCoherentInfoN n g p σ.mat - rawCoherentInfoN n g p M.1| := by
      have : rawCoherentInfoN n g' p σ.mat - rawCoherentInfoN n g p σ.mat =
          (rawCoherentInfoN n g' p σ.mat - rawCoherentInfoN n g p M.1) -
          (rawCoherentInfoN n g p σ.mat - rawCoherentInfoN n g p M.1) := by ring
      rw [this]; exact abs_sub _ _
    have hsum : ε * (n : ℝ) / (2 * Real.log 2) + ε * (n : ℝ) / (2 * Real.log 2) =
        ε * (n : ℝ) / Real.log 2 := by ring
    linarith
  have h1 : Qn n g' p - Qn n g p < ε := by
    rw [← hρ']
    have hle : Real.log 2 * (coherentInfoN (gadcCh g p) n ρ' / (n : ℝ)) ≤ Qn n g p := by
      unfold Qn; exact mul_le_mul_of_nonneg_left (le_coherentInfoRegN _ hn ρ') hlog2.le
    have hdiff := (abs_lt.mp (hstep ρ')).2
    have hmul : Real.log 2 * (rawCoherentInfoN n g' p ρ'.mat - rawCoherentInfoN n g p ρ'.mat) / (n : ℝ) < ε := by
      rw [div_lt_iff₀ hn']
      have := mul_lt_mul_of_pos_left hdiff hlog2
      field_simp [hlog2.ne'] at this
      linarith
    have hconv : Real.log 2 * (coherentInfoN (gadcCh g' p) n ρ' / (n : ℝ)) -
        Real.log 2 * (coherentInfoN (gadcCh g p) n ρ' / (n : ℝ)) =
        Real.log 2 * (rawCoherentInfoN n g' p ρ'.mat - rawCoherentInfoN n g p ρ'.mat) / (n : ℝ) := by
      unfold rawCoherentInfoN coherentInfoN; ring
    linarith
  have h2 : Qn n g p - Qn n g' p < ε := by
    rw [← hρ]
    have hle : Real.log 2 * (coherentInfoN (gadcCh g' p) n ρ / (n : ℝ)) ≤ Qn n g' p := by
      unfold Qn; exact mul_le_mul_of_nonneg_left (le_coherentInfoRegN _ hn ρ) hlog2.le
    have hdiff := (abs_lt.mp (hstep ρ)).1
    have hmul : Real.log 2 * (rawCoherentInfoN n g p ρ.mat - rawCoherentInfoN n g' p ρ.mat) / (n : ℝ) < ε := by
      rw [div_lt_iff₀ hn']
      have := mul_lt_mul_of_pos_left (show rawCoherentInfoN n g p ρ.mat - rawCoherentInfoN n g' p ρ.mat <
        ε * (n : ℝ) / Real.log 2 by linarith) hlog2
      field_simp [hlog2.ne'] at this
      linarith
    have hconv : Real.log 2 * (coherentInfoN (gadcCh g p) n ρ / (n : ℝ)) -
        Real.log 2 * (coherentInfoN (gadcCh g' p) n ρ / (n : ℝ)) =
        Real.log 2 * (rawCoherentInfoN n g p ρ.mat - rawCoherentInfoN n g' p ρ.mat) / (n : ℝ) := by
      unfold rawCoherentInfoN coherentInfoN; ring
    linarith
  exact abs_lt.mpr ⟨by linarith, h1⟩

/-! ### 4. Thresholds `γ_n(p)` and `γ*(p)` -/

/-- `n`-use threshold `γ_n(p) = min { g ∈ [0, 1] : Q_n(g, p) = 0 }`. -/
noncomputable def gammaN (n : ℕ) (p : ℝ) : ℝ :=
  sInf { g : ℝ | g ∈ Set.Icc (0 : ℝ) 1 ∧ Qn n g p = 0 }

/-- Capacity threshold `γ*(p) = inf { g ∈ [0, 1] : Q(g, p) = 0 }`. -/
noncomputable def gammaStar (p : ℝ) : ℝ :=
  sInf { g : ℝ | g ∈ Set.Icc (0 : ℝ) 1 ∧ Qcap g p = 0 }

theorem gammaN_mem_and_eq_zero {n : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    gammaN n p ∈ Set.Icc (0 : ℝ) 1 ∧ Qn n (gammaN n p) p = 0 := by
  let S : Set ℝ := { g : ℝ | g ∈ Set.Icc (0 : ℝ) 1 ∧ Qn n g p = 0 }
  have hS_ne : S.Nonempty := ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
    Qn_eq_zero_of_ge_half hn le_rfl (by norm_num) hp0 hp1⟩
  have hS_bdd : BddBelow S := ⟨0, fun g hg => hg.1.1⟩
  have hS_closed : IsClosed S := by
    have heq : S = Set.Icc (0 : ℝ) 1 ∩ (fun g => Qn n g p) ⁻¹' {0} := rfl
    rw [heq]
    exact (continuousOn_Qn_g hn p).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  exact hS_closed.csInf_mem hS_ne hS_bdd

theorem gammaN_pos_le_half {n : ℕ} (hn : 0 < n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < gammaN n p ∧ gammaN n p ≤ 1 / 2 := by
  have ⟨hmem, hzero⟩ := gammaN_mem_and_eq_zero hn hp0 hp1
  constructor
  · by_contra hle
    have h0 : gammaN n p = 0 := le_antisymm (not_lt.mp hle) hmem.1
    rw [h0, Qn_zero_eq_log2 hn hp0 hp1] at hzero
    exact (Real.log_pos (by norm_num)).ne' hzero
  · exact csInf_le ⟨0, fun g hg => hg.1.1⟩
      ⟨⟨by norm_num, by norm_num⟩, Qn_eq_zero_of_ge_half hn le_rfl (by norm_num) hp0 hp1⟩

theorem Qn_eq_zero_iff_ge_gammaN {n : ℕ} (hn : 0 < n) {p g : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    Qn n g p = 0 ↔ gammaN n p ≤ g := by
  constructor
  · intro h0
    exact csInf_le ⟨0, fun x hx => hx.1.1⟩ ⟨⟨hg0, hg1⟩, h0⟩
  · intro hge
    have ⟨hmem, hzero⟩ := gammaN_mem_and_eq_zero hn hp0 hp1
    exact le_antisymm
      ((Qn_antitone_g hn hp0 hp1 hmem.1 hge hg1).trans hzero.le)
      (Qn_nonneg hn g p)

theorem Qn_pos_iff_lt_gammaN {n : ℕ} (hn : 0 < n) {p g : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    0 < Qn n g p ↔ g < gammaN n p := by
  have hnn := Qn_nonneg hn g p
  have hiff := Qn_eq_zero_iff_ge_gammaN hn hp0 hp1 hg0 hg1
  constructor
  · intro hpos
    by_contra hge
    have h0 := hiff.mpr (not_lt.mp hge)
    linarith
  · intro hlt
    by_contra hle
    have h0 : Qn n g p = 0 := le_antisymm (not_lt.mp hle) hnn
    linarith [hiff.mp h0]

/-- `γ*(p) = sup_{n ≥ 1} γ_n(p)`. -/
theorem gammaStar_eq_sSup_gammaN {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    gammaStar p = sSup { r : ℝ | ∃ n : ℕ, 0 < n ∧ r = gammaN n p } := by
  let S : Set ℝ := { g : ℝ | g ∈ Set.Icc (0 : ℝ) 1 ∧ Qcap g p = 0 }
  let T : Set ℝ := { r : ℝ | ∃ n : ℕ, 0 < n ∧ r = gammaN n p }
  have hS_ne : S.Nonempty := ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
    Qcap_eq_zero_of_ge_half le_rfl (by norm_num) hp0 hp1⟩
  have hS_bdd : BddBelow S := ⟨0, fun g hg => hg.1.1⟩
  have hT_ne : T.Nonempty := ⟨gammaN 1 p, 1, one_pos, rfl⟩
  have hT_bdd : BddAbove T := ⟨1 / 2, by rintro _ ⟨n, hn, rfl⟩; exact (gammaN_pos_le_half hn hp0 hp1).2⟩
  refine le_antisymm ?_ ?_
  · -- `gammaStar p ≤ sSup T` since `Qcap (sSup T) p = 0` and `sSup T ∈ [0, 1]`
    have hsT_ge0 : 0 ≤ sSup T :=
      (gammaN_pos_le_half one_pos hp0 hp1).1.le.trans (le_csSup hT_bdd ⟨1, one_pos, rfl⟩)
    have hsT_le1 : sSup T ≤ 1 := (csSup_le hT_ne fun _ ⟨n, hn, h⟩ =>
      h ▸ (gammaN_pos_le_half hn hp0 hp1).2).trans (by norm_num)
    have hQ0 : Qcap (sSup T) p = 0 := by
      rw [Qcap_eq_zero_iff_forall_Qn_eq_zero]
      intro n hn
      rw [Qn_eq_zero_iff_ge_gammaN hn hp0 hp1 hsT_ge0 hsT_le1]
      exact le_csSup hT_bdd ⟨n, hn, rfl⟩
    exact csInf_le hS_bdd ⟨⟨hsT_ge0, hsT_le1⟩, hQ0⟩
  · -- `sSup T ≤ gammaStar p` since every `g ∈ S` satisfies `gammaN n p ≤ g`
    refine csSup_le hT_ne ?_
    rintro _ ⟨n, hn, rfl⟩
    refine le_csInf hS_ne ?_
    rintro g ⟨⟨hg0, hg1⟩, hQ0⟩
    rw [Qcap_eq_zero_iff_forall_Qn_eq_zero] at hQ0
    exact (Qn_eq_zero_iff_ge_gammaN hn hp0 hp1 hg0 hg1).mp (hQ0 n hn)

theorem gammaStar_pos_le_half {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < gammaStar p ∧ gammaStar p ≤ 1 / 2 := by
  rw [gammaStar_eq_sSup_gammaN hp0 hp1]
  have hT_ne : { r : ℝ | ∃ n : ℕ, 0 < n ∧ r = gammaN n p }.Nonempty := ⟨gammaN 1 p, 1, one_pos, rfl⟩
  have hT_bdd : BddAbove { r : ℝ | ∃ n : ℕ, 0 < n ∧ r = gammaN n p } :=
    ⟨1 / 2, by rintro _ ⟨n, hn, rfl⟩; exact (gammaN_pos_le_half hn hp0 hp1).2⟩
  exact ⟨lt_of_lt_of_le (gammaN_pos_le_half one_pos hp0 hp1).1 (le_csSup hT_bdd ⟨1, one_pos, rfl⟩),
    csSup_le hT_ne (by rintro _ ⟨n, hn, rfl⟩; exact (gammaN_pos_le_half hn hp0 hp1).2)⟩

theorem Qcap_gammaStar_eq_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Qcap (gammaStar p) p = 0 := by
  have ⟨h0, h1⟩ := gammaStar_pos_le_half hp0 hp1
  rw [Qcap_eq_zero_iff_forall_Qn_eq_zero]
  intro n hn
  rw [Qn_eq_zero_iff_ge_gammaN hn hp0 hp1 h0.le (by linarith), gammaStar_eq_sSup_gammaN hp0 hp1]
  have hT_bdd : BddAbove { r : ℝ | ∃ m : ℕ, 0 < m ∧ r = gammaN m p } :=
    ⟨1 / 2, by rintro _ ⟨m, hm, rfl⟩; exact (gammaN_pos_le_half hm hp0 hp1).2⟩
  exact le_csSup hT_bdd ⟨n, hn, rfl⟩

theorem Qcap_pos_iff_lt_gammaStar {p g : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hg0 : 0 ≤ g) (hg1 : g ≤ 1) :
    0 < Qcap g p ↔ g < gammaStar p := by
  constructor
  · intro hpos
    by_contra hge; push Not at hge
    have ⟨h0, h1⟩ := gammaStar_pos_le_half hp0 hp1
    have hle := Qcap_antitone_g hp0 hp1 h0.le hge hg1
    rw [Qcap_gammaStar_eq_zero hp0 hp1] at hle
    linarith
  · intro hlt
    rw [gammaStar_eq_sSup_gammaN hp0 hp1] at hlt
    have hT_ne : { r : ℝ | ∃ n : ℕ, 0 < n ∧ r = gammaN n p }.Nonempty := ⟨gammaN 1 p, 1, one_pos, rfl⟩
    obtain ⟨_, ⟨n, hn, rfl⟩, hgn⟩ := exists_lt_of_lt_csSup hT_ne hlt
    have hQn_pos : 0 < Qn n g p := (Qn_pos_iff_lt_gammaN hn hp0 hp1 hg0 hg1).mpr hgn
    exact lt_of_lt_of_le hQn_pos (Qn_le_Qcap hn g p)

end InfoTheory.PaperProofs.ThermalDampingSeparationSupport.Thresholds
