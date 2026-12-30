import InfoTheory.PaperProofs.LinearRankEntropyRegionN6Support.Basic

/-!
# The refined doubling and parity-dimension bound (Proposition 1)
-/

open Module

namespace InfoTheory.PaperProofs.LinearRankEntropyRegionN6

variable {K : Type*} [Field K] {W : Type*} [AddCommGroup W] [Module K W]

/-- A complement of `X` inside a larger subspace `Y`. -/
theorem exists_compl_in [FiniteDimensional K W] {X Y : Submodule K W} (h : X ≤ Y) :
    ∃ A : Submodule K W, A ≤ Y ∧ X ⊔ A = Y ∧ X ⊓ A = ⊥ ∧ rdim A = rdim Y - rdim X := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl X
  have h1 : X ⊔ (C ⊓ Y) = Y := by
    rw [← sup_inf_assoc_of_le C h, hC.sup_eq_top, top_inf_eq]
  have h2 : X ⊓ (C ⊓ Y) = ⊥ := by
    rw [← inf_assoc, hC.inf_eq_bot, bot_inf_eq]
  refine ⟨C ⊓ Y, inf_le_right, h1, h2, ?_⟩
  have := rdim_sup_add_inf X (C ⊓ Y)
  rw [h1, h2, rdim_bot] at this
  linarith

theorem rdim_map_equiv {W' : Type*} [AddCommGroup W'] [Module K W'] (f : W ≃ₗ[K] W')
    (U : Submodule K W) : rdim (U.map (f : W →ₗ[K] W')) = rdim U :=
  rdim_map_inj _ f.injective U

/-- An operator--subspace configuration `(W; T, M; 𝒮, 𝒫)`. -/
structure Config (K W : Type*) [Field K] [AddCommGroup W] [Module K W] where
  /-- the translation -/
  T : W ≃ₗ[K] W
  /-- the multiplier -/
  M : W ≃ₗ[K] W
  /-- the seed subspace -/
  seed : Submodule K W
  /-- the parity subspace -/
  parity : Submodule K W

namespace Config

/-- Image under `T`. -/
abbrev tr (C : Config K W) (U : Submodule K W) : Submodule K W := U.map (C.T : W →ₗ[K] W)

/-- Image under `M`. -/
abbrev mu (C : Config K W) (U : Submodule K W) : Submodule K W := U.map (C.M : W →ₗ[K] W)

/-- `S = dim 𝒮`. -/
noncomputable def sdim (C : Config K W) : ℝ := rdim C.seed
/-- `P = dim 𝒫`. -/
noncomputable def pdim (C : Config K W) : ℝ := rdim C.parity
/-- `a = dim (𝒮 + M𝒮) - S`. -/
noncomputable def defA (C : Config K W) : ℝ := rdim (C.seed ⊔ C.mu C.seed) - rdim C.seed
/-- The operator `MT - T² M`. -/
def bsOp (C : Config K W) : W →ₗ[K] W :=
  (C.M : W →ₗ[K] W) ∘ₗ (C.T : W →ₗ[K] W) -
    (C.T : W →ₗ[K] W) ∘ₗ (C.T : W →ₗ[K] W) ∘ₗ (C.M : W →ₗ[K] W)
/-- `b = rank (MT - T² M)`. -/
noncomputable def defB (C : Config K W) : ℝ := rdim (LinearMap.range C.bsOp)
/-- `c = dim (𝒮 + 𝒫) - P`. -/
noncomputable def defC (C : Config K W) : ℝ := rdim (C.seed ⊔ C.parity) - rdim C.parity
/-- `d = dim (𝒫 + T²𝒫) - P`. -/
noncomputable def defD (C : Config K W) : ℝ :=
  rdim (C.parity ⊔ C.tr (C.tr C.parity)) - rdim C.parity
/-- `e = dim (𝒫 ∩ T𝒫)`. -/
noncomputable def defE (C : Config K W) : ℝ := rdim (C.parity ⊓ C.tr C.parity)

/-- The Krylov span `K_q = ∑_{i<q} T^i 𝒮`. -/
def kry (C : Config K W) : ℕ → Submodule K W
  | 0 => ⊥
  | q + 1 => C.seed ⊔ C.tr (kry C q)

/-- The even-translate span `U_q = ∑_{i<q} T^{2i} 𝒮`. -/
def evn (C : Config K W) : ℕ → Submodule K W
  | 0 => ⊥
  | q + 1 => C.seed ⊔ C.tr (C.tr (evn C q))

theorem kry_two_mul (C : Config K W) (q : ℕ) : C.kry (2 * q) = C.evn q ⊔ C.tr (C.evn q) := by
  induction q with
  | zero => simp [kry, evn, tr]
  | succ q ih =>
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by ring, kry, kry, ih, evn]
    simp only [tr, Submodule.map_sup]
    ac_rfl

variable [FiniteDimensional K W] (C : Config K W)

theorem defA_nonneg : 0 ≤ C.defA := sub_nonneg.2 (rdim_mono le_sup_left)
theorem defB_nonneg : 0 ≤ C.defB := rdim_nonneg _
theorem defC_nonneg : 0 ≤ C.defC := sub_nonneg.2 (rdim_mono le_sup_right)
theorem defD_nonneg : 0 ≤ C.defD := sub_nonneg.2 (rdim_mono le_sup_left)
theorem defE_nonneg : 0 ≤ C.defE := rdim_nonneg _

/-- Step 1: the copy bound, `M K_{q+1}` lies in `U_{q+1}` up to an error space. -/
theorem copy_space (q : ℕ) : ∃ X : Submodule K W, C.mu (C.kry (q + 1)) ≤ C.evn (q + 1) ⊔ X ∧
    rdim X ≤ (q + 1) * C.defA + q * C.defB := by
  obtain ⟨A, -, hA, -, hAd⟩ := exists_compl_in (le_sup_left : C.seed ≤ C.seed ⊔ C.mu C.seed)
  have hMS : C.mu C.seed ≤ C.seed ⊔ A := hA ▸ le_sup_right
  induction q with
  | zero =>
    refine ⟨A, ?_, ?_⟩
    · simpa [kry, evn, tr] using hMS
    · rw [hAd]; simp [defA]
  | succ q ih =>
    obtain ⟨X, hX, hXd⟩ := ih
    refine ⟨A ⊔ (LinearMap.range C.bsOp ⊔ C.tr (C.tr X)), ?_, ?_⟩
    · have h1 : C.mu (C.tr (C.kry (q + 1))) ≤
          LinearMap.range C.bsOp ⊔ C.tr (C.tr (C.mu (C.kry (q + 1)))) := by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have : C.M (C.T x) = C.bsOp x + C.T (C.T (C.M x)) := by simp [bsOp]
        change C.M (C.T x) ∈ _
        rw [this]
        exact Submodule.add_mem_sup (LinearMap.mem_range_self _ x)
          (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hx)))
      have h2 : C.tr (C.tr (C.mu (C.kry (q + 1)))) ≤
          C.tr (C.tr (C.evn (q + 1))) ⊔ C.tr (C.tr X) := by
        have := Submodule.map_mono (f := (C.T : W →ₗ[K] W))
          (Submodule.map_mono (f := (C.T : W →ₗ[K] W)) hX)
        simpa only [tr, Submodule.map_sup] using this
      rw [kry, evn, mu, Submodule.map_sup]
      refine sup_le (hMS.trans (sup_le (le_sup_left.trans le_sup_left)
        (le_sup_left.trans le_sup_right))) (h1.trans (sup_le ?_ (h2.trans (sup_le ?_ ?_))))
      · exact (le_sup_left.trans le_sup_right).trans le_sup_right
      · exact le_sup_right.trans le_sup_left
      · exact (le_sup_right.trans le_sup_right).trans le_sup_right
    · have h1 := rdim_sup_le A (LinearMap.range C.bsOp ⊔ C.tr (C.tr X))
      have h2 := rdim_sup_le (LinearMap.range C.bsOp) (C.tr (C.tr X))
      have h3 : rdim (C.tr (C.tr X)) = rdim X := by rw [tr, rdim_map_equiv, tr, rdim_map_equiv]
      have h4 : rdim A = C.defA := hAd
      have h5 : rdim (LinearMap.range C.bsOp) = C.defB := rfl
      push_cast
      linarith

/-- The copy bound `s_{q+1} ≤ u_{q+1} + (q+1) a + q b`. -/
theorem copy_bound (q : ℕ) : rdim (C.kry (q + 1)) ≤
    rdim (C.evn (q + 1)) + (q + 1) * C.defA + q * C.defB := by
  obtain ⟨X, hX, hXd⟩ := C.copy_space q
  have h1 := rdim_mono hX
  rw [mu, rdim_map_equiv] at h1
  have := rdim_sup_le (C.evn (q + 1)) X
  linarith

/-- The parity leakage `dim ((V + 𝒫) / 𝒫)`. -/
noncomputable def leak (V : Submodule K W) : ℝ := rdim (V ⊔ C.parity) - rdim C.parity

theorem leak_sup_le (V V' : Submodule K W) : C.leak (V ⊔ V') ≤ C.leak V + C.leak V' := by
  have h1 := rdim_sup_add_inf (V ⊔ C.parity) (V' ⊔ C.parity)
  have h2 : rdim C.parity ≤ rdim ((V ⊔ C.parity) ⊓ (V' ⊔ C.parity)) :=
    rdim_mono (le_inf le_sup_right le_sup_right)
  have h3 : rdim ((V ⊔ V') ⊔ C.parity) ≤ rdim ((V ⊔ C.parity) ⊔ (V' ⊔ C.parity)) :=
    rdim_mono (sup_le (sup_le_sup le_sup_left le_sup_left) (le_sup_right.trans le_sup_left))
  unfold leak; linarith

theorem leak_sq_le (V : Submodule K W) : C.leak (C.tr (C.tr V)) ≤ C.leak V + C.defD := by
  have h1 := rdim_sup_add_inf (C.tr (C.tr (V ⊔ C.parity)))
    (C.parity ⊔ C.tr (C.tr C.parity))
  have h2 : rdim (C.tr (C.tr C.parity)) ≤
      rdim (C.tr (C.tr (V ⊔ C.parity)) ⊓ (C.parity ⊔ C.tr (C.tr C.parity))) :=
    rdim_mono (le_inf (Submodule.map_mono (Submodule.map_mono le_sup_right)) le_sup_right)
  have h3 : rdim (C.tr (C.tr V) ⊔ C.parity) ≤
      rdim (C.tr (C.tr (V ⊔ C.parity)) ⊔ (C.parity ⊔ C.tr (C.tr C.parity))) :=
    rdim_mono (sup_le_sup (Submodule.map_mono (Submodule.map_mono le_sup_left)) le_sup_left)
  have e1 : rdim (C.tr (C.tr C.parity)) = rdim C.parity := by
    rw [tr, rdim_map_equiv, tr, rdim_map_equiv]
  have e2 : rdim (C.tr (C.tr (V ⊔ C.parity))) = rdim (V ⊔ C.parity) := by
    rw [tr, rdim_map_equiv, tr, rdim_map_equiv]
  unfold leak defD; linarith

/-- Step 2: `γ(U_{q+1}) ≤ (q+1) c + q d`. -/
theorem leak_evn (q : ℕ) : C.leak (C.evn (q + 1)) ≤ (q + 1) * C.defC + q * C.defD := by
  induction q with
  | zero => simp [evn, tr, leak, defC]
  | succ q ih =>
    have h1 := C.leak_sup_le C.seed (C.tr (C.tr (C.evn (q + 1))))
    have h2 := C.leak_sq_le (C.evn (q + 1))
    have h3 : C.leak C.seed = C.defC := rfl
    rw [evn]
    push_cast
    linarith

/-- Step 3: the doubling step `s_{2q} ≥ 2 u_q - 2 γ(U_q) - e`. -/
theorem doubling_step (q : ℕ) :
    2 * rdim (C.evn q) - 2 * C.leak (C.evn q) - C.defE ≤ rdim (C.kry (2 * q)) := by
  rw [kry_two_mul]
  set U := C.evn q
  have h1 := rdim_sup_add_inf U (C.tr U)
  have h2 := rdim_sup_add_inf (U ⊓ C.parity) (C.tr U ⊓ C.tr C.parity)
  have h3 : rdim ((U ⊓ C.parity) ⊔ (C.tr U ⊓ C.tr C.parity)) ≤ rdim (U ⊔ C.tr U) :=
    rdim_mono (sup_le_sup inf_le_left inf_le_left)
  have h4 : rdim ((U ⊓ C.parity) ⊓ (C.tr U ⊓ C.tr C.parity)) ≤ C.defE :=
    rdim_mono (inf_le_inf inf_le_right inf_le_right)
  have h5 : rdim (C.tr U ⊓ C.tr C.parity) = rdim (U ⊓ C.parity) := by
    rw [tr, tr, ← Submodule.map_inf _ C.T.injective, rdim_map_equiv]
  have h6 : rdim (C.tr U) = rdim U := rdim_map_equiv _ _
  have h7 := rdim_sup_add_inf U C.parity
  unfold leak
  linarith

theorem kry_pow_bound (l : ℕ) : 2 ^ (l + 1) * C.sdim - 2 ^ (l + 1) * l * C.defA
      - 2 ^ (l + 1) * (l + 1) * C.defC - (2 ^ (l + 1) * (l - 1) + 2) * (C.defB + C.defD)
      - (2 ^ (l + 1) - 1) * C.defE ≤ rdim (C.kry (2 ^ (l + 1))) := by
  induction l with
  | zero =>
    have h1 := C.doubling_step 1
    have h2 := C.leak_evn 0
    have h3 : rdim (C.evn 1) = C.sdim := by simp [evn, tr, sdim]
    rw [h3] at h1
    norm_num at h1 h2 ⊢
    linarith
  | succ l ih =>
    obtain ⟨r, hr⟩ : ∃ r, 2 ^ (l + 1) = r + 1 := ⟨2 ^ (l + 1) - 1, by
      have := Nat.one_le_two_pow (n := l + 1); omega⟩
    have hr' : (2 : ℝ) ^ (l + 1) = r + 1 := by exact_mod_cast hr
    have h1 := C.doubling_step (2 ^ (l + 1))
    have h2 := C.leak_evn r
    have h3 := C.copy_bound r
    rw [show 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) by ring]
    rw [show (2 : ℝ) ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) by ring]
    rw [← hr] at h2 h3
    have hr'' : (r : ℝ) = 2 ^ (l + 1) - 1 := by linarith
    rw [hr''] at h2 h3
    push_cast
    generalize (2 : ℝ) ^ (l + 1) = x at *
    nlinarith

/-- **Proposition 1, eq. (p-bound).** The refined parity-dimension bound, for every `l ≥ 0`. -/
theorem parity_bound (l : ℕ) :
    2 ^ l * (C.sdim - l * C.defA) - 2 ^ l * (l + 1) * C.defC
      - (2 ^ l * (l - 1) + 1) * (C.defB + C.defD) - (2 ^ l - 1) * C.defE ≤ C.pdim := by
  have key (r : ℕ) : rdim (C.kry (r + 1)) ≤
      C.pdim + (r + 1) * (C.defA + C.defC) + r * (C.defB + C.defD) := by
    have h2 := C.leak_evn r
    have h3 := C.copy_bound r
    have h4 : rdim (C.evn (r + 1)) ≤ rdim (C.evn (r + 1) ⊔ C.parity) := rdim_mono le_sup_left
    unfold leak at h2; unfold pdim
    linarith
  cases l with
  | zero =>
    have := key 0
    have h3 : rdim (C.kry 1) = C.sdim := by simp [kry, tr, sdim]
    have h4 := C.leak_evn 0
    have h5 : rdim (C.evn 1) = C.sdim := by simp [evn, tr, sdim]
    have h6 : rdim (C.evn 1) ≤ rdim (C.evn 1 ⊔ C.parity) := rdim_mono le_sup_left
    unfold leak at h4
    norm_num at h4 ⊢
    unfold pdim
    linarith
  | succ l =>
    obtain ⟨r, hr⟩ : ∃ r, 2 ^ (l + 1) = r + 1 := ⟨2 ^ (l + 1) - 1, by
      have := Nat.one_le_two_pow (n := l + 1); omega⟩
    have hr' : (r : ℝ) = 2 ^ (l + 1) - 1 := by
      have : (2 : ℝ) ^ (l + 1) = r + 1 := by exact_mod_cast hr
      linarith
    have h1 := C.kry_pow_bound l
    have h2 := key r
    rw [← hr, hr'] at h2
    push_cast
    generalize (2 : ℝ) ^ (l + 1) = x at *
    nlinarith

/-- `D ≥ 2P - e`. -/
theorem two_parity_le : 2 * C.pdim - C.defE ≤ finrank K W := by
  have h1 := rdim_sup_add_inf C.parity (C.tr C.parity)
  have h2 : rdim (C.tr C.parity) = rdim C.parity := rdim_map_equiv _ _
  have h3 : rdim (C.parity ⊔ C.tr C.parity) ≤ finrank K W := by
    unfold rdim; exact_mod_cast Submodule.finrank_le _
  unfold pdim defE
  linarith

/-- **Proposition 1, eq. (d-bound).** The ambient-dimension bound, for every `L ≥ 1`. -/
theorem ambient_bound (L : ℕ) (hL : 1 ≤ L) :
    2 ^ L * C.sdim - 2 ^ L * (L - 1) * C.defA - 2 ^ L * L * C.defC
      - (2 ^ L * (L - 2) + 2) * (C.defB + C.defD) - (2 ^ L - 1) * C.defE
        ≤ 2 * C.pdim - C.defE ∧ 2 * C.pdim - C.defE ≤ finrank K W := by
  refine ⟨?_, C.two_parity_le⟩
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
  have h := C.parity_bound l
  rw [show (2 : ℝ) ^ (l + 1) = 2 * 2 ^ l by ring]
  push_cast
  generalize (2 : ℝ) ^ l = x at *
  nlinarith

/-- The defect coefficients in Proposition 1 are nonnegative. -/
theorem coeff_nonneg (l : ℕ) : (0 : ℝ) ≤ 2 ^ l * (l - 1) + 1 := by
  cases l with
  | zero => norm_num
  | succ l =>
    have : (0 : ℝ) ≤ 2 ^ (l + 1) * l := by positivity
    push_cast; linarith [show (2 : ℝ) ^ (l + 1) * (l + 1 - 1) = 2 ^ (l + 1) * l by ring]

end Config

end InfoTheory.PaperProofs.LinearRankEntropyRegionN6
