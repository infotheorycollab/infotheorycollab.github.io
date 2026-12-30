import InfoTheory.PaperProofs.PauliHashingGapSupport.BipartiteSpectral

/-!
# Support Restriction and Exact Spectral Expansions at `B` and `E`

Proves:
1. `relEntropyNat_support_restrict`: restricting a PSD matrix `V` and nonnegative diagonal `W`
   to the positive support `S = {i | 0 < w i}` preserves `relEntropyNat V W`.
2. `pauliBExt_expand`: `(B ⊗ id)(ρ) - π ⊗ σ = (1/2) ∑_{k≠0} λ_k (P_k ⊗ J_k)`.
3. Exact spectral expansions of `bkmForm` and `arithForm` at `B ⊗ id` and support-restricted
   `E ⊗ id` for diagonal full-rank `σ = diag(s)`.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-! ### Support restriction preserves `relEntropyNat` -/

/-- For a PSD matrix `V` and diagonal `W = diag(w)` (`w_i ≥ 0`), if `V` vanishes outside
`S = {i | 0 < w i}`, then `relEntropyNat V W` equals `relEntropyNat V_sub W_sub` on `Fin S.card`. -/
theorem relEntropyNat_support_restrict {d : ℕ} {V : Matrix (Fin d) (Fin d) ℂ} (hV : V.PosSemidef)
    (w : Fin d → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsupp : ∀ i j : Fin d, w i = 0 ∨ w j = 0 → V i j = 0) :
    let S := Finset.univ.filter (fun i : Fin d => 0 < w i)
    let e : Fin S.card ↪o Fin d := S.orderEmbOfFin rfl
    let V_sub : Matrix (Fin S.card) (Fin S.card) ℂ := Matrix.of fun a b => V (e a) (e b)
    let W_sub : Matrix (Fin S.card) (Fin S.card) ℂ := Matrix.diagonal (fun a => (w (e a) : ℂ))
    relEntropyNat V (Matrix.diagonal (fun i => (w i : ℂ))) = relEntropyNat V_sub W_sub := by
  intro S e V_sub W_sub
  let W : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => (w i : ℂ))
  have hWH : W.IsHermitian := by
    ext i j; by_cases h : i = j
    · subst h; simp [W]
    · simp [W, Matrix.conjTranspose_apply, h, Ne.symm h]
  have hWsubH : W_sub.IsHermitian := by
    ext a b; by_cases h : a = b
    · subst h; simp [W_sub]
    · simp [W_sub, Matrix.conjTranspose_apply, h, Ne.symm h]
  -- Define isometric embedding M : Fin d × Fin S.card → ℂ with M (e a) a = 1, 0 otherwise.
  let M : Matrix (Fin d) (Fin S.card) ℂ := Matrix.of fun i a => if i = e a then 1 else 0
  have hMHM : Mᴴ * M = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, M, Matrix.of_apply, Matrix.one_apply]
    have hterm : ∀ i : Fin d,
        star (if i = e a then (1 : ℂ) else 0) * (if i = e b then 1 else 0) =
        if i = e a ∧ a = b then 1 else 0 := by
      intro i
      by_cases ha : i = e a
      · by_cases hb : i = e b
        · have hab : a = b := e.injective (ha.symm.trans hb)
          simp [ha, hb, hab]
        · have hab : a ≠ b := fun h => hb (h ▸ ha)
          simp [ha, hb, hab]
      · simp [ha]
    simp_rw [hterm]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  have hV_eq : V = M * V_sub * Mᴴ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, M, V_sub, Matrix.of_apply]
    by_cases hi : 0 < w i
    · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      obtain ⟨a, ha⟩ : ∃ a : Fin S.card, e a = i := by
        have hmem : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hiS
        exact hmem
      by_cases hj : 0 < w j
      · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
        obtain ⟨b, hb⟩ : ∃ b : Fin S.card, e b = j := by
          have hmem : j ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hjS
          exact hmem
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · simp [ha, hb]
          · intro a' _ ha'
            have hne : i ≠ e a' := fun h => ha' (e.injective (ha.trans h)).symm
            simp [hne]
          · intro ha_abs; exact absurd (Finset.mem_univ a) ha_abs
        · intro b' _ hb'
          have hne : j ≠ e b' := fun h => hb' (e.injective (hb.trans h)).symm
          simp [hne]
        · intro hb_abs; exact absurd (Finset.mem_univ b) hb_abs
      · have hwj : w j = 0 := le_antisymm (not_lt.mp hj) (hw j)
        rw [hsupp i j (Or.inr hwj)]
        symm; refine Finset.sum_eq_zero fun b _ => ?_
        have hne : j ≠ e b := by
          intro h
          have hmem : e b ∈ S := by
            rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S rfl]; exact ⟨b, rfl⟩
          have hpos := (Finset.mem_filter.mp hmem).2
          rw [← h] at hpos; linarith
        simp [hne]
    · have hwi : w i = 0 := le_antisymm (not_lt.mp hi) (hw i)
      rw [hsupp i j (Or.inl hwi)]
      symm; refine Finset.sum_eq_zero fun b _ => ?_
      have h0 : ∑ x : Fin S.card, (if i = e x then (1 : ℂ) else 0) * V (e x) (e b) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        have hne : i ≠ e a := by
          intro h
          have hmem : e a ∈ S := by
            rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S rfl]; exact ⟨a, rfl⟩
          have hpos := (Finset.mem_filter.mp hmem).2
          rw [← h] at hpos; linarith
        simp [hne]
      rw [h0, zero_mul]
  -- V_sub is PosSemidef
  have hVsub_psd : V_sub.PosSemidef := by
    have heq : V_sub = Mᴴ * V * M := by
      rw [hV_eq]; simp only [Matrix.mul_assoc]; rw [hMHM, Matrix.mul_one, ← Matrix.mul_assoc, hMHM, Matrix.one_mul]
    rw [heq]
    simpa [Matrix.conjTranspose_conjTranspose] using hV.conjTranspose_mul_mul_same M
  -- Prove vnEntropyNat V = vnEntropyNat V_sub via √V_sub and vnEntropyNat_mul_conjTranspose_eq_conjTranspose_mul!
  have hS_eq : vnEntropyNat V = vnEntropyNat V_sub := by
    let R := matSqrt V_sub
    have hRH : R.IsHermitian := by
      unfold R matSqrt
      rw [dite_eq_left hVsub_psd.isHermitian]
      set U : Matrix (Fin S.card) (Fin S.card) ℂ :=
        (hVsub_psd.isHermitian.eigenvectorUnitary : Matrix (Fin S.card) (Fin S.card) ℂ)
      set D : Matrix (Fin S.card) (Fin S.card) ℂ :=
        Matrix.diagonal (fun a => ((Real.sqrt (max (hVsub_psd.isHermitian.eigenvalues a) 0) : ℝ) : ℂ))
      have hD : D.IsHermitian := by
        ext a b; by_cases h : a = b
        · subst h; simp [D]
        · simp [D, Matrix.conjTranspose_apply, h, Ne.symm h]
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hD.eq, Matrix.mul_assoc]
    have hRR : R * R = V_sub := by
      unfold R matSqrt
      rw [dite_eq_left hVsub_psd.isHermitian]
      set U : Matrix (Fin S.card) (Fin S.card) ℂ :=
        (hVsub_psd.isHermitian.eigenvectorUnitary : Matrix (Fin S.card) (Fin S.card) ℂ)
      have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hVsub_psd.isHermitian.eigenvectorUnitary.2
      set D := Matrix.diagonal (fun a => ((Real.sqrt (max (hVsub_psd.isHermitian.eigenvalues a) 0) : ℝ) : ℂ))
      have hDD : D * D = Matrix.diagonal (fun a => (hVsub_psd.isHermitian.eigenvalues a : ℂ)) := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext a
        have hnn : 0 ≤ hVsub_psd.isHermitian.eigenvalues a := hVsub_psd.eigenvalues_nonneg a
        rw [max_eq_left hnn, ← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
      have hspec : V_sub = U * Matrix.diagonal (fun a => (hVsub_psd.isHermitian.eigenvalues a : ℂ)) * Uᴴ := by
        have h := hVsub_psd.isHermitian.spectral_theorem
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
          RCLike.ofReal_eq_complex_ofReal] using h
      calc (U * D * Uᴴ) * (U * D * Uᴴ)
          = U * D * (Uᴴ * U) * D * Uᴴ := by simp [Matrix.mul_assoc]
        _ = U * (D * D) * Uᴴ := by rw [hU'U]; simp [Matrix.mul_assoc]
        _ = V_sub := by rw [hDD, ← hspec]
    have hV_MR : V = (M * R) * (M * R)ᴴ := by
      rw [Matrix.conjTranspose_mul, hRH.eq, Matrix.mul_assoc, ← Matrix.mul_assoc R, hRR,
        ← Matrix.mul_assoc, ← hV_eq]
    have hVsub_MR : V_sub = (M * R)ᴴ * (M * R) := by
      rw [Matrix.conjTranspose_mul, hRH.eq, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ, hMHM,
        Matrix.one_mul, hRR]
    rw [hV_MR, hVsub_MR]
    exact vnEntropyNat_mul_conjTranspose_eq_conjTranspose_mul (M * R)
  -- For any diagonal Hermitian matrix D = diag(f), the linear trace term in relEntropyNat V D
  -- equals ∑_i (V i i).re * log(f i).
  have hlin_diag : ∀ {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (f : Fin k → ℝ)
      (hD : (Matrix.diagonal (fun i => (f i : ℂ))).IsHermitian),
      (∑ i : Fin k, (((hD.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)ᴴ * A *
        (hD.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)) i i).re * Real.log (hD.eigenvalues i)) =
      ∑ i : Fin k, (A i i).re * Real.log (f i) := by
    intro k A f hD
    let U : Matrix (Fin k) (Fin k) ℂ := hD.eigenvectorUnitary
    have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hD.eigenvectorUnitary.2
    have hU'U : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hD.eigenvectorUnitary.2
    have hspec : Matrix.diagonal (fun i => (f i : ℂ)) =
        U * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * Uᴴ := by
      have h := hD.spectral_theorem
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
        RCLike.ofReal_eq_complex_ofReal] using h
    have hinter : Matrix.diagonal (fun i => (f i : ℂ)) * U =
        U * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) := by
      calc Matrix.diagonal (fun i => (f i : ℂ)) * U
          = U * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) * (Uᴴ * U) := by
            conv_lhs => rw [hspec]
            rw [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun i => (hD.eigenvalues i : ℂ)) := by rw [hU'U, Matrix.mul_one]
    have hU_zero : ∀ i j : Fin k, f i ≠ hD.eigenvalues j → U i j = 0 := by
      intro i j hne
      have hij := congrFun (congrFun hinter i) j
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
      have hsub : ((f i : ℂ) - (hD.eigenvalues j : ℂ)) * U i j = 0 := by linear_combination hij
      have hneC : (f i : ℂ) - (hD.eigenvalues j : ℂ) ≠ 0 := fun h =>
        hne (Complex.ofReal_injective (sub_eq_zero.mp h))
      exact (mul_eq_zero.mp hsub).resolve_left hneC
    have hinter_log : Matrix.diagonal (fun i => (Real.log (f i) : ℂ)) * U =
        U * Matrix.diagonal (fun i => (Real.log (hD.eigenvalues i) : ℂ)) := by
      ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases h : f i = hD.eigenvalues j
      · rw [h]; ring
      · simp [hU_zero i j h]
    have htr : ((Uᴴ * A * U) * Matrix.diagonal (fun i => (Real.log (hD.eigenvalues i) : ℂ))).trace =
        (A * Matrix.diagonal (fun i => (Real.log (f i) : ℂ))).trace := by
      calc ((Uᴴ * A * U) * Matrix.diagonal (fun i => (Real.log (hD.eigenvalues i) : ℂ))).trace
          = (Uᴴ * A * (U * Matrix.diagonal (fun i => (Real.log (hD.eigenvalues i) : ℂ)))).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Uᴴ * A * (Matrix.diagonal (fun i => (Real.log (f i) : ℂ)) * U)).trace := by
            rw [← hinter_log]
        _ = ((Uᴴ * A * Matrix.diagonal (fun i => (Real.log (f i) : ℂ))) * U).trace := by
            simp only [Matrix.mul_assoc]
        _ = (U * (Uᴴ * A * Matrix.diagonal (fun i => (Real.log (f i) : ℂ)))).trace :=
            Matrix.trace_mul_comm _ _
        _ = ((U * Uᴴ) * (A * Matrix.diagonal (fun i => (Real.log (f i) : ℂ)))).trace := by
            simp only [Matrix.mul_assoc]
        _ = (A * Matrix.diagonal (fun i => (Real.log (f i) : ℂ))).trace := by rw [hUU, Matrix.one_mul]
    have hre := congrArg Complex.re htr
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, Complex.re_sum] at hre
    have hconv : ∀ (B : Matrix (Fin k) (Fin k) ℂ) (g : Fin k → ℝ),
        (∑ i : Fin k, (B i i * (g i : ℂ)).re) = ∑ i : Fin k, (B i i).re * g i := fun B g =>
      Finset.sum_congr rfl fun i _ => by simp [Complex.mul_re]
    rw [hconv, hconv] at hre
    exact hre
  unfold relEntropyNat
  rw [dite_eq_left hWH, dite_eq_left hWsubH, hS_eq, hlin_diag V w hWH, hlin_diag V_sub (fun a => w (e a)) hWsubH]
  congr 1
  -- ∑_{i : Fin d} (V i i).re * log(w i) = ∑_{a : Fin S.card} (V (e a) (e a)).re * log(w (e a))
  have hsplit : ∑ i : Fin d, (V i i).re * Real.log (w i) =
      ∑ i ∈ S, (V i i).re * Real.log (w i) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
    have hwi : w i = 0 := by
      have hnot : ¬ 0 < w i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact le_antisymm (not_lt.mp hnot) (hw i)
    simp [hwi]
  rw [hsplit]
  symm
  refine Finset.sum_nbij (fun a => e a) ?_ ?_ ?_ ?_
  · intro a _; rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin S rfl]; exact ⟨a, rfl⟩
  · intro a₁ _ a₂ _ h; exact e.injective h
  · intro i hi
    have hmem : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hi
    rcases hmem with ⟨a, rfl⟩
    exact ⟨a, Finset.mem_univ a, rfl⟩
  · intro a _; rfl

/-! ### Exact spectral expansions at `B ⊗ id` and `E ⊗ id` -/

/-- Exact action of `B ⊗ id` on `ρ`:
`(B ⊗ id)(ρ) - π ⊗ σ = (1/2) ∑_{k : Fin 3} λ_{k+1} (P_{k+1} ⊗ J_{k+1})`. -/
theorem pauliBExt_sub_target_eq {p : Fin 4 → ℝ} (hp_sum : ∑ i : Fin 4, p i = 1)
    {m : ℕ} (ρ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    pauliBExt p m ρ - kronMat maxMixed2 (partialTraceA ρ) =
      ((1 / 2 : ℝ) : ℂ) • ∑ k : Fin 3,
        (pauliMultiplier p k.succ : ℂ) • kronMat (pauliMat k.succ) (pauliModeBlock ρ k.succ) := by
  have hB_expand : pauliBExt p m ρ =
      ((1 / 2 : ℝ) : ℂ) • ∑ k : Fin 4,
        (pauliMultiplier p k : ℂ) • kronMat (pauliMat k) (pauliModeBlock ρ k) := by
    unfold pauliBExt
    conv_lhs => rw [bipartite_pauli_expand ρ]
    simp_rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul,
      kronMat_mul, Matrix.one_mul, Matrix.mul_one, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsum_k : ∑ i : Fin 4, (p i : ℂ) • (((1 / 2 : ℝ) : ℂ) •
        kronMat (pauliMat i * pauliMat k * pauliMat i) (pauliModeBlock ρ k)) =
        ((1 / 2 : ℝ) : ℂ) • kronMat (pauliB p (pauliMat k)) (pauliModeBlock ρ k) := by
      ext r c
      simp only [pauliB, kronMat, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum_k, pauliB_pauliMat hp_sum k]
    ext r c; simp [kronMat]; ring
  rw [hB_expand, Fin.sum_univ_succ]
  have h0 : ((1 / 2 : ℝ) : ℂ) • ((pauliMultiplier p 0 : ℂ) •
      kronMat (pauliMat 0) (pauliModeBlock ρ 0)) = kronMat maxMixed2 (partialTraceA ρ) := by
    have hJ0 : pauliModeBlock ρ 0 = partialTraceA ρ := by
      ext j l
      simp [pauliModeBlock, partialTraceA, pauliMat, pauliI, kronMat_one, Matrix.one_mul,
        Fin.sum_univ_two]
    rw [hJ0]
    ext r c; simp [pauliMultiplier, pauliMat, pauliI, maxMixed2, kronMat]; ring
  rw [smul_add, h0, add_sub_cancel_left]

/-- Exact BKM and arithmetic quadratic forms at `B ⊗ id` for diagonal full-rank marginal `σ = diag(s)`. -/
theorem forms_pauliBExt_diag {p : Fin 4 → ℝ} (hp_sum : ∑ i : Fin 4, p i = 1)
    {m : ℕ} (ρ : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (s : Fin m → ℝ) (hs_pos : ∀ j, 0 < s j)
    (hmarg : partialTraceA ρ = Matrix.diagonal (fun j => (s j : ℂ))) :
    let W_B := kronMat maxMixed2 (partialTraceA ρ)
    let J_B := pauliBExt p m ρ - W_B
    bkmFormMat W_B J_B =
      ∑ k : Fin 3, pauliMultiplier p k.succ ^ 2 *
        ∑ j : Fin m, ∑ l : Fin m,
          Complex.normSq (pauliModeBlock ρ k.succ j l) * logDivDiff (s j) (s l) ∧
    arithFormMat W_B J_B =
      ∑ k : Fin 3, pauliMultiplier p k.succ ^ 2 *
        ∑ j : Fin m, ∑ l : Fin m,
          Complex.normSq (pauliModeBlock ρ k.succ j l) * (2 / (s j + s l)) := by
  intro W_B J_B
  by_cases hm0 : m = 0
  · subst hm0
    have hW0 : W_B = 0 := by ext i; exact Fin.elim0 i
    simp [bkmFormMat, arithFormMat, bkmForm, arithForm, hW0]
  have hm : 0 < m := Nat.pos_of_ne_zero hm0
  let wB : Fin (2 * m) → ℝ := fun idx => s ⟨idx.1 % m, Nat.mod_lt _ hm⟩ / 2
  have hwB_pos : ∀ idx, 0 < wB idx := fun idx => half_pos (hs_pos _)
  have hWB_diag : W_B = Matrix.diagonal (fun idx => (wB idx : ℂ)) := by
    ext r c
    simp only [W_B, hmarg, kronMat, maxMixed2, Matrix.of_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul, wB]
    by_cases hrc : r = c
    · subst hrc; simp; ring
    · simp only [hrc, ↓reduceIte]
      by_cases hdiv : r.1 / m = c.1 / m
      · have hmod : r.1 % m ≠ c.1 % m := by
          intro hmod; apply hrc; ext
          have hr := Nat.div_add_mod r.1 m
          have hc := Nat.div_add_mod c.1 m
          rw [hdiv, hmod] at hr
          linarith
        have hfin : (⟨r.1 % m, Nat.mod_lt _ hm⟩ : Fin m) ≠ ⟨c.1 % m, Nat.mod_lt _ hm⟩ :=
          fun h => hmod (congrArg Fin.val h)
        simp [hfin]
      · have hfin : (⟨r.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin 2) ≠
            ⟨c.1 / m, Nat.div_lt_of_lt_mul (by omega)⟩ :=
          fun h => hdiv (congrArg Fin.val h)
        simp [hfin]
  have hforms := bkmFormMat_arithFormMat_diag wB hwB_pos J_B
  rw [← hWB_diag] at hforms
  rw [hforms.1, hforms.2]
  -- Pauli Frobenius orthogonality for 2×2 traceless combination:
  -- ∑_{a,b : Fin 2} |(1/2) ∑_{k : Fin 3} c_k (P_{k+1})_{ab}|^2 = (1/2) ∑_{k : Fin 3} |c_k|^2
  have hpauli_frob : ∀ c : Fin 3 → ℂ,
      ∑ a : Fin 2, ∑ b : Fin 2,
        Complex.normSq (((1 / 2 : ℝ) : ℂ) * ∑ k : Fin 3, c k * pauliMat k.succ a b) =
      (1 / 2 : ℝ) * ∑ k : Fin 3, Complex.normSq (c k) := by
    intro c
    simp_rw [Fin.sum_univ_two, Fin.sum_univ_three]
    have hs0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
    have hs1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
    have hs2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
    simp only [hs0, hs1, hs2, pauliMat, pauliX, pauliZ, pauliY,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
      Complex.one_im, Complex.zero_re, Complex.zero_im, Complex.neg_re, Complex.neg_im]
    ring
  -- General reindexing for any weight φ(x, y) homogeneous of degree -1 (φ(x/2, y/2) = 2 φ(x, y)):
  have hgen : ∀ φ : ℝ → ℝ → ℝ,
      (∀ x y, 0 < x → 0 < y → φ (x / 2) (y / 2) = 2 * φ x y) →
      ∑ r : Fin (2 * m), ∑ c : Fin (2 * m), Complex.normSq (J_B r c) * φ (wB r) (wB c) =
      ∑ k : Fin 3, pauliMultiplier p k.succ ^ 2 *
        ∑ j : Fin m, ∑ l : Fin m, Complex.normSq (pauliModeBlock ρ k.succ j l) * φ (s j) (s l) := by
    intro φ hhom
    let e : Fin 2 × Fin m ≃ Fin (2 * m) := finProdFinEquiv
    have hreidx : ∀ f : Fin (2 * m) → ℝ,
        ∑ idx : Fin (2 * m), f idx =
        ∑ a : Fin 2, ∑ j : Fin m, f ⟨a.1 * m + j.1, by nlinarith [a.2, j.2]⟩ := by
      intro f
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
      congr 1; ext; simp [e, finProdFinEquiv]; ring
    have hdivmod : ∀ (a : Fin 2) (j : Fin m),
        (a.1 * m + j.1) / m = a.1 ∧ (a.1 * m + j.1) % m = j.1 := by
      intro a j
      constructor
      · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.2, zero_add]
      · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
    rw [hreidx]
    simp_rw [hreidx]
    -- Move ∑ a, ∑ b inside ∑ j, ∑ l
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext j; arg 2; ext a; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    have hinner : ∀ j l : Fin m,
        ∑ a : Fin 2, ∑ b : Fin 2,
          Complex.normSq (J_B ⟨a.1 * m + j.1, by nlinarith [a.2, j.2]⟩
                              ⟨b.1 * m + l.1, by nlinarith [b.2, l.2]⟩) *
            φ (wB ⟨a.1 * m + j.1, by nlinarith [a.2, j.2]⟩)
              (wB ⟨b.1 * m + l.1, by nlinarith [b.2, l.2]⟩) =
        ∑ k : Fin 3, pauliMultiplier p k.succ ^ 2 *
          Complex.normSq (pauliModeBlock ρ k.succ j l) * φ (s j) (s l) := by
      intro j l
      have hwj : ∀ a : Fin 2, wB ⟨a.1 * m + j.1, by nlinarith [a.2, j.2]⟩ = s j / 2 := fun a => by
        simp [wB, (hdivmod a j).2]
      have hwl : ∀ b : Fin 2, wB ⟨b.1 * m + l.1, by nlinarith [b.2, l.2]⟩ = s l / 2 := fun b => by
        simp [wB, (hdivmod b l).2]
      have hJ_ent : ∀ a b : Fin 2,
          J_B ⟨a.1 * m + j.1, by nlinarith [a.2, j.2]⟩
              ⟨b.1 * m + l.1, by nlinarith [b.2, l.2]⟩ =
          ((1 / 2 : ℝ) : ℂ) * ∑ k : Fin 3,
            ((pauliMultiplier p k.succ : ℂ) * pauliModeBlock ρ k.succ j l) * pauliMat k.succ a b := by
        intro a b
        change (pauliBExt p m ρ - kronMat maxMixed2 (partialTraceA ρ)) _ _ = _
        rw [pauliBExt_sub_target_eq hp_sum ρ]
        simp only [Matrix.smul_apply, Matrix.sum_apply, kronMat, Matrix.of_apply, smul_eq_mul,
          (hdivmod a j).1, (hdivmod a j).2, (hdivmod b l).1, (hdivmod b l).2]
        congr 1; refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hwj, hwl, hhom (s j) (s l) (hs_pos j) (hs_pos l), hJ_ent, ← Finset.sum_mul,
        hpauli_frob]
      rw [mul_assoc, mul_left_comm (1 / 2 : ℝ), ← mul_assoc (1 / 2 : ℝ) 2,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.normSq_mul, Complex.normSq_ofReal, ← sq]
    simp_rw [hinner]
    conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => by ring
  constructor
  · unfold bkmForm
    exact hgen logDivDiff (fun x y hx hy => by
      by_cases hxy : x = y
      · subst hxy
        simp only [logDivDiff, ↓reduceIte]
        field_simp [hx.ne']
      · have h2 : x / 2 ≠ y / 2 := fun h => hxy (by linarith)
        simp only [logDivDiff, hxy, h2, ↓reduceIte]
        rw [Real.log_div hx.ne' (by norm_num), Real.log_div hy.ne' (by norm_num)]
        have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
        field_simp [hsub]; ring)
  · unfold arithForm
    have h := hgen (fun x y => 2 / (x + y)) (fun x y hx hy => by
      have hxy : x + y ≠ 0 := by linarith
      field_simp [hxy])
    rw [← h]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring

end

end InfoTheory.PaperProofs.PauliHashingGap
