import InfoTheory.PaperProofs.CodedMatrixMultRecoveryThresholdSupport.CitedInputs

/-!
# Theorem 3: exact small-`N` thresholds and the `8 → 9` phase transition for `(2,2,2)`

Cited inputs (see `CitedInputs.lean`): `BilinearRank222GeSeven F` (Winograd; Hopcroft–Kerr) and
`DeGrooteUniqueness F` (de Groote 1978).  From them we prove `Rank7Rigidity222 F`: every rank-`≤ 1`
tensor in the pair span of a rank-`7` algorithm is a multiple of one of its seven products
(transport of Lemma 2 through `g₁ ⊗ g₂`, a slot permutation and rescalings).

* `theorem_3a_optThresholdFinite_ge_eight`: `K*_F(2,2,2;N) ≥ 8` for all `N ≥ 8`, every field.
* `theorem_3a_kstar_eight`: `K*_F(2,2,2;8) = 8`.
* `theorem_3b_kstar_nine`: `K*_F(2,2,2;9) = 8` for `char F ∉ {2,3}`.
* `theorem_3_phase_transition`: an `N_max ∈ [9,126]` with `K*_F(2,2,2;N) = 8` for
  `8 ≤ N ≤ N_max` and `= 9` for `N > N_max` (infinite `F`, `char F ∉ {2,3}`).
* `remark_finite_field_222`: `K*_{F_q}(2,2,2;N) = 9` whenever `127 ≤ N ≤ q`.
-/

namespace InfoTheory.PaperProofs.CodedMatrixMultRecoveryThreshold

open Matrix

section Transport

variable {F : Type*} [Field F]

lemma workerTensor_smul_smul (c d : F) (P Q : Matrix (Fin 2) (Fin 2) F) :
    workerTensor (c • P) (d • Q) = (c * d) • workerTensor P Q := by
  ext i j; simp [workerTensor]; ring

lemma workerTensor_sum_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → F) (P : ι → Matrix (Fin 2) (Fin 2) F) (y : κ → F) (Q : κ → Matrix (Fin 2) (Fin 2) F) :
    workerTensor (∑ a, x a • P a) (∑ b, y b • Q b) =
      ∑ a, ∑ b, (x a * y b) • workerTensor (P a) (Q b) := by
  ext i j
  simp only [workerTensor, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma mat22_decomp (P : Matrix (Fin 2) (Fin 2) F) :
    P = ∑ a : Fin 2 × Fin 2, P a.1 a.2 • Matrix.single a.1 a.2 (1 : F) := by
  ext i j
  rw [Matrix.sum_apply, Fintype.sum_eq_single (i, j)]
  · simp [Matrix.single_apply]
  · intro a ha
    simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    rw [if_neg (fun h => ha (Prod.ext h.1 h.2)), mul_zero]

lemma single22_apply (x y : Fin 2 × Fin 2) :
    Matrix.single x.1 x.2 (1 : F) y.1 y.2 = if x = y then 1 else 0 := by
  by_cases hxy : x = y
  · subst hxy; simp [Matrix.single_apply]
  · rw [Matrix.single_apply, if_neg (fun h => hxy (Prod.ext h.1 h.2)), if_neg hxy]

lemma tensor22_decomp (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) F) :
    M = ∑ a, ∑ b, M a b • workerTensor (Matrix.single a.1 a.2 (1 : F))
      (Matrix.single b.1 b.2 (1 : F)) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, workerTensor, Matrix.of_apply, single22_apply,
    smul_eq_mul]
  rw [Fintype.sum_eq_single i]
  · rw [Fintype.sum_eq_single j]
    · simp
    · intro b hb; simp [hb]
  · intro a ha
    exact Finset.sum_eq_zero fun b _ => by simp [ha]

/-- `g ⊗ h` acting on `F^{2×2} ⊗ F^{2×2}`. -/
noncomputable def tensorMap (g h : Matrix (Fin 2) (Fin 2) F ≃ₗ[F] Matrix (Fin 2) (Fin 2) F) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) F →ₗ[F] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) F where
  toFun M := ∑ a, ∑ b, M a b •
    workerTensor (g (Matrix.single a.1 a.2 1)) (h (Matrix.single b.1 b.2 1))
  map_add' M N := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

lemma tensorMap_workerTensor (g h : Matrix (Fin 2) (Fin 2) F ≃ₗ[F] Matrix (Fin 2) (Fin 2) F)
    (P Q : Matrix (Fin 2) (Fin 2) F) :
    tensorMap g h (workerTensor P Q) = workerTensor (g P) (h Q) := by
  conv_rhs => rw [mat22_decomp P, mat22_decomp Q]
  rw [map_sum, map_sum]
  simp only [map_smul]
  rw [workerTensor_sum_sum]
  rfl

lemma tensorMap_symm_apply (g h : Matrix (Fin 2) (Fin 2) F ≃ₗ[F] Matrix (Fin 2) (Fin 2) F)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) F) :
    tensorMap g.symm h.symm (tensorMap g h M) = M := by
  conv_lhs => rw [tensor22_decomp M]
  simp only [map_sum, map_smul, tensorMap_workerTensor, LinearEquiv.symm_apply_apply]
  exact (tensor22_decomp M).symm

lemma tensorMap_injective (g h : Matrix (Fin 2) (Fin 2) F ≃ₗ[F] Matrix (Fin 2) (Fin 2) F) :
    Function.Injective (tensorMap g h) := fun M N hMN => by
  rw [← tensorMap_symm_apply g h M, hMN, tensorMap_symm_apply]

/-- Rank-1 rigidity for every ordered pair of distinct slots of Strassen's algorithm. -/
lemma strassen_rigidity_pair (a b : Fin 3) (hab : a ≠ b) (c : Fin 7 → F)
    (h : IsRankLeOne (∑ k, c k • workerTensor (strassenSlot (F := F) a k) (strassenSlot b k))) :
    ∃ k0 : Fin 7, ∀ k, k ≠ k0 → c k = 0 := by
  have hswap : ∀ P Q : Fin 7 → Matrix (Fin 2) (Fin 2) F,
      IsRankLeOne (∑ k, c k • workerTensor (Q k) (P k)) →
        IsRankLeOne (∑ k, c k • workerTensor (P k) (Q k)) := by
    rintro P Q ⟨A, B, hAB⟩
    refine ⟨B, A, ?_⟩
    ext i j
    have := congr_fun (congr_fun hAB j) i
    simp only [Matrix.sum_apply, Matrix.smul_apply, workerTensor, Matrix.of_apply,
      smul_eq_mul] at this ⊢
    rw [show ∑ k, c k * (P k i.1 i.2 * Q k j.1 j.2) = ∑ k, c k * (Q k j.1 j.2 * P k i.1 i.2) from
      Finset.sum_congr rfl fun _ _ => by ring, this]
    ring
  fin_cases a <;> fin_cases b
  · exact absurd rfl hab
  · exact lemma_2_strassen_rigidity_XY c h
  · exact lemma_2_strassen_rigidity_ZX c (hswap strassenZ strassenX h)
  · exact lemma_2_strassen_rigidity_XY c (hswap strassenX strassenY h)
  · exact absurd rfl hab
  · exact lemma_2_strassen_rigidity_YZ c h
  · exact lemma_2_strassen_rigidity_ZX c h
  · exact lemma_2_strassen_rigidity_YZ c (hswap strassenY strassenZ h)
  · exact absurd rfl hab

end Transport

section Theorem3

variable {F : Type*} [Field F]

/-- Consequence of the cited inputs used in Theorem 3(a) (proved in
`rank7Rigidity222_of_cited` below): no `6`-worker scheme has threshold `6` (`R_F(2,2,2) ≥ 7`),
and for every `7`-worker scheme of threshold `7` (a rank-`7` algorithm) the only rank-`≤ 1`
tensors in `span{M_1, …, M_7}` are multiples of the `M_i`. -/
def Rank7Rigidity222 (F : Type*) [Field F] : Prop :=
  (∀ S : LinearCodedScheme F 2 2 2 6, ¬ S.HasRecoveryThreshold 6) ∧
  (∀ S : LinearCodedScheme F 2 2 2 7, S.HasRecoveryThreshold 7 →
    ∀ (A B : Matrix (Fin 2) (Fin 2) F),
      workerTensor A B ∈ S.globalSpan →
      ∃ (i : Fin 7) (c : F), workerTensor A B = c • S.tensor i)

/-- **Theorem 3(a)** (modulo cited de Groote uniqueness + `R_F(2,2,2) = 7`):
Over every field `F`, for every `N ≥ 8`, `K*_F(2, 2, 2; N) ≥ 8`.
In particular, `K*_F(2, 2, 2; 8) = 8`. -/
theorem theorem_3a_optThresholdFinite_ge_eight_of_rigidity (hDG : Rank7Rigidity222 F)
    {N : ℕ} (hN : 8 ≤ N) :
    (8 : ℕ∞) ≤ optThresholdFinite F 2 2 2 N := by
  apply le_optThresholdFinite_of_no_scheme (B := 8)
  intro K hK S hS
  -- If `K ≤ 6`, restrict to 6 workers and contradict `R_F(2,2,2) ≥ 7`.
  by_cases hK6 : K ≤ 6
  · exact hDG.1 (S.restrict (Fin.castLEEmb (by omega)))
      ((hS.mono_K hK6 (by omega)).restrict _ le_rfl)
  · -- So `K = 7`. Restrict to 8 workers, where `dim L ≤ 7` by Lemma 1(a).
    have hK7 : K = 7 := by omega
    subst hK7
    let S8 := S.restrict (Fin.castLEEmb hN)
    have hS8 : S8.HasRecoveryThreshold 7 := hS.restrict _ (by omega)
    let S7 := S8.restrict (Fin.castLEEmb (by omega : 7 ≤ 8))
    have hS7 : S7.HasRecoveryThreshold 7 := hS8.restrict _ le_rfl
    -- `S7.tensor` are linearly independent (otherwise 6 of them span `𝒲`).
    have hdim_L8 : Module.finrank F S8.globalSpan ≤ 7 :=
      lemma_1a_dim_collapse (by omega) (by omega) (by omega) S8 hS8
    have hL7_le_L8 : S7.globalSpan ≤ S8.globalSpan := by
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨Fin.castLE (by omega) i, rfl⟩
    have hdim_L7_ge7 : 7 ≤ Module.finrank F S7.globalSpan := by
      by_contra hlt
      push Not at hlt
      -- Since `finrank S7.globalSpan ≤ 6`, some `i0 : Fin 7` lies in the span of the other 6.
      have hdep : ¬ LinearIndependent F S7.tensor := by
        intro hind
        have h := finrank_span_eq_card hind
        change Module.finrank F S7.globalSpan = Fintype.card (Fin 7) at h
        simp at h; omega
      rw [Fintype.linearIndependent_iff] at hdep
      push Not at hdep
      obtain ⟨g, hg_sum, i0, hi0⟩ := hdep
      let ι6 : Fin 6 ↪ Fin 7 := Fin.succAboveEmb i0
      have hS6 : (S7.restrict ι6).HasRecoveryThreshold 6 := by
        refine ⟨le_rfl, fun T hT => ?_⟩
        have hTuniv : T = Finset.univ := Finset.eq_univ_of_card T (by simpa using hT)
        rw [hTuniv]
        refine (hS7.2 Finset.univ (by simp)).trans ?_
        rw [LinearCodedScheme.subsetSpan, Submodule.span_le]
        rintro _ ⟨j, _, rfl⟩
        by_cases hj : j = i0
        · subst hj
          have hmem_i0 : S7.tensor j =
              (-(g j)⁻¹) • ∑ k ∈ Finset.univ.erase j, g k • S7.tensor k := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hg_sum
            have h1 : g j • S7.tensor j = -(∑ k ∈ Finset.univ.erase j, g k • S7.tensor k) :=
              eq_neg_of_add_eq_zero_left hg_sum
            calc S7.tensor j = ((g j)⁻¹ * g j) • S7.tensor j := by rw [inv_mul_cancel₀ hi0, one_smul]
              _ = (g j)⁻¹ • (g j • S7.tensor j) := by rw [mul_smul]
              _ = (-(g j)⁻¹) • ∑ k ∈ Finset.univ.erase j, g k • S7.tensor k := by
                rw [h1, smul_neg, neg_smul]
          rw [hmem_i0]
          refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _ ?_)
          have hkne : k ≠ j := (Finset.mem_erase.mp hk).1
          obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hkne
          exact Submodule.subset_span ⟨r, Finset.mem_univ r, by simp [LinearCodedScheme.restrict, LinearCodedScheme.tensor, ι6, hr]⟩
        · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hj
          exact Submodule.subset_span ⟨r, Finset.mem_univ r, by simp [LinearCodedScheme.restrict, LinearCodedScheme.tensor, ι6, hr]⟩
      exact hDG.1 (S7.restrict ι6) hS6
    -- Therefore `S7.globalSpan = S8.globalSpan`, so `M_8 ∈ S7.globalSpan`!
    have hL7_eq_L8 : S7.globalSpan = S8.globalSpan :=
      Submodule.eq_of_le_of_finrank_eq hL7_le_L8 (by
        have hle := Submodule.finrank_mono hL7_le_L8
        omega)
    have hM8_mem : S8.tensor 7 ∈ S7.globalSpan := by
      rw [hL7_eq_L8]; exact Submodule.subset_span ⟨7, rfl⟩
    -- By de Groote rigidity, `M_8 = c • M_i` for some `i : Fin 7`.
    obtain ⟨i0, c0, hM8_eq⟩ := hDG.2 S7 hS7 (S8.X 7) (S8.Y 7) hM8_mem
    -- Replace one worker `j0 ≠ i0` in `{0..6}` by worker `7`: the resulting 7-subset has
    -- `M_7 = c0 • M_{i0}`, so its 6 other workers already span `𝒲`!
    let j0 : Fin 7 := if i0 = 0 then 1 else 0
    have hj0_ne : j0 ≠ i0 := by
      dsimp only [j0]; split_ifs with h
      · subst h; decide
      · exact Ne.symm h
    let S6_sub : Fin 6 ↪ Fin 7 := Fin.succAboveEmb j0
    have hS6_rec : (S7.restrict S6_sub).HasRecoveryThreshold 6 := by
      refine ⟨le_rfl, fun T hT => ?_⟩
      have hTuniv : T = Finset.univ := Finset.eq_univ_of_card T (by simpa using hT)
      rw [hTuniv]
      let T7 : Finset (Fin 8) := Finset.univ.erase (Fin.castLE (by omega) j0)
      have hT7_card : T7.card = 7 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      refine (hS8.2 T7 hT7_card).trans ?_
      rw [LinearCodedScheme.subsetSpan, Submodule.span_le]
      rintro _ ⟨k, hk, rfl⟩
      have hk_ne : k ≠ Fin.castLE (by omega) j0 := (Finset.mem_erase.mp hk).1
      have hin_S6 : ∀ m : Fin 7, m ≠ j0 → S7.tensor m ∈ (S7.restrict S6_sub).subsetSpan Finset.univ := by
        intro m hm
        obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hm
        exact Submodule.subset_span ⟨r, Finset.mem_univ r, by simp [LinearCodedScheme.restrict, LinearCodedScheme.tensor, S6_sub, hr]⟩
      by_cases hk7 : k = 7
      · subst hk7
        change workerTensor (S8.X 7) (S8.Y 7) ∈ _
        rw [hM8_eq]
        exact Submodule.smul_mem _ _ (hin_S6 i0 hj0_ne.symm)
      · have hk_lt : k.val < 7 := by omega
        let m : Fin 7 := ⟨k.val, hk_lt⟩
        have hm_ne : m ≠ j0 := fun h => hk_ne (Fin.ext (by simpa [m] using congr_arg Fin.val h))
        have hEq : S8.tensor k = S7.tensor m := rfl
        rw [hEq]
        exact hin_S6 m hm_ne
    exact hDG.1 (S7.restrict S6_sub) hS6_rec

/-- **Theorem 3(a) exact value at `N = 8`**: `K*_F(2, 2, 2; 8) = 8`. -/
theorem theorem_3a_kstar_eight_of_rigidity (hDG : Rank7Rigidity222 F) :
    optThresholdFinite F 2 2 2 8 = 8 :=
  le_antisymm optThresholdFinite_222_eight_le (theorem_3a_optThresholdFinite_ge_eight_of_rigidity hDG le_rfl)

/-- **Theorem 3(b) exact value at `N = 9`**: for `char(F) ∉ {2, 3}`, `K*_F(2, 2, 2; 9) = 8`. -/
theorem theorem_3b_kstar_nine_of_rigidity (hDG : Rank7Rigidity222 F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    optThresholdFinite F 2 2 2 9 = 8 :=
  le_antisymm (theorem_3b_optThresholdFinite_nine_le h2 h3)
    (theorem_3a_optThresholdFinite_ge_eight_of_rigidity hDG (by omega))

/-- **Theorem 3 (Phase transition)**: Over any infinite field `F` with `char(F) ∉ {2, 3}`
(modulo de Groote uniqueness), `K*_F(2,2,2; 9) = 8 < 9 = K*_F(2,2,2; 127)`. -/
theorem theorem_3_phase_transition_of_rigidity [Infinite F] (hDG : Rank7Rigidity222 F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    optThresholdFinite F 2 2 2 9 = 8 ∧
    optThresholdFinite F 2 2 2 127 = 9 := by
  refine ⟨theorem_3b_kstar_nine_of_rigidity hDG h2 h3, ?_⟩
  apply le_antisymm _ (theorem_1_optThresholdFinite_ge_nine le_rfl)
  obtain ⟨ι⟩ := exists_embedding_fin_of_infinite (F := F) 127
  exact optThresholdFinite_le_of_scheme (epScheme222 ι)
    (epScheme222_hasRecoveryThreshold (by omega) ι ι.injective)


/-- The cited inputs imply `Rank7Rigidity222 F`. -/
theorem rank7Rigidity222_of_cited (hR : BilinearRank222GeSeven F) (hDG : DeGrooteUniqueness F) :
    Rank7Rigidity222 F := by
  have hdec : ∀ {r : ℕ} (S : LinearCodedScheme F 2 2 2 r), S.HasRecoveryThreshold r →
      ∃ Z : Fin r → Matrix (Fin 2) (Fin 2) F, ∀ u w : Fin 2,
        ∑ l, Z l u w • workerTensor (S.X l) (S.Y l) = targetTensor (F := F) (p2 := 2) u w := by
    intro r S hS
    have hmem : ∀ u w : Fin 2,
        targetTensor (F := F) (p2 := 2) u w ∈ Submodule.span F (Set.range S.tensor) := by
      intro u w
      have := hS.2 Finset.univ (by simp) (targetTensor_mem_targetSubspace u w)
      simpa [LinearCodedScheme.subsetSpan] using this
    choose Z hZ using fun u w => (Submodule.mem_span_range_iff_exists_fun F).mp (hmem u w)
    exact ⟨fun l u w => Z u w l, fun u w => hZ u w⟩
  refine ⟨fun S hS => hR ?_, fun S hS A B hAB => ?_⟩
  · obtain ⟨Z, hZ⟩ := hdec S hS
    exact ⟨S.X, S.Y, Z, hZ⟩
  · obtain ⟨Z, hZ⟩ := hdec S hS
    obtain ⟨a, b, g1, g2, σ, lam, mu, hab, hlam, hmu, hXY⟩ := hDG S.X S.Y Z hZ
    rw [LinearCodedScheme.globalSpan, Submodule.mem_span_range_iff_exists_fun] at hAB
    obtain ⟨d, hd⟩ := hAB
    let e : Fin 7 → F := fun k => d (σ.symm k) * lam (σ.symm k) * mu (σ.symm k)
    have key : workerTensor (g1.symm A) (g2.symm B) =
        ∑ k, e k • workerTensor (strassenSlot (F := F) a k) (strassenSlot b k) := by
      rw [← tensorMap_workerTensor, ← hd, map_sum]
      simp only [map_smul, LinearCodedScheme.tensor, tensorMap_workerTensor]
      rw [← Equiv.sum_comp σ (fun k => e k • workerTensor (strassenSlot (F := F) a k)
        (strassenSlot b k))]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [(hXY l).1, (hXY l).2, map_smul, map_smul, LinearEquiv.symm_apply_apply,
        LinearEquiv.symm_apply_apply, workerTensor_smul_smul, smul_smul]
      simp only [e, Equiv.symm_apply_apply]
      ring_nf
    obtain ⟨k0, hk0⟩ := strassen_rigidity_pair a b hab e ⟨g1.symm A, g2.symm B, key.symm⟩
    have hsingle : ∑ k, e k • workerTensor (strassenSlot a k) (strassenSlot b k) =
        e k0 • workerTensor (strassenSlot (F := F) a k0) (strassenSlot b k0) :=
      Fintype.sum_eq_single k0 fun k hk => by rw [hk0 k hk, zero_smul]
    let l0 := σ.symm k0
    have hl0 : σ l0 = k0 := Equiv.apply_symm_apply σ k0
    have hlm : lam l0 * mu l0 ≠ 0 := mul_ne_zero (hlam l0) (hmu l0)
    refine ⟨l0, e k0 * (lam l0 * mu l0)⁻¹, ?_⟩
    apply tensorMap_injective g1.symm g2.symm
    rw [tensorMap_workerTensor, key, hsingle, map_smul, LinearCodedScheme.tensor,
      tensorMap_workerTensor, (hXY l0).1, (hXY l0).2, map_smul, map_smul,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, workerTensor_smul_smul,
      smul_smul, hl0, mul_assoc, inv_mul_cancel₀ hlm, mul_one]

/-- **Theorem 3(a).**  Over every field `F` and for every `N ≥ 8`, `K*_F(2,2,2;N) ≥ 8`
(given the cited inputs `R_F(2,2,2) ≥ 7` and de Groote's uniqueness theorem). -/
theorem theorem_3a_optThresholdFinite_ge_eight (hR : BilinearRank222GeSeven F)
    (hDG : DeGrooteUniqueness F) {N : ℕ} (hN : 8 ≤ N) :
    (8 : ℕ∞) ≤ optThresholdFinite F 2 2 2 N :=
  theorem_3a_optThresholdFinite_ge_eight_of_rigidity (rank7Rigidity222_of_cited hR hDG) hN

/-- **Theorem 3(a), exact value:** `K*_F(2,2,2;8) = 8` over every field. -/
theorem theorem_3a_kstar_eight (hR : BilinearRank222GeSeven F) (hDG : DeGrooteUniqueness F) :
    optThresholdFinite F 2 2 2 8 = 8 :=
  theorem_3a_kstar_eight_of_rigidity (rank7Rigidity222_of_cited hR hDG)

/-- **Theorem 3(b):** `K*_F(2,2,2;9) = 8` whenever `char F ∉ {2,3}`. -/
theorem theorem_3b_kstar_nine (hR : BilinearRank222GeSeven F) (hDG : DeGrooteUniqueness F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    optThresholdFinite F 2 2 2 9 = 8 :=
  theorem_3b_kstar_nine_of_rigidity (rank7Rigidity222_of_cited hR hDG) h2 h3

lemma optThresholdFinite_222_le_nine [Infinite F] {N : ℕ} (hN : 9 ≤ N) :
    optThresholdFinite F 2 2 2 N ≤ 9 := by
  obtain ⟨ι⟩ := exists_embedding_fin_of_infinite (F := F) N
  exact optThresholdFinite_le_of_scheme (epScheme222 ι)
    (epScheme222_hasRecoveryThreshold hN ι ι.injective)

lemma exists_selfThreshold_222 [Infinite F] {N : ℕ} (hN : 8 ≤ N) :
    ∃ S : LinearCodedScheme F 2 2 2 N, S.HasRecoveryThreshold N := by
  rcases Nat.lt_or_ge N 9 with h | h
  · obtain rfl : N = 8 := by omega
    exact ⟨naiveScheme222, naiveScheme222_hasRecoveryThreshold⟩
  · obtain ⟨ι⟩ := exists_embedding_fin_of_infinite (F := F) N
    exact ⟨epScheme222 ι, (epScheme222_hasRecoveryThreshold h ι ι.injective).mono_K h le_rfl⟩

/-- **Theorem 3 (phase transition).**  Over every infinite field with `char F ∉ {2,3}` there is
`N_max ∈ [9, 126]` such that, for `N ≥ 8`, `K*_F(2,2,2;N) = 8` iff `N ≤ N_max`, and
`K*_F(2,2,2;N) = 9` for every `N > N_max`. -/
theorem theorem_3_phase_transition [Infinite F] (hR : BilinearRank222GeSeven F)
    (hDG : DeGrooteUniqueness F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    ∃ Nmax : ℕ, 9 ≤ Nmax ∧ Nmax ≤ 126 ∧
      (∀ N, 8 ≤ N → (optThresholdFinite F 2 2 2 N = 8 ↔ N ≤ Nmax)) ∧
      (∀ N, Nmax < N → optThresholdFinite F 2 2 2 N = 9) := by
  classical
  let P : ℕ → Prop := fun N => optThresholdFinite F 2 2 2 N ≤ 8
  let Nmax := Nat.findGreatest P 126
  have h9 : P 9 := (theorem_3b_kstar_nine hR hDG h2 h3).le
  have hge9 : 9 ≤ Nmax := Nat.le_findGreatest (by norm_num) h9
  have hle : Nmax ≤ 126 := Nat.findGreatest_le 126
  have hPmax : P Nmax := Nat.findGreatest_spec (P := P) (by norm_num : 9 ≤ 126) h9
  have hlow : ∀ N, 8 ≤ N → 8 ≤ optThresholdFinite F 2 2 2 N := fun N hN =>
    theorem_3a_optThresholdFinite_ge_eight hR hDG hN
  have hbig : ∀ N, Nmax < N → optThresholdFinite F 2 2 2 N = 9 := by
    intro N hN
    have hupper := optThresholdFinite_222_le_nine (F := F) (N := N) (by omega)
    have hnot : ¬ P N := by
      by_cases hN126 : N ≤ 126
      · exact Nat.findGreatest_is_greatest hN hN126
      · intro hP
        have := theorem_1_optThresholdFinite_ge_nine (F := F) (N := N) (by omega)
        have := this.trans hP
        exact absurd this (by norm_num)
    have hgt : (8 : ℕ∞) < optThresholdFinite F 2 2 2 N := lt_of_not_ge hnot
    have hne : optThresholdFinite F 2 2 2 N ≠ ⊤ := ne_top_of_le_ne_top (by simp) hupper
    lift optThresholdFinite F 2 2 2 N to ℕ using hne with x hx
    have h1 : x ≤ 9 := by exact_mod_cast hupper
    have h2' : 8 < x := by exact_mod_cast hgt
    have : x = 9 := by omega
    rw [this]; rfl
  refine ⟨Nmax, hge9, hle, fun N hN => ⟨fun h8 => ?_, fun hNle => ?_⟩, hbig⟩
  · by_contra hcon
    have := hbig N (by omega)
    rw [h8] at this
    exact absurd this (by norm_num)
  · have hmono := optThresholdFinite_mono (F := F) (p1 := 2) (p2 := 2) (p3 := 2) hNle
      (exists_selfThreshold_222 hN)
    exact le_antisymm (hmono.trans hPmax) (hlow N hN)

/-- **Remark after Theorem 1 (finite fields).**  If `F` is finite with `q ≥ N ≥ 127` elements,
then `K*_F(2,2,2;N) = 9`. -/
theorem remark_finite_field_222 [Fintype F] {N : ℕ} (hN : 127 ≤ N)
    (hq : N ≤ Fintype.card F) :
    optThresholdFinite F 2 2 2 N = 9 := by
  apply le_antisymm _ (theorem_1_optThresholdFinite_ge_nine hN)
  obtain ⟨ι⟩ : Nonempty (Fin N ↪ F) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hq)
  exact optThresholdFinite_le_of_scheme (epScheme222 ι)
    (epScheme222_hasRecoveryThreshold (by omega) ι ι.injective)

end Theorem3

end InfoTheory.PaperProofs.CodedMatrixMultRecoveryThreshold
