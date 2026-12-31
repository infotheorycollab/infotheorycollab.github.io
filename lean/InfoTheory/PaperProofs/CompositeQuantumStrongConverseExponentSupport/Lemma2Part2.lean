import InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponentSupport.Lemma2Holder

noncomputable section

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Filter Topology

namespace InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent

/-!
# Lemma 2, Part 2: Universal Tilting Test (`lem:holder-univ` Part 2 / Appendix B)

Formalizes Appendix B of `main.tex`:
- `kronListMat`: `m`-fold Kronecker product of `D × D` matrices on `Fin (D ^ m)`.
- `(1+δ)`-adic spectral binning of `ω_ε(t_ℓ)` into `L` bins with projections `P_k^{(ℓ)}`
  and type-class projections `Π_c^{(ℓ)}`.
- Fixed-point slope matching `t* ∈ (0, 1]` via joint continuity + concavity (yielding
  `sup_{u ∈ [0, 1]} (u r - Λ_ρ^{exact}(t*; u)) = t* r - Λ_ρ^{exact}(t*; t*)`).
- Non-i.i.d. Chebyshev exponential tilting across all three cases (`u* ∈ (0, 1)`, `u* = 0`, `u* = 1`).
- **Lemma 2, Part 2 (`lemma2_part2_univ_test`)**: uniform threshold `m₀(ε, n₀, d, c₀)`
  independent of `K` and `r > 0`.
-/

/-! ### 1. `m`-Fold Kronecker Product `kronListMat` -/

/-- Canonical equivalence `Fin (D * D ^ m) ≃ Fin (D ^ (m + 1))`. -/
def finPowSuccEquiv (D m : ℕ) : Fin (D * D ^ m) ≃ Fin (D ^ (m + 1)) :=
  finCongr (pow_succ' D m).symm

/-- Canonical equivalence `Fin ((d ^ n₀) ^ m) ≃ Fin (d ^ (m * n₀))`. -/
def finPowMulEquiv (d n₀ m : ℕ) : Fin ((d ^ n₀) ^ m) ≃ Fin (d ^ (m * n₀)) :=
  finCongr (by rw [← pow_mul, mul_comm])

/-- `m`-fold Kronecker product `A 0 ⊗ A 1 ⊗ ⋯ ⊗ A (m - 1)` on `Fin (D ^ m)`. -/
def kronListMat {D : ℕ} : (m : ℕ) → (Fin m → Matrix (Fin D) (Fin D) ℂ) →
    Matrix (Fin (D ^ m)) (Fin (D ^ m)) ℂ
  | 0, _ => 1
  | m + 1, A =>
      reindexMat (finPowSuccEquiv D m) (kronMat (A 0) (kronListMat m (fun i => A i.succ)))

lemma kronListMat_posSemidef {D : ℕ} : ∀ (m : ℕ) (A : Fin m → Matrix (Fin D) (Fin D) ℂ),
    (∀ i, (A i).PosSemidef) → (kronListMat m A).PosSemidef
  | 0, _, _ => Matrix.PosSemidef.one
  | m + 1, A, hA =>
      reindexMat_posSemidef (finPowSuccEquiv D m)
        (kronMat_posSemidef (hA 0) (kronListMat_posSemidef m (fun i => A i.succ) (fun i => hA i.succ)))

lemma reindexMat_isHermitian {m n : ℕ} (e : Fin m ≃ Fin n)
    {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian) :
    (reindexMat e A).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, reindexMat, Matrix.of_apply]
  simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq (e.symm i)) (e.symm j)

lemma kronMat_isHermitian {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} {B : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (kronMat A B).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, kronMat, Matrix.of_apply, star_mul']
  have ha : star (A (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm i).1) =
      A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 := by
    simpa [Matrix.conjTranspose_apply] using
      congrFun (congrFun hA.eq (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm j).1
  have hb : star (B (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm i).2) =
      B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2 := by
    simpa [Matrix.conjTranspose_apply] using
      congrFun (congrFun hB.eq (finProdFinEquiv.symm i).2) (finProdFinEquiv.symm j).2
  rw [ha, hb, mul_comm]

lemma kronListMat_isHermitian {D : ℕ} : ∀ (m : ℕ) (A : Fin m → Matrix (Fin D) (Fin D) ℂ),
    (∀ i, (A i).IsHermitian) → (kronListMat m A).IsHermitian
  | 0, _, _ => Matrix.isHermitian_one
  | m + 1, A, hA =>
      reindexMat_isHermitian _ (kronMat_isHermitian (hA 0)
        (kronListMat_isHermitian m (fun i => A i.succ) (fun i => hA i.succ)))

lemma kronListMat_trReal {D : ℕ} : ∀ (m : ℕ) (A B : Fin m → Matrix (Fin D) (Fin D) ℂ),
    (∀ i, (A i).IsHermitian) → (∀ i, (B i).IsHermitian) →
    trReal (kronListMat m A) (kronListMat m B) = ∏ i : Fin m, trReal (A i) (B i)
  | 0, _, _, _, _ => by
      simp only [kronListMat, trReal, mul_one, Matrix.trace, Matrix.diag,
        Matrix.one_apply_eq, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, pow_zero, one_smul, Complex.one_re, Fin.prod_univ_zero]
  | m + 1, A, B, hA, hB => by
      simp only [kronListMat, Fin.prod_univ_succ]
      rw [reindexMat_trReal]
      rw [kronMat_trReal (hA 0) (hB 0)
        (kronListMat_isHermitian m _ fun i => hA i.succ)
        (kronListMat_isHermitian m _ fun i => hB i.succ),
        kronListMat_trReal m (fun i => A i.succ) (fun i => B i.succ) (fun i => hA i.succ) (fun i => hB i.succ)]

lemma kronListMat_one {D : ℕ} : ∀ (m : ℕ),
    kronListMat m (fun _ : Fin m => (1 : Matrix (Fin D) (Fin D) ℂ)) = 1
  | 0 => rfl
  | m + 1 => by
      simp only [kronListMat, kronListMat_one m]
      ext i j
      simp only [reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply, kronMat,
        Matrix.of_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (finPowSuccEquiv D m).symm i ≠ (finPowSuccEquiv D m).symm j :=
          fun h => hij ((finPowSuccEquiv D m).symm.injective h)
        rw [ite_eq_right_iff.mpr fun h => absurd h hij]
        by_cases h1 : (finProdFinEquiv.symm ((finPowSuccEquiv D m).symm i)).1 =
            (finProdFinEquiv.symm ((finPowSuccEquiv D m).symm j)).1
        · have h2 : (finProdFinEquiv.symm ((finPowSuccEquiv D m).symm i)).2 ≠
              (finProdFinEquiv.symm ((finPowSuccEquiv D m).symm j)).2 :=
            fun h2 => hne (finProdFinEquiv.symm.injective (Prod.ext h1 h2))
          rw [ite_eq_right_iff.mpr fun h => absurd h h2, mul_zero]
        · rw [ite_eq_right_iff.mpr fun h => absurd h h1, zero_mul]

lemma kronListMat_smul {D : ℕ} : ∀ (m : ℕ) (c : Fin m → ℂ) (A : Fin m → Matrix (Fin D) (Fin D) ℂ),
    kronListMat m (fun i => c i • A i) = (∏ i : Fin m, c i) • kronListMat m A
  | 0, _, _ => by simp only [kronListMat, Fin.prod_univ_zero, one_smul]
  | m + 1, c, A => by
      simp only [kronListMat, Fin.prod_univ_succ]
      rw [kronListMat_smul m (fun i => c i.succ) (fun i => A i.succ),
        kronMat_smul_left, kronMat_smul_right, reindexMat_smul, reindexMat_smul, smul_smul]

lemma kronListMat_sum {D L : ℕ} (P : Fin L → Matrix (Fin D) (Fin D) ℂ) :
    ∀ (m : ℕ), ∑ f : Fin m → Fin L, kronListMat m (fun i => P (f i)) =
      kronListMat m (fun _ => ∑ k : Fin L, P k)
  | 0 => by
      simp only [kronListMat]
      have : Fintype.card (Fin 0 → Fin L) = 1 := by simp
      rw [Finset.sum_const, Finset.card_univ, this, one_smul]
  | m + 1 => by
      simp only [kronListMat]
      let e : (Fin (m + 1) → Fin L) ≃ Fin L × (Fin m → Fin L) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun f => by ext i; refine Fin.cases rfl (fun j => rfl) i
          right_inv := fun ⟨a, g⟩ => by ext <;> rfl }
      rw [Fintype.sum_equiv e
          (fun f => reindexMat (finPowSuccEquiv D m) (kronMat (P (f 0)) (kronListMat m fun i => P (f i.succ))))
          (fun p => reindexMat (finPowSuccEquiv D m) (kronMat (P p.1) (kronListMat m fun i => P (p.2 i))))
          (fun f => rfl)]
      rw [Fintype.sum_prod_type]
      have h1 : ∀ k : Fin L, ∑ g : Fin m → Fin L,
          reindexMat (finPowSuccEquiv D m) (kronMat (P k) (kronListMat m (fun i => P (g i)))) =
          reindexMat (finPowSuccEquiv D m) (kronMat (P k) (∑ g : Fin m → Fin L, kronListMat m (fun i => P (g i)))) := by
        intro k; ext i j
        simp only [Matrix.sum_apply, reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply,
          kronMat, Matrix.of_apply, Finset.mul_sum]
      simp_rw [h1, kronListMat_sum P m]
      ext i j
      simp only [Matrix.sum_apply, reindexMat, Matrix.reindex_apply, Matrix.submatrix_apply,
        kronMat, Matrix.of_apply, Finset.sum_mul]

/-- `m`-fold Kronecker product is monotone on PSD matrices: if `0 ≤ A i ≤ B i` for all `i`,
then `kronListMat m A ≤ kronListMat m B`. -/
lemma kronListMat_mono {D : ℕ} : ∀ (m : ℕ) (A B : Fin m → Matrix (Fin D) (Fin D) ℂ),
    (∀ i, (A i).PosSemidef) → (∀ i, A i ≤ B i) →
    kronListMat m A ≤ kronListMat m B
  | 0, _, _, _, _ => le_rfl
  | m + 1, A, B, hA, hAB => by
      simp only [kronListMat]
      have hB : ∀ i, (B i).PosSemidef := fun i => by
        have h1 : B i = A i + (B i - A i) := by ext r c; simp
        rw [h1]; exact (hA i).add (Matrix.le_iff.mp (hAB i))
      have ih := kronListMat_mono m (fun i => A i.succ) (fun i => B i.succ)
        (fun i => hA i.succ) (fun i => hAB i.succ)
      rw [Matrix.le_iff]
      have hsub : reindexMat (finPowSuccEquiv D m) (kronMat (B 0) (kronListMat m (fun i => B i.succ))) -
          reindexMat (finPowSuccEquiv D m) (kronMat (A 0) (kronListMat m (fun i => A i.succ))) =
          reindexMat (finPowSuccEquiv D m)
            (kronMat (B 0 - A 0) (kronListMat m (fun i => B i.succ)) +
             kronMat (A 0) (kronListMat m (fun i => B i.succ) - kronListMat m (fun i => A i.succ))) := by
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, reindexMat, Matrix.reindex_apply,
          Matrix.submatrix_apply, kronMat, Matrix.of_apply]
        ring
      rw [hsub]
      refine reindexMat_posSemidef _ ((kronMat_posSemidef (Matrix.le_iff.mp (hAB 0))
        (kronListMat_posSemidef m _ (fun i => hB i.succ))).add
        (kronMat_posSemidef (hA 0) (Matrix.le_iff.mp ih)))

/-! ### 2. Joint Continuity & Concavity Fixed-Point Lemma (Slope Matching without Matrix Logs!) -/

/-- For any continuous `h : ℝ × ℝ → ℝ` on `[0, 1] × [0, 1]` that is concave in its second
argument and satisfies `h(0, 0) < h(0, 1)` (with `h(0, u)` strictly increasing on `[0, 1]`),
there exists `t* ∈ (0, 1]` such that `∀ u ∈ [0, 1], h(t*, u) ≤ h(t*, t*)`. -/
lemma exists_diag_maximizer_Ioc (h : ℝ → ℝ → ℝ)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => h p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1))
    (hconc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (h t))
    (h0_strict : ∀ u ∈ Set.Icc (0 : ℝ) 1, u < 1 → h 0 u < h 0 1) :
    ∃ t_star ∈ Set.Ioc (0 : ℝ) 1, ∀ u ∈ Set.Icc (0 : ℝ) 1, h t_star u ≤ h t_star t_star := by
  let E : Set ℝ := { t ∈ Set.Icc (0 : ℝ) 1 | ∃ u ∈ Set.Icc t 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, h t v ≤ h t u }
  have h0_mem : (0 : ℝ) ∈ E := ⟨⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, fun v hv => by
    rcases eq_or_lt_of_le hv.2 with rfl | hlt
    · exact le_rfl
    · exact (h0_strict v hv hlt).le⟩
  have hE_bdd : BddAbove E := ⟨1, fun _ ht => ht.1.2⟩
  set t_star : ℝ := sSup E
  have ht_Icc : t_star ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_csSup hE_bdd h0_mem, csSup_le ⟨0, h0_mem⟩ fun _ ht => ht.1.2⟩
  -- `E` is closed (sequentially closed in `ℝ`), so `t_star ∈ E`!
  have ht_mem : t_star ∈ E := by
    -- Pick sequence `t_k ∈ E` with `t_k → t_star` (via `csSup_mem` of closed `E`, or direct `t_k` with `t_star - 1/(k+1) < t_k ≤ t_star`)!
    have hex_seq : ∀ k : ℕ, ∃ t ∈ E, t_star - 1 / ((k : ℝ) + 1) < t := fun k =>
      exists_lt_of_lt_csSup ⟨0, h0_mem⟩ (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
    choose t_seq ht_seq ht_close using hex_seq
    choose u_seq hu_seq hu_max using fun k => (ht_seq k).2
    have ht_tend : Filter.Tendsto t_seq Filter.atTop (nhds t_star) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (g := fun k : ℕ => t_star - 1 / ((k : ℝ) + 1)) (h := fun _ : ℕ => t_star) ?_ tendsto_const_nhds
        (fun k => (ht_close k).le) (fun k => le_csSup hE_bdd (ht_seq k))
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hu_Icc : ∀ k, u_seq k ∈ Set.Icc (0 : ℝ) 1 := fun k =>
      ⟨le_trans (ht_seq k).1.1 (hu_seq k).1, (hu_seq k).2⟩
    obtain ⟨u₁, hu₁_Icc, φ, hφ_mono, hu_tend⟩ := isCompact_Icc.tendsto_subseq hu_Icc
    have ht_sub : Filter.Tendsto (t_seq ∘ φ) Filter.atTop (nhds t_star) := ht_tend.comp hφ_mono.tendsto_atTop
    have hu₁_ge : t_star ≤ u₁ := le_of_tendsto_of_tendsto ht_sub hu_tend (Eventually.of_forall fun k => (hu_seq (φ k)).1)
    refine ⟨ht_Icc, u₁, ⟨hu₁_ge, hu₁_Icc.2⟩, fun v hv => ?_⟩
    have hL : Filter.Tendsto (fun k => h (t_seq (φ k)) v) Filter.atTop (nhds (h t_star v)) := by
      have hp : Filter.Tendsto (fun k => (t_seq (φ k), v)) Filter.atTop
          (nhdsWithin (t_star, v) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
        tendsto_nhdsWithin_iff.mpr ⟨ht_sub.prodMk_nhds tendsto_const_nhds,
          Eventually.of_forall fun k => ⟨(ht_seq (φ k)).1, hv⟩⟩
      exact (hcont (t_star, v) ⟨ht_Icc, hv⟩).tendsto.comp hp
    have hR : Filter.Tendsto (fun k => h (t_seq (φ k)) (u_seq (φ k))) Filter.atTop (nhds (h t_star u₁)) := by
      have hp : Filter.Tendsto (fun k => (t_seq (φ k), u_seq (φ k))) Filter.atTop
          (nhdsWithin (t_star, u₁) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
        tendsto_nhdsWithin_iff.mpr ⟨ht_sub.prodMk_nhds hu_tend,
          Eventually.of_forall fun k => ⟨(ht_seq (φ k)).1, hu_Icc (φ k)⟩⟩
      exact (hcont (t_star, u₁) ⟨ht_Icc, hu₁_Icc⟩).tendsto.comp hp
    exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun k => hu_max (φ k) v hv)
  -- Show `t_star > 0` (if `t_star = 0`, then for small `t > 0`, `h(t, ·)` has a maximizer `u` close to `1 > t`, contradicting `t ∉ E`!).
  have ht_pos : 0 < t_star := by
    by_contra hle
    have ht0 : t_star = 0 := le_antisymm (not_lt.mp hle) ht_Icc.1
    -- For every `k`, `t_k := 1 / (k + 2) ∈ (0, 1]` is `∉ E`, so any maximizer `u_k` of `h(t_k, ·)` has `u_k < t_k → 0`!
    have hex_max_k : ∀ k : ℕ, ∃ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
        h (1 / ((k : ℝ) + 2)) v ≤ h (1 / ((k : ℝ) + 2)) u := fun k => by
      have htk : 1 / ((k : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
      have hcont_u : ContinuousOn (h (1 / ((k : ℝ) + 2))) (Set.Icc 0 1) :=
        hcont.comp (continuousOn_const.prodMk continuousOn_id) (fun u hu => ⟨htk, hu⟩)
      obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ hcont_u
      exact ⟨u, hu, fun v hv => hmax hv⟩
    choose u_k hu_k hu_max using hex_max_k
    have hu_lt : ∀ k : ℕ, u_k k < 1 / ((k : ℝ) + 2) := by
      intro k; by_contra hge; push Not at hge
      have htk_mem : 1 / ((k : ℝ) + 2) ∈ E :=
        ⟨⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩, u_k k, ⟨hge, (hu_k k).2⟩, hu_max k⟩
      have : 1 / ((k : ℝ) + 2) ≤ t_star := le_csSup hE_bdd htk_mem
      have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      linarith
    have htk_tend : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
      refine h1.congr fun k => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    have hu_tend : Filter.Tendsto u_k Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htk_tend
        (fun k => (hu_k k).1) (fun k => (hu_lt k).le)
    have hL : Filter.Tendsto (fun k : ℕ => h (1 / ((k : ℝ) + 2)) 1) Filter.atTop (nhds (h 0 1)) := by
      have hp : Filter.Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 2), (1 : ℝ))) Filter.atTop
          (nhdsWithin (0, 1) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
        tendsto_nhdsWithin_iff.mpr ⟨htk_tend.prodMk_nhds tendsto_const_nhds,
          Eventually.of_forall fun k => ⟨⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩, zero_le_one, le_rfl⟩⟩
      exact (hcont (0, 1) ⟨⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩⟩).tendsto.comp hp
    have hR : Filter.Tendsto (fun k : ℕ => h (1 / ((k : ℝ) + 2)) (u_k k)) Filter.atTop (nhds (h 0 0)) := by
      have hp : Filter.Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 2), u_k k)) Filter.atTop
          (nhdsWithin (0, 0) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
        tendsto_nhdsWithin_iff.mpr ⟨htk_tend.prodMk_nhds hu_tend,
          Eventually.of_forall fun k => ⟨⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩, hu_k k⟩⟩
      exact (hcont (0, 0) ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩).tendsto.comp hp
    have hle0 := le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun k : ℕ => hu_max k 1 ⟨zero_le_one, le_rfl⟩)
    exact not_lt.mpr hle0 (h0_strict 0 ⟨le_rfl, zero_le_one⟩ zero_lt_one)
  -- Now prove `∀ u ∈ [0, 1], h(t_star, u) ≤ h(t_star, t_star)`!
  refine ⟨t_star, ⟨ht_pos, ht_Icc.2⟩, ?_⟩
  obtain ⟨u₁, hu₁, hu₁_max⟩ := ht_mem.2
  rcases eq_or_lt_of_le ht_Icc.2 with ht1 | ht_lt1
  · have hu1_eq : u₁ = t_star := le_antisymm (by linarith [hu₁.2]) hu₁.1
    simpa [hu1_eq] using hu₁_max
  · -- Take `t_k = min 1 (t_star + 1 / (k + 1))` (`> t_star`), so `t_k ∉ E`, hence maximizers `u_k < t_k`!
    let t_seq : ℕ → ℝ := fun k => min 1 (t_star + 1 / ((k : ℝ) + 1))
    have ht_seq_gt : ∀ k, t_star < t_seq k := fun k =>
      lt_min ht_lt1 (by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity])
    have ht_seq_Icc : ∀ k, t_seq k ∈ Set.Icc (0 : ℝ) 1 := fun k =>
      ⟨le_trans ht_Icc.1 (ht_seq_gt k).le, min_le_left _ _⟩
    have hex_max_k : ∀ k : ℕ, ∃ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
        h (t_seq k) v ≤ h (t_seq k) u := fun k => by
      have hcont_u : ContinuousOn (h (t_seq k)) (Set.Icc 0 1) :=
        hcont.comp (continuousOn_const.prodMk continuousOn_id) (fun u hu => ⟨ht_seq_Icc k, hu⟩)
      obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ hcont_u
      exact ⟨u, hu, fun v hv => hmax hv⟩
    choose u_k hu_k hu_max using hex_max_k
    have hu_lt : ∀ k : ℕ, u_k k < t_seq k := by
      intro k; by_contra hge; push Not at hge
      have hmem : t_seq k ∈ E := ⟨ht_seq_Icc k, u_k k, ⟨hge, (hu_k k).2⟩, hu_max k⟩
      exact not_lt.mpr (le_csSup hE_bdd hmem) (ht_seq_gt k)
    have ht_tend : Filter.Tendsto t_seq Filter.atTop (nhds t_star) := by
      have h1 : Filter.Tendsto (fun k : ℕ => t_star + 1 / ((k : ℝ) + 1)) Filter.atTop (nhds t_star) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h2 := tendsto_const_nhds (x := (1 : ℝ)).min h1
      rwa [min_eq_right ht_Icc.2] at h2
    obtain ⟨u₂, hu₂_Icc, φ, hφ_mono, hu₂_tend⟩ := isCompact_Icc.tendsto_subseq hu_k
    have ht_sub := ht_tend.comp hφ_mono.tendsto_atTop
    have hu₂_le : u₂ ≤ t_star := le_of_tendsto_of_tendsto hu₂_tend ht_sub (Eventually.of_forall fun k => (hu_lt (φ k)).le)
    have hu₂_max : ∀ v ∈ Set.Icc (0 : ℝ) 1, h t_star v ≤ h t_star u₂ := fun v hv => by
      have hL : Filter.Tendsto (fun k => h (t_seq (φ k)) v) Filter.atTop (nhds (h t_star v)) := by
        have hp : Filter.Tendsto (fun k => (t_seq (φ k), v)) Filter.atTop
            (nhdsWithin (t_star, v) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
          tendsto_nhdsWithin_iff.mpr ⟨ht_sub.prodMk_nhds tendsto_const_nhds,
            Eventually.of_forall fun k => ⟨ht_seq_Icc (φ k), hv⟩⟩
        exact (hcont (t_star, v) ⟨ht_Icc, hv⟩).tendsto.comp hp
      have hR : Filter.Tendsto (fun k => h (t_seq (φ k)) (u_k (φ k))) Filter.atTop (nhds (h t_star u₂)) := by
        have hp : Filter.Tendsto (fun k => (t_seq (φ k), u_k (φ k))) Filter.atTop
            (nhdsWithin (t_star, u₂) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
          tendsto_nhdsWithin_iff.mpr ⟨ht_sub.prodMk_nhds hu₂_tend,
            Eventually.of_forall fun k => ⟨ht_seq_Icc (φ k), hu_k (φ k)⟩⟩
        exact (hcont (t_star, u₂) ⟨ht_Icc, hu₂_Icc⟩).tendsto.comp hp
      exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun k => hu_max (φ k) v hv)
    -- Now `u₂ ≤ t_star ≤ u₁` both maximize the concave function `h(t_star, ·)` on `[0, 1]`!
    rcases eq_or_lt_of_le hu₂_le with rfl | hlt2
    · exact hu₂_max
    · rcases eq_or_lt_of_le hu₁.1 with rfl | hlt1
      · exact hu₁_max
      · have hden : 0 < u₁ - u₂ := by linarith
        set α : ℝ := (u₁ - t_star) / (u₁ - u₂)
        set β : ℝ := (t_star - u₂) / (u₁ - u₂)
        have hα : 0 ≤ α := div_nonneg (by linarith) hden.le
        have hβ : 0 ≤ β := div_nonneg (by linarith) hden.le
        have hαβ : α + β = 1 := by simp only [α, β]; field_simp [hden.ne']; ring
        have hcomb : α • u₂ + β • u₁ = t_star := by
          simp only [α, β, smul_eq_mul]; field_simp [hden.ne']; ring
        have hc := (hconc t_star ht_Icc).2 (x := u₂) (y := u₁) hu₂_Icc ⟨le_trans ht_Icc.1 hu₁.1, hu₁.2⟩ hα hβ hαβ
        rw [hcomb] at hc; simp only [smul_eq_mul] at hc
        intro v hv
        have hv1 := hu₁_max v hv
        have hv2 := hu₂_max v hv
        calc h t_star v = α * h t_star v + β * h t_star v := by linear_combination -h t_star v * hαβ
          _ ≤ α * h t_star u₂ + β * h t_star u₁ :=
              add_le_add (mul_le_mul_of_nonneg_left hv2 hα) (mul_le_mul_of_nonneg_left hv1 hβ)
          _ ≤ h t_star t_star := hc

/-! ### 3. Independent Finite-Sum Chebyshev Exponential Tilting (3-Case Bound) -/

/-- Exact variance of a sum of independent discrete random variables on `Fin m → Fin L`. -/
lemma indep_sum_variance {m L : ℕ} (q : Fin m → Fin L → ℝ) (y : Fin L → ℝ)
    (hq_sum : ∀ j, ∑ k : Fin L, q j k = 1) :
    let μ : Fin m → ℝ := fun j => ∑ k : Fin L, q j k * y k
    ∑ f : Fin m → Fin L, (∏ j : Fin m, q j (f j)) * ((∑ j : Fin m, (y (f j) - μ j)) ^ 2) =
      ∑ j : Fin m, ∑ k : Fin L, q j k * (y k - μ j) ^ 2 := by
  intro μ
  -- Expand `(∑ j, z_j)^2 = ∑ j₁, ∑ j₂, z_{j₁} * z_{j₂}`!
  have hexp : ∀ f : Fin m → Fin L, (∑ j : Fin m, (y (f j) - μ j)) ^ 2 =
      ∑ j₁ : Fin m, ∑ j₂ : Fin m, (y (f j₁) - μ j₁) * (y (f j₂) - μ j₂) := fun f => by
    rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j₁ _ => Finset.mul_sum _ _ _
  simp_rw [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [Finset.sum_comm]
  -- For `j₂ ≠ j₁`, the cross term vanishes because `∑ k, q j₁ k * (y k - μ j₁) = 0`!
  have hmean0 : ∀ j : Fin m, ∑ k : Fin L, q j k * (y k - μ j) = 0 := fun j => by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum j, one_mul, μ, sub_self]
  have hterm : ∀ j₂ : Fin m,
      ∑ f : Fin m → Fin L, (∏ j : Fin m, q j (f j)) * ((y (f j₁) - μ j₁) * (y (f j₂) - μ j₂)) =
        if j₂ = j₁ then ∑ k : Fin L, q j₁ k * (y k - μ j₁) ^ 2 else 0 := by
    intro j₂
    by_cases h12 : j₂ = j₁
    · subst h12
      rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
      let g : Fin m → Fin L → ℝ := fun j k => if j = j₂ then q j k * (y k - μ j) ^ 2 else q j k
      have hprod : ∀ f : Fin m → Fin L,
          (∏ j : Fin m, q j (f j)) * ((y (f j₂) - μ j₂) * (y (f j₂) - μ j₂)) = ∏ j : Fin m, g j (f j) := by
        intro f
        rw [← Finset.mul_prod_erase Finset.univ (fun j => q j (f j)) (Finset.mem_univ j₂),
            ← Finset.mul_prod_erase Finset.univ (fun j => g j (f j)) (Finset.mem_univ j₂)]
        have herase : ∏ j ∈ Finset.univ.erase j₂, g j (f j) = ∏ j ∈ Finset.univ.erase j₂, q j (f j) :=
          Finset.prod_congr rfl fun j hj => ite_eq_right_iff.mpr fun h => absurd h (Finset.ne_of_mem_erase hj)
        rw [herase]; simp only [g, ↓reduceIte, sq]; ring
      simp_rw [hprod]
      rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₂)]
      have hrest : ∏ j ∈ Finset.univ.erase j₂, ∑ k : Fin L, g j k = 1 :=
        Finset.prod_eq_one fun j hj => by
          have : ∀ k, g j k = q j k := fun k => ite_eq_right_iff.mpr fun h => absurd h (Finset.ne_of_mem_erase hj)
          simp_rw [this]; exact hq_sum j
      rw [hrest, mul_one]; simp only [g, ↓reduceIte]
    · rw [ite_eq_right_iff.mpr fun h => absurd h h12]
      let g : Fin m → Fin L → ℝ := fun j k =>
        if j = j₁ then q j k * (y k - μ j) else if j = j₂ then q j k * (y k - μ j) else q j k
      have hprod : ∀ f : Fin m → Fin L,
          (∏ j : Fin m, q j (f j)) * ((y (f j₁) - μ j₁) * (y (f j₂) - μ j₂)) = ∏ j : Fin m, g j (f j) := by
        intro f
        have hmem2 : j₂ ∈ Finset.univ.erase j₁ := Finset.mem_erase.mpr ⟨h12, Finset.mem_univ _⟩
        rw [← Finset.mul_prod_erase Finset.univ (fun j => q j (f j)) (Finset.mem_univ j₁),
            ← Finset.mul_prod_erase (Finset.univ.erase j₁) (fun j => q j (f j)) hmem2,
            ← Finset.mul_prod_erase Finset.univ (fun j => g j (f j)) (Finset.mem_univ j₁),
            ← Finset.mul_prod_erase (Finset.univ.erase j₁) (fun j => g j (f j)) hmem2]
        have herase : ∏ j ∈ (Finset.univ.erase j₁).erase j₂, g j (f j) =
            ∏ j ∈ (Finset.univ.erase j₁).erase j₂, q j (f j) :=
          Finset.prod_congr rfl fun j hj => by
            have hj2 : j ≠ j₂ := Finset.ne_of_mem_erase hj
            have hj1 : j ≠ j₁ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
            simp [g, hj1, hj2]
        rw [herase]; simp only [g, ↓reduceIte, h12]; ring
      simp_rw [hprod]
      rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁)]
      have h0 : ∑ k : Fin L, g j₁ k = 0 := by simp only [g, ↓reduceIte]; exact hmean0 j₁
      rw [h0, zero_mul]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma deriv_nonpos_of_isMaxOn_left {f : ℝ → ℝ} {f' : ℝ}
    (hmax : IsMaxOn f (Set.Icc (0 : ℝ) 1) 0) (hd : HasDerivAt f f' 0) : f' ≤ 0 := by
  have htend : Filter.Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 2))⁻¹ * (f (1 / ((k : ℝ) + 2)) - f 0))
      Filter.atTop (nhds f') := by
    have h1 := hd.tendsto_slope_zero_right
    have hseq : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => by show (0 : ℝ) < 1 / ((k : ℝ) + 2); positivity⟩
      have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
      refine h0.congr fun k => ?_; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    exact (h1.comp hseq).congr fun k => by simp only [Function.comp_apply, smul_eq_mul, zero_add]
  refine le_of_tendsto htend (Eventually.of_forall fun k => ?_)
  have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
  have hk_mem : (1 : ℝ) / ((k : ℝ) + 2) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨hk_pos.le, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hk_pos.le) (sub_nonpos.mpr (hmax hk_mem))

lemma deriv_nonneg_of_isMaxOn_right {f : ℝ → ℝ} {f' : ℝ}
    (hmax : IsMaxOn f (Set.Icc (0 : ℝ) 1) 1) (hd : HasDerivAt f f' 1) : 0 ≤ f' := by
  have htend : Filter.Tendsto (fun k : ℕ => (-(1 / ((k : ℝ) + 2)))⁻¹ * (f (1 + -(1 / ((k : ℝ) + 2))) - f 1))
      Filter.atTop (nhds f') := by
    have h1 := hd.tendsto_slope_zero_left
    have hseq : Filter.Tendsto (fun k : ℕ => -(1 / ((k : ℝ) + 2))) Filter.atTop (nhdsWithin 0 (Set.Iio 0)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k => by
        show -(1 / ((k : ℝ) + 2)) < 0; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]⟩
      have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (Filter.tendsto_add_atTop_nat 1)
      have hneg := h0.neg
      rw [neg_zero] at hneg
      refine hneg.congr fun k => ?_; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    exact (h1.comp hseq).congr fun k => by simp only [Function.comp_apply, smul_eq_mul]
  refine ge_of_tendsto htend (Eventually.of_forall fun k => ?_)
  have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
  have hk_le1 : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hk_mem : 1 + -(1 / ((k : ℝ) + 2)) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (by linarith)) (sub_nonpos.mpr (hmax hk_mem))

/-- Core 3-case non-i.i.d. Chebyshev exponential tilting lower bound (Appendix B):
for any independent distributions `p_j` on `Fin L` (`j : Fin m`), values `y : Fin L → ℝ`
bounded in `[a, b]` (`M = b - a ≥ 0`), `r : ℝ`, `n₀ > 0`, `δ > 0`,
`∑ f, (∏ j, p j (f j)) * min 1 ((1 + δ)^(-m) * exp(-m n₀ r + ∑ j, y (f j)))`
is at least `(1/2) * (1 + δ)^(-m) * exp(-m n₀ * sup_{u ∈ [0, 1]} (u r - Λ_m(u)) - 2 √(2 m) M)`. -/
lemma chebyshev_tilting_lower_bound {m L n₀ : ℕ} (hm : 0 < m) (hn₀ : 0 < n₀)
    (p : Fin m → Fin L → ℝ) (hp_nn : ∀ j k, 0 ≤ p j k) (hp_sum : ∀ j, ∑ k : Fin L, p j k = 1)
    (y : Fin L → ℝ) {a b δ r : ℝ} (hy : ∀ k, a ≤ y k ∧ y k ≤ b) (hδ : 0 < δ) :
    let M := b - a
    let Λ : ℝ → ℝ := fun u => (1 / ((m : ℝ) * (n₀ : ℝ))) *
      ∑ j : Fin m, Real.log (∑ k : Fin L, p j k * Real.exp (u * y k))
    (1 / 2 : ℝ) * (1 + δ) ^ (-(m : ℤ)) *
      Real.exp (-((m : ℝ) * (n₀ : ℝ)) * sSup ((fun u => u * r - Λ u) '' Set.Icc (0 : ℝ) 1) -
        2 * Real.sqrt (2 * (m : ℝ)) * M) ≤
    ∑ f : Fin m → Fin L, (∏ j : Fin m, p j (f j)) *
      min 1 ((1 + δ) ^ (-(m : ℤ)) * Real.exp (-((m : ℝ) * (n₀ : ℝ)) * r + ∑ j : Fin m, y (f j))) := by
  intro M Λ
  have hM_nn : 0 ≤ M := by
    have hL_ne : Nonempty (Fin L) := by
      by_contra h
      have hL0 : L = 0 := by
        cases L with
        | zero => rfl
        | succ k => exact absurd ⟨⟨0, Nat.succ_pos k⟩⟩ h
      subst hL0
      have := hp_sum ⟨0, hm⟩; simp at this
    obtain ⟨k₀⟩ := hL_ne
    linarith [(hy k₀).1, (hy k₀).2]
  have hmn : (0 : ℝ) < (m : ℝ) * (n₀ : ℝ) := by positivity
  -- Partition function `Z j u > 0` for all `j, u`!
  let Z : Fin m → ℝ → ℝ := fun j u => ∑ k : Fin L, p j k * Real.exp (u * y k)
  have hZ_pos : ∀ j u, 0 < Z j u := fun j u => by
    have h1 : Real.exp (min (u * a) (u * b)) ≤ Z j u := by
      calc Real.exp (min (u * a) (u * b))
          = (∑ k : Fin L, p j k) * Real.exp (min (u * a) (u * b)) := by rw [hp_sum j, one_mul]
        _ = ∑ k : Fin L, p j k * Real.exp (min (u * a) (u * b)) := Finset.sum_mul _ _ _
        _ ≤ ∑ k : Fin L, p j k * Real.exp (u * y k) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by
                rcases le_total 0 u with hu | hu
                · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left (hy k).1 hu)
                · exact le_trans (min_le_right _ _) (by nlinarith [(hy k).2])
              )) (hp_nn j k)
    exact lt_of_lt_of_le (Real.exp_pos _) h1
  -- Derivative of `Λ`: `Λ'(u) = (1 / (m n₀)) * ∑ j, (∑ k, p j k * exp(u y_k) * y_k) / Z j u`!
  let Λ' : ℝ → ℝ := fun u => (1 / ((m : ℝ) * (n₀ : ℝ))) *
    ∑ j : Fin m, (∑ k : Fin L, p j k * Real.exp (u * y k) * y k) / Z j u
  have hΛ_deriv : ∀ u : ℝ, HasDerivAt Λ (Λ' u) u := fun u => by
    have hZ_d : ∀ j : Fin m, HasDerivAt (Z j) (∑ k : Fin L, p j k * (Real.exp (u * y k) * y k)) u := fun j => by
      have hterm : ∀ k ∈ (Finset.univ : Finset (Fin L)),
          HasDerivAt (fun v => p j k * Real.exp (v * y k)) (p j k * (Real.exp (u * y k) * y k)) u := fun k _ => by
        have hlin : HasDerivAt (fun v : ℝ => v * y k) (1 * y k) u := (hasDerivAt_id' u).mul_const (y k)
        have h1 : HasDerivAt (fun v : ℝ => Real.exp (v * y k)) (Real.exp (u * y k) * (1 * y k)) u :=
          hlin.exp
        simpa [one_mul] using h1.const_mul (p j k)
      exact HasDerivAt.fun_sum hterm
    have hlog_d : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        HasDerivAt (fun v => Real.log (Z j v)) ((∑ k : Fin L, p j k * Real.exp (u * y k) * y k) / Z j u) u := fun j _ => by
      simpa [mul_assoc] using (hZ_d j).log (hZ_pos j u).ne'
    have hsum_d := HasDerivAt.fun_sum hlog_d
    exact hsum_d.const_mul (1 / ((m : ℝ) * (n₀ : ℝ)))
  -- Continuous `u ↦ u * r - Λ u` attains its maximum on `[0, 1]` at some `u_star ∈ [0, 1]`!
  have hcont_obj : Continuous (fun u : ℝ => u * r - Λ u) :=
    (continuous_id.mul continuous_const).sub (continuous_iff_continuousAt.mpr fun u => (hΛ_deriv u).continuousAt)
  obtain ⟨u_star, hu_star, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), le_rfl, zero_le_one⟩ hcont_obj.continuousOn
  have hsup_eq : sSup ((fun u => u * r - Λ u) '' Set.Icc (0 : ℝ) 1) = u_star * r - Λ u_star :=
    le_antisymm (csSup_le ⟨_, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hmax hu))
      (le_csSup ⟨u_star * r - Λ u_star, by rintro _ ⟨u, hu, rfl⟩; exact hmax hu⟩ ⟨u_star, hu_star, rfl⟩)
  rw [hsup_eq]
  -- Define tilted product law `q j k = p j k * exp(u_star * y k) / Z j u_star`!
  let q : Fin m → Fin L → ℝ := fun j k => p j k * Real.exp (u_star * y k) / Z j u_star
  have hq_nn : ∀ j k, 0 ≤ q j k := fun j k =>
    div_nonneg (mul_nonneg (hp_nn j k) (Real.exp_pos _).le) (hZ_pos j u_star).le
  have hq_sum : ∀ j, ∑ k : Fin L, q j k = 1 := fun j => by
    simp only [q, ← Finset.sum_div]; exact div_self (hZ_pos j u_star).ne'
  let μ : Fin m → ℝ := fun j => ∑ k : Fin L, q j k * y k
  have hμ_sum : ∑ j : Fin m, μ j = ((m : ℝ) * (n₀ : ℝ)) * Λ' u_star := by
    simp only [Λ', ← mul_assoc, mul_one_div_cancel hmn.ne', one_mul, μ, q]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ => by ring
  -- Bound each variance `∑ k, q j k * (y k - μ j)^2 ≤ M^2`!
  have hμ_Icc : ∀ j, a ≤ μ j ∧ μ j ≤ b := fun j => ⟨by
    calc a = (∑ k : Fin L, q j k) * a := by rw [hq_sum j, one_mul]
      _ = ∑ k : Fin L, q j k * a := Finset.sum_mul _ _ _
      _ ≤ ∑ k : Fin L, q j k * y k := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hy k).1 (hq_nn j k),
    by
    calc ∑ k : Fin L, q j k * y k
        ≤ ∑ k : Fin L, q j k * b := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hy k).2 (hq_nn j k)
      _ = (∑ k : Fin L, q j k) * b := (Finset.sum_mul _ _ _).symm
      _ = b := by rw [hq_sum j, one_mul]⟩
  have hvar_le : ∑ f : Fin m → Fin L, (∏ j : Fin m, q j (f j)) *
      ((∑ j : Fin m, (y (f j) - μ j)) ^ 2) ≤ (m : ℝ) * M ^ 2 := by
    rw [indep_sum_variance q y hq_sum]
    calc ∑ j : Fin m, ∑ k : Fin L, q j k * (y k - μ j) ^ 2
        ≤ ∑ j : Fin m, ∑ k : Fin L, q j k * M ^ 2 := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left ?_ (hq_nn j k)
          have h1 : |y k - μ j| ≤ M := abs_le.mpr ⟨by linarith [(hy k).1, (hμ_Icc j).2],
            by linarith [(hy k).2, (hμ_Icc j).1]⟩
          exact sq_le_sq' (by linarith [(abs_le.mp h1).1]) (abs_le.mp h1).2
      _ = ∑ j : Fin m, (∑ k : Fin L, q j k) * M ^ 2 := by simp_rw [← Finset.sum_mul]
      _ = (m : ℝ) * M ^ 2 := by simp [hq_sum]
  -- Define Chebyshev event `E = {f | |∑ j, y (f j) - ∑ j, μ j| ≤ Δ}` with `Δ = √(2 m) M`!
  set Δ : ℝ := Real.sqrt (2 * (m : ℝ)) * M
  have hΔ_nn : 0 ≤ Δ := mul_nonneg (Real.sqrt_nonneg _) hM_nn
  let E : Finset (Fin m → Fin L) :=
    Finset.univ.filter (fun f => |∑ j : Fin m, y (f j) - ∑ j : Fin m, μ j| ≤ Δ)
  have hQE_ge : (1 / 2 : ℝ) ≤ ∑ f ∈ E, ∏ j : Fin m, q j (f j) := by
    have hQ_tot : ∑ f : Fin m → Fin L, ∏ j : Fin m, q j (f j) = 1 := by
      rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun j _ => hq_sum j
    by_cases hM0 : M = 0
    · have hE_all : E = Finset.univ := by
        ext f; simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Δ, hM0, mul_zero]
        have h0 : ∀ j, y (f j) = μ j := fun j => by
          linarith [(hy (f j)).1, (hy (f j)).2, (hμ_Icc j).1, (hμ_Icc j).2, hM0]
        simp [h0]
      rw [hE_all, hQ_tot]; norm_num
    · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
      have hΔ_sq : Δ ^ 2 = 2 * (m : ℝ) * M ^ 2 := by
        simp only [Δ, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))]
      have hΔ_sq_pos : 0 < Δ ^ 2 := by rw [hΔ_sq]; positivity
      have hcomp_le : (∑ f ∈ Eᶜ, ∏ j : Fin m, q j (f j)) * Δ ^ 2 ≤ (m : ℝ) * M ^ 2 := by
        calc (∑ f ∈ Eᶜ, ∏ j : Fin m, q j (f j)) * Δ ^ 2
            = ∑ f ∈ Eᶜ, (∏ j : Fin m, q j (f j)) * Δ ^ 2 := Finset.sum_mul _ _ _
          _ ≤ ∑ f ∈ Eᶜ, (∏ j : Fin m, q j (f j)) * ((∑ j : Fin m, (y (f j) - μ j)) ^ 2) := by
              refine Finset.sum_le_sum fun f hf => mul_le_mul_of_nonneg_left ?_
                (Finset.prod_nonneg fun j _ => hq_nn j (f j))
              have hnot : Δ < |∑ j : Fin m, y (f j) - ∑ j : Fin m, μ j| := by
                simpa [E] using hf
              rw [Finset.sum_sub_distrib, ← sq_abs (∑ j : Fin m, y (f j) - ∑ j : Fin m, μ j)]
              exact pow_le_pow_left₀ hΔ_nn hnot.le 2
          _ ≤ ∑ f : Fin m → Fin L, (∏ j : Fin m, q j (f j)) * ((∑ j : Fin m, (y (f j) - μ j)) ^ 2) :=
              Finset.sum_le_univ_sum_of_nonneg fun f =>
                mul_nonneg (Finset.prod_nonneg fun j _ => hq_nn j (f j)) (sq_nonneg _)
          _ ≤ (m : ℝ) * M ^ 2 := hvar_le
      have hcomp_half : ∑ f ∈ Eᶜ, ∏ j : Fin m, q j (f j) ≤ 1 / 2 := by
        rw [hΔ_sq] at hcomp_le; nlinarith [show (0 : ℝ) < (m : ℝ) * M ^ 2 by positivity]
      have hsplit : ∑ f ∈ E, (∏ j : Fin m, q j (f j)) + ∑ f ∈ Eᶜ, (∏ j : Fin m, q j (f j)) = 1 := by
        rw [Finset.sum_add_sum_compl, hQ_tot]
      linarith
  -- Change of measure identity: `∏ j, p j (f j) = (∏ j, q j (f j)) * exp(m n₀ Λ(u*) - u* ∑ j, y (f j))`!
  have hchg : ∀ f : Fin m → Fin L,
      ∏ j : Fin m, p j (f j) = (∏ j : Fin m, q j (f j)) *
        Real.exp (((m : ℝ) * (n₀ : ℝ)) * Λ u_star - u_star * ∑ j : Fin m, y (f j)) := fun f => by
    have hZ_prod : Real.exp (((m : ℝ) * (n₀ : ℝ)) * Λ u_star) = ∏ j : Fin m, Z j u_star := by
      simp only [Λ, ← mul_assoc, mul_one_div_cancel hmn.ne', one_mul, Real.exp_sum]
      exact Finset.prod_congr rfl fun j _ => Real.exp_log (hZ_pos j u_star)
    have hY_prod : Real.exp (-(u_star * ∑ j : Fin m, y (f j))) = ∏ j : Fin m, Real.exp (-(u_star * y (f j))) := by
      rw [← Real.exp_sum, Finset.mul_sum, Finset.sum_neg_distrib]
    rw [sub_eq_add_neg, Real.exp_add, hZ_prod, hY_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [q]
    rw [← mul_assoc, div_mul_cancel₀ _ (hZ_pos j u_star).ne', mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hpoint : ∀ f ∈ E,
      (1 + δ) ^ (-(m : ℤ)) * Real.exp (-((m : ℝ) * (n₀ : ℝ)) * (u_star * r - Λ u_star) - 2 * Δ) ≤
      Real.exp (((m : ℝ) * (n₀ : ℝ)) * Λ u_star - u_star * ∑ j : Fin m, y (f j)) *
        min 1 ((1 + δ) ^ (-(m : ℤ)) * Real.exp (-((m : ℝ) * (n₀ : ℝ)) * r + ∑ j : Fin m, y (f j))) := by
    intro f hf
    have hS : |∑ j : Fin m, y (f j) - ((m : ℝ) * (n₀ : ℝ)) * Λ' u_star| ≤ Δ := by
      rw [← hμ_sum]; exact (Finset.mem_filter.mp hf).2
    have h1δ_le1 : (1 + δ) ^ (-(m : ℤ)) ≤ 1 := by
      rw [zpow_neg, zpow_natCast, inv_le_one_iff₀]; right
      exact one_le_pow₀ (by linarith)
    have h1δ_pos : 0 < (1 + δ) ^ (-(m : ℤ)) := zpow_pos (by linarith) _
    have hobj_d : HasDerivAt (fun u : ℝ => u * r - Λ u) (r - Λ' u_star) u_star := by
      have h1 : HasDerivAt (fun u : ℝ => u * r) r u_star := by
        simpa [one_mul] using (hasDerivAt_id' u_star).mul_const r
      exact h1.sub (hΛ_deriv u_star)
    rcases eq_or_lt_of_le hu_star.1 with hu0 | hu_pos
    · have hΛ0 : Λ 0 = 0 := by simp [Λ, hp_sum]
      have hmax0 : IsMaxOn (fun u : ℝ => u * r - Λ u) (Set.Icc (0 : ℝ) 1) 0 := by
        intro u hu; have := hmax hu; rwa [← hu0] at this
      have hobj_d0 : HasDerivAt (fun u : ℝ => u * r - Λ u) (r - Λ' 0) 0 := by
        have h1 : HasDerivAt (fun u : ℝ => u * r) r 0 := by
          simpa [one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const r
        exact h1.sub (hΛ_deriv 0)
      have hderiv_le : r - Λ' 0 ≤ 0 := deriv_nonpos_of_isMaxOn_left hmax0 hobj_d0
      rw [← hu0, hΛ0, zero_mul, sub_zero, zero_mul, sub_zero, mul_zero, mul_zero, zero_sub,
        Real.exp_zero, one_mul]
      have hS_ge : ((m : ℝ) * (n₀ : ℝ)) * r - Δ ≤ ∑ j : Fin m, y (f j) := by
        have := (abs_le.mp hS).1; rw [← hu0] at this; nlinarith
      refine le_min (le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by linarith)) h1δ_pos.le) (by linarith)) ?_
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) h1δ_pos.le
    · rcases eq_or_lt_of_le hu_star.2 with hu1 | hu_lt1
      · have hmax1 : IsMaxOn (fun u : ℝ => u * r - Λ u) (Set.Icc (0 : ℝ) 1) 1 := by
          intro u hu; have := hmax hu; rwa [hu1] at this
        have hobj_d1 : HasDerivAt (fun u : ℝ => u * r - Λ u) (r - Λ' 1) 1 := by
          have h1 : HasDerivAt (fun u : ℝ => u * r) r 1 := by
            simpa [one_mul] using (hasDerivAt_id' (1 : ℝ)).mul_const r
          exact h1.sub (hΛ_deriv 1)
        have hderiv_ge : 0 ≤ r - Λ' 1 := deriv_nonneg_of_isMaxOn_right hmax1 hobj_d1
        rw [hu1, one_mul, one_mul]
        have hS_le : -((m : ℝ) * (n₀ : ℝ)) * r + ∑ j : Fin m, y (f j) ≤ Δ := by
          have := (abs_le.mp hS).2; rw [hu1] at this; nlinarith
        have hmin_ge : (1 + δ) ^ (-(m : ℤ)) * Real.exp (-Δ) *
            Real.exp (-((m : ℝ) * (n₀ : ℝ)) * r + ∑ j : Fin m, y (f j)) ≤
            min 1 ((1 + δ) ^ (-(m : ℤ)) * Real.exp (-((m : ℝ) * (n₀ : ℝ)) * r + ∑ j : Fin m, y (f j))) := by
          refine le_min ?_ ?_
          · rw [mul_assoc, ← Real.exp_add]
            calc (1 + δ) ^ (-(m : ℤ)) * Real.exp (-Δ + (-((m : ℝ) * (n₀ : ℝ)) * r + ∑ j : Fin m, y (f j)))
                ≤ 1 * 1 := mul_le_mul h1δ_le1 (Real.exp_le_one_iff.mpr (by linarith)) (Real.exp_pos _).le zero_le_one
              _ = 1 := one_mul 1
          · rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_left (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith))) h1δ_pos.le
        calc (1 + δ) ^ (-(m : ℤ)) * Real.exp (-((m : ℝ) * (n₀ : ℝ)) * (r - Λ 1) - 2 * Δ)
            ≤ (1 + δ) ^ (-(m : ℤ)) * Real.exp (-((m : ℝ) * (n₀ : ℝ)) * (r - Λ 1) - Δ) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) h1δ_pos.le
          _ = Real.exp (((m : ℝ) * (n₀ : ℝ)) * Λ 1 - ∑ j : Fin m, y (f j)) *
              ((1 + δ) ^ (-(m : ℤ)) * Real.exp (-Δ) *
                Real.exp (-((m : ℝ) * (n₀ : ℝ)) * r + ∑ j : Fin m, y (f j))) := by
              rw [mul_comm (Real.exp (((m : ℝ) * (n₀ : ℝ)) * Λ 1 - ∑ j : Fin m, y (f j))),
                mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hmin_ge (Real.exp_pos _).le
      · have hderiv0 : r - Λ' u_star = 0 :=
          (IsLocalMax.hasDerivAt_eq_zero (hmax.isLocalMax (Icc_mem_nhds hu_pos hu_lt1)) hobj_d)
        have hS_r : |∑ j : Fin m, y (f j) - ((m : ℝ) * (n₀ : ℝ)) * r| ≤ Δ := by
          have : Λ' u_star = r := by linarith
          rwa [this] at hS
        rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le]
        refine le_min ?_ ?_
        · calc (1 + δ) ^ (-(m : ℤ)) * Real.exp (-((m : ℝ) * (n₀ : ℝ)) * (u_star * r - Λ u_star) - 2 * Δ)
              ≤ 1 * Real.exp (((m : ℝ) * (n₀ : ℝ)) * Λ u_star - u_star * ∑ j : Fin m, y (f j)) :=
                mul_le_mul h1δ_le1 (Real.exp_le_exp.mpr (by
                  have := (abs_le.mp hS_r).2; nlinarith [hu_pos, hu_lt1, hΔ_nn])) (Real.exp_pos _).le zero_le_one
            _ = Real.exp (((m : ℝ) * (n₀ : ℝ)) * Λ u_star - u_star * ∑ j : Fin m, y (f j)) * 1 := by ring
        · rw [mul_left_comm (Real.exp _), ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
            have := (abs_le.mp hS_r).1; nlinarith [hu_pos, hu_lt1, hΔ_nn])) h1δ_pos.le
  -- Sum over `f ∈ E`!
  have hΔ_assoc : 2 * Real.sqrt (2 * (m : ℝ)) * M = 2 * Δ := by simp only [Δ]; ring
  rw [hΔ_assoc]
  calc (1 / 2 : ℝ) * (1 + δ) ^ (-(m : ℤ)) *
        Real.exp (-((m : ℝ) * (n₀ : ℝ)) * (u_star * r - Λ u_star) - 2 * Δ)
      ≤ (∑ f ∈ E, ∏ j : Fin m, q j (f j)) *
        ((1 + δ) ^ (-(m : ℤ)) * Real.exp (-((m : ℝ) * (n₀ : ℝ)) * (u_star * r - Λ u_star) - 2 * Δ)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hQE_ge (mul_nonneg (zpow_nonneg (by linarith) _) (Real.exp_pos _).le)
    _ = ∑ f ∈ E, (∏ j : Fin m, q j (f j)) *
        ((1 + δ) ^ (-(m : ℤ)) * Real.exp (-((m : ℝ) * (n₀ : ℝ)) * (u_star * r - Λ u_star) - 2 * Δ)) :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ f ∈ E, (∏ j : Fin m, q j (f j)) *
        (Real.exp (((m : ℝ) * (n₀ : ℝ)) * Λ u_star - u_star * ∑ j : Fin m, y (f j)) *
          min 1 ((1 + δ) ^ (-(m : ℤ)) * Real.exp (-((m : ℝ) * (n₀ : ℝ)) * r + ∑ j : Fin m, y (f j)))) :=
        Finset.sum_le_sum fun f hf => mul_le_mul_of_nonneg_left (hpoint f hf)
          (Finset.prod_nonneg fun j _ => hq_nn j (f j))
    _ = ∑ f ∈ E, (∏ j : Fin m, p j (f j)) *
        min 1 ((1 + δ) ^ (-(m : ℤ)) * Real.exp (-((m : ℝ) * (n₀ : ℝ)) * r + ∑ j : Fin m, y (f j))) := by
        refine Finset.sum_congr rfl fun f _ => ?_; rw [← mul_assoc, ← hchg f]
    _ ≤ ∑ f : Fin m → Fin L, (∏ j : Fin m, p j (f j)) *
        min 1 ((1 + δ) ^ (-(m : ℤ)) * Real.exp (-((m : ℝ) * (n₀ : ℝ)) * r + ∑ j : Fin m, y (f j))) :=
        Finset.sum_le_univ_sum_of_nonneg fun f =>
          mul_nonneg (Finset.prod_nonneg fun j _ => hp_nn j (f j))
            (le_min zero_le_one (mul_nonneg (zpow_nonneg (by linarith) _) (Real.exp_pos _).le))

end InfoTheory.PaperProofs.CompositeQuantumStrongConverseExponent
