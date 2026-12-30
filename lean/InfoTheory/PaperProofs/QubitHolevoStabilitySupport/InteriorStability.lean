import InfoTheory.PaperProofs.QubitHolevoStabilitySupport.InteriorStabilityPartA
import InfoTheory.PaperProofs.QubitHolevoStabilitySupport.BlochConcavity
import InfoTheory.PaperProofs.QubitHolevoStabilitySupport.DephasingStability

/-!
# Interior-Choi Qubit Holevo Stability — Parts (b) and (c) of Theorem 1

Formalizes under Assumption 1 (`WuBlockEntropyInequality`):
1. `channelPower`: `QuantumChannel (2 ^ m) (2 ^ m)` realizing `N^{⊗ m}`.
2. `isolateSiteEquiv`: site-isolation equivalence `Fin (2 ^ (m + 1)) ≃ Fin (2 * 2 ^ m)`
   putting site `j` first and the remaining `m` sites in `Fin (2 ^ m)`.
3. `matEntropy_le_sum_singleSiteMarginals`: `S(σ) ≤ ∑_r S(σ_r)` for `n`-qubit states.
4. `convexRoof_channelPower_ge_sum`: superadditivity `F_{N^{⊗ m}}(b) ≥ ∑_r F_N(b_r)`.
5. **Theorem 1(b)** (`theorem1b_tensor_power_stability`):
   `n χ(N) - χ(N^{⊗ n}; E) ≥ (2 k_*(λ) s² / ln 2) ∑_x p_x max_j det(ρ_{x,j})`.
6. **Theorem 1(c)** (`theorem1c_pure_product_uniqueness`):
   if `λ > 0`, `s > 0`, and `χ(N^{⊗ n}; E) = n χ(N)`, then every signal `ρ_x` with
   `p_x > 0` is a pure product state `⨂_{j=1}^n |φ_{x,j}⟩⟨φ_{x,j}|`.
-/

open scoped Matrix ComplexOrder BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.QubitHolevoStability

noncomputable section

/-! ### `m`-Fold Tensor Power Channel `N^{⊗ m}` as a `QuantumChannel` -/

/-- The `m`-fold tensor power of a qubit channel `N` packaged as a `QuantumChannel (2 ^ m) (2 ^ m)`. -/
def channelPower (N : QuantumChannel 2 2) (m : ℕ) : QuantumChannel (2 ^ m) (2 ^ m) where
  numKraus := Fintype.card (Fin m → Fin N.numKraus)
  kraus := fun k =>
    let e := Fintype.equivFin (Fin m → Fin N.numKraus)
    kronPowerMat m (fun j => N.kraus (e.symm k j))
  tracePreserving := by
    let e := Fintype.equivFin (Fin m → Fin N.numKraus)
    rw [Equiv.sum_comp e.symm (fun s : Fin m → Fin N.numKraus =>
      (kronPowerMat m (fun j => N.kraus (s j)))ᴴ * kronPowerMat m (fun j => N.kraus (s j)))]
    simp_rw [kronPowerMat_conjTranspose, kronPowerMat_mul]
    ext i k
    simp only [Matrix.sum_apply, kronPowerMat_apply, Matrix.one_apply]
    rw [← Fintype.prod_sum (fun (j : Fin m) (a : Fin N.numKraus) =>
      ((N.kraus a)ᴴ * N.kraus a) (bitOfIdx m i j) (bitOfIdx m k j))]
    have htp : ∀ j : Fin m,
        ∑ a : Fin N.numKraus, ((N.kraus a)ᴴ * N.kraus a) (bitOfIdx m i j) (bitOfIdx m k j) =
        if bitOfIdx m i j = bitOfIdx m k j then 1 else 0 := fun j => by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M (bitOfIdx m i j) (bitOfIdx m k j))
        N.tracePreserving
      simpa [Matrix.sum_apply, Matrix.one_apply] using h
    simp_rw [htp]
    by_cases hik : i = k
    · subst hik; simp
    · rw [if_neg hik]
      have hne : ∃ j : Fin m, bitOfIdx m i j ≠ bitOfIdx m k j := by
        by_contra hall; push Not at hall
        exact hik ((bitEquiv m).injective (funext hall))
      obtain ⟨j₀, hj₀⟩ := hne
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

lemma channelPower_applyMat (N : QuantumChannel 2 2) (m : ℕ)
    (ρ : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    (channelPower N m).applyMat ρ = channelPowerApply N m ρ := by
  let e := Fintype.equivFin (Fin m → Fin N.numKraus)
  unfold QuantumChannel.applyMat channelPower channelPowerApply
  dsimp only
  exact Equiv.sum_comp e.symm (fun s : Fin m → Fin N.numKraus =>
    kronPowerMat m (fun j => N.kraus (s j)) * ρ * (kronPowerMat m (fun j => N.kraus (s j)))ᴴ)

/-! ### Matrix Reindexing by an Equivalence (Unitary Conjugation) -/

/-- Reindex a square matrix by an equivalence `e : Fin d₁ ≃ Fin d₂`. -/
def reindexMat {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) (M : Matrix (Fin d₁) (Fin d₁) ℂ) :
    Matrix (Fin d₂) (Fin d₂) ℂ :=
  Matrix.of fun a b => M (e.symm a) (e.symm b)

/-- Permutation matrix associated with `e : Fin d₁ ≃ Fin d₂`. -/
def permMat {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) : Matrix (Fin d₂) (Fin d₁) ℂ :=
  Matrix.of fun a i => if e i = a then 1 else 0

lemma reindexMat_eq_perm_conj {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂)
    (M : Matrix (Fin d₁) (Fin d₁) ℂ) :
    reindexMat e M = permMat e * M * (permMat e)ᴴ := by
  ext a b
  simp only [reindexMat, permMat, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single (e.symm b)]
  · rw [Finset.sum_eq_single (e.symm a)]
    · simp
    · intro i _ hi
      have hne : e i ≠ a := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    have hne : e j ≠ b := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma reindexMat_posSemidef {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂)
    {M : Matrix (Fin d₁) (Fin d₁) ℂ} (hM : M.PosSemidef) :
    (reindexMat e M).PosSemidef := by
  rw [reindexMat_eq_perm_conj]
  exact hM.mul_mul_conjTranspose_same (permMat e)

lemma reindexMat_trace {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂)
    (M : Matrix (Fin d₁) (Fin d₁) ℂ) :
    (reindexMat e M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, reindexMat, Matrix.of_apply]
  exact Equiv.sum_comp e.symm (fun i => M i i)

/-- Reindex a density matrix by an equivalence `e : Fin d₁ ≃ Fin d₂`. -/
def reindexDensity {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂) (ρ : DensityMatrix d₁) : DensityMatrix d₂ where
  mat := reindexMat e ρ.mat
  posSemidef := reindexMat_posSemidef e ρ.posSemidef
  trace_one := by rw [reindexMat_trace, ρ.trace_one]

lemma matEntropy_reindexMat {d₁ d₂ : ℕ} (e : Fin d₁ ≃ Fin d₂)
    {M : Matrix (Fin d₁) (Fin d₁) ℂ} (hM : M.PosSemidef) :
    matEntropy (reindexMat e M) = matEntropy M := by
  have hd : d₁ = d₂ := by
    have h := Fintype.card_congr e
    simpa using h
  subst hd
  rw [reindexMat_eq_perm_conj]
  have hUl : (permMat e)ᴴ * permMat e = 1 := by
    ext i j
    simp only [permMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (e i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : e j ≠ e i := fun h => hij (e.injective h.symm)
        simp [hij, hne]
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  exact matEntropy_unitary_conj (permMat e) hUl M

/-! ### Site-Isolation Equivalence `Fin (2 ^ (m + 1)) ≃ Fin (2 * 2 ^ m)` -/

/-- Equivalence isolating site `j : Fin (m + 1)` as the leading qubit and keeping the remaining
`m` sites in order via `Fin.succAbove` / `Fin.insertNth`. -/
def isolateSiteEquiv (m : ℕ) (j : Fin (m + 1)) : Fin (2 ^ (m + 1)) ≃ Fin (2 * 2 ^ m) where
  toFun idx :=
    qubitIdx (bitOfIdx (m + 1) idx j) (idxOfBits m (fun k => bitOfIdx (m + 1) idx (j.succAbove k)))
  invFun p :=
    let b : Fin 2 := ⟨p.1 / 2 ^ m, Nat.div_lt_of_lt_mul (by linarith [p.2])⟩
    let r : Fin (2 ^ m) := ⟨p.1 % 2 ^ m, Nat.mod_lt _ (by positivity)⟩
    idxOfBits (m + 1) (j.insertNth b (bitOfIdx m r))
  left_inv idx := by
    dsimp only
    let q := qubitIdx (bitOfIdx (m + 1) idx j)
      (idxOfBits m (fun k => bitOfIdx (m + 1) idx (j.succAbove k)))
    have hb : (⟨q.1 / 2 ^ m, Nat.div_lt_of_lt_mul (by linarith [q.2])⟩ : Fin 2) = bitOfIdx (m + 1) idx j :=
      Fin.ext (qubitIdx_div _ _)
    have hr : (⟨q.1 % 2 ^ m, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ m)) =
        idxOfBits m (fun k => bitOfIdx (m + 1) idx (j.succAbove k)) :=
      Fin.ext (qubitIdx_mod _ _)
    change idxOfBits (m + 1) (j.insertNth ⟨q.1 / 2 ^ m, _⟩ (bitOfIdx m ⟨q.1 % 2 ^ m, _⟩)) = idx
    rw [hb, hr]
    apply (bitEquiv (m + 1)).injective
    funext l
    change bitOfIdx (m + 1) (idxOfBits (m + 1) _) l = bitOfIdx (m + 1) idx l
    rw [bitOfIdx_idxOfBits]
    by_cases hlj : l = j
    · subst hlj; simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hlj
      simp [bitOfIdx_idxOfBits]
  right_inv p := by
    dsimp only
    let b : Fin 2 := ⟨p.1 / 2 ^ m, Nat.div_lt_of_lt_mul (by linarith [p.2])⟩
    let r : Fin (2 ^ m) := ⟨p.1 % 2 ^ m, Nat.mod_lt _ (by positivity)⟩
    have h1 : bitOfIdx (m + 1) (idxOfBits (m + 1) (j.insertNth b (bitOfIdx m r))) j = b := by
      rw [bitOfIdx_idxOfBits]; simp
    have h2 : (fun k : Fin m =>
        bitOfIdx (m + 1) (idxOfBits (m + 1) (j.insertNth b (bitOfIdx m r))) (j.succAbove k)) =
        bitOfIdx m r := by
      funext k; rw [bitOfIdx_idxOfBits]; simp
    rw [h1, h2, idxOfBits_bitOfIdx]
    ext; dsimp [qubitIdx, b, r]
    exact Nat.div_add_mod' p.1 (2 ^ m)

lemma isolateSiteEquiv_symm_qubitIdx (m : ℕ) (j : Fin (m + 1)) (b : Fin 2) (r : Fin (2 ^ m)) :
    (isolateSiteEquiv m j).symm (qubitIdx b r) =
      idxOfBits (m + 1) (j.insertNth b (bitOfIdx m r)) := by
  apply (isolateSiteEquiv m j).injective
  rw [Equiv.apply_symm_apply]
  dsimp only [isolateSiteEquiv, Equiv.coe_fn_mk]
  have h1 : bitOfIdx (m + 1) (idxOfBits (m + 1) (j.insertNth b (bitOfIdx m r))) j = b := by
    rw [bitOfIdx_idxOfBits]; simp
  have h2 : (fun k : Fin m =>
      bitOfIdx (m + 1) (idxOfBits (m + 1) (j.insertNth b (bitOfIdx m r))) (j.succAbove k)) =
      bitOfIdx m r := by
    funext k; rw [bitOfIdx_idxOfBits]; simp
  rw [h1, h2, idxOfBits_bitOfIdx]

lemma marginalA_reindex_isolateSite (m : ℕ) (j : Fin (m + 1)) (ρ : DensityMatrix (2 ^ (m + 1))) :
    marginalA (reindexDensity (isolateSiteEquiv m j) ρ) = singleSiteMarginal ρ j := by
  apply densityMatrix_ext
  ext b₁ b₂
  change (∑ r : Fin (2 ^ m),
      ρ.mat ((isolateSiteEquiv m j).symm (qubitIdx b₁ r))
            ((isolateSiteEquiv m j).symm (qubitIdx b₂ r))) =
    ∑ x : {f : Fin (m + 1) → Fin 2 // f j = 0},
      ρ.mat (idxOfBits (m + 1) (Function.update x.1 j b₁))
            (idxOfBits (m + 1) (Function.update x.1 j b₂))
  let e : Fin (2 ^ m) ≃ {f : Fin (m + 1) → Fin 2 // f j = 0} :=
    { toFun := fun r => ⟨j.insertNth 0 (bitOfIdx m r), by simp⟩
      invFun := fun x => idxOfBits m (fun k => x.1 (j.succAbove k))
      left_inv := fun r => by
        apply (bitEquiv m).injective; funext k
        change bitOfIdx m (idxOfBits m _) k = bitOfIdx m r k
        rw [bitOfIdx_idxOfBits]; simp
      right_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext; funext l
        by_cases hlj : l = j
        · subst hlj; simp [hf]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hlj
          simp [bitOfIdx_idxOfBits] }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [isolateSiteEquiv_symm_qubitIdx, isolateSiteEquiv_symm_qubitIdx]
  have hupd : ∀ b : Fin 2, Function.update (e r).1 j b = j.insertNth b (bitOfIdx m r) := fun b => by
    funext l
    by_cases hlj : l = j
    · subst hlj; simp [e]
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hlj
      simp [e, Fin.succAbove_ne]
  rw [hupd b₁, hupd b₂]

lemma singleSiteMarginal_marginalB_isolateSite (m : ℕ) (j : Fin (m + 1)) (k : Fin m)
    (ρ : DensityMatrix (2 ^ (m + 1))) :
    singleSiteMarginal (marginalB (reindexDensity (isolateSiteEquiv m j) ρ)) k =
      singleSiteMarginal ρ (j.succAbove k) := by
  apply densityMatrix_ext
  ext c₁ c₂
  change (∑ x : {g : Fin m → Fin 2 // g k = 0}, ∑ b : Fin 2,
      ρ.mat ((isolateSiteEquiv m j).symm (qubitIdx b (idxOfBits m (Function.update x.1 k c₁))))
            ((isolateSiteEquiv m j).symm (qubitIdx b (idxOfBits m (Function.update x.1 k c₂))))) =
    ∑ y : {f : Fin (m + 1) → Fin 2 // f (j.succAbove k) = 0},
      ρ.mat (idxOfBits (m + 1) (Function.update y.1 (j.succAbove k) c₁))
            (idxOfBits (m + 1) (Function.update y.1 (j.succAbove k) c₂))
  let e : {g : Fin m → Fin 2 // g k = 0} × Fin 2 ≃
      {f : Fin (m + 1) → Fin 2 // f (j.succAbove k) = 0} :=
    { toFun := fun p => ⟨j.insertNth p.2 p.1.1, by simp [p.1.2]⟩
      invFun := fun y => (⟨fun r => y.1 (j.succAbove r), y.2⟩, y.1 j)
      left_inv := fun ⟨⟨g, hg⟩, b⟩ => by
        apply Prod.ext
        · apply Subtype.ext; funext r; simp
        · simp
      right_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext; funext l
        by_cases hlj : l = j
        · subst hlj; simp
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hlj; simp }
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun ⟨⟨g, hg⟩, b⟩ _ => ?_
  rw [isolateSiteEquiv_symm_qubitIdx, isolateSiteEquiv_symm_qubitIdx]
  have hupd : ∀ c : Fin 2,
      j.insertNth (α := fun _ => Fin 2) b (bitOfIdx m (idxOfBits m (Function.update g k c))) =
      Function.update (j.insertNth (α := fun _ => Fin 2) b g) (j.succAbove k) c := fun c => by
    funext l
    by_cases hlj : l = j
    · rw [hlj, Fin.insertNth_apply_same, Function.update_of_ne (Fin.succAbove_ne j k).symm,
        Fin.insertNth_apply_same]
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hlj
      simp only [Fin.insertNth_apply_succAbove, bitOfIdx_idxOfBits]
      by_cases hrk : r = k
      · subst hrk
        rw [Function.update_self, Function.update_self]
      · have hne : j.succAbove r ≠ j.succAbove k := fun h => hrk (Fin.succAbove_right_injective h)
        rw [Function.update_of_ne hrk, Function.update_of_ne hne, Fin.insertNth_apply_succAbove]
  rw [hupd c₁, hupd c₂]; rfl

/-- Key intertwining identity: isolating site `j` conjugates `N^{⊗(m+1)}` to `N ⊗ N^{⊗ m}`. -/
lemma tensorChannelApply_isolateSite (N : QuantumChannel 2 2) (m : ℕ) (j : Fin (m + 1))
    (ρ : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ) :
    tensorChannelApply N (channelPower N m) (reindexMat (isolateSiteEquiv m j) ρ) =
      reindexMat (isolateSiteEquiv m j) (channelPowerApply N (m + 1) ρ) := by
  let eK := Fintype.equivFin (Fin m → Fin N.numKraus)
  let eS : Fin N.numKraus × Fin (channelPower N m).numKraus ≃ (Fin (m + 1) → Fin N.numKraus) :=
    { toFun := fun p => j.insertNth (α := fun _ => Fin N.numKraus) p.1 (eK.symm p.2)
      invFun := fun s => (s j, eK (fun k => s (j.succAbove k)))
      left_inv := fun ⟨a, k⟩ => by
        apply Prod.ext
        · simp
        · dsimp only
          have h : (fun r : Fin m => j.insertNth (α := fun _ => Fin N.numKraus) a (eK.symm k) (j.succAbove r)) =
              eK.symm k := by
            funext r; simp
          rw [h]
          exact eK.apply_symm_apply k
      right_inv := fun s => by
        funext l
        dsimp only
        by_cases hlj : l = j
        · rw [hlj, Fin.insertNth_apply_same]
        · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hlj
          simp [eK] }
  -- Helper: Kraus operator intertwining
  have hkraus_eq : ∀ (a : Fin N.numKraus) (k : Fin (channelPower N m).numKraus),
      kronMat (N.kraus a) ((channelPower N m).kraus k) =
      reindexMat (isolateSiteEquiv m j) (kronPowerMat (m + 1) (fun l => N.kraus (eS (a, k) l))) := by
    intro a k
    ext p q
    rcases qubitIdx_surj p with ⟨b₁, r₁, rfl⟩
    rcases qubitIdx_surj q with ⟨b₂, r₂, rfl⟩
    simp only [kronMat, reindexMat, Matrix.of_apply, channelPower,
      isolateSiteEquiv_symm_qubitIdx, kronPowerMat_apply]
    have hd1 : (⟨(qubitIdx b₁ r₁).1 / 2 ^ m, Nat.div_lt_of_lt_mul (by linarith [(qubitIdx b₁ r₁).2])⟩ : Fin 2) = b₁ :=
      Fin.ext (qubitIdx_div b₁ r₁)
    have hm1 : (⟨(qubitIdx b₁ r₁).1 % 2 ^ m, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ m)) = r₁ :=
      Fin.ext (qubitIdx_mod b₁ r₁)
    have hd2 : (⟨(qubitIdx b₂ r₂).1 / 2 ^ m, Nat.div_lt_of_lt_mul (by linarith [(qubitIdx b₂ r₂).2])⟩ : Fin 2) = b₂ :=
      Fin.ext (qubitIdx_div b₂ r₂)
    have hm2 : (⟨(qubitIdx b₂ r₂).1 % 2 ^ m, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ m)) = r₂ :=
      Fin.ext (qubitIdx_mod b₂ r₂)
    rw [hd1, hm1, hd2, hm2, Fin.prod_univ_succAbove _ j]
    congr 1
    · have hsj : a = eS (a, k) j := by simp [eS]
      have hb1 : b₁ = bitOfIdx (m + 1) (idxOfBits (m + 1) (j.insertNth b₁ (bitOfIdx m r₁))) j := by
        rw [bitOfIdx_idxOfBits, Fin.insertNth_apply_same]
      have hb2 : b₂ = bitOfIdx (m + 1) (idxOfBits (m + 1) (j.insertNth b₂ (bitOfIdx m r₂))) j := by
        rw [bitOfIdx_idxOfBits, Fin.insertNth_apply_same]
      exact congr (congr (congrArg N.kraus hsj) hb1) hb2
    · refine Finset.prod_congr rfl fun l _ => ?_
      have hsl : eK.symm k l = eS (a, k) (j.succAbove l) := by simp [eS]
      have hb1 : bitOfIdx m r₁ l =
          bitOfIdx (m + 1) (idxOfBits (m + 1) (j.insertNth b₁ (bitOfIdx m r₁))) (j.succAbove l) := by
        rw [bitOfIdx_idxOfBits, Fin.insertNth_apply_succAbove]
      have hb2 : bitOfIdx m r₂ l =
          bitOfIdx (m + 1) (idxOfBits (m + 1) (j.insertNth b₂ (bitOfIdx m r₂))) (j.succAbove l) := by
        rw [bitOfIdx_idxOfBits, Fin.insertNth_apply_succAbove]
      exact congr (congr (congrArg N.kraus hsl) hb1) hb2
  -- Helper: `reindexMat e (A * B) = reindexMat e A * reindexMat e B` and `reindexMat e Aᴴ = (reindexMat e A)ᴴ`
  have hreindex_mul : ∀ (A B : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ),
      reindexMat (isolateSiteEquiv m j) (A * B) =
      reindexMat (isolateSiteEquiv m j) A * reindexMat (isolateSiteEquiv m j) B := by
    intro A B; ext p q
    simp only [reindexMat, Matrix.of_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp (isolateSiteEquiv m j).symm (fun x => A _ x * B x _)).symm
  have hreindex_conj : ∀ (A : Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ),
      reindexMat (isolateSiteEquiv m j) Aᴴ = (reindexMat (isolateSiteEquiv m j) A)ᴴ := by
    intro A; ext p q; simp [reindexMat, Matrix.conjTranspose_apply]
  have hreindex_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Matrix (Fin (2 ^ (m + 1))) (Fin (2 ^ (m + 1))) ℂ),
      reindexMat (isolateSiteEquiv m j) (∑ i ∈ s, f i) = ∑ i ∈ s, reindexMat (isolateSiteEquiv m j) (f i) := by
    intro ι s f; ext p q; simp [reindexMat]
  unfold tensorChannelApply channelPowerApply
  rw [← Fintype.sum_prod_type', hreindex_sum, ← Equiv.sum_comp eS]
  refine Finset.sum_congr rfl fun ⟨a, k⟩ _ => ?_
  rw [hkraus_eq a k, ← hreindex_conj, ← hreindex_mul, ← hreindex_mul]

/-! ### `n`-Qubit Subadditivity and Single-Site Marginals under `N^{⊗ n}` -/

lemma matEntropy_le_sum_singleSiteMarginals {n : ℕ} (σ : DensityMatrix (2 ^ n)) :
    matEntropy σ.mat ≤ ∑ r : Fin n, matEntropy (singleSiteMarginal σ r).mat := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have h1 : σ.mat = 1 := by
      ext i j
      have hi : i = 0 := Fin.eq_zero i
      have hj : j = 0 := Fin.eq_zero j
      subst hi; subst hj
      simpa [Matrix.trace, Matrix.diag] using σ.trace_one
    rw [h1]
    have h0 := matEntropy_eq_log2_iff (by norm_num : 0 < 1) (maxMixedState 1 (by norm_num))
    have hmax : (maxMixedState 1 (by norm_num)).mat = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext i j; simp [maxMixedState]
    have hlog1 : log2 ((1 : ℕ) : ℝ) = 0 := by simp [log2]
    rw [← hmax, h0.mpr (by simp [maxMixedState]), hlog1]
  | succ m ih =>
    let σ' := reindexDensity (isolateSiteEquiv m 0) σ
    have hsub := vonNeumannEntropy_subadditive σ'
    rw [← matEntropy_eq_vonNeumannEntropy, ← matEntropy_eq_vonNeumannEntropy,
      ← matEntropy_eq_vonNeumannEntropy] at hsub
    have hS_eq : matEntropy σ'.mat = matEntropy σ.mat := matEntropy_reindexMat _ σ.posSemidef
    have hA_eq : marginalA σ' = singleSiteMarginal σ 0 := marginalA_reindex_isolateSite m 0 σ
    have hB_ih := ih (marginalB σ')
    have hB_marg : ∀ k : Fin m, singleSiteMarginal (marginalB σ') k = singleSiteMarginal σ k.succ :=
      fun k => singleSiteMarginal_marginalB_isolateSite m 0 k σ
    simp_rw [hB_marg] at hB_ih
    rw [Fin.sum_univ_succ]
    linarith [hsub, hS_eq, congrArg (fun D : DensityMatrix 2 => matEntropy D.mat) hA_eq, hB_ih]

lemma singleSiteMarginal_channelPowerApply (N : QuantumChannel 2 2) {n : ℕ}
    (ρ : DensityMatrix (2 ^ n)) (r : Fin n) :
    singleSiteMarginalMat (channelPowerApply N n ρ.mat) r =
      N.applyMat (singleSiteMarginal ρ r).mat := by
  cases n with
  | zero => exact Fin.elim0 r
  | succ m =>
    let ω : DensityMatrix (2 ^ (m + 1)) :=
      ⟨channelPowerApply N (m + 1) ρ.mat,
        channelPowerApply_posSemidef N ρ.posSemidef,
        by rw [channelPowerApply_trace, ρ.trace_one]⟩
    have h1 := congrArg DensityMatrix.mat (marginalA_reindex_isolateSite m r ω)
    have h2 : (reindexDensity (isolateSiteEquiv m r) ω).mat =
        tensorChannelApply N (channelPower N m) (reindexDensity (isolateSiteEquiv m r) ρ).mat :=
      (tensorChannelApply_isolateSite N m r ρ.mat).symm
    have h3 : (marginalA (reindexDensity (isolateSiteEquiv m r) ω)).mat =
        N.applyMat (marginalA (reindexDensity (isolateSiteEquiv m r) ρ)).mat := by
      change partialTraceB (reindexDensity (isolateSiteEquiv m r) ω).mat = _
      rw [h2, partialTraceB_tensorChannelApply]
    rw [marginalA_reindex_isolateSite m r ρ] at h3
    exact h1.symm.trans h3

/-! ### Superadditivity of `F_{N^{⊗ m}}` under Assumption 1 -/

/-- Under Assumption 1, `F_{N^{⊗ m}}(b) ≥ ∑_r F_N(b_r)` for every qubit channel `N` and `m`-qubit state `b`. -/
theorem convexRoof_channelPower_ge_sum (hWu : WuBlockEntropyInequality)
    (N : QuantumChannel 2 2) {m : ℕ} (b : DensityMatrix (2 ^ m)) :
    ∑ r : Fin m, convexRoof N (singleSiteMarginal b r) ≤ convexRoof (channelPower N m) b := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact convexRoof_nonneg _ _
  | succ k ih =>
    -- Prove the lower bound against every finite decomposition `b = ∑ i, Q_i φ_i`
    have hne : { r : ℝ | ∃ (t : ℕ) (Q : ProbDist (Fin t)) (φ : Fin t → DensityMatrix (2 ^ (k + 1))),
        b.mat = ∑ i : Fin t, (Q.pmf i : ℂ) • (φ i).mat ∧
        r = ∑ i : Fin t, Q.pmf i * matEntropy ((channelPower N (k + 1)).applyMat (φ i).mat) }.Nonempty := by
      refine ⟨matEntropy ((channelPower N (k + 1)).applyMat b.mat), 1,
        ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩, fun _ => b, ?_, ?_⟩ <;> simp
    apply le_csInf hne
    rintro r ⟨t, Q, φ, hdecomp, rfl⟩
    -- Obtain a Lemma 1 decomposition with `λ₀ = λ₁ = 0` to get `g_{N, N^{⊗ k}} ≥ 0`
    rcases qubit_rank1_normal_form N with
      ⟨ψ₀, ψ₁, K, E₀, E₁, hON, hE₀_psd, hE₁_psd, _, _, htp, hN_eq⟩
    have hE₀_0 : (E₀ - ((0 : ℝ) : ℂ) • 1).PosSemidef := by simpa using hE₀_psd
    have hE₁_0 : (E₁ - ((0 : ℝ) : ℂ) • 1).PosSemidef := by simpa using hE₁_psd
    have hstep : ∀ i : Fin t,
        ∑ r : Fin (k + 1), convexRoof N (singleSiteMarginal (φ i) r) ≤
          matEntropy ((channelPower N (k + 1)).applyMat (φ i).mat) := by
      intro i
      let φ' := reindexDensity (isolateSiteEquiv k 0) (φ i)
      have hsurp := theorem1a_asymmetric_reserve hWu N (channelPower N k) φ' hON
        hE₀_psd hE₁_psd (le_refl 0) (le_refl 0) hE₀_0 hE₁_0 htp hN_eq
      simp only [add_zero, zero_mul, additivitySurplus] at hsurp
      have hS_eq : matEntropy (tensorChannelApply N (channelPower N k) φ'.mat) =
          matEntropy ((channelPower N (k + 1)).applyMat (φ i).mat) := by
        change matEntropy (tensorChannelApply N (channelPower N k) (reindexMat (isolateSiteEquiv k 0) (φ i).mat)) = _
        rw [tensorChannelApply_isolateSite, channelPower_applyMat]
        exact matEntropy_reindexMat _ (channelPowerApply_posSemidef N (φ i).posSemidef)
      have hA_eq : marginalA φ' = singleSiteMarginal (φ i) 0 := marginalA_reindex_isolateSite k 0 (φ i)
      have hB_ih := ih (marginalB φ')
      have hB_marg : ∀ r : Fin k, singleSiteMarginal (marginalB φ') r = singleSiteMarginal (φ i) r.succ :=
        fun r => singleSiteMarginal_marginalB_isolateSite k 0 r (φ i)
      simp_rw [hB_marg] at hB_ih
      rw [Fin.sum_univ_succ]
      linarith [hsurp, hS_eq, congrArg (convexRoof N) hA_eq, hB_ih]
    -- Average over `i` and use `convexRoof_convex` at each site `r`
    have hmarg_decomp : ∀ r : Fin (k + 1),
        (singleSiteMarginal b r).mat = ∑ i : Fin t, (Q.pmf i : ℂ) • (singleSiteMarginal (φ i) r).mat := by
      intro r; ext c₁ c₂
      simp only [singleSiteMarginal, singleSiteMarginalMat, Matrix.of_apply, hdecomp,
        Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_comm
    have hconv : ∀ r : Fin (k + 1),
        convexRoof N (singleSiteMarginal b r) ≤
          ∑ i : Fin t, Q.pmf i * convexRoof N (singleSiteMarginal (φ i) r) := fun r =>
      convexRoof_convex N Q (fun i => singleSiteMarginal (φ i) r) (singleSiteMarginal b r) (hmarg_decomp r)
    calc ∑ r : Fin (k + 1), convexRoof N (singleSiteMarginal b r)
        ≤ ∑ r : Fin (k + 1), ∑ i : Fin t, Q.pmf i * convexRoof N (singleSiteMarginal (φ i) r) :=
          Finset.sum_le_sum fun r _ => hconv r
      _ = ∑ i : Fin t, Q.pmf i * ∑ r : Fin (k + 1), convexRoof N (singleSiteMarginal (φ i) r) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ i : Fin t, Q.pmf i * matEntropy ((channelPower N (k + 1)).applyMat (φ i).mat) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hstep i) (Q.nonneg i)

/-! ### Theorem 1(b): Tensor-Power Quantitative Stability -/

/-- **Theorem 1(b) (Tensor-power quantitative stability; conditional on Assumption 1):**
If `λ = λ_min(J_N) ∈ (0, 1/2]` and `s = ‖T_N‖_op`, then for every `n ≥ 1` and every finite
`n`-qubit ensemble `E = {p_x, ρ_x}` with single-site marginals `ρ_{x,j}`,
`n χ(N) - χ(N^{⊗ n}; E) ≥ (2 k_*(λ) s² / ln 2) ∑_x p_x max_j det(ρ_{x,j})`. -/
theorem theorem1b_tensor_power_stability (hWu : WuBlockEntropyInequality)
    (N : QuantumChannel 2 2) (hlam_pos : 0 < choiMinEig N)
    {n m : ℕ} (hn : 1 ≤ n)
    (P : ProbDist (Fin m)) (ρ : Fin m → DensityMatrix (2 ^ n)) :
    (2 * kStar (choiMinEig N) * (blochOpNorm N) ^ 2 / Real.log 2) *
      ∑ x : Fin m, P.pmf x *
        Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun j : Fin n => (singleSiteMarginal (ρ x) j).mat.det.re) ≤
      (n : ℝ) * holevoCap N - holevoEnsembleN N n P ρ := by
  set lam := choiMinEig N
  set s := blochOpNorm N
  have hlam_le : lam ≤ 1 / 2 := choiMinEig_le_half N
  have hk_pos : 0 < kStar lam := kStar_pos hlam_pos
  have hk_le_one : kStar lam ≤ 1 := le_trans (kStar_le_one_third hlam_pos hlam_le) (by norm_num)
  -- Pointwise lower bound on `S(N^{⊗ n}(ρ_x))` for every `n ≥ 1`
  have hpt : ∀ (x : Fin m) (j : Fin n),
      (∑ r : Fin n, convexRoof N (singleSiteMarginal (ρ x) r)) +
        (2 * kStar lam * s ^ 2 / Real.log 2) * (singleSiteMarginal (ρ x) j).mat.det.re ≤
      matEntropy (channelPowerApply N n (ρ x).mat) := by
    intro x j
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
    cases k with
    | zero =>
      -- `n = 1` case: `j = 0`, `singleSiteMarginal (ρ x) 0 = ρ x`
      have hj0 : j = 0 := Fin.eq_zero j
      subst hj0
      have hmarg1 : (singleSiteMarginal (ρ x) 0).mat = (ρ x).mat := by
        ext a b
        simp only [singleSiteMarginal, singleSiteMarginalMat, Matrix.of_apply]
        have huniq : ∀ f : {f : Fin 1 → Fin 2 // f 0 = 0}, f = ⟨fun _ => 0, rfl⟩ := fun ⟨f, hf⟩ =>
          Subtype.ext (funext fun i => by rw [Fin.eq_zero i]; exact hf)
        rw [Finset.sum_eq_single ⟨fun _ => 0, rfl⟩]
        · have hi : ∀ c : Fin 2, idxOfBits 1 (Function.update (fun _ : Fin 1 => (0 : Fin 2)) 0 c) = c :=
            fun c => by ext; simp [idxOfBits]
          rw [hi a, hi b]
        · intro f _ hf; exact absurd (huniq f) hf
        · intro h; exact absurd (Finset.mem_univ _) h
      have hpow1 : channelPowerApply N 1 (ρ x).mat = N.applyMat (singleSiteMarginal (ρ x) 0).mat := by
        rw [hmarg1]
        have h := singleSiteMarginal_channelPowerApply N (ρ x) 0
        -- `singleSiteMarginalMat M 0 = M` for `1`-qubit matrices
        have hself : ∀ M : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ, singleSiteMarginalMat M 0 = M := fun M => by
          ext a b; simp only [singleSiteMarginalMat, Matrix.of_apply]
          have huniq : ∀ f : {f : Fin 1 → Fin 2 // f 0 = 0}, f = ⟨fun _ => 0, rfl⟩ := fun ⟨f, hf⟩ =>
            Subtype.ext (funext fun i => by rw [Fin.eq_zero i]; exact hf)
          rw [Finset.sum_eq_single ⟨fun _ => 0, rfl⟩]
          · have hi : ∀ c : Fin 2, idxOfBits 1 (Function.update (fun _ : Fin 1 => (0 : Fin 2)) 0 c) = c :=
              fun c => by ext; simp [idxOfBits]
            rw [hi a, hi b]
          · intro f _ hf; exact absurd (huniq f) hf
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [← hself (channelPowerApply N 1 (ρ x).mat), h, hmarg1]
      rw [Fin.sum_univ_one, hpow1]
      have hdet := constrainedHolevo_ge_det N (singleSiteMarginal (ρ x) 0)
      have hdet_nn : 0 ≤ (singleSiteMarginal (ρ x) 0).mat.det.re := by
        rw [det_qubit_eq_bloch]; linarith [blochNormSq_le_one (singleSiteMarginal (ρ x) 0)]
      have hmul : (2 * kStar lam * s ^ 2 / Real.log 2) * (singleSiteMarginal (ρ x) 0).mat.det.re ≤
          (2 * s ^ 2 / Real.log 2) * (singleSiteMarginal (ρ x) 0).mat.det.re := by
        have hcoeff : 2 * kStar lam * s ^ 2 / Real.log 2 ≤ 2 * s ^ 2 / Real.log 2 := by
          have : 2 * kStar lam * s ^ 2 / Real.log 2 = kStar lam * (2 * s ^ 2 / Real.log 2) := by ring
          rw [this]
          have hnn : 0 ≤ 2 * s ^ 2 / Real.log 2 :=
            div_nonneg (by positivity) (le_of_lt (Real.log_pos (by norm_num)))
          nlinarith
        exact mul_le_mul_of_nonneg_right hcoeff hdet_nn
      unfold constrainedHolevo at hdet
      linarith
    | succ l =>
      -- `n = l + 2 ≥ 2`: isolate site `j`, apply Theorem 1(a) + superadditivity + Lemma 3
      let m' := l + 1
      let ρ' := reindexDensity (isolateSiteEquiv m' j) (ρ x)
      have hsurp := (theorem1a_kstar_surplus hWu N (channelPower N m') ρ' hlam_pos).2
      unfold additivitySurplus at hsurp
      have hS_eq : matEntropy (tensorChannelApply N (channelPower N m') ρ'.mat) =
          matEntropy (channelPowerApply N (m' + 1) (ρ x).mat) := by
        change matEntropy (tensorChannelApply N (channelPower N m') (reindexMat (isolateSiteEquiv m' j) (ρ x).mat)) = _
        rw [tensorChannelApply_isolateSite]
        exact matEntropy_reindexMat _ (channelPowerApply_posSemidef N (ρ x).posSemidef)
      have hA_eq : marginalA ρ' = singleSiteMarginal (ρ x) j := marginalA_reindex_isolateSite m' j (ρ x)
      have hB_sup := convexRoof_channelPower_ge_sum hWu N (marginalB ρ')
      have hB_marg : ∀ r : Fin m', singleSiteMarginal (marginalB ρ') r = singleSiteMarginal (ρ x) (j.succAbove r) :=
        fun r => singleSiteMarginal_marginalB_isolateSite m' j r (ρ x)
      simp_rw [hB_marg] at hB_sup
      have hdet := constrainedHolevo_ge_det N (singleSiteMarginal (ρ x) j)
      have hdet_k : (2 * kStar lam * s ^ 2 / Real.log 2) * (singleSiteMarginal (ρ x) j).mat.det.re ≤
          kStar lam * constrainedHolevo N (singleSiteMarginal (ρ x) j) := by
        have h := mul_le_mul_of_nonneg_left hdet (le_of_lt hk_pos)
        have hring : kStar lam * (2 * s ^ 2 / Real.log 2 * (singleSiteMarginal (ρ x) j).mat.det.re) =
            (2 * kStar lam * s ^ 2 / Real.log 2) * (singleSiteMarginal (ρ x) j).mat.det.re := by ring
        linarith
      rw [Fin.sum_univ_succAbove _ j]
      rw [hS_eq, hA_eq] at hsurp
      linarith
  -- Maximize over `j : Fin n`
  have hpt_max : ∀ x : Fin m,
      (∑ r : Fin n, convexRoof N (singleSiteMarginal (ρ x) r)) +
        (2 * kStar lam * s ^ 2 / Real.log 2) *
          Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
            (fun j : Fin n => (singleSiteMarginal (ρ x) j).mat.det.re) ≤
      matEntropy (channelPowerApply N n (ρ x).mat) := by
    intro x
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j : Fin n => (singleSiteMarginal (ρ x) j).mat.det.re)
    rw [hj₀]
    exact hpt x j₀
  -- Average output state `ρ̄` and its single-site marginals
  let ρbar : DensityMatrix (2 ^ n) :=
    { mat := ∑ x : Fin m, (P.pmf x : ℂ) • (ρ x).mat
      posSemidef := posSemidef_finset_sum _ fun x _ =>
        (ρ x).posSemidef.smul (Complex.zero_le_real.mpr (P.nonneg x))
      trace_one := by
        rw [Matrix.trace_sum]
        simp_rw [Matrix.trace_smul, smul_eq_mul, (ρ _).trace_one, mul_one,
          ← Complex.ofReal_sum, P.sum_one, Complex.ofReal_one] }
  let ωbar : DensityMatrix (2 ^ n) :=
    { mat := channelPowerApply N n ρbar.mat
      posSemidef := channelPowerApply_posSemidef N ρbar.posSemidef
      trace_one := by rw [channelPowerApply_trace, ρbar.trace_one] }
  have havg_eq : ∑ x : Fin m, (P.pmf x : ℂ) • channelPowerApply N n (ρ x).mat = ωbar.mat := by
    change _ = channelPowerApply N n (∑ x : Fin m, (P.pmf x : ℂ) • (ρ x).mat)
    rw [← channelPower_applyMat, applyMat_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [applyMat_smul, channelPower_applyMat]
  have hsub := matEntropy_le_sum_singleSiteMarginals ωbar
  have hω_marg : ∀ r : Fin n, (singleSiteMarginal ωbar r).mat =
      N.applyMat (singleSiteMarginal ρbar r).mat := fun r =>
    singleSiteMarginal_channelPowerApply N ρbar r
  have hρbar_marg : ∀ r : Fin n,
      (singleSiteMarginal ρbar r).mat = ∑ x : Fin m, (P.pmf x : ℂ) • (singleSiteMarginal (ρ x) r).mat := by
    intro r; ext c₁ c₂
    simp only [singleSiteMarginal, singleSiteMarginalMat, Matrix.of_apply, ρbar,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hconv : ∀ r : Fin n,
      convexRoof N (singleSiteMarginal ρbar r) ≤
        ∑ x : Fin m, P.pmf x * convexRoof N (singleSiteMarginal (ρ x) r) := fun r =>
    convexRoof_convex N P (fun x => singleSiteMarginal (ρ x) r) (singleSiteMarginal ρbar r) (hρbar_marg r)
  have hcap : ∀ r : Fin n, constrainedHolevo N (singleSiteMarginal ρbar r) ≤ holevoCap N :=
    fun r => constrainedHolevo_le_holevoCap N (by norm_num) (singleSiteMarginal ρbar r)
  -- Assemble the Holevo deficit bound
  unfold holevoEnsembleN; dsimp only
  rw [havg_eq]
  have havg_pt : (∑ r : Fin n, convexRoof N (singleSiteMarginal ρbar r)) +
      (2 * kStar lam * s ^ 2 / Real.log 2) *
        ∑ x : Fin m, P.pmf x *
          Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
            (fun j : Fin n => (singleSiteMarginal (ρ x) j).mat.det.re) ≤
      ∑ x : Fin m, P.pmf x * matEntropy (channelPowerApply N n (ρ x).mat) := by
    calc (∑ r : Fin n, convexRoof N (singleSiteMarginal ρbar r)) +
          (2 * kStar lam * s ^ 2 / Real.log 2) *
            ∑ x : Fin m, P.pmf x *
              Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
                (fun j : Fin n => (singleSiteMarginal (ρ x) j).mat.det.re)
        ≤ (∑ r : Fin n, ∑ x : Fin m, P.pmf x * convexRoof N (singleSiteMarginal (ρ x) r)) +
          (2 * kStar lam * s ^ 2 / Real.log 2) *
            ∑ x : Fin m, P.pmf x *
              Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
                (fun j : Fin n => (singleSiteMarginal (ρ x) j).mat.det.re) := by
          gcongr with r _; exact hconv r
      _ = ∑ x : Fin m, P.pmf x *
            ((∑ r : Fin n, convexRoof N (singleSiteMarginal (ρ x) r)) +
              (2 * kStar lam * s ^ 2 / Real.log 2) *
                Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
                  (fun j : Fin n => (singleSiteMarginal (ρ x) j).mat.det.re)) := by
          rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.mul_sum]; ring
      _ ≤ ∑ x : Fin m, P.pmf x * matEntropy (channelPowerApply N n (ρ x).mat) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt_max x) (P.nonneg x)
  have hsum_cap : ∑ r : Fin n, (matEntropy (N.applyMat (singleSiteMarginal ρbar r).mat) -
      convexRoof N (singleSiteMarginal ρbar r)) ≤ (n : ℝ) * holevoCap N := by
    calc ∑ r : Fin n, (matEntropy (N.applyMat (singleSiteMarginal ρbar r).mat) -
            convexRoof N (singleSiteMarginal ρbar r))
        ≤ ∑ _r : Fin n, holevoCap N := Finset.sum_le_sum fun r _ => hcap r
      _ = (n : ℝ) * holevoCap N := by simp
  rw [Finset.sum_sub_distrib] at hsum_cap
  simp_rw [hω_marg] at hsub
  linarith

/-! ### Theorem 1(c): Pure-Product Uniqueness for Nonconstant Interior-Choi Channels -/

/-- **Theorem 1(c) (Pure-product uniqueness; conditional on Assumption 1):**
If `λ = λ_min(J_N) > 0` and `s = ‖T_N‖_op > 0`, and a finite `n`-qubit ensemble `E = {p_x, ρ_x}`
achieves `χ(N^{⊗ n}; E) = n χ(N)`, then every signal `ρ_x` with `p_x > 0` is a pure product
state `ρ_x = ⨂_{j=1}^n |φ_{x,j}⟩⟨φ_{x,j}|` for unit vectors `φ_{x,j} ∈ ℂ²`. -/
theorem theorem1c_pure_product_uniqueness (hWu : WuBlockEntropyInequality)
    (N : QuantumChannel 2 2) (hlam_pos : 0 < choiMinEig N) (hs_pos : 0 < blochOpNorm N)
    {n m : ℕ} (hn : 1 ≤ n)
    (P : ProbDist (Fin m)) (ρ : Fin m → DensityMatrix (2 ^ n))
    (hopt : holevoEnsembleN N n P ρ = (n : ℝ) * holevoCap N) :
    ∀ x : Fin m, 0 < P.pmf x →
      ∃ φ : Fin n → (Fin 2 → ℂ),
        (∀ j : Fin n, ∑ i : Fin 2, star (φ j i) * φ j i = 1) ∧
        (ρ x).mat = kronPowerMat n (fun j => ketBra (φ j) (φ j)) := by
  have hstab := theorem1b_tensor_power_stability hWu N hlam_pos hn P ρ
  rw [hopt, sub_self] at hstab
  have hcoeff_pos : 0 < 2 * kStar (choiMinEig N) * (blochOpNorm N) ^ 2 / Real.log 2 := by
    have hk := kStar_pos hlam_pos
    have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  have hsum_le : ∑ x : Fin m, P.pmf x *
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun j : Fin n => (singleSiteMarginal (ρ x) j).mat.det.re) ≤ 0 := by
    nlinarith
  have hterm_nn : ∀ x : Fin m, 0 ≤ P.pmf x *
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        (fun j : Fin n => (singleSiteMarginal (ρ x) j).mat.det.re) := fun x =>
    mul_nonneg (P.nonneg x) (le_trans (by
      rw [det_qubit_eq_bloch]; linarith [blochNormSq_le_one (singleSiteMarginal (ρ x) ⟨0, hn⟩)])
      (Finset.le_sup' (fun j : Fin n => (singleSiteMarginal (ρ x) j).mat.det.re)
        (Finset.mem_univ ⟨0, hn⟩)))
  intro x hpx
  have hx_zero : P.pmf x * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun j : Fin n => (singleSiteMarginal (ρ x) j).mat.det.re) = 0 :=
    le_antisymm (le_trans (Finset.single_le_sum (fun y _ => hterm_nn y) (Finset.mem_univ x)) hsum_le)
      (hterm_nn x)
  have hsup_zero : Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      (fun j : Fin n => (singleSiteMarginal (ρ x) j).mat.det.re) = 0 :=
    (mul_eq_zero.mp hx_zero).resolve_left (ne_of_gt hpx)
  -- Every single-site marginal `ρ_{x,j}` has `det = 0`, hence is pure `|φ_j⟩⟨φ_j|`
  have hpure : ∀ j : Fin n, ∃ v : Fin 2 → ℂ,
      (∑ i : Fin 2, star (v i) * v i = 1) ∧ (singleSiteMarginal (ρ x) j).mat = ketBra v v := by
    intro j
    have hdet_le : (singleSiteMarginal (ρ x) j).mat.det.re ≤ 0 := by
      rw [← hsup_zero]
      exact Finset.le_sup' (fun l : Fin n => (singleSiteMarginal (ρ x) l).mat.det.re) (Finset.mem_univ j)
    have hnorm : blochNormSq (blochVec (singleSiteMarginal (ρ x) j).mat) = 1 := by
      have h1 := det_qubit_eq_bloch (singleSiteMarginal (ρ x) j)
      have h2 := blochNormSq_le_one (singleSiteMarginal (ρ x) j)
      linarith
    -- Every pure qubit state (`‖v_a‖₂² = 1`) is rank-1 `|v⟩⟨v|`
    let a := singleSiteMarginal (ρ x) j
    have hH := a.posSemidef.isHermitian
    have htr : hH.eigenvalues 0 + hH.eigenvalues 1 = 1 := by
      have h := congrArg Complex.re hH.trace_eq_sum_eigenvalues
      rw [a.trace_one] at h; simpa [Fin.sum_univ_two, Complex.re_sum] using h.symm
    have hdet : hH.eigenvalues 0 * hH.eigenvalues 1 = 0 := by
      have h := congrArg Complex.re hH.det_eq_prod_eigenvalues
      rw [det_qubit_eq_bloch, hnorm] at h
      simp [Fin.prod_univ_two] at h; exact mul_eq_zero.mpr h
    have h01 : (hH.eigenvalues 0 = 1 ∧ hH.eigenvalues 1 = 0) ∨
        (hH.eigenvalues 0 = 0 ∧ hH.eigenvalues 1 = 1) := by
      rcases mul_eq_zero.mp hdet with h0 | h1
      · right; exact ⟨h0, by linarith⟩
      · left; exact ⟨by linarith, h1⟩
    let U := eigenUnitary hH
    have hUl := eigenUnitary_conjTranspose_mul hH
    rcases h01 with ⟨he0, he1⟩ | ⟨he0, he1⟩
    · refine ⟨fun i => U i 0, ?_, ?_⟩
      · have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hUl
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
      · rw [eigenUnitary_spectral hH]
        ext p q; simp [ketBra, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, he0, he1, U]
    · refine ⟨fun i => U i 1, ?_, ?_⟩
      · have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) hUl
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using h
      · rw [eigenUnitary_spectral hH]
        ext p q; simp [ketBra, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, he0, he1, U]
  choose φ hφ_unit hφ_eq using hpure
  refine ⟨φ, hφ_unit, ?_⟩
  -- For each `j`, build a `2 × 2` unitary `V j` sending `φ j ↦ |0⟩` (rows `star (φ j)` and `(-φ j 1, φ j 0)`)
  let V : Fin n → Matrix (Fin 2) (Fin 2) ℂ := fun j =>
    Matrix.of ![![star (φ j 0), star (φ j 1)], ![-φ j 1, φ j 0]]
  have hV_unit : ∀ j : Fin n, (V j)ᴴ * V j = 1 ∧ V j * (V j)ᴴ = 1 := fun j => by
    have h1 : (starRingEnd ℂ) (φ j 0) * φ j 0 + (starRingEnd ℂ) (φ j 1) * φ j 1 = 1 := by
      simpa [Fin.sum_univ_two, Complex.star_def] using hφ_unit j
    constructor
    · ext a b; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
      fin_cases a <;> fin_cases b <;> simp [V, Complex.star_def]
      all_goals try linear_combination h1
      all_goals try ring
    · ext a b; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
      fin_cases a <;> fin_cases b <;> simp [V, Complex.star_def]
      all_goals try linear_combination h1
      all_goals try ring
  have hV_ket : ∀ j : Fin n, V j * ketBra (φ j) (φ j) * (V j)ᴴ = Matrix.single 0 0 1 := fun j => by
    have h1 : (starRingEnd ℂ) (φ j 0) * φ j 0 + (starRingEnd ℂ) (φ j 1) * φ j 1 = 1 := by
      simpa [Fin.sum_univ_two, Complex.star_def] using hφ_unit j
    let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![star (φ j 0), star (φ j 1)], ![0, 0]]
    have hM : V j * ketBra (φ j) (φ j) = M := by
      ext a b; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases a <;> fin_cases b <;>
        simp [V, M, ketBra, Complex.star_def]
      · linear_combination (starRingEnd ℂ) (φ j 0) * h1
      · linear_combination (starRingEnd ℂ) (φ j 1) * h1
      · ring
      · ring
    rw [hM]
    ext a b; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
    fin_cases a <;> fin_cases b <;> simp [V, M, Complex.star_def]
    · linear_combination h1
    · ring
  -- Conjugate `ρ x` by `Vn := ⨂_j V j`
  let Vn : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := kronPowerMat n V
  have hVn_l : Vnᴴ * Vn = 1 := by
    dsimp only [Vn]; rw [kronPowerMat_conjTranspose, kronPowerMat_mul]
    simp_rw [(hV_unit _).1]; exact kronPowerMat_one n
  have hVn_r : Vn * Vnᴴ = 1 := by
    dsimp only [Vn]; rw [kronPowerMat_conjTranspose, kronPowerMat_mul]
    simp_rw [(hV_unit _).2]; exact kronPowerMat_one n
  let σ' : DensityMatrix (2 ^ n) :=
    { mat := Vn * (ρ x).mat * Vnᴴ
      posSemidef := (ρ x).posSemidef.mul_mul_conjTranspose_same Vn
      trace_one := by rw [Matrix.trace_mul_cycle, hVn_l, Matrix.one_mul, (ρ x).trace_one] }
  -- Every single-site marginal of `σ'` is `|0⟩⟨0|`
  have hσ'_marg : ∀ j : Fin n, (singleSiteMarginal σ' j).mat = Matrix.single 0 0 1 := by
    intro j
    -- Define the 1-Kraus unitary channel `U_j(X) = V_j X V_jᴴ`
    -- Since `V_j` depends on `j`, compute `(singleSiteMarginal σ' j)` directly via `kronPowerMat_apply`!
    -- Even simpler: `(singleSiteMarginal σ' j) 1 1 = Tr[(P_j^⊥ ⊗ I) ρ] = (V_j ρ_{x,j} V_jᴴ) 1 1 = 0`!
    -- Actually prove `singleSiteMarginalMat (Vn * M * Vnᴴ) j = V j * singleSiteMarginalMat M j * (V j)ᴴ`!
    have hconj_marg : singleSiteMarginalMat (Vn * (ρ x).mat * Vnᴴ) j =
        V j * singleSiteMarginalMat (ρ x).mat j * (V j)ᴴ := by
      ext b₁ b₂
      simp only [singleSiteMarginalMat, Matrix.of_apply, Matrix.mul_apply, Vn,
        kronPowerMat_conjTranspose, kronPowerMat_apply]
      -- Expand `Vn * ρ * Vnᴴ` and sum over `y : {f // f j = 0}` using `V_kᴴ V_k = 1` for `k ≠ j`
      have hsum_all : ∀ (b₁ b₂ : Fin 2),
          ∑ y : {f : Fin n → Fin 2 // f j = 0},
            ∑ q : Fin (2 ^ n), (∑ p : Fin (2 ^ n),
              (∏ l : Fin n, V l (bitOfIdx n (idxOfBits n (Function.update y.1 j b₁)) l) (bitOfIdx n p l)) *
                (ρ x).mat p q) *
              (∏ l : Fin n, (V l)ᴴ (bitOfIdx n q l) (bitOfIdx n (idxOfBits n (Function.update y.1 j b₂)) l)) =
          ∑ p : Fin (2 ^ n), ∑ q : Fin (2 ^ n), (ρ x).mat p q *
            (V j b₁ (bitOfIdx n p j) * (V j)ᴴ (bitOfIdx n q j) b₂) *
            ∑ y : {f : Fin n → Fin 2 // f j = 0},
              ∏ l ∈ Finset.univ.erase j,
                (V l (y.1 l) (bitOfIdx n p l) * (V l)ᴴ (bitOfIdx n q l) (y.1 l)) := by
        intro b₁ b₂
        have h1 : ∀ y : {f : Fin n → Fin 2 // f j = 0},
            ∑ q : Fin (2 ^ n), (∑ p : Fin (2 ^ n),
              (∏ l : Fin n, V l (bitOfIdx n (idxOfBits n (Function.update y.1 j b₁)) l) (bitOfIdx n p l)) *
                (ρ x).mat p q) *
              (∏ l : Fin n, (V l)ᴴ (bitOfIdx n q l) (bitOfIdx n (idxOfBits n (Function.update y.1 j b₂)) l)) =
            ∑ p : Fin (2 ^ n), ∑ q : Fin (2 ^ n), (ρ x).mat p q *
              (V j b₁ (bitOfIdx n p j) * (V j)ᴴ (bitOfIdx n q j) b₂) *
              ∏ l ∈ Finset.univ.erase j,
                (V l (y.1 l) (bitOfIdx n p l) * (V l)ᴴ (bitOfIdx n q l) (y.1 l)) := by
          intro y
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
              ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
          simp only [bitOfIdx_idxOfBits, Function.update_self]
          have heq1 : ∏ l ∈ Finset.univ.erase j, V l (Function.update y.1 j b₁ l) (bitOfIdx n p l) =
              ∏ l ∈ Finset.univ.erase j, V l (y.1 l) (bitOfIdx n p l) :=
            Finset.prod_congr rfl fun l hl => by simp [(Finset.mem_erase.mp hl).1]
          have heq2 : ∏ l ∈ Finset.univ.erase j, (V l)ᴴ (bitOfIdx n q l) (Function.update y.1 j b₂ l) =
              ∏ l ∈ Finset.univ.erase j, (V l)ᴴ (bitOfIdx n q l) (y.1 l) :=
            Finset.prod_congr rfl fun l hl => by simp [(Finset.mem_erase.mp hl).1]
          rw [heq1, heq2, Finset.prod_mul_distrib]; ring
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
      rw [hsum_all b₁ b₂]
      -- Evaluate `∑ y, ∏_{l ≠ j} V_l(y_l, p_l) (V_l)ᴴ(q_l, y_l) = ∏_{l ≠ j} δ(p_l, q_l)`
      have horth : ∀ (p q : Fin (2 ^ n)),
          ∑ y : {f : Fin n → Fin 2 // f j = 0},
            ∏ l ∈ Finset.univ.erase j,
              (V l (y.1 l) (bitOfIdx n p l) * (V l)ᴴ (bitOfIdx n q l) (y.1 l)) =
          if ∀ l : Fin n, l ≠ j → bitOfIdx n p l = bitOfIdx n q l then 1 else 0 := by
        intro p q
        let eOther : {f : Fin n → Fin 2 // f j = 0} ≃ ({l : Fin n // l ≠ j} → Fin 2) :=
          { toFun := fun y l => y.1 l.1
            invFun := fun g => ⟨fun l => if h : l = j then 0 else g ⟨l, h⟩, by simp⟩
            left_inv := fun ⟨f, hf⟩ => by
              apply Subtype.ext; funext l
              by_cases h : l = j
              · subst h; simp [hf]
              · simp [h]
            right_inv := fun g => by funext ⟨l, hl⟩; simp [hl] }
        rw [← Equiv.sum_comp eOther.symm]
        have hprod_eq : ∀ g : {l : Fin n // l ≠ j} → Fin 2,
            ∏ l ∈ Finset.univ.erase j,
              (V l ((eOther.symm g).1 l) (bitOfIdx n p l) * (V l)ᴴ (bitOfIdx n q l) ((eOther.symm g).1 l)) =
            ∏ l : {l : Fin n // l ≠ j},
              (V l.1 (g l) (bitOfIdx n p l.1) * (V l.1)ᴴ (bitOfIdx n q l.1) (g l)) := by
          intro g
          refine Finset.prod_bij (fun l hl => (⟨l, (Finset.mem_erase.mp hl).1⟩ : {l : Fin n // l ≠ j}))
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun ⟨l, hl⟩ _ => ⟨l, Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩, rfl⟩)
            (fun l hl => by simp [eOther, (Finset.mem_erase.mp hl).1])
        simp_rw [hprod_eq]
        rw [← Fintype.prod_sum (fun (l : {l : Fin n // l ≠ j}) (c : Fin 2) =>
          V l.1 c (bitOfIdx n p l.1) * (V l.1)ᴴ (bitOfIdx n q l.1) c)]
        have hinner : ∀ l : {l : Fin n // l ≠ j},
            ∑ c : Fin 2, V l.1 c (bitOfIdx n p l.1) * (V l.1)ᴴ (bitOfIdx n q l.1) c =
            if bitOfIdx n p l.1 = bitOfIdx n q l.1 then 1 else 0 := fun ⟨l, _⟩ => by
          have hu := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M (bitOfIdx n q l) (bitOfIdx n p l))
            (hV_unit l).1
          simp only [Matrix.mul_apply, Matrix.one_apply] at hu
          have hswap : ∑ c : Fin 2, V l c (bitOfIdx n p l) * (V l)ᴴ (bitOfIdx n q l) c =
              ∑ c : Fin 2, (V l)ᴴ (bitOfIdx n q l) c * V l c (bitOfIdx n p l) :=
            Finset.sum_congr rfl fun c _ => mul_comm _ _
          rw [hswap, hu]
          by_cases h : bitOfIdx n p l = bitOfIdx n q l
          · simp [h]
          · simp [h, Ne.symm h]
        simp_rw [hinner]
        by_cases hall : ∀ l : Fin n, l ≠ j → bitOfIdx n p l = bitOfIdx n q l
        · rw [if_pos hall]
          exact Finset.prod_eq_one fun ⟨l, hl⟩ _ => by simp [hall l hl]
        · rw [if_neg hall]
          push Not at hall
          obtain ⟨l₀, hl₀, hne⟩ := hall
          exact Finset.prod_eq_zero (Finset.mem_univ ⟨l₀, hl₀⟩) (by simp [hne])
      simp_rw [horth]
      -- Now sum over `(p, q)` agreeing off site `j`: reindex as `(y : {f // f j = 0}, c₁ : Fin 2, c₂ : Fin 2)`
      let ePQ : Fin (2 ^ n) ≃ {f : Fin n → Fin 2 // f j = 0} × Fin 2 :=
        { toFun := fun idx => (⟨Function.update (bitOfIdx n idx) j 0, by simp⟩, bitOfIdx n idx j)
          invFun := fun p => idxOfBits n (Function.update p.1.1 j p.2)
          left_inv := fun idx => by
            dsimp only
            have : Function.update (Function.update (bitOfIdx n idx) j 0) j (bitOfIdx n idx j) =
                bitOfIdx n idx := by
              funext l; by_cases h : l = j <;> simp [h]
            rw [this, idxOfBits_bitOfIdx]
          right_inv := fun ⟨⟨f, hf⟩, c⟩ => by
            apply Prod.ext
            · apply Subtype.ext; funext l
              by_cases h : l = j
              · subst h; simp [hf]
              · simp [bitOfIdx_idxOfBits, h]
            · simp [bitOfIdx_idxOfBits] }
      rw [← Equiv.sum_comp ePQ.symm, Fintype.sum_prod_type]
      simp_rw [← Equiv.sum_comp ePQ.symm, Fintype.sum_prod_type]
      have hinner_y : ∀ (y : {f : Fin n → Fin 2 // f j = 0}) (c₁ : Fin 2),
          ∑ y' : {f : Fin n → Fin 2 // f j = 0}, ∑ c₂ : Fin 2,
            (ρ x).mat (ePQ.symm (y, c₁)) (ePQ.symm (y', c₂)) *
              (V j b₁ (bitOfIdx n (ePQ.symm (y, c₁)) j) * (V j)ᴴ (bitOfIdx n (ePQ.symm (y', c₂)) j) b₂) *
              (if ∀ l : Fin n, l ≠ j → bitOfIdx n (ePQ.symm (y, c₁)) l = bitOfIdx n (ePQ.symm (y', c₂)) l
                then 1 else 0) =
          ∑ c₂ : Fin 2, (ρ x).mat (idxOfBits n (Function.update y.1 j c₁))
              (idxOfBits n (Function.update y.1 j c₂)) * (V j b₁ c₁ * (V j)ᴴ c₂ b₂) := by
        intro y c₁
        rw [Finset.sum_eq_single y]
        · refine Finset.sum_congr rfl fun c₂ _ => ?_
          have hall_eq : ∀ l : Fin n, l ≠ j →
              bitOfIdx n (ePQ.symm (y, c₁)) l = bitOfIdx n (ePQ.symm (y, c₂)) l := fun l hl => by
            simp [ePQ, bitOfIdx_idxOfBits, hl]
          rw [if_pos hall_eq, mul_one]
          simp [ePQ, bitOfIdx_idxOfBits]
        · intro y' _ hy'
          refine Finset.sum_eq_zero fun c₂ _ => ?_
          have hne : ¬ (∀ l : Fin n, l ≠ j → bitOfIdx n (ePQ.symm (y, c₁)) l =
              bitOfIdx n (ePQ.symm (y', c₂)) l) := by
            intro hall; apply hy'; apply Subtype.ext; funext l
            by_cases h : l = j
            · subst h; rw [y'.2, y.2]
            · have := hall l h
              simpa [ePQ, bitOfIdx_idxOfBits, h] using this.symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner_y]
      -- Swap sums to match `(V j * singleSiteMarginalMat (ρ x).mat j * (V j)ᴴ) b₁ b₂`
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext c₁; rw [Finset.sum_comm]
      conv_rhs =>
        arg 2; ext c₂; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c₁ _ => ?_
      refine Finset.sum_congr rfl fun y _ => by ring
    change singleSiteMarginalMat (Vn * (ρ x).mat * Vnᴴ) j = _
    rw [hconj_marg]
    have hEq := hφ_eq j
    change singleSiteMarginalMat (ρ x).mat j = ketBra (φ j) (φ j) at hEq
    rw [hEq, hV_ket j]
  -- Deduce `σ'.mat = |0…0⟩⟨0…0|` from `singleSiteMarginal σ' j = |0⟩⟨0|` for all `j`
  have hσ'_diag_zero : ∀ idx : Fin (2 ^ n), idx ≠ 0 → σ'.mat idx idx = 0 := by
    intro idx hne
    have hbit : ∃ j : Fin n, bitOfIdx n idx j = 1 := by
      by_contra hall; push Not at hall
      apply hne
      apply (bitEquiv n).injective; funext j
      have h0 : bitOfIdx n (0 : Fin (2 ^ n)) j = 0 := by
        ext; simp [bitOfIdx]
      change bitOfIdx n idx j = bitOfIdx n 0 j
      rw [h0]
      have hj := hall j
      generalize bitOfIdx n idx j = b at hj ⊢
      fin_cases b
      · rfl
      · exact absurd rfl hj
    obtain ⟨j, hj⟩ := hbit
    have hm11 : (singleSiteMarginal σ' j).mat 1 1 = 0 := by
      rw [hσ'_marg j]; simp [Matrix.single_apply]
    have hdiag_sum := singleSiteMarginalMat_diag σ'.mat j 1
    change (singleSiteMarginal σ' j).mat 1 1 = _ at hdiag_sum
    rw [hm11] at hdiag_sum
    have hre_sum : ∑ k : Fin (2 ^ n), (if bitOfIdx n k j = 1 then (σ'.mat k k).re else 0) = 0 := by
      have h := congrArg Complex.re hdiag_sum.symm
      rw [Complex.re_sum] at h
      simpa [apply_ite Complex.re] using h
    have hre_nn : ∀ k : Fin (2 ^ n), 0 ≤ if bitOfIdx n k j = 1 then (σ'.mat k k).re else 0 := fun k => by
      split_ifs
      · exact (Complex.nonneg_iff.mp (σ'.posSemidef.diag_nonneg (i := k))).1
      · exact le_refl 0
    have hidx_re : (σ'.mat idx idx).re = 0 := by
      have hle := Finset.single_le_sum (fun k _ => hre_nn k) (Finset.mem_univ idx)
      rw [if_pos hj] at hle
      exact le_antisymm (by linarith) (Complex.nonneg_iff.mp (σ'.posSemidef.diag_nonneg (i := idx))).1
    have hidx_im : (σ'.mat idx idx).im = 0 :=
      (Complex.nonneg_iff.mp (σ'.posSemidef.diag_nonneg (i := idx))).2.symm
    exact Complex.ext (by simp [hidx_re]) (by simp [hidx_im])
  have hσ'_zero_zero : σ'.mat 0 0 = 1 := by
    have htr := σ'.trace_one
    rw [Matrix.trace, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (2 ^ n)))] at htr
    have hrest : ∑ idx ∈ Finset.univ.erase (0 : Fin (2 ^ n)), Matrix.diag σ'.mat idx = 0 :=
      Finset.sum_eq_zero fun idx hidx => hσ'_diag_zero idx (Finset.mem_erase.mp hidx).1
    rw [hrest, add_zero] at htr
    exact htr
  have hσ'_eq : σ'.mat = Matrix.single 0 0 1 := by
    ext a b
    by_cases hab : a = b
    · subst hab
      by_cases ha : a = 0
      · subst ha; simp [hσ'_zero_zero]
      · simp [hσ'_diag_zero a ha, Ne.symm ha]
    · simp only [Matrix.single_apply]
      have hnot : ¬ (0 = a ∧ 0 = b) := fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)
      rw [if_neg hnot]
      -- Positivity of 2×2 principal minor forces `σ'.mat a b = 0` since `a ≠ 0 ∨ b ≠ 0`
      have hzero_diag : σ'.mat a a = 0 ∨ σ'.mat b b = 0 := by
        by_cases ha : a = 0
        · right; exact hσ'_diag_zero b (by rwa [← ha, ne_comm])
        · left; exact hσ'_diag_zero a ha
      -- If `σ'.mat a b ≠ 0`, test `v = t e_a - c e_b` or `e_b - t c e_a`
      by_contra hne
      let c : ℂ := σ'.mat a b
      have hba : σ'.mat b a = star c := by
        have := congrArg (fun M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ => M b a)
          σ'.posSemidef.isHermitian.eq
        simpa [Matrix.conjTranspose_apply, c] using this.symm
      have hnormSq_pos : 0 < Complex.normSq c := Complex.normSq_pos.mpr hne
      rcases hzero_diag with ha0 | hb0
      · -- `σ'.mat a a = 0`: test `v = -((σ'.mat b b).re + 1) • e_a + c • e_b` -> Wait: use `r = 1 / ((σ'.mat b b).re + 1)`
        let bb : ℝ := (σ'.mat b b).re
        have hbb_nn : 0 ≤ bb := (Complex.nonneg_iff.mp (σ'.posSemidef.diag_nonneg (i := b))).1
        have hbb_eq : σ'.mat b b = (bb : ℂ) :=
          Complex.ext rfl (by simp [(Complex.nonneg_iff.mp (σ'.posSemidef.diag_nonneg (i := b))).2.symm])
        let r : ℝ := 1 / (bb + 1)
        have hr_pos : 0 < r := by positivity
        let v : Fin (2 ^ n) → ℂ := fun k =>
          if k = a then -(c) else if k = b then (r : ℂ) * (Complex.normSq c : ℂ) else 0
        -- Even simpler: `v = (bb + 1) • e_a - star c • e_b` gives quadratic form `bb * |c|² - 2 (bb + 1) |c|² = -(bb + 2) |c|² < 0`!
        let w : Fin (2 ^ n) → ℂ := fun k =>
          if k = a then ((bb + 1 : ℝ) : ℂ) else if k = b then -(star c) else 0
        have hnn := (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp σ'.posSemidef).2 w)).1
        have hq : star w ⬝ᵥ σ'.mat.mulVec w =
            ((bb : ℂ) - 2 * ((bb + 1 : ℝ) : ℂ)) * (Complex.normSq c : ℂ) := by
          have hsum_w : ∀ F : Fin (2 ^ n) → ℂ,
              (∑ k : Fin (2 ^ n), w k * F k) =
              ((bb + 1 : ℝ) : ℂ) * F a + (-(star c)) * F b := fun F => by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩)]
            have hrest : ∑ k ∈ (Finset.univ.erase a).erase b, w k * F k = 0 :=
              Finset.sum_eq_zero fun k hk => by
                have hkb := (Finset.mem_erase.mp hk).1
                have hka := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
                simp [w, hka, hkb]
            rw [hrest, add_zero]; simp [w, Ne.symm hab]
          have hsum_sw : ∀ F : Fin (2 ^ n) → ℂ,
              (∑ k : Fin (2 ^ n), star (w k) * F k) =
              ((bb + 1 : ℝ) : ℂ) * F a + (-c) * F b := fun F => by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩)]
            have hrest : ∑ k ∈ (Finset.univ.erase a).erase b, star (w k) * F k = 0 :=
              Finset.sum_eq_zero fun k hk => by
                have hkb := (Finset.mem_erase.mp hk).1
                have hka := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
                simp [w, hka, hkb]
            rw [hrest, add_zero]; simp [w, Ne.symm hab]
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
          rw [hsum_sw]
          have hmul_comm : ∀ i : Fin (2 ^ n),
              ∑ j : Fin (2 ^ n), σ'.mat i j * w j = ∑ j : Fin (2 ^ n), w j * σ'.mat i j :=
            fun i => Finset.sum_congr rfl fun j _ => mul_comm _ _
          simp_rw [hmul_comm, hsum_w]
          rw [ha0, hbb_eq, hba]
          have hcc : c * star c = (Complex.normSq c : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj]
          have hsc : star c * c = (Complex.normSq c : ℂ) := by rw [mul_comm, hcc]
          calc ((bb + 1 : ℝ) : ℂ) * (((bb + 1 : ℝ) : ℂ) * 0 + -star c * σ'.mat a b) +
                -c * (((bb + 1 : ℝ) : ℂ) * star c + -star c * (bb : ℂ))
              = (bb : ℂ) * (c * star c) - ((bb + 1 : ℝ) : ℂ) * (star c * c) -
                ((bb + 1 : ℝ) : ℂ) * (c * star c) := by dsimp only [c]; ring
            _ = ((bb : ℂ) - 2 * ((bb + 1 : ℝ) : ℂ)) * (Complex.normSq c : ℂ) := by
                rw [hcc, hsc]; ring
        rw [hq] at hnn
        simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.sub_im, Complex.mul_im, mul_zero, sub_zero, Complex.re_ofNat, Complex.im_ofNat,
          zero_mul] at hnn
        nlinarith
      · -- `σ'.mat b b = 0`: symmetric test `w = -c • e_a + (aa + 1) • e_b`
        let aa : ℝ := (σ'.mat a a).re
        have haa_nn : 0 ≤ aa := (Complex.nonneg_iff.mp (σ'.posSemidef.diag_nonneg (i := a))).1
        have haa_eq : σ'.mat a a = (aa : ℂ) :=
          Complex.ext rfl (by simp [(Complex.nonneg_iff.mp (σ'.posSemidef.diag_nonneg (i := a))).2.symm])
        let w : Fin (2 ^ n) → ℂ := fun k =>
          if k = a then (-c) else if k = b then ((aa + 1 : ℝ) : ℂ) else 0
        have hnn := (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp σ'.posSemidef).2 w)).1
        have hq : star w ⬝ᵥ σ'.mat.mulVec w =
            ((aa : ℂ) - 2 * ((aa + 1 : ℝ) : ℂ)) * (Complex.normSq c : ℂ) := by
          have hsum_w : ∀ F : Fin (2 ^ n) → ℂ,
              (∑ k : Fin (2 ^ n), w k * F k) =
              (-c) * F a + ((aa + 1 : ℝ) : ℂ) * F b := fun F => by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩)]
            have hrest : ∑ k ∈ (Finset.univ.erase a).erase b, w k * F k = 0 :=
              Finset.sum_eq_zero fun k hk => by
                have hkb := (Finset.mem_erase.mp hk).1
                have hka := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
                simp [w, hka, hkb]
            rw [hrest, add_zero]; simp [w, Ne.symm hab]
          have hsum_sw : ∀ F : Fin (2 ^ n) → ℂ,
              (∑ k : Fin (2 ^ n), star (w k) * F k) =
              (-(star c)) * F a + ((aa + 1 : ℝ) : ℂ) * F b := fun F => by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩)]
            have hrest : ∑ k ∈ (Finset.univ.erase a).erase b, star (w k) * F k = 0 :=
              Finset.sum_eq_zero fun k hk => by
                have hkb := (Finset.mem_erase.mp hk).1
                have hka := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
                simp [w, hka, hkb]
            rw [hrest, add_zero]; simp [w, Ne.symm hab]
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
          rw [hsum_sw]
          have hmul_comm : ∀ i : Fin (2 ^ n),
              ∑ j : Fin (2 ^ n), σ'.mat i j * w j = ∑ j : Fin (2 ^ n), w j * σ'.mat i j :=
            fun i => Finset.sum_congr rfl fun j _ => mul_comm _ _
          simp_rw [hmul_comm, hsum_w]
          rw [haa_eq, hb0, hba]
          have hcc : c * star c = (Complex.normSq c : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj]
          have hsc : star c * c = (Complex.normSq c : ℂ) := by rw [mul_comm, hcc]
          calc -star c * (-c * (aa : ℂ) + ((aa + 1 : ℝ) : ℂ) * σ'.mat a b) +
                ((aa + 1 : ℝ) : ℂ) * (-c * star c + ((aa + 1 : ℝ) : ℂ) * 0)
              = (aa : ℂ) * (star c * c) - ((aa + 1 : ℝ) : ℂ) * (star c * c) -
                ((aa + 1 : ℝ) : ℂ) * (c * star c) := by dsimp only [c]; ring
            _ = ((aa : ℂ) - 2 * ((aa + 1 : ℝ) : ℂ)) * (Complex.normSq c : ℂ) := by
                rw [hcc, hsc]; ring
        rw [hq] at hnn
        simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.sub_im, Complex.mul_im, mul_zero, sub_zero, Complex.re_ofNat, Complex.im_ofNat,
          zero_mul] at hnn
        nlinarith
  -- Conjugate back: `(ρ x).mat = Vnᴴ * |0…0⟩⟨0…0| * Vn = ⨂_j (V_jᴴ |0⟩⟨0| V_j) = ⨂_j |φ_j⟩⟨φ_j|`
  have hsingle_kron : (Matrix.single (0 : Fin (2 ^ n)) (0 : Fin (2 ^ n)) (1 : ℂ)) =
      kronPowerMat n (fun _ => Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) := by
    ext a b
    simp only [Matrix.single_apply, kronPowerMat_apply]
    by_cases h0 : 0 = a ∧ 0 = b
    · rcases h0 with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩]
      exact (Finset.prod_eq_one fun j _ => by
        have hb : bitOfIdx n (0 : Fin (2 ^ n)) j = 0 := by ext; simp [bitOfIdx]
        simp [hb]).symm
    · rw [if_neg h0]
      have hex : ∃ j : Fin n, ¬ (0 = bitOfIdx n a j ∧ 0 = bitOfIdx n b j) := by
        by_contra hall; push Not at hall
        apply h0
        have ha : a = 0 := (bitEquiv n).injective (funext fun j => by
          have hb : bitOfIdx n (0 : Fin (2 ^ n)) j = 0 := by ext; simp [bitOfIdx]
          change bitOfIdx n a j = bitOfIdx n (0 : Fin (2 ^ n)) j
          rw [hb]; exact (hall j).1.symm)
        have hb : b = 0 := (bitEquiv n).injective (funext fun j => by
          have hb0 : bitOfIdx n (0 : Fin (2 ^ n)) j = 0 := by ext; simp [bitOfIdx]
          change bitOfIdx n b j = bitOfIdx n (0 : Fin (2 ^ n)) j
          rw [hb0]; exact (hall j).2.symm)
        exact ⟨ha.symm, hb.symm⟩
      obtain ⟨j₀, hj₀⟩ := hex
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (by rw [if_neg hj₀])).symm
  have hV_back : ∀ j : Fin n, (V j)ᴴ * Matrix.single (0 : Fin 2) 0 (1 : ℂ) * V j =
      ketBra (φ j) (φ j) := fun j => by
    calc (V j)ᴴ * Matrix.single 0 0 1 * V j
        = (V j)ᴴ * (V j * ketBra (φ j) (φ j) * (V j)ᴴ) * V j := by rw [hV_ket j]
      _ = ((V j)ᴴ * V j) * ketBra (φ j) (φ j) * ((V j)ᴴ * V j) := by simp [Matrix.mul_assoc]
      _ = ketBra (φ j) (φ j) := by rw [(hV_unit j).1, Matrix.one_mul, Matrix.mul_one]
  calc (ρ x).mat
      = (Vnᴴ * Vn) * (ρ x).mat * (Vnᴴ * Vn) := by rw [hVn_l, Matrix.one_mul, Matrix.mul_one]
    _ = Vnᴴ * σ'.mat * Vn := by simp [σ', Matrix.mul_assoc]
    _ = Vnᴴ * kronPowerMat n (fun _ => Matrix.single (0 : Fin 2) 0 (1 : ℂ)) * Vn := by
        rw [hσ'_eq, hsingle_kron]
    _ = kronPowerMat n (fun j => (V j)ᴴ * Matrix.single (0 : Fin 2) 0 (1 : ℂ) * V j) := by
        dsimp only [Vn]; rw [kronPowerMat_conjTranspose, kronPowerMat_mul, kronPowerMat_mul]
    _ = kronPowerMat n (fun j => ketBra (φ j) (φ j)) := by simp_rw [hV_back]

end

end InfoTheory.PaperProofs.QubitHolevoStability
