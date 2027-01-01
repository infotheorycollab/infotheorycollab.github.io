import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Model
import InfoTheory.Bridge.CoverThomas
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Compactness.Compact

/-!
# Foundations (Operational & Entropic): Proposition 1(a)–(c)

Proves Proposition 1(a), (b), (c) of
"Individual Key Rates in Vector Linear Secure Aggregation: Geometry and Nonlinearity":
- **Proposition 1(a):**
  - `H_set_rational_convex`, `closure_H_set_compact_convex`: `H(F, G)` is closed under rational
    convex combinations, and its closure `closure H(F, G)` is compact and convex.
  - `prop_foundations_a_ind`: `R_ind = upwardHull (closure H(F, G))` and `R_ind_fix = R_ind`.
  - `prop_foundations_a_joint`: `R_joint_fix = R_joint = [1, ∞)^K × R_ind × [N, ∞)`.
- **Proposition 1(b) (`prop_foundations_b`):** Subset-cut outer bound `R_ind ⊆ P_cut`.
- **Proposition 1(c) (`prop_foundations_c`):** Subfield invariance `R_ind(F, G; Fq) = R_ind(F, G; Fq0)`.
-/

open scoped BigOperators Matrix
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry

section SectionOps

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] {M N K : ℕ}

/-- Every deterministic section has coordinate entropy vector in `[0, 1]^K`. -/
lemma DetSection.coordEntropyVec_mem_Icc {L : ℕ} {inst : VLSAInstance Fq M N K}
    (s : DetSection inst L) (k : Fin K) :
    0 ≤ s.coordEntropyVec k ∧ s.coordEntropyVec k ≤ 1 := by
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hlog_pos : 0 < log2 (Fintype.card Fq) := log2_pos_of_two_le hq2
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr s.hL
  unfold DetSection.coordEntropyVec Hq
  constructor
  · exact div_nonneg (div_nonneg (H2_nonneg _ _) (le_of_lt hlog_pos)) (le_of_lt hL_pos)
  · rw [div_le_one hL_pos, div_le_iff₀ hlog_pos]
    have hle := H2_le_log2_card (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq))
      (fun u => s.toFun u k)
    have hcard : Fintype.card (Fin L → Fq) = (Fintype.card Fq) ^ L := by
      rw [Fintype.card_fun, Fintype.card_fin]
    rw [hcard] at hle
    have hlog : log2 ((Fintype.card Fq ^ L : ℕ) : ℝ) = (L : ℝ) * log2 (Fintype.card Fq) := by
      unfold log2; rw [Nat.cast_pow, Real.log_pow, mul_div_assoc]
    linarith

/-- Block concatenation of two deterministic sections `s1` (length `L1`) and `s2` (length `L2`)
yields a deterministic section of length `L1 + L2` whose coordinate entropy vector is the
blocklength-weighted average `(L1 / (L1 + L2)) h(s1) + (L2 / (L1 + L2)) h(s2)`. -/
def DetSection.concat {inst : VLSAInstance Fq M N K} {L1 L2 : ℕ}
    (s1 : DetSection inst L1) (s2 : DetSection inst L2) :
    DetSection inst (L1 + L2) where
  hL := Nat.add_pos_left s1.hL L2
  toFun := fun u =>
    let u1 : Matrix (Fin N) (Fin L1) Fq := Matrix.of fun i j => u i ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right _ _)⟩
    let u2 : Matrix (Fin N) (Fin L2) Fq := Matrix.of fun i j => u i ⟨L1 + j.1, Nat.add_lt_add_left j.2 L1⟩
    Matrix.of fun k j =>
      if h : j.1 < L1 then s1.toFun u1 k ⟨j.1, h⟩
      else s2.toFun u2 k ⟨j.1 - L1, by omega⟩
  ker_F := fun u => by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    split_ifs with hj
    · exact congrFun (congrFun (s1.ker_F _) i) ⟨j.1, hj⟩
    · exact congrFun (congrFun (s2.ker_F _) i) ⟨j.1 - L1, by omega⟩
  sec_G := fun u => by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply]
    split_ifs with hj
    · have h := congrFun (congrFun (s1.sec_G (Matrix.of fun i' j' =>
          u i' ⟨j'.1, Nat.lt_of_lt_of_le j'.2 (Nat.le_add_right _ _)⟩)) i) ⟨j.1, hj⟩
      simpa [Matrix.mul_apply] using h
    · have h := congrFun (congrFun (s2.sec_G (Matrix.of fun i' j' =>
          u i' ⟨L1 + j'.1, Nat.add_lt_add_left j'.2 L1⟩)) i) ⟨j.1 - L1, by omega⟩
      have hidx : (⟨L1 + (j.1 - L1), by omega⟩ : Fin (L1 + L2)) = j := by ext; dsimp; omega
      simpa [Matrix.mul_apply, hidx] using h

lemma DetSection.concat_coordEntropyVec {inst : VLSAInstance Fq M N K} {L1 L2 : ℕ}
    (s1 : DetSection inst L1) (s2 : DetSection inst L2) (k : Fin K) :
    (s1.concat s2).coordEntropyVec k =
      ((L1 : ℝ) / ((L1 + L2 : ℕ) : ℝ)) * s1.coordEntropyVec k +
      ((L2 : ℝ) / ((L1 + L2 : ℕ) : ℝ)) * s2.coordEntropyVec k := by
  classical
  -- Split `Matrix (Fin N) (Fin (L1 + L2)) Fq ≃ Matrix (Fin N) (Fin L1) Fq × Matrix (Fin N) (Fin L2) Fq`
  let eU : Matrix (Fin N) (Fin (L1 + L2)) Fq ≃
      Matrix (Fin N) (Fin L1) Fq × Matrix (Fin N) (Fin L2) Fq :=
    { toFun := fun u =>
        (Matrix.of fun i j => u i ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right _ _)⟩,
         Matrix.of fun i j => u i ⟨L1 + j.1, Nat.add_lt_add_left j.2 L1⟩)
      invFun := fun p => Matrix.of fun i j =>
        if h : j.1 < L1 then p.1 i ⟨j.1, h⟩ else p.2 i ⟨j.1 - L1, by omega⟩
      left_inv := fun u => by
        ext i j; simp only [Matrix.of_apply]; split_ifs with h
        · rfl
        · congr 1; ext; dsimp; omega
      right_inv := fun ⟨u1, u2⟩ => by
        ext i j
        · simp [j.2]
        · have hnot : ¬ (L1 + j.1 < L1) := by omega
          simp only [Matrix.of_apply, hnot, ↓reduceDIte]
          congr 1; ext; dsimp; omega }
  let eOut : (Fin (L1 + L2) → Fq) ≃ (Fin L1 → Fq) × (Fin L2 → Fq) :=
    { toFun := fun v =>
        (fun j => v ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.le_add_right _ _)⟩,
         fun j => v ⟨L1 + j.1, Nat.add_lt_add_left j.2 L1⟩)
      invFun := fun p j => if h : j.1 < L1 then p.1 ⟨j.1, h⟩ else p.2 ⟨j.1 - L1, by omega⟩
      left_inv := fun v => by
        ext j; dsimp only; split_ifs with h
        · rfl
        · congr 1; ext; dsimp; omega
      right_inv := fun ⟨v1, v2⟩ => by
        ext j
        · simp [j.2]
        · have hnot : ¬ (L1 + j.1 < L1) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; ext; dsimp; omega }
  -- Under `eU`, `ProbDist.uniform` maps to `ProbDist.uniform.prod ProbDist.uniform`
  have hUnif : (ProbDist.uniform (α := Matrix (Fin N) (Fin (L1 + L2)) Fq)).map eU =
      (ProbDist.uniform (α := Matrix (Fin N) (Fin L1) Fq)).prod
      (ProbDist.uniform (α := Matrix (Fin N) (Fin L2) Fq)) := by
    apply probDist_ext; intro p
    simp only [ProbDist.map, ProbDist.prod, ProbDist.uniform]
    rw [Finset.sum_eq_single (eU.symm p)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte]
      have hcard : Fintype.card (Matrix (Fin N) (Fin (L1 + L2)) Fq) =
          Fintype.card (Matrix (Fin N) (Fin L1) Fq) * Fintype.card (Matrix (Fin N) (Fin L2) Fq) := by
        rw [← Fintype.card_prod]; exact Fintype.card_congr eU
      rw [hcard, Nat.cast_mul]; ring
    · intro u _ hne
      have : eU u ≠ p := fun h => hne (eU.symm_apply_eq.mpr h.symm).symm
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Product of maps (specialized to avoid universe polymorphism issues)
  have hprod_map :
      ((ProbDist.uniform (α := Matrix (Fin N) (Fin L1) Fq)).prod
        (ProbDist.uniform (α := Matrix (Fin N) (Fin L2) Fq))).map
          (fun p => (s1.toFun p.1 k, s2.toFun p.2 k)) =
      ((ProbDist.uniform (α := Matrix (Fin N) (Fin L1) Fq)).map (fun u1 => s1.toFun u1 k)).prod
      ((ProbDist.uniform (α := Matrix (Fin N) (Fin L2) Fq)).map (fun u2 => s2.toFun u2 k)) := by
    apply probDist_ext; intro ⟨b1, b2⟩
    simp only [ProbDist.map, ProbDist.prod, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a1 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a2 _ => ?_
    by_cases h1 : s1.toFun a1 k = b1 <;> by_cases h2 : s2.toFun a2 k = b2 <;> simp [h1, h2]
  have hH2_add : H2 (ProbDist.uniform (α := Matrix (Fin N) (Fin (L1 + L2)) Fq))
      (fun u => (s1.concat s2).toFun u k) =
      H2 (ProbDist.uniform (α := Matrix (Fin N) (Fin L1) Fq)) (fun u1 => s1.toFun u1 k) +
      H2 (ProbDist.uniform (α := Matrix (Fin N) (Fin L2) Fq)) (fun u2 => s2.toFun u2 k) := by
    have h1 := H2_congr_equiv (ProbDist.uniform (α := Matrix (Fin N) (Fin (L1 + L2)) Fq))
      (fun u => (s1.concat s2).toFun u k) eOut
    rw [← h1]
    unfold H2
    have hcomp : eOut ∘ (fun u => (s1.concat s2).toFun u k) =
        (fun p : Matrix (Fin N) (Fin L1) Fq × Matrix (Fin N) (Fin L2) Fq =>
          (s1.toFun p.1 k, s2.toFun p.2 k)) ∘ eU := by
      funext u
      apply Prod.ext
      · ext j; simp [eOut, eU, DetSection.concat]
      · ext j
        have hnot : ¬ (L1 + j.1 < L1) := by omega
        change (if h : L1 + j.1 < L1 then _ else s2.toFun _ k ⟨L1 + j.1 - L1, _⟩) = _
        rw [dif_neg hnot]
        congr 1; ext; dsimp; omega
    rw [hcomp, ← map_comp_eq, hUnif, hprod_map, shannonEntropy_prod]
  unfold DetSection.coordEntropyVec Hq
  rw [hH2_add]
  have hL1_ne : (L1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt s1.hL)
  have hL2_ne : (L2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt s2.hL)
  have hL12_ne : ((L1 + L2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := s1.hL; omega)
  field_simp [hL1_ne, hL2_ne, hL12_ne]

/-- Repeating a deterministic section `m ≥ 1` times preserves `coordEntropyVec`. -/
def DetSection.repeat {inst : VLSAInstance Fq M N K} {L : ℕ}
    (s : DetSection inst L) : (m : ℕ) → 0 < m → DetSection inst (m * L)
  | 0, hm => absurd hm (by omega)
  | 1, _ => by
      refine { hL := by simpa using s.hL, toFun := fun u => ?_, ker_F := ?_, sec_G := ?_ }
      · exact Matrix.of fun k j => s.toFun (Matrix.of fun i j' => u i ⟨j'.1, by omega⟩) k ⟨j.1, by omega⟩
      · intro u; ext i j
        have h := congrFun (congrFun (s.ker_F (Matrix.of fun i' j' => u i' ⟨j'.1, by omega⟩)) i) ⟨j.1, by omega⟩
        simpa [Matrix.mul_apply] using h
      · intro u; ext i j
        have h := congrFun (congrFun (s.sec_G (Matrix.of fun i' j' => u i' ⟨j'.1, by omega⟩)) i) ⟨j.1, by omega⟩
        simpa [Matrix.mul_apply] using h
  | m + 2, _ =>
      let prev := s.repeat (m + 1) (Nat.succ_pos m)
      have heq : (m + 1) * L + L = (m + 2) * L := by ring
      heq ▸ (prev.concat s)

/-- `closure inst.H_set` is compact (closed subset of `[0, 1]^K`). -/
theorem closure_H_set_compact (inst : VLSAInstance Fq M N K) :
    IsCompact (closure inst.H_set) := by
  have hsub : inst.H_set ⊆ Set.pi Set.univ (fun _ : Fin K => Set.Icc (0 : ℝ) 1) := by
    rintro h ⟨L, s, rfl⟩ k _
    exact s.coordEntropyVec_mem_Icc k
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Fin K => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  exact hcomp.of_isClosed_subset isClosed_closure
    (closure_minimal hsub (isClosed_set_pi fun _ _ => isClosed_Icc))

end SectionOps

/-! ### Proposition 1(b): Subset-Cut Outer Bound `R_ind ⊆ P_cut` -/

section Prop1b

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] {M N K : ℕ}

/-- **Proposition 1(b) (Section-Level Subset-Cut Bound):**
For every reduced VLSA instance `(F, G)`, every deterministic section `s` at blocklength `L`,
and every subset `A ⊆ Fin K`, `N - ρ(Aᶜ) ≤ ∑_{k ∈ A} h(s)_k`. -/
theorem prop_foundations_b_section (inst : VLSAInstance Fq M N K)
    {L : ℕ} (s : DetSection inst L) (A : Finset (Fin K)) :
    (N : ℝ) - (inst.rho Aᶜ : ℝ) ≤ ∑ k ∈ A, s.coordEntropyVec k := by
  classical
  let B := Aᶜ
  -- Consider `φ : (Fin N → Fq) →ₗ ((B → Fq) ⧸ range (subF B)ᵀ)` sending `w ↦ (G_B)ᵀ w mod rowspan(F_B)`.
  let fF_B := Matrix.mulVecLin (inst.subF B)ᵀ
  let fG_B := Matrix.mulVecLin (inst.G.submatrix id (Subtype.val : {k // k ∈ B} → Fin K))ᵀ
  let fFG_B := Matrix.mulVecLin (inst.subFG B)ᵀ
  let φ : (Fin N → Fq) →ₗ[Fq] ((B → Fq) ⧸ LinearMap.range fF_B) :=
    (Submodule.mkQ (LinearMap.range fF_B)).comp fG_B
  -- Dimension of `range φ` equals `rho B`
  have hrange_φ : Module.finrank Fq (LinearMap.range φ) = inst.rho B := by
    -- `range φ = map mkQ (range fG_B) = map mkQ (range fF_B ⊔ range fG_B) = map mkQ (range fFG_B)`
    have hsup : LinearMap.range fFG_B = LinearMap.range fF_B ⊔ LinearMap.range fG_B := by
      ext v
      simp only [LinearMap.mem_range, Submodule.mem_sup, fFG_B, fF_B, fG_B, Matrix.mulVecLin_apply]
      constructor
      · rintro ⟨w, rfl⟩
        refine ⟨_, ⟨fun i => w (Sum.inl i), rfl⟩, _, ⟨fun j => w (Sum.inr j), rfl⟩, ?_⟩
        ext ⟨k, hk⟩
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          VLSAInstance.subFG, VLSAInstance.subF, stackMatrix, Matrix.submatrix_apply, id_eq,
          Fintype.sum_sum_type]
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => rfl)
          (Finset.sum_congr rfl fun _ _ => rfl)
      · rintro ⟨_, ⟨a, rfl⟩, _, ⟨u, rfl⟩, rfl⟩
        refine ⟨Sum.elim a u, ?_⟩
        ext ⟨k, hk⟩
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          VLSAInstance.subFG, VLSAInstance.subF, stackMatrix, Matrix.submatrix_apply, id_eq,
          Fintype.sum_sum_type]
        exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => rfl)
          (Finset.sum_congr rfl fun _ _ => rfl)
    have hdim_F : Module.finrank Fq (LinearMap.range fF_B) = (inst.subF B).rank := by
      rw [← Matrix.rank_transpose]; rfl
    have hdim_FG : Module.finrank Fq (LinearMap.range fFG_B) = (inst.subFG B).rank := by
      rw [← Matrix.rank_transpose]; rfl
    have hle : LinearMap.range fF_B ≤ LinearMap.range fFG_B := by rw [hsup]; exact le_sup_left
    -- `finrank (range φ) + finrank (range fF_B) = finrank (range fFG_B)`
    have hrn := LinearMap.finrank_range_add_finrank_ker
      ((Submodule.mkQ (LinearMap.range fF_B)).domRestrict (LinearMap.range fFG_B))
    have hker_eq : Module.finrank Fq
        (LinearMap.ker ((Submodule.mkQ (LinearMap.range fF_B)).domRestrict (LinearMap.range fFG_B))) =
        Module.finrank Fq (LinearMap.range fF_B) := by
      have h1 : LinearMap.ker ((Submodule.mkQ (LinearMap.range fF_B)).domRestrict (LinearMap.range fFG_B)) =
          (LinearMap.range fF_B).comap (LinearMap.range fFG_B).subtype := by
        ext ⟨v, hv⟩
        simp [LinearMap.mem_ker, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      rw [h1, LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle)]
    have hrng_eq : LinearMap.range ((Submodule.mkQ (LinearMap.range fF_B)).domRestrict (LinearMap.range fFG_B)) =
        LinearMap.range φ := by
      ext q
      simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Submodule.mkQ_apply,
        φ, LinearMap.comp_apply]
      constructor
      · rintro ⟨⟨v, hv⟩, rfl⟩
        rw [hsup, Submodule.mem_sup] at hv
        obtain ⟨vF, hvF, vG, ⟨w, rfl⟩, rfl⟩ := hv
        refine ⟨w, ?_⟩
        rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).mpr hvF, zero_add]
      · rintro ⟨w, rfl⟩
        exact ⟨⟨fG_B w, by rw [hsup]; exact Submodule.mem_sup_right ⟨w, rfl⟩⟩, rfl⟩
    rw [hrng_eq, hker_eq, hdim_F, hdim_FG] at hrn
    unfold VLSAInstance.rho
    omega
  -- Therefore `d_A := finrank (ker φ) = N - rho B`
  let dA := Module.finrank Fq (LinearMap.ker φ)
  have hdA : dA = N - inst.rho B := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange_φ, Module.finrank_fin_fun] at hrn
    omega
  -- Pick a basis of `ker φ` as rows of `T : Matrix (Fin dA) (Fin N) Fq`
  let bKer := Module.finBasis Fq (LinearMap.ker φ)
  let T : Matrix (Fin dA) (Fin N) Fq := Matrix.of (fun r j => (bKer r).1 j)
  -- For each row `r`, `T r ∈ ker φ`, so `(G_B)ᵀ (T r) ∈ range (F_B)ᵀ`, giving `Q r : Fin M → Fq`
  -- with `(T * G - Q * F)` vanishing on `B`!
  have hQ_exists : ∀ r : Fin dA, ∃ q : Fin M → Fq,
      ∀ k ∈ B, (inst.Gᵀ.mulVec (bKer r).1) k = (inst.Fᵀ.mulVec q) k := by
    intro r
    have hmem : fG_B (bKer r).1 ∈ LinearMap.range fF_B := by
      have h0 : φ (bKer r).1 = 0 := (bKer r).2
      exact (Submodule.Quotient.mk_eq_zero _).mp h0
    obtain ⟨q, hq⟩ := hmem
    refine ⟨q, fun k hk => ?_⟩
    have := congrFun hq ⟨k, hk⟩
    simp only [fF_B, fG_B, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, VLSAInstance.subF, Matrix.submatrix_apply, id_eq] at this
    exact this.symm
  choose Qrow hQrow using hQ_exists
  let Q : Matrix (Fin dA) (Fin M) Fq := Matrix.of (fun r i => Qrow r i)
  -- Show `T * U` is a deterministic function of `(s_k(U))_{k ∈ A}`!
  have hTU_det : ∀ u : Matrix (Fin N) (Fin L) Fq,
      T * u = Matrix.of (fun r j => ∑ k ∈ A, (T * inst.G - Q * inst.F) r k * s.toFun u k j) := by
    intro u
    ext r j
    have h1 : (T * u) r j = ((T * inst.G - Q * inst.F) * s.toFun u) r j := by
      rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, s.sec_G u, s.ker_F u,
        Matrix.mul_zero, sub_zero]
    rw [h1, Matrix.mul_apply, Matrix.of_apply]
    symm
    refine Finset.sum_subset (Finset.subset_univ A) fun k _ hkA => ?_
    have hkB : k ∈ B := Finset.mem_compl.mpr hkA
    have hcoef : (T * inst.G - Q * inst.F) r k = 0 := by
      have hq := hQrow r k hkB
      simp only [Matrix.sub_apply, Matrix.mul_apply, sub_eq_zero]
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hq
      simpa [T, Q, mul_comm] using hq
    rw [hcoef, zero_mul]
  -- Entropy of `T * U` under uniform `U` equals `dA * L` (since rows of `T` are linearly independent, so `U ↦ T * U` is surjective!)
  let fTU : Matrix (Fin N) (Fin L) Fq →ₗ[Fq] Matrix (Fin dA) (Fin L) Fq :=
    { toFun := fun u => T * u
      map_add' := fun u1 u2 => Matrix.mul_add T u1 u2
      map_smul' := fun c u => Matrix.mul_smul T c u }
  have hfTU_surj : Function.Surjective fTU := by
    -- `T` has linearly independent rows, so `Tᵀ` is injective, so `T` is surjective on vectors `Fin N → Fq`, hence on `Matrix (Fin N) (Fin L) Fq`!
    have hT_surj : Function.Surjective (Matrix.mulVecLin T) := by
      rw [← LinearMap.range_eq_top]
      have hrankT : Module.finrank Fq (LinearMap.range (Matrix.mulVecLin T)) = dA := by
        have htr : T.rank = Tᵀ.rank := (Matrix.rank_transpose T).symm
        change T.rank = dA
        rw [htr]
        have hinj : LinearMap.ker (Matrix.mulVecLin Tᵀ) = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro c hc
          have hlin : ∑ r : Fin dA, c r • (bKer r).1 = 0 := by
            ext j
            have hj := congrFun hc j
            simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, T, mul_comm] using hj
          have hlin' : ∑ r : Fin dA, c r • bKer r = 0 := by
            apply Subtype.ext; simpa [Submodule.coe_sum, SetLike.val_smul] using hlin
          have hall0 := Fintype.linearIndependent_iff.mp bKer.linearIndependent c hlin'
          ext r; exact hall0 r
        have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin Tᵀ)
        rw [hinj, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
        exact hrn
      exact Submodule.eq_top_of_finrank_eq (by rw [hrankT, Module.finrank_fin_fun])
    intro Y
    choose ucol hucol using fun j : Fin L => hT_surj (fun r => Y r j)
    refine ⟨Matrix.of fun i j => ucol j i, ?_⟩
    ext r j
    have := congrFun (hucol j) r
    simpa [fTU, Matrix.mul_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using this
  -- Therefore `Hq(T * U) = dA * L`!
  have hH_TU : H2 (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)) (fun u => T * u) =
      (dA : ℝ) * (L : ℝ) * log2 (Fintype.card Fq) := by
    have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
    have hlog_pos : 0 < log2 (Fintype.card Fq) := log2_pos_of_two_le hq2
    -- Each fiber of `fTU` has size `|ker fTU|`, and `fTU` is surjective onto `Matrix (Fin dA) (Fin L) Fq`!
    -- Use `Hq_linearMap_uniform`? Even simpler: `H2 = Hq * log2 q` and `fTU` has uniform pushforward!
    have hpush : (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map fTU =
        ProbDist.uniform := by
      -- Since `fTU` is a surjective linear map, all fibers have equal size `|ker fTU|`!
      have hcard_prod : Fintype.card (LinearMap.ker fTU) * Fintype.card (Matrix (Fin dA) (Fin L) Fq) =
          Fintype.card (Matrix (Fin N) (Fin L) Fq) := by
        have h1 := Module.card_eq_pow_finrank (K := Fq) (V := LinearMap.ker fTU)
        have h2 := Module.card_eq_pow_finrank (K := Fq) (V := LinearMap.range fTU)
        have h3 := Module.card_eq_pow_finrank (K := Fq) (V := Matrix (Fin N) (Fin L) Fq)
        have hrng : LinearMap.range fTU = ⊤ := LinearMap.range_eq_top.mpr hfTU_surj
        have h4 : Fintype.card (LinearMap.range fTU) = Fintype.card (Matrix (Fin dA) (Fin L) Fq) :=
          Fintype.card_congr (LinearEquiv.ofTop (LinearMap.range fTU) hrng).toEquiv
        rw [← h4, h1, h2, h3, ← pow_add]
        congr 1; rw [add_comm]; exact LinearMap.finrank_range_add_finrank_ker fTU
      apply probDist_ext; intro Y
      obtain ⟨u0, rfl⟩ := hfTU_surj Y
      simp only [ProbDist.map, ProbDist.uniform]
      have hfilt : (Finset.univ.filter fun u => fTU u = fTU u0).card = Fintype.card (LinearMap.ker fTU) := by
        refine Finset.card_bij (fun u hu => ⟨u - u0, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
          simp [LinearMap.mem_ker, hu]⟩) (fun _ _ => Finset.mem_univ _)
          (fun a1 _ a2 _ h => sub_left_injective (congrArg Subtype.val h))
          (fun ⟨k, hk⟩ _ => ⟨k + u0, by simp [LinearMap.mem_ker.mp hk], by ext; simp⟩)
      have hsum_eq : (∑ a : Matrix (Fin N) (Fin L) Fq,
          if fTU a = fTU u0 then (1 : ℝ) / Fintype.card (Matrix (Fin N) (Fin L) Fq) else 0) =
          (Fintype.card (LinearMap.ker fTU) : ℝ) * (1 / Fintype.card (Matrix (Fin N) (Fin L) Fq)) := by
        rw [← hfilt, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
      trans (Fintype.card (LinearMap.ker fTU) : ℝ) * (1 / Fintype.card (Matrix (Fin N) (Fin L) Fq))
      · rw [← hsum_eq]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases h : fTU a = fTU u0 <;> simp [h]
      have hR : (Fintype.card (Matrix (Fin N) (Fin L) Fq) : ℝ) =
          (Fintype.card (LinearMap.ker fTU) : ℝ) * (Fintype.card (Matrix (Fin dA) (Fin L) Fq) : ℝ) := by
        exact_mod_cast hcard_prod.symm
      have h1ne : (Fintype.card (LinearMap.ker fTU) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have h2ne : (Fintype.card (Matrix (Fin dA) (Fin L) Fq) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [hR]; field_simp [h1ne, h2ne]
    unfold H2
    change shannonEntropy ((ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map fTU) = _
    rw [hpush]
    have h1 := H2_uniform (α := Matrix (Fin dA) (Fin L) Fq)
    have hmap_id : (ProbDist.uniform (α := Matrix (Fin dA) (Fin L) Fq)).map id = ProbDist.uniform := by
      apply probDist_ext; intro x
      simp only [ProbDist.map, id_eq]
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    unfold H2 at h1; rw [hmap_id] at h1
    rw [h1]
    have hcard : Fintype.card (Matrix (Fin dA) (Fin L) Fq) = (Fintype.card Fq) ^ (dA * L) := by
      change Fintype.card (Fin dA → Fin L → Fq) = _
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
    rw [hcard]
    unfold log2
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul]
    ring
  -- Subadditivity over `A`: `H2(T * U) ≤ H2(s_A(U)) ≤ ∑_{k ∈ A} H2(s_k(U))`
  let Udist := ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)
  have hle_sA : H2 Udist (fun u => T * u) ≤ H2 Udist (fun u (k : A) => s.toFun u k.1) := by
    have hcongr : (fun u => T * u) =
        (fun (v : A → Fin L → Fq) => Matrix.of fun r j =>
          ∑ k : A, (T * inst.G - Q * inst.F) r k.1 * v k j) ∘
        (fun u (k : A) => s.toFun u k.1) := by
      funext u
      rw [hTU_det u]
      ext r j
      simp only [Function.comp_apply, Matrix.of_apply]
      rw [← Finset.sum_attach A]
      rfl
    rw [hcongr]
    exact H2_map_le Udist (fun u (k : A) => s.toFun u k.1) _
  have hsubadd : ∀ (S : Finset (Fin K)),
      H2 Udist (fun u (k : S) => s.toFun u k.1) ≤ ∑ k ∈ S, H2 Udist (fun u => s.toFun u k) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h0 : H2 Udist (fun u (k : (∅ : Finset (Fin K))) => s.toFun u k.1) ≤ log2 (Fintype.card ((∅ : Finset (Fin K)) → Fin L → Fq)) :=
        H2_le_log2_card Udist _
      have hcard1 : Fintype.card ((∅ : Finset (Fin K)) → Fin L → Fq) = 1 := by simp
      rw [hcard1] at h0
      have hlog1 : log2 (1 : ℝ) = 0 := by unfold log2; simp
      simpa [hlog1] using h0
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha]
      let e : ({k : Fin K // k ∈ insert a S} → Fin L → Fq) ≃
          (Fin L → Fq) × ({k : Fin K // k ∈ S} → Fin L → Fq) :=
        { toFun := fun f => (f ⟨a, Finset.mem_insert_self a S⟩,
            fun k => f ⟨k.1, Finset.mem_insert_of_mem k.2⟩)
          invFun := fun p k =>
            if h : k.1 = a then p.1
            else p.2 ⟨k.1, (Finset.mem_insert.mp k.2).resolve_left h⟩
          left_inv := fun f => by
            ext ⟨k, hk⟩ j; dsimp only; split_ifs with h
            · subst h; rfl
            · rfl
          right_inv := fun ⟨v, g⟩ => by
            apply Prod.ext
            · ext j; simp
            · ext ⟨k, hk⟩ j
              have hne : k ≠ a := fun h => ha (h ▸ hk)
              simp [hne] }
      have h1 := H2_congr_equiv Udist (fun u (k : (insert a S : Finset (Fin K))) => s.toFun u k.1) e
      rw [← h1]
      have h2 := H2_pair_le_add Udist (fun u => s.toFun u a) (fun u (k : S) => s.toFun u k.1)
      have hcomp : e ∘ (fun u (k : (insert a S : Finset (Fin K))) => s.toFun u k.1) =
          fun u => (s.toFun u a, fun (k : S) => s.toFun u k.1) := rfl
      rw [hcomp]
      linarith
  have hbits : (dA : ℝ) * (L : ℝ) * log2 (Fintype.card Fq) ≤
      ∑ k ∈ A, H2 Udist (fun u => s.toFun u k) := by
    linarith [hH_TU, hle_sA, hsubadd A]
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hlog_pos : 0 < log2 (Fintype.card Fq) := log2_pos_of_two_le hq2
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr s.hL
  have hden_pos : 0 < (L : ℝ) * log2 (Fintype.card Fq) := mul_pos hL_pos hlog_pos
  have hsum_eq : ∑ k ∈ A, s.coordEntropyVec k =
      (∑ k ∈ A, H2 Udist (fun u => s.toFun u k)) / ((L : ℝ) * log2 (Fintype.card Fq)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold DetSection.coordEntropyVec Hq
    rw [div_div, mul_comm]
  rw [hsum_eq, le_div_iff₀ hden_pos]
  have hdA_ge : (N : ℝ) - (inst.rho B : ℝ) ≤ (dA : ℝ) := by
    rw [hdA]
    by_cases hle : inst.rho B ≤ N
    · rw [Nat.cast_sub hle]
    · have h0 : N - inst.rho B = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hle)
      rw [h0, Nat.cast_zero]
      have : (N : ℝ) ≤ (inst.rho B : ℝ) := Nat.cast_le.mpr (le_of_not_ge hle)
      linarith
  have := mul_le_mul_of_nonneg_right hdA_ge (le_of_lt hden_pos)
  linarith

/-- Since `P_cut` is closed and upward-closed, `upwardHull (closure H_set) ⊆ P_cut`. -/
theorem prop_foundations_b_hull (inst : VLSAInstance Fq M N K) :
    VLSAInstance.upwardHull (closure inst.H_set) ⊆ inst.P_cut := by
  have hPcut_closed : IsClosed inst.P_cut := by
    unfold VLSAInstance.P_cut
    have h1 : IsClosed {R : Fin K → ℝ | ∀ k, 0 ≤ R k} := by
      have heq : {R : Fin K → ℝ | ∀ k, 0 ≤ R k} = ⋂ k : Fin K, {R : Fin K → ℝ | 0 ≤ R k} := by
        ext R; simp
      rw [heq]
      exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)
    have h2 : IsClosed {R : Fin K → ℝ | ∀ A : Finset (Fin K),
        ((N : ℝ) - (inst.rho Aᶜ : ℝ)) ≤ ∑ k ∈ A, R k} := by
      have heq : {R : Fin K → ℝ | ∀ A : Finset (Fin K),
          ((N : ℝ) - (inst.rho Aᶜ : ℝ)) ≤ ∑ k ∈ A, R k} =
          ⋂ A : Finset (Fin K), {R : Fin K → ℝ | ((N : ℝ) - (inst.rho Aᶜ : ℝ)) ≤ ∑ k ∈ A, R k} := by
        ext R; simp
      rw [heq]
      exact isClosed_iInter fun A => isClosed_le continuous_const (by
        induction A using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert k s hk ih =>
          have hadd := Continuous.add (continuous_apply k) ih
          simpa [Finset.sum_insert hk, Pi.add_def] using hadd)
    exact h1.inter h2
  have hH_sub : inst.H_set ⊆ inst.P_cut := by
    rintro h ⟨L, s, rfl⟩
    exact ⟨fun k => (s.coordEntropyVec_mem_Icc k).1, fun A => prop_foundations_b_section inst s A⟩
  have hcl_sub : closure inst.H_set ⊆ inst.P_cut := closure_minimal hH_sub hPcut_closed
  rintro R ⟨R', hR', hle⟩
  have ⟨hnn, hcut⟩ := hcl_sub hR'
  exact ⟨fun k => (hnn k).trans (hle k),
    fun A => (hcut A).trans (Finset.sum_le_sum fun k _ => hle k)⟩

end Prop1b

/-! ### Proposition 1(a): Rational Convexity, Compactness, Achievability, and Converse -/

section Prop1aConvexity

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] {M N K : ℕ}

lemma DetSection.repeat_coordEntropyVec {inst : VLSAInstance Fq M N K} {L : ℕ}
    (s : DetSection inst L) :
    ∀ (m : ℕ) (hm : 0 < m) (k : Fin K), (s.repeat m hm).coordEntropyVec k = s.coordEntropyVec k
  | 0, hm, _ => absurd hm (by omega)
  | 1, _, k => by
      classical
      unfold DetSection.coordEntropyVec Hq
      simp only [one_mul]
      congr 2
      let eU : Matrix (Fin N) (Fin (1 * L)) Fq ≃ Matrix (Fin N) (Fin L) Fq :=
        { toFun := fun u => Matrix.of fun i j => u i ⟨j.1, by omega⟩
          invFun := fun u => Matrix.of fun i j => u i ⟨j.1, by omega⟩
          left_inv := fun u => by ext i j; rfl
          right_inv := fun u => by ext i j; rfl }
      let eOut : (Fin (1 * L) → Fq) ≃ (Fin L → Fq) :=
        { toFun := fun v j => v ⟨j.1, by omega⟩
          invFun := fun v j => v ⟨j.1, by omega⟩
          left_inv := fun v => by ext j; rfl
          right_inv := fun v => by ext j; rfl }
      have h1 := H2_congr_equiv (ProbDist.uniform (α := Matrix (Fin N) (Fin (1 * L)) Fq))
        (fun u => (s.repeat 1 Nat.one_pos).toFun u k) eOut
      rw [← h1]
      have hcomp : eOut ∘ (fun u => (s.repeat 1 Nat.one_pos).toFun u k) =
          (fun u' => s.toFun u' k) ∘ eU := by
        funext u; ext j; rfl
      unfold H2
      rw [hcomp, ← map_comp_eq]
      have hUnif : (ProbDist.uniform (α := Matrix (Fin N) (Fin (1 * L)) Fq)).map eU =
          ProbDist.uniform := by
        apply probDist_ext; intro u'
        simp only [ProbDist.map, ProbDist.uniform]
        rw [Finset.sum_eq_single (eU.symm u')]
        · simp only [Equiv.apply_symm_apply, ↓reduceIte, Fintype.card_congr eU]
        · intro u _ hne
          have : eU u ≠ u' := fun h => hne (eU.symm_apply_eq.mpr h.symm).symm
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hUnif]
  | m + 2, _, k => by
      have ih := DetSection.repeat_coordEntropyVec s (m + 1) (Nat.succ_pos m) k
      have heq : (m + 1) * L + L = (m + 2) * L := by ring
      have hcast : ∀ {L1 L2 : ℕ} (h : L1 = L2) (t : DetSection inst L1),
          (h ▸ t : DetSection inst L2).coordEntropyVec k = t.coordEntropyVec k := by
        rintro L1 _ rfl t; rfl
      change (heq ▸ ((s.repeat (m + 1) (Nat.succ_pos m)).concat s)).coordEntropyVec k = _
      rw [hcast heq, DetSection.concat_coordEntropyVec, ih]
      have hpos : (((m + 1) * L + L : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := s.hL; omega)
      field_simp [hpos]
      push_cast; ring

/-- `inst.H_set` is closed under rational convex combinations: if `h1, h2 ∈ H_set` and
`p, q : ℕ` with `0 < p + q`, then `(p / (p + q)) • h1 + (q / (p + q)) • h2 ∈ H_set`. -/
theorem H_set_rational_convex (inst : VLSAInstance Fq M N K)
    {h1 h2 : Fin K → ℝ} (hh1 : h1 ∈ inst.H_set) (hh2 : h2 ∈ inst.H_set)
    {p q : ℕ} (hpq : 0 < p + q) :
    ((p : ℝ) / ((p + q : ℕ) : ℝ)) • h1 + ((q : ℝ) / ((p + q : ℕ) : ℝ)) • h2 ∈ inst.H_set := by
  by_cases hp : p = 0
  · subst hp
    have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa [div_self hq] using hh2
  by_cases hq : q = 0
  · subst hq
    have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simpa [div_self hp'] using hh1
  obtain ⟨L1, s1, rfl⟩ := hh1
  obtain ⟨L2, s2, rfl⟩ := hh2
  have hp_pos : 0 < p := Nat.pos_of_ne_zero hp
  have hq_pos : 0 < q := Nat.pos_of_ne_zero hq
  have h1_pos : 0 < p * L2 := Nat.mul_pos hp_pos s2.hL
  have h2_pos : 0 < q * L1 := Nat.mul_pos hq_pos s1.hL
  let t1 := s1.repeat (p * L2) h1_pos
  let t2 := s2.repeat (q * L1) h2_pos
  refine ⟨p * L2 * L1 + q * L1 * L2, t1.concat t2, ?_⟩
  ext k
  rw [DetSection.concat_coordEntropyVec, DetSection.repeat_coordEntropyVec,
    DetSection.repeat_coordEntropyVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hL1 : (L1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt s1.hL)
  have hL2 : (L2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt s2.hL)
  have hpq' : ((p + q : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpq)
  have hden : ((p * L2 * L1 + q * L1 * L2 : ℕ) : ℝ) = ((p + q : ℕ) : ℝ) * ((L1 : ℝ) * (L2 : ℝ)) := by
    push_cast; ring
  rw [hden]
  have h1eq : ((p * L2 * L1 : ℕ) : ℝ) / (((p + q : ℕ) : ℝ) * ((L1 : ℝ) * (L2 : ℝ))) =
      (p : ℝ) / ((p + q : ℕ) : ℝ) := by
    push_cast; field_simp [hL1, hL2, hpq']
  have h2eq : ((q * L1 * L2 : ℕ) : ℝ) / (((p + q : ℕ) : ℝ) * ((L1 : ℝ) * (L2 : ℝ))) =
      (q : ℝ) / ((p + q : ℕ) : ℝ) := by
    push_cast; field_simp [hL1, hL2, hpq']
  rw [h1eq, h2eq]

/-- `closure inst.H_set` is convex! -/
theorem closure_H_set_convex (inst : VLSAInstance Fq M N K) :
    Convex ℝ (closure inst.H_set) := by
  intro x hx y hy a b ha hb hab
  -- First approximate `x, y` by points in `H_set`, and `(a, b)` by rational weights `(p/(p+q), q/(p+q))`!
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨x', hx', hxx'⟩ := Metric.mem_closure_iff.mp hx (ε / 3) (by linarith)
  obtain ⟨y', hy', hyy'⟩ := Metric.mem_closure_iff.mp hy (ε / 3) (by linarith)
  -- Pick `n ≥ 1` large enough that `dist (p/n • x' + (n-p)/n • y') (a • x' + b • y') < ε / 3`
  let D : ℝ := dist x' y' + 1
  have hD_pos : 0 < D := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (3 * D / ε)
  have hn_pos : 0 < n := by
    by_contra h0; push Not at h0
    have : n = 0 := by omega
    subst this; simp at hn
    have : 0 < 3 * D / ε := by positivity
    linarith
  let p : ℕ := min n ⌊a * (n : ℝ)⌋₊
  let q : ℕ := n - p
  have hpq : p + q = n := Nat.add_sub_of_le (Nat.min_le_left _ _)
  have hpq_pos : 0 < p + q := hpq.symm ▸ hn_pos
  refine ⟨((p : ℝ) / ((p + q : ℕ) : ℝ)) • x' + ((q : ℝ) / ((p + q : ℕ) : ℝ)) • y',
    H_set_rational_convex inst hx' hy' hpq_pos, ?_⟩
  have hrat_diff : |(p : ℝ) / (n : ℝ) - a| ≤ 1 / (n : ℝ) := by
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have han_nonneg : 0 ≤ a * (n : ℝ) := mul_nonneg ha (le_of_lt hnR)
    have han_le : a * (n : ℝ) ≤ (n : ℝ) := by nlinarith
    have hfl_le : ⌊a * (n : ℝ)⌋₊ ≤ n := Nat.floor_le_of_le han_le
    have hp_eq : p = ⌊a * (n : ℝ)⌋₊ := Nat.min_eq_right hfl_le
    rw [hp_eq]
    have h1 : (⌊a * (n : ℝ)⌋₊ : ℝ) ≤ a * (n : ℝ) := Nat.floor_le han_nonneg
    have h2 : a * (n : ℝ) < (⌊a * (n : ℝ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [abs_le]
    have hmul : (1 / (n : ℝ)) * (n : ℝ) = 1 := one_div_mul_cancel (ne_of_gt hnR)
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hnR]; nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hnR]; nlinarith
  have hdist_ab : dist (a • x + b • y) (a • x' + b • y') ≤ a * dist x x' + b * dist y y' := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have hsub : (a • x + b • y) - (a • x' + b • y') = a • (x - x') + b • (y - y') := by
      ext k; simp; ring
    rw [hsub]
    calc ‖a • (x - x') + b • (y - y')‖
        ≤ ‖a • (x - x')‖ + ‖b • (y - y')‖ := norm_add_le _ _
      _ = |a| * ‖x - x'‖ + |b| * ‖y - y'‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ = a * ‖x - x'‖ + b * ‖y - y'‖ := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
  have hdist_rat : dist (a • x' + b • y')
      (((p : ℝ) / ((p + q : ℕ) : ℝ)) • x' + ((q : ℝ) / ((p + q : ℕ) : ℝ)) • y') < ε / 3 := by
    rw [hpq, dist_eq_norm]
    have hqn : (q : ℝ) / (n : ℝ) = 1 - (p : ℝ) / (n : ℝ) := by
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos)
      have hcast : (p : ℝ) + (q : ℝ) = (n : ℝ) := by exact_mod_cast hpq
      field_simp [hnR]; linarith
    have hb_eq : b = 1 - a := by linarith
    have hsub : (a • x' + b • y') - (((p : ℝ) / (n : ℝ)) • x' + ((q : ℝ) / (n : ℝ)) • y') =
        (a - (p : ℝ) / (n : ℝ)) • (x' - y') := by
      rw [hqn, hb_eq]; ext k; simp; ring
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_sub_comm]
    have hle1 : |(p : ℝ) / (n : ℝ) - a| * ‖x' - y'‖ ≤ (1 / (n : ℝ)) * D := by
      apply mul_le_mul hrat_diff (by rw [← dist_eq_norm]; linarith) (norm_nonneg _) (by positivity)
    have hlt2 : (1 / (n : ℝ)) * D < ε / 3 := by
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      rw [one_div, inv_mul_lt_iff₀ hnR]
      have := (div_lt_iff₀ hε).mp hn
      linarith
    linarith
  have h1 : a * dist x x' + b * dist y y' < ε / 3 := by
    have hsum : a * (ε / 3) + b * (ε / 3) = ε / 3 := by rw [← add_mul, hab, one_mul]
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1a : a * dist x x' < a * (ε / 3) := mul_lt_mul_of_pos_left hxx' ha_pos
      have h1b : b * dist y y' ≤ b * (ε / 3) := mul_le_mul_of_nonneg_left (le_of_lt hyy') hb
      linarith
  calc dist (a • x + b • y) (((p : ℝ) / ((p + q : ℕ) : ℝ)) • x' + ((q : ℝ) / ((p + q : ℕ) : ℝ)) • y')
      ≤ dist (a • x + b • y) (a • x' + b • y') +
        dist (a • x' + b • y') (((p : ℝ) / ((p + q : ℕ) : ℝ)) • x' + ((q : ℝ) / ((p + q : ℕ) : ℝ)) • y') :=
        dist_triangle _ _ _
    _ < ε / 3 + ε / 3 := by linarith
    _ < ε := by linarith

/-- Since `closure inst.H_set` is compact, `upwardHull (closure inst.H_set)` is closed! -/
theorem upwardHull_closure_H_set_closed (inst : VLSAInstance Fq M N K) :
    IsClosed (VLSAInstance.upwardHull (closure inst.H_set)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u R hu hlim
  choose v hv hvu using hu
  obtain ⟨v0, hv0, φ, hφ_mono, hφ_lim⟩ := (closure_H_set_compact inst).isSeqCompact hv
  refine ⟨v0, hv0, fun k => ?_⟩
  have h1 : Filter.Tendsto (fun n => v (φ n) k) Filter.atTop (nhds (v0 k)) :=
    (continuous_apply k).tendsto v0 |>.comp hφ_lim
  have h2 : Filter.Tendsto (fun n => u (φ n) k) Filter.atTop (nhds (R k)) :=
    (continuous_apply k).tendsto R |>.comp (hlim.comp hφ_mono.tendsto_atTop)
  exact le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun n => hvu (φ n) k)

end Prop1aConvexity

/-! ### Proposition 1(a) Achievability: `DetSection → ValidVLSAScheme` -/

section Prop1aAchievability

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq] {M N K : ℕ}

/-- Additive-masking achievability (Proposition 1(a)): any deterministic section `s` at length `L`
yields a valid VLSA scheme with `X = W + s(U)`, `H_q(X_k)/L = 1`, `H_q(Z_k)/L = h(s)_k`, and
`H_q(Z)/L = N`. -/
noncomputable def sectionToScheme (inst : VLSAInstance Fq M N K) {L : ℕ}
    (s : DetSection inst L) : ValidVLSAScheme inst L where
  hL := s.hL
  KeyAlph := fun _ => Fin L → Fq
  MsgAlph := fun _ => Fin L → Fq
  keyDist := (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map s.toFun
  enc := fun _ w z => w + z
  decodable := by
    classical
    -- `F * (W + Z) = F * W + F * s(U) = F * W`, so `F * W` is determined by `X = W + Z` on the support!
    let P := (ProbDist.uniform (α := Matrix (Fin K) (Fin L) Fq)).prod
      ((ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map s.toFun)
    let Xfn : Matrix (Fin K) (Fin L) Fq × Matrix (Fin K) (Fin L) Fq → Matrix (Fin K) (Fin L) Fq :=
      fun wz => wz.1 + wz.2
    have hFW_eq : ∀ wz, P.pmf wz ≠ 0 → inst.F * wz.1 = inst.F * Xfn wz := by
      intro ⟨w, z⟩ hpos
      simp only [P, ProbDist.prod, ProbDist.map, ne_eq, mul_eq_zero, not_or] at hpos
      have hz_pos : ∃ u : Matrix (Fin N) (Fin L) Fq, s.toFun u = z := by
        by_contra hnone; push Not at hnone
        apply hpos.2
        apply Finset.sum_eq_zero; intro u _; simp [hnone u]
      obtain ⟨u, rfl⟩ := hz_pos
      simp only [Xfn, Matrix.mul_add, s.ker_F u, add_zero]
    -- Show `H2Cond P (fun wz => inst.F * wz.1) Xfn = 0` by `H2 P (F*W, X) = H2 P X`!
    unfold H2Cond
    have heq : H2 P (fun wz => (inst.F * wz.1, Xfn wz)) = H2 P Xfn := by
      have hmap : P.map (fun wz => (inst.F * wz.1, Xfn wz)) =
          (P.map Xfn).map (fun x => (inst.F * x, x)) := by
        apply probDist_ext; intro ⟨y, x⟩
        simp only [ProbDist.map]
        by_cases hy : (inst.F * x, x) = (y, x)
        · rw [Finset.sum_eq_single x]
          · rw [if_pos hy]
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases hp : P.pmf a = 0
            · simp [hp]
            · have hF := hFW_eq a hp
              by_cases hx : Xfn a = x
              · simp only [hF, hx, hy, ↓reduceIte]
              · have hne : (inst.F * a.1, Xfn a) ≠ (y, x) := fun h => hx (Prod.mk.inj h).2
                rw [if_neg hne, if_neg hx]
          · intro x' _ hne
            have : (inst.F * x', x') ≠ (y, x) := fun h => hne (Prod.mk.inj h).2
            simp [this]
          · intro h; exact absurd (Finset.mem_univ _) h
        · trans (0 : ℝ)
          · apply Finset.sum_eq_zero; intro a _
            by_cases hp : P.pmf a = 0
            · simp [hp]
            · have hF := hFW_eq a hp
              have hne : (inst.F * a.1, Xfn a) ≠ (y, x) := by
                intro h; rw [hF] at h
                have hx : Xfn a = x := (Prod.mk.inj h).2
                rw [hx] at h; exact hy h
              simp [hne]
          · symm; apply Finset.sum_eq_zero; intro x' _
            by_cases hx' : x' = x
            · subst hx'; simp [hy]
            · have : (inst.F * x', x') ≠ (y, x) := fun h => hx' (Prod.mk.inj h).2
              simp [this]
      unfold H2
      rw [hmap]
      have hdet := H2_pair_det P Xfn (fun x => inst.F * x)
      have hswap : H2 P (fun wz => (Xfn wz, inst.F * Xfn wz)) =
          shannonEntropy ((P.map Xfn).map (fun x => (inst.F * x, x))) := by
        let e : (Matrix (Fin K) (Fin L) Fq × Matrix (Fin M) (Fin L) Fq) ≃
            (Matrix (Fin M) (Fin L) Fq × Matrix (Fin K) (Fin L) Fq) := Equiv.prodComm _ _
        have h2 := H2_congr_equiv P (fun wz => (Xfn wz, inst.F * Xfn wz)) e
        rw [← h2]; unfold H2; rw [map_comp_eq]; rfl
      rw [← hswap, hdet]; rfl
    -- Note `fun wz k => wz.1 k + wz.2 k` is definitionally `Xfn`
    change H2 P (fun wz => (inst.F * wz.1, Xfn wz)) - H2 P Xfn = 0
    rw [heq, sub_self]
  secure := by
    classical
    -- Reparametrize `(W, U) ↦ (X = W + s(U), U)`! Under uniform `(W, U)`, `(X, U)` is uniform,
    -- `F * W = F * X`, `G * W = G * X - U`, so `(G * W, X, F * W)` has the same distribution as
    -- `(U', X, F * X)` with `U'` uniform independent of `X`!
    -- Therefore `I2Cond (G*W) X (F*W) = H(G*W | F*W) - H(G*W | X, F*W) = NL log2 q - NL log2 q = 0`!
    let P := (ProbDist.uniform (α := Matrix (Fin K) (Fin L) Fq)).prod
      ((ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map s.toFun)
    let Q := (ProbDist.uniform (α := Matrix (Fin K) (Fin L) Fq)).prod
      (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq))
    let Xfn : Matrix (Fin K) (Fin L) Fq × Matrix (Fin K) (Fin L) Fq → Matrix (Fin K) (Fin L) Fq :=
      fun wz => wz.1 + wz.2
    -- Bijection `φ : (W, U) ↦ (W + s(U), U)` preserves uniform distribution `Q`
    let φ : Matrix (Fin K) (Fin L) Fq × Matrix (Fin N) (Fin L) Fq ≃
        Matrix (Fin K) (Fin L) Fq × Matrix (Fin N) (Fin L) Fq :=
      { toFun := fun wu => (wu.1 + s.toFun wu.2, wu.2)
        invFun := fun xu => (xu.1 - s.toFun xu.2, xu.2)
        left_inv := fun ⟨w, u⟩ => by ext <;> simp
        right_inv := fun ⟨x, u⟩ => by ext <;> simp }
    have hP_eq : P = Q.map (fun wu => (wu.1, s.toFun wu.2)) := by
      apply probDist_ext; intro ⟨w, z⟩
      simp only [P, Q, ProbDist.prod, ProbDist.map, Fintype.sum_prod_type]
      rw [Finset.mul_sum]
      rw [Finset.sum_eq_single w]
      · refine Finset.sum_congr rfl fun u _ => by by_cases h : s.toFun u = z <;> simp [h]
      · intro w' _ hne
        apply Finset.sum_eq_zero; intro u _
        have : (w', s.toFun u) ≠ (w, z) := fun h => hne (Prod.mk.inj h).1
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Under `Q`, `(G * W, X, F * W)` maps to `(G * X - U, X, F * X)` under `φ`,
    -- and `(X, U) ↦ (G * X - U, X)` is a bijection on `Fq^{K×L} × Fq^{N×L}`!
    let ψ : Matrix (Fin K) (Fin L) Fq × Matrix (Fin N) (Fin L) Fq ≃
        Matrix (Fin N) (Fin L) Fq × Matrix (Fin K) (Fin L) Fq :=
      { toFun := fun xu => (inst.G * xu.1 - xu.2, xu.1)
        invFun := fun ux => (ux.2, inst.G * ux.2 - ux.1)
        left_inv := fun ⟨x, u⟩ => by refine Prod.ext rfl ?_; ext i j; simp
        right_inv := fun ⟨u, x⟩ => by refine Prod.ext ?_ rfl; ext i j; simp }
    have hQ_unif : ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
        (e : Matrix (Fin K) (Fin L) Fq × Matrix (Fin N) (Fin L) Fq ≃ α),
        Q.map e = ProbDist.uniform := by
      intro α _ _ _ e
      apply probDist_ext; intro a
      simp only [Q, ProbDist.map, ProbDist.prod, ProbDist.uniform]
      rw [Finset.sum_eq_single (e.symm a)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte]
        have hcard : Fintype.card α =
            Fintype.card (Matrix (Fin K) (Fin L) Fq) * Fintype.card (Matrix (Fin N) (Fin L) Fq) := by
          rw [← Fintype.card_prod]; exact (Fintype.card_congr e).symm
        rw [hcard, Nat.cast_mul]; ring
      · intro b _ hne
        have : e b ≠ a := fun h => hne (e.symm_apply_eq.mpr h.symm).symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Express `H2 P (G*W, (X, F*W))` and `H2 P (X, F*W)` via `Q` and `φ.trans ψ`!
    have htriple : H2 P (fun wz => (inst.G * wz.1, Xfn wz, inst.F * wz.1)) =
        H2 (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)) id +
        H2 (ProbDist.uniform (α := Matrix (Fin K) (Fin L) Fq)) id := by
      have h1 : P.map (fun wz => (inst.G * wz.1, Xfn wz, inst.F * wz.1)) =
          (Q.map (φ.trans ψ)).map (fun ux => (ux.1, ux.2, inst.F * ux.2)) := by
        rw [hP_eq, map_comp_eq, map_comp_eq]
        congr 1; funext ⟨w, u⟩
        simp only [Function.comp_apply, Equiv.trans_apply, φ, ψ, Xfn, Equiv.coe_fn_mk,
          Matrix.mul_add, s.ker_F u, s.sec_G u, add_zero, add_sub_cancel_right]
      unfold H2 at *
      rw [h1, hQ_unif (φ.trans ψ)]
      -- `ux ↦ (ux.1, ux.2, F * ux.2)` is equivalent to `id` on `ux`!
      have h2 := H2_pair_det (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq × Matrix (Fin K) (Fin L) Fq))
        id (fun ux => inst.F * ux.2)
      let e3 : (Matrix (Fin N) (Fin L) Fq × Matrix (Fin K) (Fin L) Fq) × Matrix (Fin M) (Fin L) Fq ≃
          Matrix (Fin N) (Fin L) Fq × Matrix (Fin K) (Fin L) Fq × Matrix (Fin M) (Fin L) Fq :=
        Equiv.prodAssoc _ _ _
      have h3 := H2_congr_equiv (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq × Matrix (Fin K) (Fin L) Fq))
        (fun ux => (ux, inst.F * ux.2)) e3
      have hcomp3 : e3 ∘ (fun ux => (ux, inst.F * ux.2)) = fun ux => (ux.1, ux.2, inst.F * ux.2) := rfl
      unfold H2 at h2 h3
      simp only [id_eq] at h2
      rw [hcomp3] at h3
      rw [h3, h2]
      have hprod_unif : (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq × Matrix (Fin K) (Fin L) Fq)) =
          (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).prod
          (ProbDist.uniform (α := Matrix (Fin K) (Fin L) Fq)) := by
        apply probDist_ext; intro ⟨u, x⟩
        simp only [ProbDist.uniform, ProbDist.prod, Fintype.card_prod, Nat.cast_mul]; ring
      have hmap_id : ∀ {α : Type} [Fintype α] [DecidableEq α] (D : ProbDist α), D.map id = D := by
        intro α _ _ D; apply probDist_ext; intro a; simp only [ProbDist.map, id_eq]
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte]
        · intro b _ hne; exact if_neg hne
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hmap_id, hmap_id, hmap_id, hprod_unif, shannonEntropy_prod]
    have hXF : H2 P (fun wz => (Xfn wz, inst.F * wz.1)) =
        H2 (ProbDist.uniform (α := Matrix (Fin K) (Fin L) Fq)) id := by
      have h1 : P.map (fun wz => (Xfn wz, inst.F * wz.1)) =
          (Q.map (φ.trans ψ)).map (fun ux => (ux.2, inst.F * ux.2)) := by
        rw [hP_eq, map_comp_eq, map_comp_eq]
        congr 1; funext ⟨w, u⟩
        simp only [Function.comp_apply, Equiv.trans_apply, φ, ψ, Xfn, Equiv.coe_fn_mk,
          Matrix.mul_add, s.ker_F u, add_zero]
      unfold H2
      rw [h1, hQ_unif (φ.trans ψ)]
      have hdet := H2_pair_det (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq × Matrix (Fin K) (Fin L) Fq))
        Prod.snd (fun x => inst.F * x)
      unfold H2 at hdet
      rw [hdet]
      have hmarg : (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq × Matrix (Fin K) (Fin L) Fq)).map Prod.snd =
          ProbDist.uniform := by
        apply probDist_ext; intro x
        simp only [ProbDist.map, ProbDist.uniform, Fintype.sum_prod_type, Fintype.card_prod]
        have hsum : ∀ u : Matrix (Fin N) (Fin L) Fq,
            (∑ x' : Matrix (Fin K) (Fin L) Fq, if x' = x then
              (1 : ℝ) / ((Fintype.card (Matrix (Fin N) (Fin L) Fq) * Fintype.card (Matrix (Fin K) (Fin L) Fq) : ℕ) : ℝ)
              else 0) =
            1 / ((Fintype.card (Matrix (Fin N) (Fin L) Fq) * Fintype.card (Matrix (Fin K) (Fin L) Fq) : ℕ) : ℝ) := by
          intro u; rw [Finset.sum_eq_single x]
          · simp only [↓reduceIte]
          · intro x' _ hne; exact if_neg hne
          · intro h; exact absurd (Finset.mem_univ _) h
        trans ∑ _u : Matrix (Fin N) (Fin L) Fq,
            (1 : ℝ) / ((Fintype.card (Matrix (Fin N) (Fin L) Fq) * Fintype.card (Matrix (Fin K) (Fin L) Fq) : ℕ) : ℝ)
        · exact Finset.sum_congr rfl fun u _ => hsum u
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
        have h1ne : (Fintype.card (Matrix (Fin N) (Fin L) Fq) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have h2ne : (Fintype.card (Matrix (Fin K) (Fin L) Fq) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        field_simp [h1ne, h2ne]
      rw [hmarg]
      have hmap_id : (ProbDist.uniform (α := Matrix (Fin K) (Fin L) Fq)).map id = ProbDist.uniform := by
        apply probDist_ext; intro x; simp only [ProbDist.map, id_eq]
        rw [Finset.sum_eq_single x]
        · simp only [↓reduceIte]
        · intro y _ hne; exact if_neg hne
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hmap_id]
    have hcond_eq : H2Cond P (fun wz => inst.G * wz.1) (fun wz => (Xfn wz, inst.F * wz.1)) =
        H2 (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)) id := by
      unfold H2Cond
      rw [htriple, hXF]; ring
    have hle_top : H2Cond P (fun wz => inst.G * wz.1) (fun wz => inst.F * wz.1) ≤
        H2 (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)) id := by
      have hpair := H2_pair_le_add P (fun wz => inst.G * wz.1) (fun wz => inst.F * wz.1)
      have hcond : H2Cond P (fun wz => inst.G * wz.1) (fun wz => inst.F * wz.1) =
          H2 P (fun wz => (inst.G * wz.1, inst.F * wz.1)) - H2 P (fun wz => inst.F * wz.1) := rfl
      have hcard := H2_le_log2_card P (fun wz => inst.G * wz.1)
      have hunif := H2_uniform (α := Matrix (Fin N) (Fin L) Fq)
      linarith
    have hnn := I2Cond_nonneg P (fun wz => inst.G * wz.1) Xfn (fun wz => inst.F * wz.1)
    change I2Cond P (fun wz => inst.G * wz.1) Xfn (fun wz => inst.F * wz.1) = 0
    have hdef : I2Cond P (fun wz => inst.G * wz.1) Xfn (fun wz => inst.F * wz.1) =
        H2Cond P (fun wz => inst.G * wz.1) (fun wz => inst.F * wz.1) -
        H2Cond P (fun wz => inst.G * wz.1) (fun wz => (Xfn wz, inst.F * wz.1)) := by
      unfold I2Cond H2Cond; ring
    linarith

lemma sectionToScheme_keyEntropyRate (inst : VLSAInstance Fq M N K) {L : ℕ}
    (s : DetSection inst L) (k : Fin K) :
    (sectionToScheme inst s).keyEntropyRate k = s.coordEntropyVec k := by
  unfold ValidVLSAScheme.keyEntropyRate DetSection.coordEntropyVec Hq H2 sectionToScheme
  congr 3
  exact map_comp_eq ProbDist.uniform s.toFun (fun z => z k)

theorem upwardHull_closure_H_set_sub_R_ind (inst : VLSAInstance Fq M N K) :
    VLSAInstance.upwardHull (closure inst.H_set) ⊆ inst.R_ind := by
  have hH_sub : inst.H_set ⊆ inst.AchievableInd := by
    rintro h ⟨L, s, rfl⟩
    exact ⟨L, sectionToScheme inst s, fun k => le_of_eq (sectionToScheme_keyEntropyRate inst s k)⟩
  -- For any `R ∈ upwardHull (closure H_set)`, pick `R' ∈ closure H_set` with `R' ≤ R`.
  -- Any ball around `R` contains `R' + (R - R')` approximated by `h + (R - R')` with `h ∈ H_set`!
  rintro R ⟨R', hR', hle⟩
  rw [VLSAInstance.R_ind, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨h, hh, hdist⟩ := Metric.mem_closure_iff.mp hR' ε hε
  refine ⟨fun k => h k + (R k - R' k), ?_, ?_⟩
  · obtain ⟨L, s, rfl⟩ := hh
    refine ⟨L, sectionToScheme inst s, fun k => ?_⟩
    rw [sectionToScheme_keyEntropyRate]
    linarith [hle k]
  · rw [dist_pi_lt_iff hε] at hdist ⊢
    intro k
    have hk := hdist k
    rw [Real.dist_eq] at hk ⊢
    have : R k - (h k + (R k - R' k)) = R' k - h k := by ring
    rwa [this]

end Prop1aAchievability

/-! ### Proposition 1(c): Subfield Invariance `R_ind(F, G; Fq) = R_ind(F, G; Fq0)` -/

section Prop1cSubfield

variable {Fq0 Fq : Type*} [Field Fq0] [Fintype Fq0] [DecidableEq Fq0]
  [Field Fq] [Fintype Fq] [DecidableEq Fq] [Algebra Fq0 Fq] {M N K : ℕ}

/-- **Proposition 1(c) (Subfield Invariance on `H_set`):**
If `inst0` is a reduced VLSA instance over a subfield `Fq0` and `inst` is its base change to
a finite extension `Fq / Fq0` (i.e. `inst.F = inst0.F.map (algebraMap Fq0 Fq)` and
`inst.G = inst0.G.map (algebraMap Fq0 Fq)`), then `inst.H_set = inst0.H_set`! -/
theorem prop_foundations_c_H_set (inst0 : VLSAInstance Fq0 M N K)
    (inst : VLSAInstance Fq M N K)
    (hF : inst.F = inst0.F.map (algebraMap Fq0 Fq))
    (hG : inst.G = inst0.G.map (algebraMap Fq0 Fq)) :
    inst.H_set = inst0.H_set := by
  classical
  let r0 : ℕ := Module.finrank Fq0 Fq
  have hr0_pos : 0 < r0 := Module.finrank_pos
  let b : Module.Basis (Fin r0) Fq0 Fq := Module.finBasis Fq0 Fq
  have hcard_q : Fintype.card Fq = (Fintype.card Fq0) ^ r0 :=
    Module.card_eq_pow_finrank (K := Fq0) (V := Fq)
  -- `Fq0`-linear equivalence `(Fin L → Fq) ≃ (Fin (r0 * L) → Fq0)` via `b.equivFun` and `finProdFinEquiv`!
  let eVec : ∀ (L : ℕ), (Fin L → Fq) ≃ₗ[Fq0] (Fin (r0 * L) → Fq0) := fun L =>
    { toFun := fun v p => b.equivFun (v (finProdFinEquiv.symm p).2) (finProdFinEquiv.symm p).1
      map_add' := fun v1 v2 => by ext p; simp
      map_smul' := fun c v => by ext p; simp
      invFun := fun w j => b.equivFun.symm (fun i => w (finProdFinEquiv (i, j)))
      left_inv := fun v => by
        ext j
        have : (fun i : Fin r0 => b.equivFun (v (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2)
            (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1) = b.equivFun (v j) := by
          ext i; simp
        change b.equivFun.symm _ = v j
        rw [this, b.equivFun.symm_apply_apply]
      right_inv := fun w => by
        ext p
        simp only [b.equivFun.apply_symm_apply]
        congr 1; exact finProdFinEquiv.apply_symm_apply p }
  -- Helper: matrix multiplication by `A.map (algebraMap Fq0 Fq)` commutes with `eVec`!
  have hmul_comm : ∀ {P Q L : ℕ} (A : Matrix (Fin P) (Fin Q) Fq0)
      (X : Matrix (Fin Q) (Fin L) Fq) (i : Fin P),
      eVec L ((A.map (algebraMap Fq0 Fq) * X) i) =
      (A * Matrix.of fun q p => eVec L (X q) p) i := by
    intro P Q L A X i
    ext p
    simp only [eVec, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
    rw [map_sum]
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hsmul : (algebraMap Fq0 Fq (A i q)) * X q (finProdFinEquiv.symm p).2 =
        A i q • X q (finProdFinEquiv.symm p).2 := (Algebra.smul_def _ _).symm
    rw [hsmul, LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul]
  -- Helper: `Hq q (s(U)) / L = Hq q0 (s0(U0)) / (r0 * L)` whenever `s` and `s0` correspond via `eVec`!
  have hlog_eq : log2 (Fintype.card Fq : ℝ) = (r0 : ℝ) * log2 (Fintype.card Fq0 : ℝ) := by
    rw [hcard_q]; unfold log2; rw [Nat.cast_pow, Real.log_pow, mul_div_assoc]
  ext h
  constructor
  · -- `inst.H_set ⊆ inst0.H_set`: view `s : DetSection inst L` as `s0 : DetSection inst0 (r0 * L)`!
    rintro ⟨L, s, rfl⟩
    let eU : Matrix (Fin N) (Fin L) Fq ≃ Matrix (Fin N) (Fin (r0 * L)) Fq0 :=
      { toFun := fun u => Matrix.of fun i p => eVec L (u i) p
        invFun := fun u0 => Matrix.of fun i j => (eVec L).symm (u0 i) j
        left_inv := fun u => by ext i j; exact congrFun ((eVec L).symm_apply_apply (u i)) j
        right_inv := fun u0 => by ext i p; exact congrFun ((eVec L).apply_symm_apply (u0 i)) p }
    let s0 : DetSection inst0 (r0 * L) :=
      { hL := Nat.mul_pos hr0_pos s.hL
        toFun := fun u0 => Matrix.of fun k p => eVec L (s.toFun (eU.symm u0) k) p
        ker_F := fun u0 => by
          ext i p
          have h1 := congrFun (hmul_comm inst0.F (s.toFun (eU.symm u0)) i) p
          rw [← hF, s.ker_F] at h1
          have h0 : (0 : Matrix (Fin M) (Fin L) Fq) i = 0 := rfl
          rw [h0, map_zero, Pi.zero_apply] at h1
          exact h1.symm
        sec_G := fun u0 => by
          ext i p
          have h1 := congrFun (hmul_comm inst0.G (s.toFun (eU.symm u0)) i) p
          rw [← hG, s.sec_G] at h1
          have h2 : eVec L (eU.symm u0 i) p = u0 i p := congrFun ((eVec L).apply_symm_apply (u0 i)) p
          rw [h2] at h1
          exact h1.symm }
    refine ⟨r0 * L, s0, ?_⟩
    ext k
    unfold DetSection.coordEntropyVec Hq
    rw [hlog_eq, Nat.cast_mul]
    have hH2_eq : H2 (ProbDist.uniform (α := Matrix (Fin N) (Fin (r0 * L)) Fq0)) (fun u0 => s0.toFun u0 k) =
        H2 (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)) (fun u => s.toFun u k) := by
      have h1 := H2_congr_equiv (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq))
        (fun u => s.toFun u k) (eVec L).toEquiv
      rw [← h1]
      unfold H2
      have hUnif : (ProbDist.uniform (α := Matrix (Fin N) (Fin (r0 * L)) Fq0)).map eU.symm =
          ProbDist.uniform := by
        apply probDist_ext; intro u
        simp only [ProbDist.map, ProbDist.uniform]
        rw [Finset.sum_eq_single (eU u)]
        · simp [Fintype.card_congr eU]
        · intro u0 _ hne
          have : eU.symm u0 ≠ u := fun h => hne (eU.symm_apply_eq.mp h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hcomp : (fun u0 => s0.toFun u0 k) = ((eVec L).toEquiv ∘ (fun u => s.toFun u k)) ∘ eU.symm := by
        funext u0; ext p; rfl
      rw [hcomp, ← map_comp_eq, hUnif]
    rw [hH2_eq]
    have hr0_ne : (r0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr0_pos)
    have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt s.hL)
    have hlog0_ne : log2 (Fintype.card Fq0 : ℝ) ≠ 0 :=
      ne_of_gt (log2_pos_of_two_le Fintype.one_lt_card)
    field_simp [hr0_ne, hL_ne, hlog0_ne]
  · -- `inst0.H_set ⊆ inst.H_set`: repeat `s0` `r0` times to get length `r0 * L0`, then lift via `eVec L0`!
    rintro ⟨L0, s0, rfl⟩
    let s0r := s0.repeat r0 hr0_pos
    let eU : Matrix (Fin N) (Fin L0) Fq ≃ Matrix (Fin N) (Fin (r0 * L0)) Fq0 :=
      { toFun := fun u => Matrix.of fun i p => eVec L0 (u i) p
        invFun := fun u0 => Matrix.of fun i j => (eVec L0).symm (u0 i) j
        left_inv := fun u => by ext i j; exact congrFun ((eVec L0).symm_apply_apply (u i)) j
        right_inv := fun u0 => by ext i p; exact congrFun ((eVec L0).apply_symm_apply (u0 i)) p }
    let s : DetSection inst L0 :=
      { hL := s0.hL
        toFun := fun u => Matrix.of fun k j => (eVec L0).symm (s0r.toFun (eU u) k) j
        ker_F := fun u => by
          funext i
          apply (eVec L0).injective
          have h1 := hmul_comm inst0.F (Matrix.of fun k j => (eVec L0).symm (s0r.toFun (eU u) k) j) i
          have hsimp : (Matrix.of fun k p => eVec L0 ((Matrix.of fun k' j' =>
              (eVec L0).symm (s0r.toFun (eU u) k') j') k) p) = s0r.toFun (eU u) := by
            ext k p; exact congrFun ((eVec L0).apply_symm_apply (s0r.toFun (eU u) k)) p
          rw [hsimp, s0r.ker_F] at h1
          rw [hF, h1]
          change (0 : Fin (r0 * L0) → Fq0) = eVec L0 (0 : Fin L0 → Fq)
          rw [map_zero]
        sec_G := fun u => by
          funext i
          apply (eVec L0).injective
          have h1 := hmul_comm inst0.G (Matrix.of fun k j => (eVec L0).symm (s0r.toFun (eU u) k) j) i
          have hsimp : (Matrix.of fun k p => eVec L0 ((Matrix.of fun k' j' =>
              (eVec L0).symm (s0r.toFun (eU u) k') j') k) p) = s0r.toFun (eU u) := by
            ext k p; exact congrFun ((eVec L0).apply_symm_apply (s0r.toFun (eU u) k)) p
          rw [hsimp, s0r.sec_G] at h1
          rw [hG, h1]; rfl }
    refine ⟨L0, s, ?_⟩
    ext k
    rw [← DetSection.repeat_coordEntropyVec s0 r0 hr0_pos k]
    unfold DetSection.coordEntropyVec Hq
    rw [hlog_eq, Nat.cast_mul]
    have hH2_eq : H2 (ProbDist.uniform (α := Matrix (Fin N) (Fin L0) Fq)) (fun u => s.toFun u k) =
        H2 (ProbDist.uniform (α := Matrix (Fin N) (Fin (r0 * L0)) Fq0)) (fun u0 => s0r.toFun u0 k) := by
      have h1 := H2_congr_equiv (ProbDist.uniform (α := Matrix (Fin N) (Fin L0) Fq))
        (fun u => s.toFun u k) (eVec L0).toEquiv
      rw [← h1]
      unfold H2
      have hUnif : (ProbDist.uniform (α := Matrix (Fin N) (Fin L0) Fq)).map eU = ProbDist.uniform := by
        apply probDist_ext; intro u0
        simp only [ProbDist.map, ProbDist.uniform]
        rw [Finset.sum_eq_single (eU.symm u0)]
        · simp [Fintype.card_congr eU]
        · intro u _ hne
          have : eU u ≠ u0 := fun h => hne (eU.symm_apply_eq.mpr h.symm).symm
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hcomp : (eVec L0).toEquiv ∘ (fun u => s.toFun u k) = (fun u0 => s0r.toFun u0 k) ∘ eU := by
        funext u; ext p
        exact congrFun ((eVec L0).apply_symm_apply (s0r.toFun (eU u) k)) p
      rw [hcomp, ← map_comp_eq, hUnif]
    change H2 ProbDist.uniform (fun u => s.toFun u k) / _ / _ =
      H2 ProbDist.uniform (fun u0 => s0r.toFun u0 k) / _ / _
    rw [hH2_eq]
    have hr0_ne : (r0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr0_pos)
    have hL_ne : (L0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt s0.hL)
    have hlog0_ne : log2 (Fintype.card Fq0 : ℝ) ≠ 0 :=
      ne_of_gt (log2_pos_of_two_le Fintype.one_lt_card)
    field_simp [hr0_ne, hL_ne, hlog0_ne]

end Prop1cSubfield

/-! ### Proposition 1(a) Converse & Joint Decoupling -/

section Prop1aConverse

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq] {M N K : ℕ}

/-- Zero conditional entropy `H2Cond P X Y = 0` forces `X` to be uniquely determined by `Y` on
the support of `P`: if `P(a1) > 0`, `P(a2) > 0`, and `Y a1 = Y a2`, then `X a1 = X a2`. -/
lemma H2Cond_eq_zero_support_det {Ω α β : Type*} [Fintype Ω] [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (P : ProbDist Ω) (X : Ω → α) (Y : Ω → β)
    (h0 : H2Cond P X Y = 0) {a1 a2 : Ω} (h1 : 0 < P.pmf a1) (h2 : 0 < P.pmf a2)
    (hY : Y a1 = Y a2) : X a1 = X a2 := by
  classical
  -- Express `H2Cond P X Y = ∑ (x, y), P_{XY}(x, y) * log2(P_Y(y) / P_{XY}(x, y))` with every term ≥ 0!
  let PXY := P.map (fun ω => (X ω, Y ω))
  let PY := P.map Y
  have hPY_eq : ∀ y : β, PY.pmf y = ∑ x : α, PXY.pmf (x, y) := by
    intro y
    simp only [PY, PXY, ProbDist.map]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hy : Y ω = y
    · rw [if_pos hy, Finset.sum_eq_single (X ω)]
      · simp [hy]
      · intro x' _ hne; have : (X ω, Y ω) ≠ (x', y) := fun h => hne (Prod.mk.inj h).1.symm; simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hy]; symm; apply Finset.sum_eq_zero; intro x' _
      have : (X ω, Y ω) ≠ (x', y) := fun h => hy (Prod.mk.inj h).2
      simp [this]
  have hterm_nonneg : ∀ p : α × β,
      0 ≤ if PXY.pmf p = 0 then 0 else PXY.pmf p * log2 (PY.pmf p.2 / PXY.pmf p) := by
    intro ⟨x, y⟩
    split_ifs with h
    · exact le_rfl
    · have hp_pos : 0 < PXY.pmf (x, y) := lt_of_le_of_ne (PXY.nonneg _) (Ne.symm h)
      have hle : PXY.pmf (x, y) ≤ PY.pmf y := by
        rw [hPY_eq y]
        exact Finset.single_le_sum (fun x' _ => PXY.nonneg (x', y)) (Finset.mem_univ x)
      have hratio : 1 ≤ PY.pmf y / PXY.pmf (x, y) := (one_le_div hp_pos).mpr hle
      have hlog : 0 ≤ log2 (PY.pmf y / PXY.pmf (x, y)) := by
        unfold log2
        exact div_nonneg (Real.log_nonneg hratio) (le_of_lt (Real.log_pos (by norm_num)))
      exact mul_nonneg (le_of_lt hp_pos) hlog
  have hH2Cond_sum : H2Cond P X Y =
      ∑ p : α × β, if PXY.pmf p = 0 then 0 else PXY.pmf p * log2 (PY.pmf p.2 / PXY.pmf p) := by
    unfold H2Cond H2 shannonEntropy
    change (∑ p : α × β, negPLogP (PXY.pmf p)) - (∑ y : β, negPLogP (PY.pmf y)) = _
    rw [Fintype.sum_prod_type]
    have hY_expand : ∑ y : β, negPLogP (PY.pmf y) =
        ∑ y : β, ∑ x : α, if PXY.pmf (x, y) = 0 then 0 else -PXY.pmf (x, y) * log2 (PY.pmf y) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold negPLogP
      by_cases hy0 : PY.pmf y ≤ 0
      · have hy_eq : PY.pmf y = 0 := le_antisymm hy0 (PY.nonneg y)
        rw [if_pos hy0]; symm; apply Finset.sum_eq_zero; intro x _
        have hxy0 : PXY.pmf (x, y) = 0 := by
          have hle : PXY.pmf (x, y) ≤ PY.pmf y := by
            rw [hPY_eq y]; exact Finset.single_le_sum (fun x' _ => PXY.nonneg (x', y)) (Finset.mem_univ x)
          linarith [PXY.nonneg (x, y)]
        simp [hxy0]
      · rw [if_neg hy0]
        have hsum_eq : ∑ x : α, (if PXY.pmf (x, y) = 0 then 0 else -PXY.pmf (x, y) * log2 (PY.pmf y)) =
            -(∑ x : α, PXY.pmf (x, y)) * log2 (PY.pmf y) := by
          rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => by by_cases hx : PXY.pmf (x, y) = 0 <;> simp [hx]
        rw [hsum_eq, ← hPY_eq y]
    rw [hY_expand, Finset.sum_comm, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold negPLogP
    by_cases hxy : PXY.pmf (x, y) = 0
    · simp [hxy]
    · have hxy_pos : 0 < PXY.pmf (x, y) := lt_of_le_of_ne (PXY.nonneg _) (Ne.symm hxy)
      have hy_pos : 0 < PY.pmf y := by
        have hle : PXY.pmf (x, y) ≤ PY.pmf y := by
          rw [hPY_eq y]; exact Finset.single_le_sum (fun x' _ => PXY.nonneg (x', y)) (Finset.mem_univ x)
        linarith
      rw [if_neg (not_le.mpr hxy_pos), if_neg hxy, if_neg hxy]
      have hlog : log2 (PY.pmf y / PXY.pmf (x, y)) = log2 (PY.pmf y) - log2 (PXY.pmf (x, y)) := by
        unfold log2; rw [Real.log_div (ne_of_gt hy_pos) (ne_of_gt hxy_pos)]; ring
      rw [hlog]; ring
  rw [hH2Cond_sum] at h0
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => hterm_nonneg p).mp h0
  have hp1_pos : 0 < PXY.pmf (X a1, Y a1) := by
    simp only [PXY, ProbDist.map]
    refine lt_of_lt_of_le h1 ?_
    have hle := Finset.single_le_sum (f := fun ω => if (X ω, Y ω) = (X a1, Y a1) then P.pmf ω else 0)
      (fun ω _ => by split_ifs <;> [exact P.nonneg ω; exact le_rfl]) (Finset.mem_univ a1)
    simp only [↓reduceIte] at hle
    exact hle.trans_eq (Finset.sum_congr rfl fun ω _ => by by_cases h : (X ω, Y ω) = (X a1, Y a1) <;> simp [h])
  have hp2_pos : 0 < PXY.pmf (X a2, Y a1) := by
    simp only [PXY, ProbDist.map]
    refine lt_of_lt_of_le h2 ?_
    have hle := Finset.single_le_sum (f := fun ω => if (X ω, Y ω) = (X a2, Y a1) then P.pmf ω else 0)
      (fun ω _ => by split_ifs <;> [exact P.nonneg ω; exact le_rfl]) (Finset.mem_univ a2)
    have heq2 : (X a2, Y a2) = (X a2, Y a1) := Prod.ext rfl hY.symm
    rw [if_pos heq2] at hle
    exact hle.trans_eq (Finset.sum_congr rfl fun ω _ => by by_cases h : (X ω, Y ω) = (X a2, Y a1) <;> simp [h])
  have h1eq := hall (X a1, Y a1) (Finset.mem_univ _)
  rw [if_neg (ne_of_gt hp1_pos)] at h1eq
  have hlog0 : log2 (PY.pmf (Y a1) / PXY.pmf (X a1, Y a1)) = 0 :=
    (mul_eq_zero.mp h1eq).resolve_left (ne_of_gt hp1_pos)
  have hrat1 : PY.pmf (Y a1) / PXY.pmf (X a1, Y a1) = 1 := by
    unfold log2 at hlog0
    have hln0 : Real.log (PY.pmf (Y a1) / PXY.pmf (X a1, Y a1)) = 0 :=
      (div_eq_zero_iff.mp hlog0).resolve_right (ne_of_gt (Real.log_pos (by norm_num)))
    have hpos_rat : 0 < PY.pmf (Y a1) / PXY.pmf (X a1, Y a1) := by
      have : PXY.pmf (X a1, Y a1) ≤ PY.pmf (Y a1) := by
        rw [hPY_eq]; exact Finset.single_le_sum (fun x' _ => PXY.nonneg _) (Finset.mem_univ _)
      exact div_pos (by linarith) hp1_pos
    exact (Real.log_eq_zero.mp hln0).resolve_left (ne_of_gt hpos_rat) |>.resolve_right (by linarith)
  have heq_y : PXY.pmf (X a1, Y a1) = PY.pmf (Y a1) := by
    have := (div_eq_one_iff_eq (ne_of_gt hp1_pos)).mp hrat1; exact this.symm
  by_contra hne
  have hsum_ge : PXY.pmf (X a1, Y a1) + PXY.pmf (X a2, Y a1) ≤ PY.pmf (Y a1) := by
    rw [hPY_eq (Y a1)]
    have hsub : ({X a1, X a2} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x' _ _ => PXY.nonneg (x', Y a1))
    rwa [Finset.sum_pair hne] at hle
  linarith

/-- For any valid VLSA scheme `S`, every supported key `z_k` makes `w_k ↦ S.enc k w_k z_k`
injective (Proposition 1(a) Converse, Step 1). -/
lemma validScheme_enc_injective (inst : VLSAInstance Fq M N K) {L : ℕ}
    (S : ValidVLSAScheme inst L) (k : Fin K) (z : ∀ j, S.KeyAlph j)
    (hz : 0 < S.keyDist.pmf z) :
    Function.Injective (fun w_k => S.enc k w_k (z k)) := by
  classical
  intro w1 w2 henc
  by_contra hne
  obtain ⟨j0, hj0⟩ : ∃ j0 : Fin L, w1 j0 ≠ w2 j0 := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨i0, hi0⟩ := inst.col_ne_zero k
  let W1 : Matrix (Fin K) (Fin L) Fq := Matrix.of fun k' j => if k' = k then w1 j else 0
  let W2 : Matrix (Fin K) (Fin L) Fq := Matrix.of fun k' j => if k' = k then w2 j else 0
  have hP1 : 0 < S.jointDist.pmf (W1, z) := by
    simp only [ValidVLSAScheme.jointDist, ProbDist.prod, ProbDist.uniform]
    exact mul_pos (div_pos one_pos (Nat.cast_pos.mpr Fintype.card_pos)) hz
  have hP2 : 0 < S.jointDist.pmf (W2, z) := by
    simp only [ValidVLSAScheme.jointDist, ProbDist.prod, ProbDist.uniform]
    exact mul_pos (div_pos one_pos (Nat.cast_pos.mpr Fintype.card_pos)) hz
  have hX : (fun k' => S.enc k' (W1 k') (z k')) = (fun k' => S.enc k' (W2 k') (z k')) := by
    funext k'
    by_cases hk : k' = k
    · subst hk
      have h1 : W1 k' = w1 := by ext j; simp [W1]
      have h2 : W2 k' = w2 := by ext j; simp [W2]
      rw [h1, h2]; exact henc
    · have h1 : W1 k' = 0 := by ext j; simp [W1, hk]
      have h2 : W2 k' = 0 := by ext j; simp [W2, hk]
      rw [h1, h2]
  have hF_eq := H2Cond_eq_zero_support_det S.jointDist (fun wz => inst.F * wz.1)
    (fun wz k' => S.enc k' (wz.1 k') (wz.2 k')) S.decodable hP1 hP2 hX
  have hval := congrFun (congrFun hF_eq i0) j0
  have h1 : (inst.F * W1) i0 j0 = inst.F i0 k * w1 j0 := by
    simp only [Matrix.mul_apply, W1, Matrix.of_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [hk']
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : (inst.F * W2) i0 j0 = inst.F i0 k * w2 j0 := by
    simp only [Matrix.mul_apply, W2, Matrix.of_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [hk']
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2] at hval
  exact hj0 (mul_left_cancel₀ hi0 hval)

/-- Under `W ~ Unif(Fq^{K×L})`, `(F * W, G * W)` is uniform on `Fq^{M×L} × Fq^{N×L}`
because `rank [F; G] = M + N`. -/
lemma uniform_FG_mul (inst : VLSAInstance Fq M N K) (L : ℕ) :
    (ProbDist.uniform (α := Matrix (Fin K) (Fin L) Fq)).map (fun w => (inst.F * w, inst.G * w)) =
      (ProbDist.uniform (α := Matrix (Fin M) (Fin L) Fq)).prod
      (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)) := by
  classical
  let fFG : Matrix (Fin K) (Fin L) Fq →ₗ[Fq] Matrix (Fin M) (Fin L) Fq × Matrix (Fin N) (Fin L) Fq :=
    { toFun := fun w => (inst.F * w, inst.G * w)
      map_add' := fun w1 w2 => by ext <;> simp [Matrix.mul_add]
      map_smul' := fun c w => by ext <;> simp [Matrix.mul_smul] }
  have hf_surj : Function.Surjective fFG := by
    -- `stackMatrix F G` has rank `M + N`, so `mulVecLin (stackMatrix F G)` is surjective onto `Fin M ⊕ Fin N → Fq`!
    have hSG_surj : Function.Surjective (Matrix.mulVecLin (stackMatrix inst.F inst.G)) := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      change (stackMatrix inst.F inst.G).rank = Module.finrank Fq (Fin M ⊕ Fin N → Fq)
      rw [inst.rank_FG, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin]
    intro ⟨Y1, Y2⟩
    choose wcol hwcol using fun j : Fin L => hSG_surj (Sum.elim (fun i => Y1 i j) (fun i => Y2 i j))
    refine ⟨Matrix.of fun k j => wcol j k, ?_⟩
    apply Prod.ext
    · ext i j
      have h := congrFun (hwcol j) (Sum.inl i)
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, stackMatrix] at h
      exact h
    · ext i j
      have h := congrFun (hwcol j) (Sum.inr i)
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, stackMatrix] at h
      exact h
  have hcard_prod : Fintype.card (LinearMap.ker fFG) *
      (Fintype.card (Matrix (Fin M) (Fin L) Fq) * Fintype.card (Matrix (Fin N) (Fin L) Fq)) =
      Fintype.card (Matrix (Fin K) (Fin L) Fq) := by
    have h1 := Module.card_eq_pow_finrank (K := Fq) (V := LinearMap.ker fFG)
    have h2 := Module.card_eq_pow_finrank (K := Fq) (V := LinearMap.range fFG)
    have h3 := Module.card_eq_pow_finrank (K := Fq) (V := Matrix (Fin K) (Fin L) Fq)
    have hrng : LinearMap.range fFG = ⊤ := LinearMap.range_eq_top.mpr hf_surj
    have h4 : Fintype.card (LinearMap.range fFG) =
        Fintype.card (Matrix (Fin M) (Fin L) Fq) * Fintype.card (Matrix (Fin N) (Fin L) Fq) := by
      rw [← Fintype.card_prod]
      exact Fintype.card_congr (LinearEquiv.ofTop (LinearMap.range fFG) hrng).toEquiv
    rw [← h4, h1, h2, h3, ← pow_add]
    congr 1; rw [add_comm]; exact LinearMap.finrank_range_add_finrank_ker fFG
  apply probDist_ext; intro Y
  obtain ⟨w0, rfl⟩ := hf_surj Y
  simp only [ProbDist.map, ProbDist.prod, ProbDist.uniform]
  have hfilt : (Finset.univ.filter fun w => fFG w = fFG w0).card = Fintype.card (LinearMap.ker fFG) := by
    refine Finset.card_bij (fun w hw => ⟨w - w0, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp [LinearMap.mem_ker, hw]⟩) (fun _ _ => Finset.mem_univ _)
      (fun a1 _ a2 _ h => sub_left_injective (congrArg Subtype.val h))
      (fun ⟨v, hv⟩ _ => ⟨v + w0, by simp [LinearMap.mem_ker.mp hv], by ext; simp⟩)
  have hsum : (∑ w : Matrix (Fin K) (Fin L) Fq,
      if fFG w = fFG w0 then (1 : ℝ) / Fintype.card (Matrix (Fin K) (Fin L) Fq) else 0) =
      (Fintype.card (LinearMap.ker fFG) : ℝ) * (1 / Fintype.card (Matrix (Fin K) (Fin L) Fq)) := by
    rw [← hfilt, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
  trans (Fintype.card (LinearMap.ker fFG) : ℝ) * (1 / Fintype.card (Matrix (Fin K) (Fin L) Fq))
  · rw [← hsum]; refine Finset.sum_congr rfl fun w _ => by
      by_cases h : (inst.F * w, inst.G * w) = fFG w0
      · have h' : fFG w = fFG w0 := h
        rw [if_pos h, if_pos h']
      · have h' : fFG w ≠ fFG w0 := h
        rw [if_neg h, if_neg h']
  · have hR : (Fintype.card (Matrix (Fin K) (Fin L) Fq) : ℝ) =
        (Fintype.card (LinearMap.ker fFG) : ℝ) *
        ((Fintype.card (Matrix (Fin M) (Fin L) Fq) : ℝ) * (Fintype.card (Matrix (Fin N) (Fin L) Fq) : ℝ)) := by
      exact_mod_cast hcard_prod.symm
    have h1ne : (Fintype.card (LinearMap.ker fFG) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have h2ne : (Fintype.card (Matrix (Fin M) (Fin L) Fq) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have h3ne : (Fintype.card (Matrix (Fin N) (Fin L) Fq) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [hR]; field_simp [h1ne, h2ne, h3ne]

/-- **Posterior-Section Converse (Proposition 1(a)):**
For every valid VLSA scheme `S` at blocklength `L`, its individual key entropy rate vector
`S.keyEntropyRate` lies in `upwardHull (closure inst.H_set)`. -/
theorem validScheme_keyEntropyRate_mem_upwardHull_closure_H_set (inst : VLSAInstance Fq M N K)
    {L : ℕ} (S : ValidVLSAScheme inst L) :
    S.keyEntropyRate ∈ VLSAInstance.upwardHull (closure inst.H_set) := by
  classical
  let P := S.jointDist
  let Xfn : Matrix (Fin K) (Fin L) Fq × (∀ k, S.KeyAlph k) → (∀ k, S.MsgAlph k) :=
    fun wz k => S.enc k (wz.1 k) (wz.2 k)
  -- Step 1: For every user `k`, `H2Cond P (fun wz => wz.1 k) Xfn ≤ H2 P (fun wz => wz.2 k)`!
  -- Because `W_k` is uniquely determined by `(X_k, Z_k)` on the support of `P` (by `validScheme_enc_injective`),
  -- so `H2(W_k, X) ≤ H2(W_k, Z_k, X) = H2(Z_k, X) ≤ H2(Z_k) + H2(X)`!
  have hWk_le_Zk : ∀ k : Fin K,
      H2Cond P (fun wz => wz.1 k) Xfn ≤ H2 S.keyDist (fun z => z k) := by
    intro k
    -- Show `H2 P (W_k, (Z_k, X)) = H2 P (Z_k, X)` because `(Z_k, X)` determines `W_k` on support!
    have hdet : H2 P (fun wz => (wz.1 k, (wz.2 k, Xfn wz))) = H2 P (fun wz => (wz.2 k, Xfn wz)) := by
      have hinj_supp : ∀ a1 a2, 0 < P.pmf a1 → 0 < P.pmf a2 →
          (a1.2 k, Xfn a1) = (a2.2 k, Xfn a2) → a1.1 k = a2.1 k := by
        intro ⟨w1, z1⟩ ⟨w2, z2⟩ hp1 hp2 heq
        have hz1 : 0 < S.keyDist.pmf z1 := by
          simp only [P, ValidVLSAScheme.jointDist, ProbDist.prod, ProbDist.uniform] at hp1
          exact lt_of_le_of_ne (S.keyDist.nonneg z1) fun h => by rw [← h, mul_zero] at hp1; linarith
        have hzk : z1 k = z2 k := (Prod.mk.inj heq).1
        have hxk : S.enc k (w1 k) (z1 k) = S.enc k (w2 k) (z2 k) := congrFun (Prod.mk.inj heq).2 k
        rw [← hzk] at hxk
        exact validScheme_enc_injective inst S k z1 hz1 hxk
      -- Construct deterministic recovery function `recFn : S.KeyAlph k × (∀ j, S.MsgAlph j) → (Fin L → Fq)` on support
      let recFn : S.KeyAlph k × (∀ j, S.MsgAlph j) → (Fin L → Fq) := fun zx =>
        if h : ∃ a, 0 < P.pmf a ∧ (a.2 k, Xfn a) = zx then h.choose.1 k else 0
      have hrec_eq : ∀ a, P.pmf a ≠ 0 → a.1 k = recFn (a.2 k, Xfn a) := by
        intro a ha
        have hp : 0 < P.pmf a := lt_of_le_of_ne (P.nonneg a) (Ne.symm ha)
        have hex : ∃ a', 0 < P.pmf a' ∧ (a'.2 k, Xfn a') = (a.2 k, Xfn a) := ⟨a, hp, rfl⟩
        simp only [recFn, dif_pos hex]
        exact hinj_supp a hex.choose hp hex.choose_spec.1 hex.choose_spec.2.symm
      have hmap : P.map (fun wz => (wz.1 k, (wz.2 k, Xfn wz))) =
          P.map (fun wz => (recFn (wz.2 k, Xfn wz), (wz.2 k, Xfn wz))) := by
        apply probDist_ext; intro y
        simp only [ProbDist.map]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : P.pmf a = 0
        · simp [ha]
        · have h1 := hrec_eq a ha
          by_cases hy : (a.1 k, a.2 k, Xfn a) = y
          · have hy' : (recFn (a.2 k, Xfn a), a.2 k, Xfn a) = y := h1 ▸ hy
            rw [if_pos hy, if_pos hy']
          · have hy' : (recFn (a.2 k, Xfn a), a.2 k, Xfn a) ≠ y := fun h => hy (h1.symm ▸ h)
            rw [if_neg hy, if_neg hy']
      unfold H2
      rw [hmap]
      let e := Equiv.prodComm (S.KeyAlph k × (∀ j, S.MsgAlph j)) (Fin L → Fq)
      have h1 := H2_congr_equiv P (fun wz => ((wz.2 k, Xfn wz), recFn (wz.2 k, Xfn wz))) e
      have h2 := H2_pair_det P (fun wz => (wz.2 k, Xfn wz)) recFn
      unfold H2 at h1 h2
      have hcomp : e ∘ (fun wz => ((wz.2 k, Xfn wz), recFn (wz.2 k, Xfn wz))) =
          fun wz => (recFn (wz.2 k, Xfn wz), (wz.2 k, Xfn wz)) := rfl
      rw [hcomp] at h1
      rw [h1, h2]
    have hle1 : H2 P (fun wz => (wz.1 k, Xfn wz)) ≤ H2 P (fun wz => (wz.1 k, (wz.2 k, Xfn wz))) := by
      have hcomp : (fun wz => (wz.1 k, Xfn wz)) =
          (fun t : (Fin L → Fq) × (S.KeyAlph k × (∀ j, S.MsgAlph j)) => (t.1, t.2.2)) ∘
          (fun wz => (wz.1 k, (wz.2 k, Xfn wz))) := rfl
      rw [hcomp]; exact H2_map_le P _ _
    have hle2 : H2 P (fun wz => (wz.2 k, Xfn wz)) ≤ H2 P (fun wz => wz.2 k) + H2 P Xfn :=
      H2_pair_le_add P _ _
    have hmargZ : H2 P (fun wz => wz.2 k) = H2 S.keyDist (fun z => z k) := by
      unfold H2
      congr 1
      apply probDist_ext; intro zk
      simp only [P, ValidVLSAScheme.jointDist, ProbDist.map, ProbDist.prod, ProbDist.uniform,
        Fintype.sum_prod_type]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
      have hcard_ne : (Fintype.card (Matrix (Fin K) (Fin L) Fq) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h : z k = zk
      · simp only [h, ↓reduceIte]; field_simp [hcard_ne]
      · simp only [h, ↓reduceIte, mul_zero]
    unfold H2Cond
    linarith
  -- Step 2: Express `H2Cond P (fun wz => wz.1 k) Xfn` as a convex combination of `H2(W_k | X = x)`
  -- over supported transcripts `x`, and for each supported `x`, build the random posterior section!
  let PX := P.map Xfn
  let suppX : Finset (∀ j, S.MsgAlph j) := Finset.univ.filter fun x => 0 < PX.pmf x
  -- For each `x ∈ suppX`, define the conditional distribution `Px` of `W` given `X = x`
  -- and pick a base input `wx` with `Px.pmf wx > 0`!
  have hex_wx : ∀ x : ∀ j, S.MsgAlph j, 0 < PX.pmf x →
      ∃ wx : Matrix (Fin K) (Fin L) Fq, 0 < ∑ z : ∀ j, S.KeyAlph j, if Xfn (wx, z) = x then P.pmf (wx, z) else 0 := by
    intro x hx
    simp only [PX, ProbDist.map, Fintype.sum_prod_type] at hx
    by_contra hall; push Not at hall
    have hle : ∑ w : Matrix (Fin K) (Fin L) Fq, ∑ z : ∀ j, S.KeyAlph j,
        (if Xfn (w, z) = x then P.pmf (w, z) else 0) ≤ 0 :=
      Finset.sum_nonpos fun w _ => hall w
    have hsum_eq : (∑ w : Matrix (Fin K) (Fin L) Fq, ∑ z : ∀ j, S.KeyAlph j,
        if Xfn (w, z) = x then P.pmf (w, z) else 0) =
        (∑ x_1 : Matrix (Fin K) (Fin L) Fq, ∑ y : ∀ j, S.KeyAlph j,
        if Xfn (x_1, y) = x then P.pmf (x_1, y) else 0) :=
      Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => by
        by_cases h : Xfn (w, z) = x <;> simp [h]
    exact absurd (lt_of_lt_of_le hx (by
      convert hle using 1
      exact Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => by
        by_cases h : Xfn (w, z) = x <;> simp [h])) (lt_irrefl _)
  -- Key lemma: for each `x ∈ suppX`, the conditional distribution of `D = W - wx` given `X = x`
  -- satisfies `F * D = 0` on its support AND `G * D` is uniform on `Fq^{N × L}`!
  have hcond_sec : ∀ (x : ∀ j, S.MsgAlph j) (hx : x ∈ suppX), ∃ h_x : Fin K → ℝ, h_x ∈ closure inst.H_set ∧
      ∀ k : Fin K, h_x k * (L : ℝ) * log2 (Fintype.card Fq) ≤
        shannonEntropy (({
          pmf := fun wk => (∑ wz : Matrix (Fin K) (Fin L) Fq × (∀ j, S.KeyAlph j),
            if wz.1 k = wk ∧ Xfn wz = x then P.pmf wz else 0) / PX.pmf x
          nonneg := fun wk => div_nonneg (Finset.sum_nonneg fun wz _ => by
            split_ifs <;> [exact P.nonneg wz; exact le_rfl]) (le_of_lt (Finset.mem_filter.mp hx).2)
          sum_one := by
            rw [← Finset.sum_div, Finset.sum_comm]
            have h1 : ∑ wz : Matrix (Fin K) (Fin L) Fq × (∀ j, S.KeyAlph j),
                ∑ wk : Fin L → Fq, (if wz.1 k = wk ∧ Xfn wz = x then P.pmf wz else 0) = PX.pmf x := by
              simp only [PX, ProbDist.map]
              refine Finset.sum_congr rfl fun wz _ => ?_
              rw [Finset.sum_eq_single (wz.1 k)]
              · by_cases hx' : Xfn wz = x <;> simp [hx']
              · intro wk _ hne; simp [hne.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [h1, div_self (ne_of_gt (Finset.mem_filter.mp hx).2)]
        } : ProbDist (Fin L → Fq))) := by
    intro x hx
    have hx_pos : 0 < PX.pmf x := (Finset.mem_filter.mp hx).2
    obtain ⟨wx, hwx_pos⟩ := hex_wx x hx_pos
    -- Conditional distribution `PD` of `D = W - wx` given `X = x`
    let PD : ProbDist (Matrix (Fin K) (Fin L) Fq) :=
      { pmf := fun d => (∑ z : ∀ j, S.KeyAlph j, if Xfn (d + wx, z) = x then P.pmf (d + wx, z) else 0) / PX.pmf x
        nonneg := fun d => div_nonneg (Finset.sum_nonneg fun z _ => by
          split_ifs <;> [exact P.nonneg _; exact le_rfl]) (le_of_lt hx_pos)
        sum_one := by
          rw [← Finset.sum_div]
          have h1 : ∑ d : Matrix (Fin K) (Fin L) Fq,
              ∑ z : ∀ j, S.KeyAlph j, (if Xfn (d + wx, z) = x then P.pmf (d + wx, z) else 0) = PX.pmf x := by
            simp only [PX, ProbDist.map, Fintype.sum_prod_type]
            exact Fintype.sum_equiv (Equiv.addRight wx) _ _ fun d =>
              Finset.sum_congr rfl fun z _ => by by_cases h : Xfn (d + wx, z) = x <;> simp [h]
          rw [h1, div_self (ne_of_gt hx_pos)] }
    -- Every `d` with `PD.pmf d > 0` satisfies `inst.F * d = 0` (by `S.decodable`)!
    have hPD_kerF : ∀ d, 0 < PD.pmf d → inst.F * d = 0 := by
      intro d hd
      have hsum_pos : 0 < ∑ z : ∀ j, S.KeyAlph j, if Xfn (d + wx, z) = x then P.pmf (d + wx, z) else 0 := by
        exact (div_pos_iff_of_pos_right hx_pos).mp hd
      obtain ⟨z1, hz1_pos, hz1_x⟩ : ∃ z1, 0 < P.pmf (d + wx, z1) ∧ Xfn (d + wx, z1) = x := by
        by_contra hnone; push Not at hnone
        have hle : ∑ z : ∀ j, S.KeyAlph j, (if Xfn (d + wx, z) = x then P.pmf (d + wx, z) else 0) ≤ 0 := by
          apply Finset.sum_nonpos; intro z _
          by_cases hx' : Xfn (d + wx, z) = x
          · rw [if_pos hx']; exact le_of_not_gt fun hp => hnone z hp hx'
          · rw [if_neg hx']
        linarith
      obtain ⟨z0, hz0_pos, hz0_x⟩ : ∃ z0, 0 < P.pmf (wx, z0) ∧ Xfn (wx, z0) = x := by
        by_contra hnone; push Not at hnone
        have hle : ∑ z : ∀ j, S.KeyAlph j, (if Xfn (wx, z) = x then P.pmf (wx, z) else 0) ≤ 0 := by
          apply Finset.sum_nonpos; intro z _
          by_cases hx' : Xfn (wx, z) = x
          · rw [if_pos hx']; exact le_of_not_gt fun hp => hnone z hp hx'
          · rw [if_neg hx']
        linarith
      have hFeq := H2Cond_eq_zero_support_det P (fun wz => inst.F * wz.1) Xfn S.decodable
        hz1_pos hz0_pos (hz1_x.trans hz0_x.symm)
      rw [Matrix.mul_add] at hFeq
      exact add_right_cancel (b := inst.F * wx) (by simpa using hFeq)
    -- `PD.map (fun d => inst.G * d) = ProbDist.uniform` (by `S.secure` and `uniform_FG_mul`)!
    have hPD_unifG : PD.map (fun d => inst.G * d) = ProbDist.uniform := by
      -- From `S.secure` (`condMutualInfo_eq_zero_iff`), `P(G*W = u, X = x, F*W = y) = P(G*W = u | F*W = y) * P(X = x, F*W = y)`.
      -- At `y = F * wx`, since `X = x` determines `F * W = F * wx`, `P(X = x, F*W = F*wx) = PX.pmf x`,
      -- and by `uniform_FG_mul`, `P(G*W = u | F*W = F*wx) = q^{-NL}`!
      let P3 := P.map (fun wz => (inst.G * wz.1, Xfn wz, inst.F * wz.1))
      have hcmi : condMutualInfo P3 = 0 := by
        unfold condMutualInfo
        have h1 : P3.map (fun t => (t.1, t.2.2)) = P.map (fun wz => (inst.G * wz.1, inst.F * wz.1)) := by
          simp only [P3, map_comp_eq]; rfl
        have h2 : P3.map (fun t => (t.2.1, t.2.2)) = P.map (fun wz => (Xfn wz, inst.F * wz.1)) := by
          simp only [P3, map_comp_eq]; rfl
        have h3 : P3.map (fun t => t.2.2) = P.map (fun wz => inst.F * wz.1) := by
          simp only [P3, map_comp_eq]; rfl
        rw [h1, h2, h3]
        exact S.secure
      have hind := (condMutualInfo_eq_zero_iff P3).mp hcmi
      -- For every `u : Matrix (Fin N) (Fin L) Fq`, evaluate `P3 (u + G * wx, x, F * wx)`!
      apply probDist_ext; intro u
      have h1 := congrArg (fun Q : ProbDist _ => Q.pmf (u + inst.G * wx, x, inst.F * wx)) hind
      -- Compute LHS of `h1`: equals `PX.pmf x * (PD.map (fun d => inst.G * d)).pmf u`!
      have hLHS : P3.pmf (u + inst.G * wx, x, inst.F * wx) =
          PX.pmf x * (PD.map (fun d => inst.G * d)).pmf u := by
        simp only [P3, PD, ProbDist.map, Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        trans ∑ d : Matrix (Fin K) (Fin L) Fq,
            ∑ z : ∀ j, S.KeyAlph j,
              if inst.G * (d + wx) = u + inst.G * wx ∧ Xfn (d + wx, z) = x ∧ inst.F * (d + wx) = inst.F * wx
              then P.pmf (d + wx, z) else 0
        · refine Fintype.sum_equiv (Equiv.addRight wx).symm _ _ fun w => ?_
          refine Finset.sum_congr rfl fun z _ => ?_
          have hw : (Equiv.addRight wx).symm w + wx = w := by
            simp only [Equiv.addRight_symm, Equiv.coe_addRight, neg_add_cancel_right]
          rw [hw]
          by_cases h : inst.G * w = u + inst.G * wx ∧ Xfn (w, z) = x ∧ inst.F * w = inst.F * wx
          · have hp : (inst.G * w, Xfn (w, z), inst.F * w) = (u + inst.G * wx, x, inst.F * wx) :=
              Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
            rw [if_pos hp, if_pos h]
          · have hp : (inst.G * w, Xfn (w, z), inst.F * w) ≠ (u + inst.G * wx, x, inst.F * wx) := fun he =>
              h ⟨(Prod.mk.inj he).1, (Prod.mk.inj (Prod.mk.inj he).2).1, (Prod.mk.inj (Prod.mk.inj he).2).2⟩
            rw [if_neg hp, if_neg h]
        · refine Finset.sum_congr rfl fun d _ => ?_
          by_cases hGd : inst.G * d = u
          · rw [if_pos hGd, mul_div_cancel₀ _ (ne_of_gt hx_pos)]
            refine Finset.sum_congr rfl fun z _ => ?_
            by_cases hx' : Xfn (d + wx, z) = x
            · by_cases hp : P.pmf (d + wx, z) = 0
              · simp [hp]
              · have hPd_pos : 0 < PD.pmf d := by
                  apply div_pos _ hx_pos
                  have hle := Finset.single_le_sum
                    (f := fun z' => if Xfn (d + wx, z') = x then P.pmf (d + wx, z') else 0)
                    (fun z' _ => by split_ifs <;> [exact P.nonneg _; exact le_rfl]) (Finset.mem_univ z)
                  rw [if_pos hx'] at hle
                  exact lt_of_lt_of_le (lt_of_le_of_ne (P.nonneg _) (Ne.symm hp)) hle
                have hFd : inst.F * d = 0 := hPD_kerF d hPd_pos
                have hG' : inst.G * (d + wx) = u + inst.G * wx := by rw [Matrix.mul_add, hGd]
                have hF' : inst.F * (d + wx) = inst.F * wx := by rw [Matrix.mul_add, hFd, zero_add]
                simp [hG', hx', hF']
            · simp [hx']
          · rw [if_neg hGd, mul_zero]
            apply Finset.sum_eq_zero; intro z _
            have hG' : inst.G * (d + wx) ≠ u + inst.G * wx := by
              rw [Matrix.mul_add]; intro h; exact hGd (add_right_cancel h)
            simp [hG']
      -- Compute RHS of `h1` (`condIndepDist P3`):
      -- `P(G*W = u + G*wx, F*W = F*wx) = 1 / (|Fq^{M×L}| * |Fq^{N×L}|)` (by `uniform_FG_mul`)
      -- `P(F*W = F*wx) = 1 / |Fq^{M×L}|`, and `P(X = x, F*W = F*wx) = PX.pmf x`!
      have hXZ : (P3.map (fun t => (t.1, t.2.2))).pmf (u + inst.G * wx, inst.F * wx) =
          1 / (Fintype.card (Matrix (Fin N) (Fin L) Fq) : ℝ) *
          (1 / (Fintype.card (Matrix (Fin M) (Fin L) Fq) : ℝ)) := by
        have hmap : P3.map (fun t => (t.1, t.2.2)) =
            (ProbDist.uniform (α := Matrix (Fin K) (Fin L) Fq)).map (fun w => (inst.G * w, inst.F * w)) := by
          simp only [P3, map_comp_eq]
          apply probDist_ext; intro ⟨u', y'⟩
          simp only [P, ValidVLSAScheme.jointDist, ProbDist.map, ProbDist.prod, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases h : (inst.G * w, inst.F * w) = (u', y')
          · simp only [Function.comp_apply, h, ↓reduceIte, ← Finset.mul_sum, S.keyDist.sum_one, mul_one]
          · simp only [Function.comp_apply, h, ↓reduceIte, Finset.sum_const_zero]
        rw [hmap]
        have hswap : (ProbDist.uniform (α := Matrix (Fin K) (Fin L) Fq)).map (fun w => (inst.G * w, inst.F * w)) =
            ((ProbDist.uniform (α := Matrix (Fin K) (Fin L) Fq)).map (fun w => (inst.F * w, inst.G * w))).map
              (Equiv.prodComm _ _) := by
          rw [map_comp_eq]; rfl
        rw [hswap, uniform_FG_mul inst L]
        simp only [ProbDist.map, ProbDist.prod, ProbDist.uniform]
        rw [Finset.sum_eq_single (inst.F * wx, u + inst.G * wx)]
        · simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, ↓reduceIte, mul_comm]
        · intro p _ hne
          have : Equiv.prodComm _ _ p ≠ (u + inst.G * wx, inst.F * wx) := fun h =>
            hne (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
          exact if_neg this
        · intro h; exact absurd (Finset.mem_univ _) h
      have hZ : (P3.map (fun t => t.2.2)).pmf (inst.F * wx) =
          1 / (Fintype.card (Matrix (Fin M) (Fin L) Fq) : ℝ) := by
        have hmap : P3.map (fun t => t.2.2) =
            ((ProbDist.uniform (α := Matrix (Fin K) (Fin L) Fq)).map (fun w => (inst.F * w, inst.G * w))).map Prod.fst := by
          simp only [P3, map_comp_eq]
          apply probDist_ext; intro y'
          simp only [P, ValidVLSAScheme.jointDist, ProbDist.map, ProbDist.prod, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases h : inst.F * w = y'
          · simp only [Function.comp_apply, h, ↓reduceIte, ← Finset.mul_sum, S.keyDist.sum_one, mul_one]
          · simp only [Function.comp_apply, h, ↓reduceIte, Finset.sum_const_zero]
        rw [hmap, uniform_FG_mul inst L]
        simp only [ProbDist.map, ProbDist.prod, ProbDist.uniform, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (inst.F * wx)]
        · simp only [↓reduceIte, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hne : (Fintype.card (Matrix (Fin N) (Fin L) Fq) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          field_simp [hne]
        · intro y _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hYZ : (P3.map (fun t => (t.2.1, t.2.2))).pmf (x, inst.F * wx) = PX.pmf x := by
        have hcomp : P3.map (fun t => (t.2.1, t.2.2)) = P.map (fun wz => (Xfn wz, inst.F * wz.1)) := by
          simp only [P3, map_comp_eq]; rfl
        rw [hcomp]
        simp only [PX, ProbDist.map]
        refine Finset.sum_congr rfl fun wz _ => ?_
        by_cases hx' : Xfn wz = x
        · by_cases hp : P.pmf wz = 0
          · simp [hp]
          · have hFd : inst.F * (wz.1 - wx) = 0 := by
              apply hPD_kerF (wz.1 - wx)
              apply div_pos _ hx_pos
              have hle := Finset.single_le_sum
                (f := fun z' => if Xfn ((wz.1 - wx) + wx, z') = x then P.pmf ((wz.1 - wx) + wx, z') else 0)
                (fun z' _ => by split_ifs <;> [exact P.nonneg _; exact le_rfl]) (Finset.mem_univ wz.2)
              have hsub : (wz.1 - wx) + wx = wz.1 := sub_add_cancel wz.1 wx
              have hpos_wz : 0 < P.pmf wz := lt_of_le_of_ne (P.nonneg _) (Ne.symm hp)
              have hterm : (if Xfn ((wz.1 - wx) + wx, wz.2) = x then P.pmf ((wz.1 - wx) + wx, wz.2) else 0) = P.pmf wz := by
                rw [hsub, if_pos hx']
              rw [hterm] at hle
              exact lt_of_lt_of_le hpos_wz hle
            have hFw : inst.F * wz.1 = inst.F * wx := by
              rw [Matrix.mul_sub, sub_eq_zero] at hFd; exact hFd
            simp [hx', hFw]
        · simp [hx']
      have hZ_ne : (P3.map (fun t => t.2.2)).pmf (inst.F * wx) ≠ 0 := by
        rw [hZ]; exact one_div_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      have hRHS : (condIndepDist P3).pmf (u + inst.G * wx, x, inst.F * wx) =
          PX.pmf x * (1 / (Fintype.card (Matrix (Fin N) (Fin L) Fq) : ℝ)) := by
        unfold condIndepDist
        simp only [hZ_ne, ↓reduceIte]
        have h1' : (P3.map fun t => (t.1, t.2.2)).pmf (u + inst.G * wx, inst.F * wx) = _ := hXZ
        have h2' : (P3.map fun t => (t.2.1, t.2.2)).pmf (x, inst.F * wx) = _ := hYZ
        have h3' : (P3.map fun t => t.2.2).pmf (inst.F * wx) = _ := hZ
        rw [h1', h2', h3']
        have hMne : (Fintype.card (Matrix (Fin M) (Fin L) Fq) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        field_simp [hMne]
      rw [hLHS, hRHS] at h1
      exact mul_left_cancel₀ (ne_of_gt hx_pos) h1
    -- Now build the random section distribution `PS` on `S_space := Matrix (Fin N) (Fin L) Fq → Matrix (Fin K) (Fin L) Fq`
    -- by sampling `f(u)` independently from `PD | (G * D = u)`!
    let mu : Matrix (Fin N) (Fin L) Fq → ProbDist (Matrix (Fin K) (Fin L) Fq) := fun u =>
      { pmf := fun d => if inst.G * d = u then PD.pmf d * (Fintype.card (Matrix (Fin N) (Fin L) Fq) : ℝ) else 0
        nonneg := fun d => by split_ifs <;> [exact mul_nonneg (PD.nonneg d) (Nat.cast_nonneg _); exact le_rfl]
        sum_one := by
          have hu := congrArg (fun Q : ProbDist _ => Q.pmf u) hPD_unifG
          simp only [ProbDist.map, ProbDist.uniform] at hu
          have hcard_ne : (Fintype.card (Matrix (Fin N) (Fin L) Fq) : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          trans (∑ d : Matrix (Fin K) (Fin L) Fq, if inst.G * d = u then PD.pmf d else 0) *
              (Fintype.card (Matrix (Fin N) (Fin L) Fq) : ℝ)
          · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
          · have hu' : (∑ d : Matrix (Fin K) (Fin L) Fq, if inst.G * d = u then PD.pmf d else 0) =
                1 / (Fintype.card (Matrix (Fin N) (Fin L) Fq) : ℝ) := by
              rw [← hu]; exact Finset.sum_congr rfl fun d _ => by by_cases h : inst.G * d = u <;> simp [h]
            rw [hu']; field_simp [hcard_ne] }
    let PS : ProbDist (Matrix (Fin N) (Fin L) Fq → Matrix (Fin K) (Fin L) Fq) :=
      { pmf := fun f => ∏ u : Matrix (Fin N) (Fin L) Fq, (mu u).pmf (f u)
        nonneg := fun f => Finset.prod_nonneg fun u _ => (mu u).nonneg (f u)
        sum_one := by
          rw [← Fintype.prod_sum (fun u d => (mu u).pmf d)]
          exact Finset.prod_eq_one fun u _ => (mu u).sum_one }
    -- Every `f` with `PS.pmf f > 0` defines a `DetSection inst L`!
    have hPS_sec : ∀ f, 0 < PS.pmf f → (∀ u, inst.F * f u = 0) ∧ (∀ u, inst.G * f u = u) := by
      intro f hf
      have hall : ∀ u, 0 < (mu u).pmf (f u) := fun u => by
        by_contra hle; push Not at hle
        have h0 : (mu u).pmf (f u) = 0 := le_antisymm hle ((mu u).nonneg _)
        have hp0 : PS.pmf f = 0 := Finset.prod_eq_zero (Finset.mem_univ u) h0
        linarith
      constructor
      · intro u
        have hu := hall u
        simp only [mu] at hu
        by_cases hG : inst.G * f u = u
        · rw [if_pos hG] at hu
          have hPD_pos : 0 < PD.pmf (f u) := by
            by_contra hle; push Not at hle
            have h0 : PD.pmf (f u) = 0 := le_antisymm hle (PD.nonneg _)
            rw [h0, zero_mul] at hu; linarith
          exact hPD_kerF (f u) hPD_pos
        · rw [if_neg hG] at hu; linarith
      · intro u
        have hu := hall u
        simp only [mu] at hu
        by_contra hG
        rw [if_neg hG] at hu; linarith
    -- Define `h_x := ∑ f, PS.pmf f • h(f)` (convex combination of `H_set` vectors, hence in `closure H_set`!)
    let hvec : (Matrix (Fin N) (Fin L) Fq → Matrix (Fin K) (Fin L) Fq) → (Fin K → ℝ) := fun f k =>
      Hq (Fintype.card Fq) (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)) (fun u => f u k) / (L : ℝ)
    let h_x : Fin K → ℝ := ∑ f : Matrix (Fin N) (Fin L) Fq → Matrix (Fin K) (Fin L) Fq, PS.pmf f • hvec f
    have hh_x_mem : h_x ∈ closure inst.H_set := by
      have hconv := closure_H_set_convex inst
      have hsub : ∀ f ∈ (Finset.univ.filter fun f => 0 < PS.pmf f), hvec f ∈ closure inst.H_set := by
        intro f hf
        have hf_pos : 0 < PS.pmf f := (Finset.mem_filter.mp hf).2
        have ⟨hF, hG⟩ := hPS_sec f hf_pos
        let sf : DetSection inst L := { hL := S.hL, toFun := f, ker_F := hF, sec_G := hG }
        exact subset_closure ⟨L, sf, rfl⟩
      have hsum1 : ∑ f ∈ (Finset.univ.filter fun f => 0 < PS.pmf f), PS.pmf f = 1 := by
        rw [← PS.sum_one]
        refine Finset.sum_subset (Finset.subset_univ _) fun f _ hf => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hf
        exact le_antisymm hf (PS.nonneg f)
      have heq_sum : h_x = ∑ f ∈ (Finset.univ.filter fun f => 0 < PS.pmf f), PS.pmf f • hvec f := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun f _ hf => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hf
        rw [le_antisymm hf (PS.nonneg f), zero_smul]
      rw [heq_sum]
      exact hconv.sum_mem (fun f _ => PS.nonneg f) hsum1 hsub
    refine ⟨h_x, hh_x_mem, fun k => ?_⟩
    -- Under `(U, f) ~ Unif × PS`, `H2Cond(f(U)_k | f) = ∑ f, PS(f) * H2(f(U)_k) = h_x k * L * log2 q`
    -- and `H2(f(U)_k) = H2(PD_k) = shannonEntropy (W_k | X = x)`!
    let Q_Uf := (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).prod PS
    -- Marginal of `f(U)` under `Q_Uf` is `PD`!
    have hmarg_PD : Q_Uf.map (fun uf => uf.2 uf.1) = PD := by
      apply probDist_ext; intro d
      simp only [Q_Uf, ProbDist.map, ProbDist.prod, ProbDist.uniform, Fintype.sum_prod_type]
      -- For fixed `u`, `∑ f, (if f u = d then PS.pmf f else 0) = (mu u).pmf d`!
      have hmarg_u : ∀ u : Matrix (Fin N) (Fin L) Fq,
          ∑ f : Matrix (Fin N) (Fin L) Fq → Matrix (Fin K) (Fin L) Fq,
            (if f u = d then PS.pmf f else 0) = (mu u).pmf d := by
        intro u
        -- Factor out coordinate `u` using `Fintype.prod_sum` on `{u' // u' ≠ u}`!
        have h1 : ∀ f, (if f u = d then PS.pmf f else 0) =
            ∏ u' : Matrix (Fin N) (Fin L) Fq, (if u' = u then (if f u' = d then (mu u').pmf (f u') else 0) else (mu u').pmf (f u')) := by
          intro f
          by_cases hfu : f u = d
          · rw [if_pos hfu]; refine Finset.prod_congr rfl fun u' _ => ?_
            by_cases hu' : u' = u
            · subst hu'; simp [hfu]
            · simp [hu']
          · rw [if_neg hfu]; symm
            exact Finset.prod_eq_zero (Finset.mem_univ u) (by simp [hfu])
        simp_rw [h1]
        rw [← Fintype.prod_sum (fun u' y => if u' = u then (if y = d then (mu u').pmf y else 0) else (mu u').pmf y)]
        rw [Finset.prod_eq_single u]
        · simp only [↓reduceIte]
          rw [Finset.sum_eq_single d]
          · simp
          · intro y _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u' _ hne; simp only [hne, ↓reduceIte]; exact (mu u').sum_one
        · intro h; exact absurd (Finset.mem_univ _) h
      trans ∑ u : Matrix (Fin N) (Fin L) Fq,
          (1 / (Fintype.card (Matrix (Fin N) (Fin L) Fq) : ℝ)) * (mu u).pmf d
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [← hmarg_u u, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
      · rw [Finset.sum_eq_single (inst.G * d)]
        · simp only [mu, ↓reduceIte]
          have hne : (Fintype.card (Matrix (Fin N) (Fin L) Fq) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          field_simp [hne]
        · intro u _ hne; simp [mu, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    -- Therefore `H2 Q_Uf (fun uf => uf.2 uf.1 k) = H2 PD (fun d => d k)` = entropy of `W_k | X = x`!
    have hH2_eq_Wk : H2 Q_Uf (fun uf => uf.2 uf.1 k) =
        shannonEntropy (({
          pmf := fun wk => (∑ wz : Matrix (Fin K) (Fin L) Fq × (∀ j, S.KeyAlph j),
            if wz.1 k = wk ∧ Xfn wz = x then P.pmf wz else 0) / PX.pmf x
          nonneg := fun wk => div_nonneg (Finset.sum_nonneg fun wz _ => by
            split_ifs <;> [exact P.nonneg wz; exact le_rfl]) (le_of_lt hx_pos)
          sum_one := by
            rw [← Finset.sum_div, Finset.sum_comm]
            have h1 : ∑ wz : Matrix (Fin K) (Fin L) Fq × (∀ j, S.KeyAlph j),
                ∑ wk : Fin L → Fq, (if wz.1 k = wk ∧ Xfn wz = x then P.pmf wz else 0) = PX.pmf x := by
              simp only [PX, ProbDist.map]
              refine Finset.sum_congr rfl fun wz _ => ?_
              rw [Finset.sum_eq_single (wz.1 k)]
              · by_cases hx' : Xfn wz = x <;> simp [hx']
              · intro wk _ hne; simp [hne.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [h1, div_self (ne_of_gt hx_pos)]
        } : ProbDist (Fin L → Fq))) := by
      have h1 : Q_Uf.map (fun uf => uf.2 uf.1 k) = PD.map (fun d => d k) := by
        rw [← hmarg_PD, map_comp_eq]; rfl
      unfold H2; rw [h1]
      -- Translation `d_k ↦ d_k + wx_k` is a bijection preserving `shannonEntropy`!
      have h2 := H2_congr_equiv PD (fun d => d k) (Equiv.addRight (wx k))
      unfold H2 at h2; rw [← h2]
      congr 1; apply probDist_ext; intro wk
      simp only [ProbDist.map, PD, Equiv.coe_addRight, Function.comp_apply, Fintype.sum_prod_type]
      trans (∑ d : Matrix (Fin K) (Fin L) Fq,
          if d k + wx k = wk then ∑ z : ∀ j, S.KeyAlph j, if Xfn (d + wx, z) = x then P.pmf (d + wx, z) else 0 else 0) /
          PX.pmf x
      · rw [Finset.sum_div]; refine Finset.sum_congr rfl fun d _ => by
          by_cases h : d k + wx k = wk
          · simp only [h, ↓reduceIte]
          · simp only [h, ↓reduceIte, zero_div]
      congr 1
      refine Fintype.sum_equiv (Equiv.addRight wx) _ _ fun d => ?_
      simp only [Equiv.coe_addRight]
      by_cases hk : d k + wx k = wk
      · rw [if_pos hk]; refine Finset.sum_congr rfl fun z _ => ?_
        have hdk : (d + wx) k = wk := hk
        simp [hdk]
      · rw [if_neg hk]; symm; apply Finset.sum_eq_zero; intro z _
        have hdk : (d + wx) k ≠ wk := hk
        simp [hdk]
    -- Meanwhile, `H2Cond Q_Uf (fun uf => uf.2 uf.1 k) Prod.snd = ∑ f, PS.pmf f * H2 Unif (fun u => f u k)`!
    have hcond_expand : H2Cond Q_Uf (fun uf => uf.2 uf.1 k) Prod.snd =
        ∑ f, PS.pmf f * H2 (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)) (fun u => f u k) := by
      unfold H2Cond H2 shannonEntropy
      have hmarg_S : Q_Uf.map Prod.snd = PS := by
        apply probDist_ext; intro f
        simp only [Q_Uf, ProbDist.map, ProbDist.prod, ProbDist.uniform, Fintype.sum_prod_type]
        have hinner : (∑ _u : Matrix (Fin N) (Fin L) Fq,
            ∑ f', if f' = f then (1 : ℝ) / Fintype.card (Matrix (Fin N) (Fin L) Fq) * PS.pmf f' else 0) =
            (Fintype.card (Matrix (Fin N) (Fin L) Fq) : ℝ) * ((1 : ℝ) / Fintype.card (Matrix (Fin N) (Fin L) Fq) * PS.pmf f) := by
          trans (∑ _u : Matrix (Fin N) (Fin L) Fq, (1 : ℝ) / Fintype.card (Matrix (Fin N) (Fin L) Fq) * PS.pmf f)
          · refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_eq_single f]
            · simp
            · intro f' _ hne; exact if_neg hne
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [hinner]
        have hne : (Fintype.card (Matrix (Fin N) (Fin L) Fq) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        field_simp [hne]
      rw [hmarg_S, Fintype.sum_prod_type, Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      have hjoint_f : ∀ v : Fin L → Fq,
          (Q_Uf.map (fun uf => (uf.2 uf.1 k, uf.2))).pmf (v, f) =
          PS.pmf f * ((ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map (fun u => f u k)).pmf v := by
        intro v
        simp only [Q_Uf, ProbDist.map, ProbDist.prod, Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_eq_single f]
        · by_cases hv : f u k = v <;> simp [hv, mul_comm]
        · intro f' _ hne
          have : (f' u k, f') ≠ (v, f) := fun h => hne (Prod.mk.inj h).2
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hjoint_f]
      by_cases hf0 : PS.pmf f = 0
      · simp [hf0, negPLogP]
      · have hf_pos : 0 < PS.pmf f := lt_of_le_of_ne (PS.nonneg f) (Ne.symm hf0)
        rw [Finset.mul_sum]
        have hsum1 : ∑ v : Fin L → Fq,
            ((ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map (fun u => f u k)).pmf v = 1 :=
          ProbDist.sum_one _
        have hneg_f : negPLogP (PS.pmf f) = -PS.pmf f * log2 (PS.pmf f) := by
          unfold negPLogP; exact if_neg (not_le.mpr hf_pos)
        rw [hneg_f]
        have hsplit : ∑ v : Fin L → Fq, negPLogP (PS.pmf f *
            ((ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map (fun u => f u k)).pmf v) =
            (∑ v : Fin L → Fq, PS.pmf f * negPLogP (((ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map (fun u => f u k)).pmf v)) +
            (-PS.pmf f * log2 (PS.pmf f)) := by
          trans (∑ v : Fin L → Fq, (PS.pmf f * negPLogP (((ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map (fun u => f u k)).pmf v) +
              (-PS.pmf f * log2 (PS.pmf f)) * ((ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map (fun u => f u k)).pmf v))
          · refine Finset.sum_congr rfl fun v _ => ?_
            set qv := ((ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map (fun u => f u k)).pmf v
            by_cases hq0 : qv ≤ 0
            · have hqeq : qv = 0 := le_antisymm hq0 (ProbDist.nonneg _ v)
              simp [hqeq, negPLogP]
            · have hq_pos : 0 < qv := lt_of_not_ge hq0
              unfold negPLogP
              rw [if_neg (not_le.mpr (mul_pos hf_pos hq_pos)), if_neg hq0]
              have hlog : log2 (PS.pmf f * qv) = log2 (PS.pmf f) + log2 qv := by
                unfold log2; rw [Real.log_mul (ne_of_gt hf_pos) (ne_of_gt hq_pos)]; ring
              rw [hlog]; ring
          · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum1, mul_one]
        rw [hsplit]; ring
    -- Since `H2Cond ≤ H2` (by `H2_pair_le_add`), we get `h_x k * L * log2 q ≤ H2(W_k | X = x)`!
    have hcond_le : H2Cond Q_Uf (fun uf => uf.2 uf.1 k) Prod.snd ≤ H2 Q_Uf (fun uf => uf.2 uf.1 k) := by
      have hpair := H2_pair_le_add Q_Uf (fun uf => uf.2 uf.1 k) Prod.snd
      unfold H2Cond; linarith
    have hEq_hx : h_x k * (L : ℝ) * log2 (Fintype.card Fq) =
        ∑ f, PS.pmf f * H2 (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)) (fun u => f u k) := by
      simp only [h_x, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      unfold hvec Hq
      have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt S.hL)
      have hlog_ne : log2 (Fintype.card Fq : ℝ) ≠ 0 := ne_of_gt (log2_pos_of_two_le Fintype.one_lt_card)
      field_simp [hL_ne, hlog_ne]
    linarith
  -- Step 3: Average `h_x` over `x ∈ suppX` with weights `PX.pmf x`!
  choose h_x hh_x_mem hh_x_le using hcond_sec
  let h_avg : Fin K → ℝ := ∑ x ∈ suppX.attach, PX.pmf x.1 • h_x x.1 x.2
  have hh_avg_mem : h_avg ∈ closure inst.H_set := by
    have hsum1 : ∑ x ∈ suppX.attach, PX.pmf x.1 = 1 := by
      rw [Finset.sum_attach suppX (fun x => PX.pmf x), ← PX.sum_one]
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      simp only [suppX, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
      exact le_antisymm hx (PX.nonneg x)
    exact (closure_H_set_convex inst).sum_mem (fun x _ => PX.nonneg x.1) hsum1
      (fun x _ => hh_x_mem x.1 x.2)
  refine ⟨h_avg, hh_avg_mem, fun k => ?_⟩
  -- `h_avg k * L * log2 q ≤ ∑ x ∈ suppX, PX(x) * H2(W_k | X = x) = H2Cond P W_k X ≤ H2(Z_k)`!
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr S.hL
  have hlog_pos : 0 < log2 (Fintype.card Fq : ℝ) := log2_pos_of_two_le Fintype.one_lt_card
  have hden_pos : 0 < (L : ℝ) * log2 (Fintype.card Fq : ℝ) := mul_pos hL_pos hlog_pos
  have havg_le : h_avg k * ((L : ℝ) * log2 (Fintype.card Fq : ℝ)) ≤ H2Cond P (fun wz => wz.1 k) Xfn := by
    -- Expand `H2Cond P (W_k) Xfn = ∑ x ∈ suppX, PX(x) * H2(W_k | X = x)`
    have hchain : H2Cond P (fun wz => wz.1 k) Xfn =
        ∑ x ∈ suppX.attach, PX.pmf x.1 * shannonEntropy (({
          pmf := fun wk => (∑ wz : Matrix (Fin K) (Fin L) Fq × (∀ j, S.KeyAlph j),
            if wz.1 k = wk ∧ Xfn wz = x.1 then P.pmf wz else 0) / PX.pmf x.1
          nonneg := fun wk => div_nonneg (Finset.sum_nonneg fun wz _ => by
            split_ifs <;> [exact P.nonneg wz; exact le_rfl]) (le_of_lt (Finset.mem_filter.mp x.2).2)
          sum_one := by
            rw [← Finset.sum_div, Finset.sum_comm]
            have h1 : ∑ wz : Matrix (Fin K) (Fin L) Fq × (∀ j, S.KeyAlph j),
                ∑ wk : Fin L → Fq, (if wz.1 k = wk ∧ Xfn wz = x.1 then P.pmf wz else 0) = PX.pmf x.1 := by
              simp only [PX, ProbDist.map]
              refine Finset.sum_congr rfl fun wz _ => ?_
              rw [Finset.sum_eq_single (wz.1 k)]
              · by_cases hx' : Xfn wz = x.1 <;> simp [hx']
              · intro wk _ hne; simp [hne.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [h1, div_self (ne_of_gt (Finset.mem_filter.mp x.2).2)]
        } : ProbDist (Fin L → Fq))) := by
      unfold H2Cond H2 shannonEntropy
      rw [Fintype.sum_prod_type, Finset.sum_comm, ← Finset.sum_sub_distrib]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ suppX) (fun x _ hx => ?_)]
      · rw [← Finset.sum_attach suppX]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hx_pos : 0 < PX.pmf x.1 := (Finset.mem_filter.mp x.2).2
        rw [Finset.mul_sum]
        have hjoint : ∀ wk : Fin L → Fq,
            (P.map (fun wz => (wz.1 k, Xfn wz))).pmf (wk, x.1) =
            PX.pmf x.1 * ((∑ wz, if wz.1 k = wk ∧ Xfn wz = x.1 then P.pmf wz else 0) / PX.pmf x.1) := by
          intro wk
          rw [mul_div_cancel₀ _ (ne_of_gt hx_pos)]
          simp only [ProbDist.map, Prod.mk.injEq]
        simp_rw [hjoint]
        have hsum1 : ∑ wk : Fin L → Fq,
            ((∑ wz, if wz.1 k = wk ∧ Xfn wz = x.1 then P.pmf wz else 0) / PX.pmf x.1) = 1 := by
          rw [← Finset.sum_div, Finset.sum_comm]
          have h1 : ∑ wz : Matrix (Fin K) (Fin L) Fq × (∀ j, S.KeyAlph j),
              ∑ wk : Fin L → Fq, (if wz.1 k = wk ∧ Xfn wz = x.1 then P.pmf wz else 0) = PX.pmf x.1 := by
            simp only [PX, ProbDist.map]
            refine Finset.sum_congr rfl fun wz _ => ?_
            rw [Finset.sum_eq_single (wz.1 k)]
            · by_cases hx' : Xfn wz = x.1 <;> simp [hx']
            · intro wk _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [h1, div_self (ne_of_gt hx_pos)]
        have hneg_x : negPLogP (PX.pmf x.1) = -PX.pmf x.1 * log2 (PX.pmf x.1) := by
          unfold negPLogP; exact if_neg (not_le.mpr hx_pos)
        rw [hneg_x]
        have hsplit : ∑ wk : Fin L → Fq,
            negPLogP (PX.pmf x.1 * ((∑ wz, if wz.1 k = wk ∧ Xfn wz = x.1 then P.pmf wz else 0) / PX.pmf x.1)) =
            (∑ wk : Fin L → Fq, PX.pmf x.1 * negPLogP ((∑ wz, if wz.1 k = wk ∧ Xfn wz = x.1 then P.pmf wz else 0) / PX.pmf x.1)) +
            (-PX.pmf x.1 * log2 (PX.pmf x.1)) := by
          trans ∑ wk : Fin L → Fq,
              (PX.pmf x.1 * negPLogP ((∑ wz, if wz.1 k = wk ∧ Xfn wz = x.1 then P.pmf wz else 0) / PX.pmf x.1) +
               (-PX.pmf x.1 * log2 (PX.pmf x.1)) * ((∑ wz, if wz.1 k = wk ∧ Xfn wz = x.1 then P.pmf wz else 0) / PX.pmf x.1))
          · refine Finset.sum_congr rfl fun wk _ => ?_
            set qw := (∑ wz, if wz.1 k = wk ∧ Xfn wz = x.1 then P.pmf wz else 0) / PX.pmf x.1
            have hqw_nn : 0 ≤ qw := div_nonneg (Finset.sum_nonneg fun wz _ => by split_ifs <;> [exact P.nonneg wz; exact le_rfl]) (le_of_lt hx_pos)
            by_cases hq0 : qw ≤ 0
            · have hqeq : qw = 0 := le_antisymm hq0 hqw_nn
              simp [hqeq, negPLogP]
            · have hq_pos : 0 < qw := lt_of_not_ge hq0
              unfold negPLogP
              rw [if_neg (not_le.mpr (mul_pos hx_pos hq_pos)), if_neg hq0]
              have hlog : log2 (PX.pmf x.1 * qw) = log2 (PX.pmf x.1) + log2 qw := by
                unfold log2; rw [Real.log_mul (ne_of_gt hx_pos) (ne_of_gt hq_pos)]; ring
              rw [hlog]; ring
          · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum1, mul_one]
        rw [hsplit]; ring
      · simp only [suppX, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
        have hx0 : PX.pmf x = 0 := le_antisymm hx (PX.nonneg x)
        have hzero : ∀ wk : Fin L → Fq, (P.map (fun wz => (wz.1 k, Xfn wz))).pmf (wk, x) = 0 := by
          intro wk
          have hle : (P.map (fun wz => (wz.1 k, Xfn wz))).pmf (wk, x) ≤ PX.pmf x := by
            simp only [PX, ProbDist.map]
            refine Finset.sum_le_sum fun wz _ => ?_
            by_cases h : (wz.1 k, Xfn wz) = (wk, x)
            · rw [if_pos h, if_pos (Prod.mk.inj h).2]
            · rw [if_neg h]; split_ifs <;> [exact P.nonneg wz; exact le_rfl]
          linarith [ProbDist.nonneg (P.map (fun wz => (wz.1 k, Xfn wz))) (wk, x)]
        simp [hzero, negPLogP]
        have hx0' : (P.map Xfn).pmf x = 0 := hx0
        rw [hx0']; simp
    rw [hchain]
    simp only [h_avg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun x _ => ?_
    have hle := hh_x_le x.1 x.2 k
    have hmul : PX.pmf x.1 * h_x x.1 x.2 k * ((L : ℝ) * log2 (Fintype.card Fq : ℝ)) =
        PX.pmf x.1 * (h_x x.1 x.2 k * (L : ℝ) * log2 (Fintype.card Fq : ℝ)) := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hle (PX.nonneg x.1)
  have hle_Zk := hWk_le_Zk k
  unfold ValidVLSAScheme.keyEntropyRate Hq
  rw [div_div, mul_comm (log2 (Fintype.card Fq : ℝ)) (L : ℝ), le_div_iff₀ hden_pos]
  linarith

/-- **Proposition 1(a) (Individual Key Rate Capacity Region):**
`R_ind^*(F, G) = upwardHull (closure H(F, G))`. -/
theorem prop_foundations_a_ind (inst : VLSAInstance Fq M N K) :
    inst.R_ind = VLSAInstance.upwardHull (closure inst.H_set) := by
  apply Set.Subset.antisymm
  · rw [VLSAInstance.R_ind]
    refine closure_minimal ?_ (upwardHull_closure_H_set_closed inst)
    rintro R ⟨L, S, hS⟩
    obtain ⟨R', hR', hR'_le⟩ := validScheme_keyEntropyRate_mem_upwardHull_closure_H_set inst S
    exact ⟨R', hR', fun k => (hR'_le k).trans (hS k)⟩
  · exact upwardHull_closure_H_set_sub_R_ind inst

/-- **Proposition 1(b) (Full Operational Form):** `R_ind^*(F, G) ⊆ P_cut(F, G)`. -/
theorem prop_foundations_b (inst : VLSAInstance Fq M N K) :
    inst.R_ind ⊆ inst.P_cut := by
  rw [prop_foundations_a_ind]
  exact prop_foundations_b_hull inst

/-- **Proposition 1(c) (Full Operational Subfield Invariance):**
`R_ind^*(F, G; Fq) = R_ind^*(F, G; Fq0)`. -/
theorem prop_foundations_c {Fq0 : Type} [Field Fq0] [Fintype Fq0] [DecidableEq Fq0]
    [Algebra Fq0 Fq] (inst0 : VLSAInstance Fq0 M N K) (inst : VLSAInstance Fq M N K)
    (hF : inst.F = inst0.F.map (algebraMap Fq0 Fq))
    (hG : inst.G = inst0.G.map (algebraMap Fq0 Fq)) :
    inst.R_ind = inst0.R_ind := by
  rw [prop_foundations_a_ind inst, prop_foundations_a_ind inst0,
    prop_foundations_c_H_set inst0 inst hF hG]

end Prop1aConverse

/-! ### Proposition 1(a) Joint Decoupling & Asymptotic Fixed-Length Transfer -/

section Prop1aJointAndFixedLength

variable {Fq : Type} [Field Fq] [Fintype Fq] [DecidableEq Fq] {M N K : ℕ}

/-- Entropy of any random variable is at most `log2` of its support cardinality. -/
lemma H2_le_log2_support {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (P : ProbDist Ω) (f : Ω → α) :
    H2 P f ≤ log2 ((Finset.univ.filter fun a => (P.map f).pmf a ≠ 0).card : ℝ) := by
  classical
  let Q := P.map f
  let S : Finset α := Finset.univ.filter fun a => Q.pmf a ≠ 0
  have hS_pos : 0 < S.card := by
    by_contra h0
    have hS_empty : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
    have hsum0 : ∑ a : α, Q.pmf a = 0 := by
      apply Finset.sum_eq_zero; intro a _
      by_contra hne
      have : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      rw [hS_empty] at this; exact Finset.notMem_empty _ this
    linarith [Q.sum_one]
  have hS_card_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- `H2 P f - log2 |S| = ∑_{a ∈ S} Q(a) * log2(1 / (|S| * Q(a))) ≤ (1 / log 2) * ∑_{a ∈ S} Q(a) * (1 / (|S| * Q(a)) - 1) = 0`!
  have hsum_S : ∑ a ∈ S, Q.pmf a = 1 := by
    rw [← Q.sum_one]
    refine Finset.sum_subset (Finset.subset_univ S) fun a _ ha => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha
    exact ha
  have hH_eq : H2 P f = ∑ a ∈ S, -Q.pmf a * log2 (Q.pmf a) := by
    unfold H2 shannonEntropy
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun a _ ha => ?_)]
    · refine Finset.sum_congr rfl fun a ha => ?_
      have hne : Q.pmf a ≠ 0 := (Finset.mem_filter.mp ha).2
      have hpos : 0 < Q.pmf a := lt_of_le_of_ne (Q.nonneg a) (Ne.symm hne)
      unfold negPLogP; exact if_neg (not_le.mpr hpos)
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha
      simp [Q, ha, negPLogP]
  have hdiff : H2 P f - log2 (S.card : ℝ) ≤ 0 := by
    rw [hH_eq, ← mul_one (log2 (S.card : ℝ)), ← hsum_S, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hpt : ∀ a ∈ S, -Q.pmf a * log2 (Q.pmf a) - log2 (S.card : ℝ) * Q.pmf a ≤
        ((1 : ℝ) / (S.card : ℝ) - Q.pmf a) / Real.log 2 := by
      intro a ha
      have hpos : 0 < Q.pmf a := lt_of_le_of_ne (Q.nonneg a) (Ne.symm (Finset.mem_filter.mp ha).2)
      have h1 := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos hS_card_pos hpos))
      have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hpos)
      have hlhs : Q.pmf a * Real.log (1 / ((S.card : ℝ) * Q.pmf a)) =
          -Q.pmf a * Real.log (Q.pmf a) - Real.log (S.card : ℝ) * Q.pmf a := by
        rw [Real.log_div one_ne_zero (ne_of_gt (mul_pos hS_card_pos hpos)), Real.log_one, zero_sub,
          Real.log_mul (ne_of_gt hS_card_pos) (ne_of_gt hpos)]
        ring
      have hrhs : Q.pmf a * (1 / ((S.card : ℝ) * Q.pmf a) - 1) = 1 / (S.card : ℝ) - Q.pmf a := by
        field_simp [ne_of_gt hpos, ne_of_gt hS_card_pos]
      rw [hlhs, hrhs] at h2
      have hdiv := div_le_div_of_nonneg_right h2 (le_of_lt hlog2_pos)
      unfold log2
      linarith [show (-Q.pmf a * Real.log (Q.pmf a) - Real.log (S.card : ℝ) * Q.pmf a) / Real.log 2 =
        -Q.pmf a * (Real.log (Q.pmf a) / Real.log 2) - (Real.log (S.card : ℝ) / Real.log 2) * Q.pmf a by ring]
    calc ∑ a ∈ S, (-Q.pmf a * log2 (Q.pmf a) - log2 (S.card : ℝ) * Q.pmf a)
        ≤ ∑ a ∈ S, ((1 : ℝ) / (S.card : ℝ) - Q.pmf a) / Real.log 2 := Finset.sum_le_sum hpt
      _ = (∑ a ∈ S, ((1 : ℝ) / (S.card : ℝ) - Q.pmf a)) / Real.log 2 := (Finset.sum_div _ _ _).symm
      _ = ((S.card : ℝ) * (1 / (S.card : ℝ)) - 1) / Real.log 2 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum_S]
      _ = 0 := by rw [mul_one_div_cancel (ne_of_gt hS_card_pos), sub_self, zero_div]
  linarith

/-- For `sectionToScheme inst s`, `commEntropyRate k = 1` and `totalKeyEntropyRate = N`. -/
lemma sectionToScheme_comm_and_total (inst : VLSAInstance Fq M N K) {L : ℕ}
    (s : DetSection inst L) :
    (∀ k, (sectionToScheme inst s).commEntropyRate k = 1) ∧
    (sectionToScheme inst s).totalKeyEntropyRate = (N : ℝ) := by
  classical
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt s.hL)
  have hlog_ne : log2 (Fintype.card Fq : ℝ) ≠ 0 := ne_of_gt (log2_pos_of_two_le Fintype.one_lt_card)
  constructor
  · intro k
    -- `W_k + Z_k` is uniform on `Fin L → Fq` since `W_k` is uniform independent of `Z_k`!
    have hX_unif : ((ProbDist.uniform (α := Matrix (Fin K) (Fin L) Fq)).prod
        ((ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map s.toFun)).map
        (fun wz => wz.1 k + wz.2 k) = ProbDist.uniform := by
      apply probDist_ext; intro xk
      simp only [ProbDist.map, ProbDist.prod, ProbDist.uniform, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      have hinner : ∀ z : Matrix (Fin K) (Fin L) Fq,
          ∑ w : Matrix (Fin K) (Fin L) Fq,
            (if w k + z k = xk then (1 : ℝ) / Fintype.card (Matrix (Fin K) (Fin L) Fq) *
              ((ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map s.toFun).pmf z else 0) =
          (1 : ℝ) / Fintype.card (Fin L → Fq) *
            ((ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map s.toFun).pmf z := by
        intro z
        have hcnt : (Finset.univ.filter fun w : Matrix (Fin K) (Fin L) Fq => w k + z k = xk).card *
            Fintype.card (Fin L → Fq) = Fintype.card (Matrix (Fin K) (Fin L) Fq) := by
          let e : {w : Matrix (Fin K) (Fin L) Fq // w k + z k = xk} × (Fin L → Fq) ≃
              Matrix (Fin K) (Fin L) Fq :=
            { toFun := fun p => Matrix.of fun k' j => if k' = k then p.2 j else p.1.1 k' j
              invFun := fun w => (⟨Matrix.of fun k' j => if k' = k then xk j - z k j else w k' j, by
                ext j; simp⟩, w k)
              left_inv := fun ⟨⟨w, hw⟩, v⟩ => by
                apply Prod.ext
                · apply Subtype.ext; ext k' j
                  by_cases hk : k' = k
                  · subst hk; have := congrFun hw j; simp only [Matrix.of_apply, ↓reduceIte]; exact (eq_sub_of_add_eq this).symm
                  · simp [hk]
                · ext j; simp
              right_inv := fun w => by ext k' j; by_cases hk : k' = k <;> simp [hk] }
          have h1 : (Finset.univ.filter fun w : Matrix (Fin K) (Fin L) Fq => w k + z k = xk).card =
              Fintype.card {w : Matrix (Fin K) (Fin L) Fq // w k + z k = xk} :=
            (Fintype.card_subtype _).symm
          rw [h1, ← Fintype.card_prod]
          exact Fintype.card_congr e
        have hsum : ∑ w : Matrix (Fin K) (Fin L) Fq,
            (if w k + z k = xk then (1 : ℝ) / Fintype.card (Matrix (Fin K) (Fin L) Fq) *
              ((ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map s.toFun).pmf z else 0) =
            ((Finset.univ.filter fun w : Matrix (Fin K) (Fin L) Fq => w k + z k = xk).card : ℝ) *
            ((1 : ℝ) / Fintype.card (Matrix (Fin K) (Fin L) Fq) *
              ((ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map s.toFun).pmf z) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
        trans ((Finset.univ.filter fun w : Matrix (Fin K) (Fin L) Fq => w k + z k = xk).card : ℝ) *
            ((1 : ℝ) / Fintype.card (Matrix (Fin K) (Fin L) Fq) *
              ((ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map s.toFun).pmf z)
        · rw [← hsum]
        have hR : (Fintype.card (Matrix (Fin K) (Fin L) Fq) : ℝ) =
            ((Finset.univ.filter fun w : Matrix (Fin K) (Fin L) Fq => w k + z k = xk).card : ℝ) *
            (Fintype.card (Fin L → Fq) : ℝ) := by exact_mod_cast hcnt.symm
        have h1ne : (Fintype.card (Fin L → Fq) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        have h2ne : ((Finset.univ.filter fun w : Matrix (Fin K) (Fin L) Fq => w k + z k = xk).card : ℝ) ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hR
          exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero hR
        rw [hR]; field_simp [h1ne, h2ne]
      trans ∑ z : Matrix (Fin K) (Fin L) Fq,
          (1 : ℝ) / Fintype.card (Fin L → Fq) *
            ((ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map s.toFun).pmf z
      · exact Finset.sum_congr rfl fun z _ => hinner z
      rw [← Finset.mul_sum, ProbDist.sum_one, mul_one]
    unfold ValidVLSAScheme.commEntropyRate Hq H2 ValidVLSAScheme.jointDist sectionToScheme
    simp only
    change shannonEntropy (((ProbDist.uniform (α := Matrix (Fin K) (Fin L) Fq)).prod
        ((ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map s.toFun)).map
        (fun wz => wz.1 k + wz.2 k)) / _ / _ = 1
    rw [hX_unif]
    have hunif := H2_uniform (α := Fin L → Fq)
    have hmap_id : (ProbDist.uniform (α := Fin L → Fq)).map id = ProbDist.uniform := by
      apply probDist_ext; intro v; simp only [ProbDist.map, id_eq]
      rw [Finset.sum_eq_single v]
      · simp
      · intro v' _ hne; exact if_neg hne
      · intro h; exact absurd (Finset.mem_univ _) h
    unfold H2 at hunif; rw [hmap_id] at hunif
    rw [hunif, Fintype.card_fun, Fintype.card_fin]
    unfold log2 at *
    rw [Nat.cast_pow, Real.log_pow]
    have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hlogq_ne : Real.log (Fintype.card Fq : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by have : (2 : ℝ) ≤ Fintype.card Fq := Nat.cast_le.mpr Fintype.one_lt_card; linarith))
    field_simp [hL_ne, hlog_ne, hlog2_ne, hlogq_ne]
  · -- `totalKeyEntropyRate = N` because `s.toFun` is injective (`G * s(u) = u`)!
    unfold ValidVLSAScheme.totalKeyEntropyRate Hq H2 sectionToScheme
    simp only
    change shannonEntropy (((ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map s.toFun).map id) / _ / _ = _
    have hmap_id : ((ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map s.toFun).map id =
        (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map s.toFun := by
      rw [map_comp_eq]; rfl
    rw [hmap_id]
    have hinj : Function.Injective s.toFun := fun u1 u2 h => by
      have := congrArg (fun X => inst.G * X) h; rwa [s.sec_G, s.sec_G] at this
    -- `H2 Unif s.toFun = H2 Unif id = N * L * log2 q`!
    have hH2_eq : shannonEntropy ((ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map s.toFun) =
        (N : ℝ) * (L : ℝ) * log2 (Fintype.card Fq : ℝ) := by
      have h1 : H2 (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)) id ≤
          H2 (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)) s.toFun := by
        have hcomp : (id : Matrix (Fin N) (Fin L) Fq → _) = (fun X => inst.G * X) ∘ s.toFun :=
          funext fun u => (s.sec_G u).symm
        rw [hcomp]
        exact H2_map_le _ _ _
      have h2 : H2 (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)) s.toFun ≤
          H2 (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)) id :=
        H2_map_le (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)) id s.toFun
      have heq : shannonEntropy ((ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map s.toFun) =
          H2 (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)) id := le_antisymm h2 h1
      rw [heq, H2_uniform]
      have hcard : Fintype.card (Matrix (Fin N) (Fin L) Fq) = (Fintype.card Fq) ^ (N * L) := by
        change Fintype.card (Fin N → Fin L → Fq) = _
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
      rw [hcard]; unfold log2; rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul]; ring
    rw [hH2_eq]
    field_simp [hL_ne, hlog_ne]

/-- **Proposition 1(a) (Communication & Total-Key Converse):**
Every valid VLSA scheme satisfies `commEntropyRate k ≥ 1` and `totalKeyEntropyRate ≥ N`. -/
theorem validScheme_comm_and_total_converse (inst : VLSAInstance Fq M N K) {L : ℕ}
    (S : ValidVLSAScheme inst L) :
    (∀ k, 1 ≤ S.commEntropyRate k) ∧ (N : ℝ) ≤ S.totalKeyEntropyRate := by
  classical
  let P := S.jointDist
  let Xfn : Matrix (Fin K) (Fin L) Fq × (∀ k, S.KeyAlph k) → (∀ k, S.MsgAlph k) :=
    fun wz k => S.enc k (wz.1 k) (wz.2 k)
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr S.hL
  have hlog_pos : 0 < log2 (Fintype.card Fq : ℝ) := log2_pos_of_two_le Fintype.one_lt_card
  have hden_pos : 0 < (L : ℝ) * log2 (Fintype.card Fq : ℝ) := mul_pos hL_pos hlog_pos
  constructor
  · intro k
    -- `H2(X_k) ≥ H2(X_k | Z_k) = H2(W_k, Z_k) - H2(Z_k) = H2(W_k) = L * log2 q`!
    -- Wait: `(X_k, Z_k)` and `(W_k, Z_k)` are in bijection on the support of `P` (by `validScheme_enc_injective`)!
    have hbij : H2 P (fun wz => (S.enc k (wz.1 k) (wz.2 k), wz.2 k)) =
        H2 P (fun wz => (wz.1 k, wz.2 k)) := by
      have h1 : H2 P (fun wz => (S.enc k (wz.1 k) (wz.2 k), wz.2 k)) ≤ H2 P (fun wz => (wz.1 k, wz.2 k)) := by
        have hcomp : (fun wz : Matrix (Fin K) (Fin L) Fq × (∀ j, S.KeyAlph j) => (S.enc k (wz.1 k) (wz.2 k), wz.2 k)) =
            (fun p : (Fin L → Fq) × S.KeyAlph k => (S.enc k p.1 p.2, p.2)) ∘ (fun wz => (wz.1 k, wz.2 k)) := rfl
        rw [hcomp]; exact H2_map_le P _ _
      have h2 : H2 P (fun wz => (wz.1 k, wz.2 k)) ≤ H2 P (fun wz => (S.enc k (wz.1 k) (wz.2 k), wz.2 k)) := by
        let recFn : S.MsgAlph k × S.KeyAlph k → (Fin L → Fq) × S.KeyAlph k := fun xz =>
          if h : ∃ a, 0 < P.pmf a ∧ (S.enc k (a.1 k) (a.2 k), a.2 k) = xz then (h.choose.1 k, xz.2) else (0, xz.2)
        have hrec : ∀ a, P.pmf a ≠ 0 → (a.1 k, a.2 k) = recFn (S.enc k (a.1 k) (a.2 k), a.2 k) := by
          intro a ha
          have hp : 0 < P.pmf a := lt_of_le_of_ne (P.nonneg a) (Ne.symm ha)
          have hex : ∃ a', 0 < P.pmf a' ∧ (S.enc k (a'.1 k) (a'.2 k), a'.2 k) = (S.enc k (a.1 k) (a.2 k), a.2 k) := ⟨a, hp, rfl⟩
          simp only [recFn, dif_pos hex]
          refine Prod.ext ?_ rfl
          have hz : 0 < S.keyDist.pmf a.2 := by
            simp only [P, ValidVLSAScheme.jointDist, ProbDist.prod, ProbDist.uniform] at hp
            exact lt_of_le_of_ne (S.keyDist.nonneg a.2) fun h => by rw [← h, mul_zero] at hp; linarith
          have hzk : hex.choose.2 k = a.2 k := (Prod.mk.inj hex.choose_spec.2).2
          have hxk : S.enc k (hex.choose.1 k) (a.2 k) = S.enc k (a.1 k) (a.2 k) := by
            have h1 := (Prod.mk.inj hex.choose_spec.2).1
            rwa [hzk] at h1
          exact (validScheme_enc_injective inst S k a.2 hz hxk).symm
        have hmap : P.map (fun wz => (wz.1 k, wz.2 k)) =
            P.map (recFn ∘ fun wz => (S.enc k (wz.1 k) (wz.2 k), wz.2 k)) := by
          apply probDist_ext; intro y
          simp only [ProbDist.map, Function.comp_apply]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : P.pmf a = 0
          · simp [ha]
          · have h := hrec a ha
            by_cases hy : (a.1 k, a.2 k) = y
            · rw [if_pos hy, if_pos (h ▸ hy)]
            · rw [if_neg hy, if_neg (fun h' => hy (h.symm ▸ h'))]
        unfold H2; rw [hmap]
        exact H2_map_le P (fun wz => (S.enc k (wz.1 k) (wz.2 k), wz.2 k)) recFn
      exact le_antisymm h1 h2
    -- And `H2 P (W_k, Z_k) = H2(W_k) + H2(Z_k) = L * log2 q + H2(Z_k)` by independence!
    have hind : H2 P (fun wz => (wz.1 k, wz.2 k)) =
        (L : ℝ) * log2 (Fintype.card Fq : ℝ) + H2 P (fun wz => wz.2 k) := by
      have hprod : P.map (fun wz => (wz.1 k, wz.2 k)) =
          (ProbDist.uniform (α := Fin L → Fq)).prod (P.map (fun wz => wz.2 k)) := by
        apply probDist_ext; intro ⟨wk, zk⟩
        simp only [P, ValidVLSAScheme.jointDist, ProbDist.map, ProbDist.prod, ProbDist.uniform,
          Fintype.sum_prod_type]
        -- Factor out the `W`-sum!
        have hcnt : (Finset.univ.filter fun w : Matrix (Fin K) (Fin L) Fq => w k = wk).card *
            Fintype.card (Fin L → Fq) = Fintype.card (Matrix (Fin K) (Fin L) Fq) := by
          let e : {w : Matrix (Fin K) (Fin L) Fq // w k = wk} × (Fin L → Fq) ≃
              Matrix (Fin K) (Fin L) Fq :=
            { toFun := fun p => Matrix.of fun k' j => if k' = k then p.2 j else p.1.1 k' j
              invFun := fun w => (⟨Matrix.of fun k' j => if k' = k then wk j else w k' j, by ext j; simp⟩, w k)
              left_inv := fun ⟨⟨w, hw⟩, v⟩ => by
                apply Prod.ext
                · apply Subtype.ext; ext k' j
                  by_cases hk : k' = k
                  · subst hk; simp only [Matrix.of_apply, ↓reduceIte]; exact (congrFun hw j).symm
                  · simp [hk]
                · ext j; simp
              right_inv := fun w => by ext k' j; by_cases hk : k' = k <;> simp [hk] }
          have h1 : (Finset.univ.filter fun w : Matrix (Fin K) (Fin L) Fq => w k = wk).card =
              Fintype.card {w : Matrix (Fin K) (Fin L) Fq // w k = wk} :=
            (Fintype.card_subtype _).symm
          rw [h1, ← Fintype.card_prod]
          exact Fintype.card_congr e
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hzk : z k = zk
        · have hLHS : ∑ w : Matrix (Fin K) (Fin L) Fq,
              (if (w k, z k) = (wk, zk) then (1 : ℝ) / Fintype.card (Matrix (Fin K) (Fin L) Fq) * S.keyDist.pmf z else 0) =
              ((Finset.univ.filter fun w : Matrix (Fin K) (Fin L) Fq => w k = wk).card : ℝ) *
              ((1 : ℝ) / Fintype.card (Matrix (Fin K) (Fin L) Fq) * S.keyDist.pmf z) := by
            rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
            refine Finset.sum_congr rfl fun w _ => by by_cases hw : w k = wk <;> simp [hw, hzk]
          have hRHS : ∑ _w : Matrix (Fin K) (Fin L) Fq,
              (if z k = zk then (1 : ℝ) / Fintype.card (Matrix (Fin K) (Fin L) Fq) * S.keyDist.pmf z else 0) =
              S.keyDist.pmf z := by
            simp only [hzk, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hne : (Fintype.card (Matrix (Fin K) (Fin L) Fq) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
            field_simp [hne]
          rw [hLHS, hRHS]
          have hR : (Fintype.card (Matrix (Fin K) (Fin L) Fq) : ℝ) =
              ((Finset.univ.filter fun w : Matrix (Fin K) (Fin L) Fq => w k = wk).card : ℝ) *
              (Fintype.card (Fin L → Fq) : ℝ) := by exact_mod_cast hcnt.symm
          have h1ne : (Fintype.card (Fin L → Fq) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          have h2ne : ((Finset.univ.filter fun w : Matrix (Fin K) (Fin L) Fq => w k = wk).card : ℝ) ≠ 0 := by
            intro h0; rw [h0, zero_mul] at hR; exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero hR
          rw [hR]; field_simp [h1ne, h2ne]
        · have hLHS : ∑ w : Matrix (Fin K) (Fin L) Fq,
              (if (w k, z k) = (wk, zk) then (1 : ℝ) / Fintype.card (Matrix (Fin K) (Fin L) Fq) * S.keyDist.pmf z else 0) = 0 :=
            Finset.sum_eq_zero fun w _ => by simp [hzk]
          have hRHS : ∑ _w : Matrix (Fin K) (Fin L) Fq,
              (if z k = zk then (1 : ℝ) / Fintype.card (Matrix (Fin K) (Fin L) Fq) * S.keyDist.pmf z else 0) = 0 :=
            Finset.sum_eq_zero fun _ _ => by simp [hzk]
          rw [hLHS, hRHS, mul_zero]
      unfold H2; rw [hprod, shannonEntropy_prod]
      have hunif := H2_uniform (α := Fin L → Fq)
      have hmap_id : (ProbDist.uniform (α := Fin L → Fq)).map id = ProbDist.uniform := by
        apply probDist_ext; intro v; simp only [ProbDist.map, id_eq]
        rw [Finset.sum_eq_single v]
        · simp
        · intro v' _ hne; exact if_neg hne
        · intro h; exact absurd (Finset.mem_univ _) h
      unfold H2 at hunif; rw [hmap_id] at hunif
      rw [hunif, Fintype.card_fun, Fintype.card_fin]
      unfold log2; rw [Nat.cast_pow, Real.log_pow]; ring
    have hpair := H2_pair_le_add P (fun wz => S.enc k (wz.1 k) (wz.2 k)) (fun wz => wz.2 k)
    unfold ValidVLSAScheme.commEntropyRate Hq
    rw [div_div, mul_comm (log2 (Fintype.card Fq : ℝ)) (L : ℝ), one_le_div hden_pos]
    linarith
  · -- Total key rate converse: `H2(Z) ≥ H2(W | X) ≥ H2(G*W | X, F*W) = H2(G*W | F*W) = N * L * log2 q`!
    -- Step 1: `H2(W, Z, X) = H2(Z, X)` (since `(X, Z)` determines `W` on support by `validScheme_enc_injective`!)
    have hdetW : H2 P (fun wz => (wz.1, (wz.2, Xfn wz))) = H2 P (fun wz => (wz.2, Xfn wz)) := by
      let recFn : (∀ j, S.KeyAlph j) × (∀ j, S.MsgAlph j) → Matrix (Fin K) (Fin L) Fq := fun zx =>
        if h : ∃ a, 0 < P.pmf a ∧ (a.2, Xfn a) = zx then h.choose.1 else 0
      have hrec : ∀ a, P.pmf a ≠ 0 → a.1 = recFn (a.2, Xfn a) := by
        intro a ha
        have hp : 0 < P.pmf a := lt_of_le_of_ne (P.nonneg a) (Ne.symm ha)
        have hex : ∃ a', 0 < P.pmf a' ∧ (a'.2, Xfn a') = (a.2, Xfn a) := ⟨a, hp, rfl⟩
        simp only [recFn, dif_pos hex]
        have hz : 0 < S.keyDist.pmf a.2 := by
          simp only [P, ValidVLSAScheme.jointDist, ProbDist.prod, ProbDist.uniform] at hp
          exact lt_of_le_of_ne (S.keyDist.nonneg a.2) fun h => by rw [← h, mul_zero] at hp; linarith
        funext k
        have hzk : hex.choose.2 k = a.2 k := congrFun (Prod.mk.inj hex.choose_spec.2).1 k
        have hxk : S.enc k (hex.choose.1 k) (a.2 k) = S.enc k (a.1 k) (a.2 k) := by
          have h1 : S.enc k (hex.choose.1 k) (hex.choose.2 k) = S.enc k (a.1 k) (a.2 k) :=
            congrFun (Prod.mk.inj hex.choose_spec.2).2 k
          rwa [hzk] at h1
        exact (validScheme_enc_injective inst S k a.2 hz hxk).symm
      have hmap : P.map (fun wz => (wz.1, (wz.2, Xfn wz))) =
          P.map (fun wz => (recFn (wz.2, Xfn wz), (wz.2, Xfn wz))) := by
        apply probDist_ext; intro y
        simp only [ProbDist.map]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : P.pmf a = 0
        · simp [ha]
        · have h := hrec a ha
          by_cases hy : (a.1, a.2, Xfn a) = y
          · rw [if_pos hy, if_pos (h ▸ hy)]
          · rw [if_neg hy, if_neg (fun h' => hy (h.symm ▸ h'))]
      unfold H2; rw [hmap]
      let e := Equiv.prodComm ((∀ j, S.KeyAlph j) × (∀ j, S.MsgAlph j)) (Matrix (Fin K) (Fin L) Fq)
      have h1 := H2_congr_equiv P (fun wz => ((wz.2, Xfn wz), recFn (wz.2, Xfn wz))) e
      have h2 := H2_pair_det P (fun wz => (wz.2, Xfn wz)) recFn
      unfold H2 at h1 h2
      have hcomp : e ∘ (fun wz => ((wz.2, Xfn wz), recFn (wz.2, Xfn wz))) =
          fun wz => (recFn (wz.2, Xfn wz), (wz.2, Xfn wz)) := rfl
      rw [hcomp] at h1; rw [h1, h2]
    -- Step 2: `H2(Z) ≥ H2(W | X)`
    have hZ_ge_W : H2Cond P Prod.fst Xfn ≤ H2 S.keyDist id := by
      have hle1 : H2 P (fun wz => (wz.1, Xfn wz)) ≤ H2 P (fun wz => (wz.1, (wz.2, Xfn wz))) := by
        have hcomp : (fun wz : Matrix (Fin K) (Fin L) Fq × (∀ j, S.KeyAlph j) => (wz.1, Xfn wz)) =
            (fun t : Matrix (Fin K) (Fin L) Fq × ((∀ j, S.KeyAlph j) × (∀ j, S.MsgAlph j)) => (t.1, t.2.2)) ∘
            (fun wz => (wz.1, (wz.2, Xfn wz))) := rfl
        rw [hcomp]; exact H2_map_le P _ _
      have hle2 : H2 P (fun wz => (wz.2, Xfn wz)) ≤ H2 P Prod.snd + H2 P Xfn := H2_pair_le_add P _ _
      have hmarg : H2 P Prod.snd = H2 S.keyDist id := by
        unfold H2; congr 1; apply probDist_ext; intro z
        simp only [P, ValidVLSAScheme.jointDist, ProbDist.map, ProbDist.prod, ProbDist.uniform,
          Fintype.sum_prod_type, id_eq]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
        have hne : (Fintype.card (Matrix (Fin K) (Fin L) Fq) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        refine Finset.sum_congr rfl fun z' _ => ?_
        by_cases h : z' = z
        · simp only [h, ↓reduceIte]; field_simp [hne]
        · simp only [h, ↓reduceIte, mul_zero]
      unfold H2Cond; linarith
    -- Step 3: `H2Cond P Prod.fst Xfn ≥ H2Cond P (G*W) (X, F*W) = H2Cond P (G*W) (F*W) = N * L * log2 q`!
    have hW_ge_GW : H2Cond P (fun wz => inst.G * wz.1) (fun wz => (Xfn wz, inst.F * wz.1)) ≤
        H2Cond P Prod.fst Xfn := by
      -- Since `H2(F*W | X) = 0`, `H2(X, F*W) = H2(X)`, and `H2(G*W, (X, F*W)) ≤ H2(W, X)`!
      have hFX : H2 P (fun wz => (Xfn wz, inst.F * wz.1)) = H2 P Xfn := by
        have hdec : H2 P (fun wz => (inst.F * wz.1, Xfn wz)) = H2 P Xfn := by
          have h0 : H2Cond P (fun wz => inst.F * wz.1) Xfn = 0 := S.decodable
          unfold H2Cond at h0; linarith
        let e := Equiv.prodComm (Matrix (Fin M) (Fin L) Fq) (∀ j, S.MsgAlph j)
        have h1 := H2_congr_equiv P (fun wz => (inst.F * wz.1, Xfn wz)) e
        have hcomp : e ∘ (fun wz => (inst.F * wz.1, Xfn wz)) = fun wz => (Xfn wz, inst.F * wz.1) := rfl
        rw [hcomp] at h1; linarith
      have hle : H2 P (fun wz => (inst.G * wz.1, (Xfn wz, inst.F * wz.1))) ≤ H2 P (fun wz => (wz.1, Xfn wz)) := by
        have hcomp : (fun wz : Matrix (Fin K) (Fin L) Fq × (∀ j, S.KeyAlph j) => (inst.G * wz.1, (Xfn wz, inst.F * wz.1))) =
            (fun wx : Matrix (Fin K) (Fin L) Fq × (∀ j, S.MsgAlph j) => (inst.G * wx.1, (wx.2, inst.F * wx.1))) ∘
            (fun wz => (wz.1, Xfn wz)) := rfl
        rw [hcomp]; exact H2_map_le P _ _
      unfold H2Cond; linarith
    have hsec_eq : H2Cond P (fun wz => inst.G * wz.1) (fun wz => (Xfn wz, inst.F * wz.1)) =
        H2Cond P (fun wz => inst.G * wz.1) (fun wz => inst.F * wz.1) := by
      have h0 : I2Cond P (fun wz => inst.G * wz.1) Xfn (fun wz => inst.F * wz.1) = 0 := S.secure
      have hdef : I2Cond P (fun wz => inst.G * wz.1) Xfn (fun wz => inst.F * wz.1) =
          H2Cond P (fun wz => inst.G * wz.1) (fun wz => inst.F * wz.1) -
          H2Cond P (fun wz => inst.G * wz.1) (fun wz => (Xfn wz, inst.F * wz.1)) := by
        unfold I2Cond H2Cond; ring
      linarith
    have hGW_FW : H2Cond P (fun wz => inst.G * wz.1) (fun wz => inst.F * wz.1) =
        (N : ℝ) * (L : ℝ) * log2 (Fintype.card Fq : ℝ) := by
      have hFG : P.map (fun wz => (inst.G * wz.1, inst.F * wz.1)) =
          (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).prod
          (ProbDist.uniform (α := Matrix (Fin M) (Fin L) Fq)) := by
        have h1 : P.map (fun wz => (inst.G * wz.1, inst.F * wz.1)) =
            ((ProbDist.uniform (α := Matrix (Fin K) (Fin L) Fq)).map (fun w => (inst.F * w, inst.G * w))).map
              (Equiv.prodComm _ _) := by
          rw [map_comp_eq]; apply probDist_ext; intro ⟨u, y⟩
          simp only [P, ValidVLSAScheme.jointDist, ProbDist.map, ProbDist.prod, Fintype.sum_prod_type,
            Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
          refine Finset.sum_congr rfl fun w _ => ?_
          by_cases h : (inst.G * w, inst.F * w) = (u, y)
          · simp only [h, ↓reduceIte, ← Finset.mul_sum, S.keyDist.sum_one, mul_one]
          · simp only [h, ↓reduceIte, Finset.sum_const_zero]
        rw [h1, uniform_FG_mul inst L]
        apply probDist_ext; intro ⟨u, y⟩
        simp only [ProbDist.map, ProbDist.prod, ProbDist.uniform]
        rw [Finset.sum_eq_single (y, u)]
        · simp [mul_comm]
        · intro p _ hne
          have : Equiv.prodComm _ _ p ≠ (u, y) := fun h => hne (Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
          exact if_neg this
        · intro h; exact absurd (Finset.mem_univ _) h
      have hF : P.map (fun wz => inst.F * wz.1) = ProbDist.uniform := by
        have h1 : P.map (fun wz => inst.F * wz.1) =
            (P.map (fun wz => (inst.G * wz.1, inst.F * wz.1))).map Prod.snd := by
          rw [map_comp_eq]; rfl
        rw [h1, hFG]; apply probDist_ext; intro y
        simp only [ProbDist.map, ProbDist.prod, ProbDist.uniform, Fintype.sum_prod_type]
        have hinner : ∀ u : Matrix (Fin N) (Fin L) Fq,
            ∑ y' : Matrix (Fin M) (Fin L) Fq,
              (if y' = y then (1 : ℝ) / Fintype.card (Matrix (Fin N) (Fin L) Fq) *
                (1 / Fintype.card (Matrix (Fin M) (Fin L) Fq)) else 0) =
            (1 : ℝ) / Fintype.card (Matrix (Fin N) (Fin L) Fq) *
              (1 / Fintype.card (Matrix (Fin M) (Fin L) Fq)) := by
          intro u; rw [Finset.sum_eq_single y]
          · simp
          · intro y' _ hne; exact if_neg hne
          · intro h; exact absurd (Finset.mem_univ _) h
        trans ∑ _u : Matrix (Fin N) (Fin L) Fq,
            (1 : ℝ) / Fintype.card (Matrix (Fin N) (Fin L) Fq) *
            (1 / Fintype.card (Matrix (Fin M) (Fin L) Fq))
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [← hinner u]
          exact Finset.sum_congr rfl fun y' _ => by by_cases h : y' = y <;> simp [h]
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hne : (Fintype.card (Matrix (Fin N) (Fin L) Fq) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        field_simp [hne]
      unfold H2Cond H2
      rw [hFG, hF, shannonEntropy_prod, add_sub_cancel_right]
      have hunif := H2_uniform (α := Matrix (Fin N) (Fin L) Fq)
      have hmap_id : (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq)).map id = ProbDist.uniform := by
        apply probDist_ext; intro u; simp only [ProbDist.map, id_eq]
        rw [Finset.sum_eq_single u]
        · simp
        · intro u' _ hne; exact if_neg hne
        · intro h; exact absurd (Finset.mem_univ _) h
      unfold H2 at hunif; rw [hmap_id] at hunif
      rw [hunif]
      have hcard : Fintype.card (Matrix (Fin N) (Fin L) Fq) = (Fintype.card Fq) ^ (N * L) := by
        change Fintype.card (Fin N → Fin L → Fq) = _
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
      rw [hcard]; unfold log2; rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul]; ring
    unfold ValidVLSAScheme.totalKeyEntropyRate Hq
    rw [div_div, mul_comm (log2 (Fintype.card Fq : ℝ)) (L : ℝ), le_div_iff₀ hden_pos]
    linarith

/-- **Proposition 1(a) (Joint Capacity Region Decoupling):**
`R_joint^*(F, G) = [1, ∞)^K × R_ind^*(F, G) × [N, ∞)`. -/
theorem prop_foundations_a_joint (inst : VLSAInstance Fq M N K) :
    inst.R_joint = {t | (∀ k, 1 ≤ t.1 k) ∧ t.2.1 ∈ inst.R_ind ∧ (N : ℝ) ≤ t.2.2} := by
  apply Set.Subset.antisymm
  · rw [VLSAInstance.R_joint]
    have hclosed : IsClosed {t : (Fin K → ℝ) × (Fin K → ℝ) × ℝ |
        (∀ k, 1 ≤ t.1 k) ∧ t.2.1 ∈ inst.R_ind ∧ (N : ℝ) ≤ t.2.2} := by
      have h1 : IsClosed {t : (Fin K → ℝ) × (Fin K → ℝ) × ℝ | ∀ k, 1 ≤ t.1 k} := by
        have heq : {t : (Fin K → ℝ) × (Fin K → ℝ) × ℝ | ∀ k, 1 ≤ t.1 k} =
            ⋂ k : Fin K, {t | 1 ≤ t.1 k} := by ext t; simp
        rw [heq]; exact isClosed_iInter fun k => isClosed_le continuous_const ((continuous_apply k).comp continuous_fst)
      have h2 : IsClosed {t : (Fin K → ℝ) × (Fin K → ℝ) × ℝ | t.2.1 ∈ inst.R_ind} :=
        isClosed_closure.preimage (continuous_fst.comp continuous_snd)
      have h3 : IsClosed {t : (Fin K → ℝ) × (Fin K → ℝ) × ℝ | (N : ℝ) ≤ t.2.2} :=
        isClosed_le continuous_const (continuous_snd.comp continuous_snd)
      exact h1.inter (h2.inter h3)
    refine closure_minimal ?_ hclosed
    rintro ⟨RX, RZ, RS⟩ ⟨L, S, hX, hZ, hS⟩
    have ⟨hXc, hSc⟩ := validScheme_comm_and_total_converse inst S
    exact ⟨fun k => (hXc k).trans (hX k), subset_closure ⟨L, S, hZ⟩, hSc.trans hS⟩
  · rintro ⟨RX, RZ, RS⟩ ⟨hRX, hRZ, hRS⟩
    rw [prop_foundations_a_ind] at hRZ
    obtain ⟨R', hR', hR'_le⟩ := hRZ
    rw [VLSAInstance.R_joint, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨h, hh, hdist⟩ := Metric.mem_closure_iff.mp hR' ε hε
    obtain ⟨L, s, rfl⟩ := hh
    refine ⟨(RX, fun k => s.coordEntropyVec k + (RZ k - R' k), RS), ?_, ?_⟩
    · have ⟨hcomm, htot⟩ := sectionToScheme_comm_and_total inst s
      refine ⟨L, sectionToScheme inst s, fun k => by rw [hcomm k]; exact hRX k,
        fun k => by rw [sectionToScheme_keyEntropyRate]; linarith [hR'_le k],
        by rw [htot]; exact hRS⟩
    · rw [Prod.dist_eq, max_lt_iff]
      refine ⟨by simpa [dist_self] using hε, ?_⟩
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, by simpa [dist_self] using hε⟩
      rw [dist_pi_lt_iff hε] at hdist ⊢
      intro k
      have hk := hdist k
      rw [Real.dist_eq] at hk ⊢
      have : RZ k - (s.coordEntropyVec k + (RZ k - R' k)) = R' k - s.coordEntropyVec k := by ring
      rwa [this]

/-- Fixed-length achievable tuples are entropy-achievable (`AchievableIndFix ⊆ AchievableInd`
and `AchievableJointFix ⊆ AchievableJoint`). -/
lemma achievableFix_sub_achievable (inst : VLSAInstance Fq M N K) :
    inst.AchievableIndFix ⊆ inst.AchievableInd ∧
    inst.AchievableJointFix ⊆ inst.AchievableJoint := by
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hlog_pos : 0 < log2 (Fintype.card Fq : ℝ) := log2_pos_of_two_le hq2
  have hbound : ∀ {Ω α : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
      (P : ProbDist Ω) (f : Ω → α) (L L0 : ℕ) (hL : 0 < L),
      (Finset.univ.filter fun a => (P.map f).pmf a ≠ 0).card ≤ (Fintype.card Fq) ^ L0 →
      Hq (Fintype.card Fq) P f / (L : ℝ) ≤ (L0 : ℝ) / (L : ℝ) := by
    intro Ω α _ _ _ P f L L0 hL hcard
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    have h1 := H2_le_log2_support P f
    have hS_pos : 0 < (Finset.univ.filter fun a => (P.map f).pmf a ≠ 0).card := by
      by_contra h0
      have hemp : (Finset.univ.filter fun a => (P.map f).pmf a ≠ 0) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
      have hsum0 : ∑ a : α, (P.map f).pmf a = 0 := by
        apply Finset.sum_eq_zero; intro a _
        by_contra hne
        have : a ∈ Finset.univ.filter fun a => (P.map f).pmf a ≠ 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
      linarith [(P.map f).sum_one]
    have h2 : log2 ((Finset.univ.filter fun a => (P.map f).pmf a ≠ 0).card : ℝ) ≤
        (L0 : ℝ) * log2 (Fintype.card Fq : ℝ) := by
      have hcast : ((Finset.univ.filter fun a => (P.map f).pmf a ≠ 0).card : ℝ) ≤
          ((Fintype.card Fq ^ L0 : ℕ) : ℝ) := Nat.cast_le.mpr hcard
      have hle := Real.log_le_log (Nat.cast_pos.mpr hS_pos) hcast
      unfold log2
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      rw [Nat.cast_pow, Real.log_pow] at hle
      have := div_le_div_of_nonneg_right hle (le_of_lt hlog2_pos)
      linarith [show (L0 : ℝ) * (Real.log (Fintype.card Fq : ℝ) / Real.log 2) =
        ((L0 : ℝ) * Real.log (Fintype.card Fq : ℝ)) / Real.log 2 by ring]
    unfold Hq
    apply div_le_div_of_nonneg_right _ (le_of_lt hL_pos)
    rw [div_le_iff₀ hlog_pos]; linarith
  constructor
  · rintro R ⟨L, S, L_Z, hcard, hrate⟩
    classical
    refine ⟨L, S, fun k => (hbound S.keyDist (fun z => z k) L (L_Z k) S.hL ?_).trans (hrate k)⟩
    have h1 := hcard k; unfold ValidVLSAScheme.keySupportCard at h1; convert h1 using 1
  · rintro ⟨RX, RZ, RS⟩ ⟨L, S, L_X, L_Z, L_Sigma, hX, hZ, hS, hRX, hRZ, hRS⟩
    classical
    refine ⟨L, S,
      fun k => (hbound S.jointDist (fun wz => S.enc k (wz.1 k) (wz.2 k)) L (L_X k) S.hL ?_).trans (hRX k),
      fun k => (hbound S.keyDist (fun z => z k) L (L_Z k) S.hL ?_).trans (hRZ k),
      (hbound S.keyDist id L L_Sigma S.hL ?_).trans hRS⟩
    · have h1 := hX k; unfold ValidVLSAScheme.msgSupportCard at h1; convert h1 using 1
    · have h1 := hZ k; unfold ValidVLSAScheme.keySupportCard at h1; convert h1 using 1
    · have hmap_id : S.keyDist.map id = S.keyDist := by
        apply probDist_ext; intro z; simp only [ProbDist.map, id_eq]
        rw [Finset.sum_eq_single z]
        · simp
        · intro z' _ hne; exact if_neg hne
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hmap_id]
      unfold ValidVLSAScheme.totalKeySupportCard at hS; convert hS using 1

/-- **Asymptotic Fixed-Length Transfer (Proposition 1(a)):**
For any deterministic section `s : DetSection inst L0` and any `ε > 0`, there exists a blocklength
`L = n * L0` and a deterministic section `sTilde : DetSection inst L` such that `sectionToScheme inst sTilde`
has `msgSupportCard k ≤ q^L`, `totalKeySupportCard ≤ q^(N*L)`, and `keySupportCard k ≤ q^(L_Z k)`
with `L_Z k / L ≤ s.coordEntropyVec k + ε`! -/
theorem detSection_asymptotic_fixed_length (inst : VLSAInstance Fq M N K) {L0 : ℕ}
    (s : DetSection inst L0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (hn : 0 < n) (sTilde : DetSection inst (n * L0)) (L_Z : Fin K → ℕ),
      (∀ k, (sectionToScheme inst sTilde).keySupportCard k ≤ (Fintype.card Fq) ^ (L_Z k)) ∧
      (∀ k, (L_Z k : ℝ) / ((n * L0 : ℕ) : ℝ) ≤ s.coordEntropyVec k + ε) := by
  classical
  have hq2 : 2 ≤ Fintype.card Fq := Fintype.one_lt_card
  have hlog_pos : 0 < log2 (Fintype.card Fq : ℝ) := log2_pos_of_two_le hq2
  have hL0_pos : (0 : ℝ) < L0 := Nat.cast_pos.mpr s.hL
  -- Apply `aep_typical_prob_tendsto_one` to each coordinate `P_k = Unif.map (fun u => s.toFun u k)`
  -- with `ε_bits = (ε / 2) * L0 * log2 q` and `δ = 1 / (2 * (K + 1))`!
  let ε_bits : ℝ := (ε / 2) * (L0 : ℝ) * log2 (Fintype.card Fq : ℝ)
  have hε_bits : 0 < ε_bits := by positivity
  let δ : ℝ := 1 / (2 * ((K : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  let Pk : Fin K → ProbDist (Fin L0 → Fq) := fun k =>
    (ProbDist.uniform (α := Matrix (Fin N) (Fin L0) Fq)).map (fun u => s.toFun u k)
  choose N_k hN_k using fun k : Fin K => aep_typical_prob_tendsto_one (Pk k) hε_bits hδ
  -- Choose `n` large enough that:
  -- 1. `n ≥ max_k N_k` and `n ≥ 1`,
  -- 2. `(log_q (⌈N * n * L0 * log2 q⌉ + 1) + 1) / (n * L0) ≤ ε / 2`!
  -- Since `log2(m) ≤ m`, even simpler: `log2 x ≤ √x` or `2^y ≥ y` — actually `Real.log x ≤ x` is too weak for `log(n)/n`,
  -- so use `Real.log x ≤ x / c + log c` (`Real.log (x / c) ≤ x / c - 1`) with `c = ...`!
  let A : ℝ := (N : ℝ) * (L0 : ℝ) * log2 (Fintype.card Fq : ℝ) + 2
  have hA_pos : 0 < A := by positivity
  -- Pick `n0 ≥ 1` so that `∀ n ≥ n0`, `log2 (A * n + 2) + log2 q ≤ (ε / 2) * (n * L0) * log2 q`!
  -- Using `Real.log (u / c) ≤ u / c` with `c = (A + 2) / (ε_bits * Real.log 2 / 4)` gives `log(A*n+2) ≤ (ε_bits * log 2 / 4) * n + C0`!
  let B : ℝ := ε_bits * Real.log 2 / 4
  have hB_pos : 0 < B := div_pos (mul_pos hε_bits (Real.log_pos (by norm_num))) (by norm_num)
  let C0 : ℝ := Real.log ((A + 2) / B) + Real.log (Fintype.card Fq : ℝ) + 1
  obtain ⟨n1, hn1⟩ := exists_nat_gt (max (C0 / B) 1)
  let n : ℕ := max (max n1 1) (Finset.univ.sup N_k)
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right n1 1) (le_max_left _ _))
  have hn_ge_Nk : ∀ k : Fin K, N_k k ≤ n := fun k =>
    le_trans (Finset.le_sup (Finset.mem_univ k)) (le_max_right _ _)
  have hn_ge_n1 : n1 ≤ n := le_trans (le_max_left n1 1) (le_max_left _ _)
  -- Define the `n`-fold i.i.d. section `sn` on `V := Fin n → Matrix (Fin N) (Fin L0) Fq`
  -- (canonically equivalent to `Matrix (Fin N) (Fin (n * L0)) Fq` via `finProdFinEquiv`!).
  let V := Fin n → Matrix (Fin N) (Fin L0) Fq
  let eV : Matrix (Fin N) (Fin (n * L0)) Fq ≃ V :=
    { toFun := fun u b => Matrix.of fun i j => u i (finProdFinEquiv (b, j))
      invFun := fun v => Matrix.of fun i p => v (finProdFinEquiv.symm p).1 i (finProdFinEquiv.symm p).2
      left_inv := fun u => by ext i p; simp only [Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv := fun v => by ext b i j; simp only [Matrix.of_apply, Equiv.symm_apply_apply] }
  let sn : V → (Fin n → Matrix (Fin K) (Fin L0) Fq) := fun v b => s.toFun (v b)
  let Tk : Fin K → Finset (Fin n → (Fin L0 → Fq)) := fun k => weakTypicalSet (Pk k) n ε_bits
  -- Good set `G_n = {v ∈ V | ∀ k, (fun b => sn v b k) ∈ Tk k}`!
  let Gn : Finset V := Finset.univ.filter fun v => ∀ k : Fin K, (fun b => sn v b k) ∈ Tk k
  -- Show `2 * Gn.card ≥ Fintype.card V` via union bound over `k : Fin K`!
  have hGn_half : Fintype.card V ≤ 2 * Gn.card := by
    -- Under uniform `v ∈ V`, `(fun b => sn v b k)` has distribution `iidDist (Pk k) n`!
    have hgood_k : ∀ k : Fin K,
        (1 - δ) * (Fintype.card V : ℝ) ≤
          ((Finset.univ.filter fun v : V => (fun b => sn v b k) ∈ Tk k).card : ℝ) := by
      intro k
      have haep := hN_k k n (hn_ge_Nk k)
      have hpush : (ProbDist.uniform (α := V)).map (fun v b => sn v b k) = iidDist (Pk k) n := by
        apply probDist_ext; intro y
        simp only [ProbDist.map, ProbDist.uniform, iidDist, Pk]
        -- `∑ v : V, (if (fun b => s (v b) k) = y then 1/|V| else 0) = ∏ b, (1/|U0|) * #{u | s u k = y b}`!
        have hcardV : Fintype.card V = (Fintype.card (Matrix (Fin N) (Fin L0) Fq)) ^ n := by
          rw [Fintype.card_fun, Fintype.card_fin]
        rw [hcardV, Nat.cast_pow, ← one_div_pow]
        have hprod_eq : ∏ b : Fin n, (∑ u : Matrix (Fin N) (Fin L0) Fq,
            if s.toFun u k = y b then (1 : ℝ) / Fintype.card (Matrix (Fin N) (Fin L0) Fq) else 0) =
            ∑ v : V, ∏ b : Fin n,
              (if s.toFun (v b) k = y b then (1 : ℝ) / Fintype.card (Matrix (Fin N) (Fin L0) Fq) else 0) :=
          Fintype.prod_sum _
        trans ∑ v : V, ∏ b : Fin n,
            (if s.toFun (v b) k = y b then (1 : ℝ) / Fintype.card (Matrix (Fin N) (Fin L0) Fq) else 0)
        · refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : (fun b => sn v b k) = y
          · rw [if_pos hv]
            have hall : ∀ b : Fin n, s.toFun (v b) k = y b := fun b => congrFun hv b
            trans ∏ _b : Fin n, ((1 : ℝ) / Fintype.card (Matrix (Fin N) (Fin L0) Fq))
            · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            · exact Finset.prod_congr rfl fun b _ => (if_pos (hall b)).symm
          · rw [if_neg hv]
            obtain ⟨b0, hb0⟩ : ∃ b0 : Fin n, s.toFun (v b0) k ≠ y b0 := by
              by_contra hall; push Not at hall; exact hv (funext hall)
            exact (Finset.prod_eq_zero (Finset.mem_univ b0) (if_neg hb0)).symm
        · rw [← hprod_eq]
          exact Finset.prod_congr rfl fun b _ => Finset.sum_congr rfl fun u _ => by
            by_cases h : s.toFun u k = y b <;> simp [h]
      have hprob_eq : ∑ y ∈ Tk k, (iidDist (Pk k) n).pmf y =
          ((Finset.univ.filter fun v : V => (fun b => sn v b k) ∈ Tk k).card : ℝ) / (Fintype.card V : ℝ) := by
        rw [← hpush]
        simp only [ProbDist.map, ProbDist.uniform]
        rw [Finset.sum_comm]
        have hinner : ∀ v : V, (∑ y ∈ Tk k, if (fun b => sn v b k) = y then (1 : ℝ) / Fintype.card V else 0) =
            if (fun b => sn v b k) ∈ Tk k then (1 : ℝ) / Fintype.card V else 0 := by
          intro v
          by_cases hmem : (fun b => sn v b k) ∈ Tk k
          · rw [if_pos hmem, Finset.sum_eq_single (fun b => sn v b k)]
            · simp
            · intro y _ hne; exact if_neg (Ne.symm hne)
            · intro h; exact absurd hmem h
          · rw [if_neg hmem]
            apply Finset.sum_eq_zero; intro y hy
            exact if_neg fun (h : (fun b => sn v b k) = y) => hmem (h.symm ▸ hy)
        trans ∑ v : V, (if (fun b => sn v b k) ∈ Tk k then (1 : ℝ) / Fintype.card V else 0)
        · exact Finset.sum_congr rfl fun v _ => by
            rw [← hinner v]; exact Finset.sum_congr rfl fun y _ => by by_cases h : (fun b => sn v b k) = y <;> simp [h]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hprob_eq, le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at haep
      exact haep
    -- Complement bound: `|Gnᶜ| ≤ ∑ k, |{v | sn v · k ∉ Tk k}| ≤ K * δ * |V| ≤ |V| / 2`!
    have hcomp_le : (Gnᶜ.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
      have hsub : Gnᶜ ⊆ Finset.univ.biUnion fun k : Fin K => Finset.univ.filter fun v : V => (fun b => sn v b k) ∉ Tk k := by
        intro v hv
        simp only [Gn, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hv
        obtain ⟨k, hk⟩ := hv
        exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
      have h1 : Gnᶜ.card ≤ ∑ k : Fin K, (Finset.univ.filter fun v : V => (fun b => sn v b k) ∉ Tk k).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      have h1R : (Gnᶜ.card : ℝ) ≤ ∑ k : Fin K, ((Finset.univ.filter fun v : V => (fun b => sn v b k) ∉ Tk k).card : ℝ) := by
        exact_mod_cast h1
      have hbad : ∀ k : Fin K,
          ((Finset.univ.filter fun v : V => (fun b => sn v b k) ∉ Tk k).card : ℝ) ≤ δ * (Fintype.card V : ℝ) := by
        intro k
        have htot : (Finset.univ.filter fun v : V => (fun b => sn v b k) ∈ Tk k).card +
            (Finset.univ.filter fun v : V => (fun b => sn v b k) ∉ Tk k).card = Fintype.card V := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
            (p := fun v => (fun b => sn v b k) ∈ Tk k)
          simpa using this
        have htotR : ((Finset.univ.filter fun v : V => (fun b => sn v b k) ∈ Tk k).card : ℝ) +
            ((Finset.univ.filter fun v : V => (fun b => sn v b k) ∉ Tk k).card : ℝ) = Fintype.card V := by
          exact_mod_cast htot
        linarith [hgood_k k]
      have hsum_le : (Gnᶜ.card : ℝ) ≤ (K : ℝ) * (δ * (Fintype.card V : ℝ)) := by
        calc (Gnᶜ.card : ℝ)
            ≤ ∑ k : Fin K, ((Finset.univ.filter fun v : V => (fun b => sn v b k) ∉ Tk k).card : ℝ) := h1R
          _ ≤ ∑ _k : Fin K, (δ * (Fintype.card V : ℝ)) := Finset.sum_le_sum fun k _ => hbad k
          _ = (K : ℝ) * (δ * (Fintype.card V : ℝ)) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hKδ : (K : ℝ) * δ ≤ 1 / 2 := by
        unfold δ
        have hpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        linarith
      nlinarith [show (0 : ℝ) ≤ Fintype.card V from Nat.cast_nonneg _]
    have hcard_tot : Gn.card + Gnᶜ.card = Fintype.card V := by
      rw [Finset.card_compl]; exact Nat.add_sub_of_le (Finset.card_le_univ Gn)
    have hcard_totR : (Gn.card : ℝ) + (Gnᶜ.card : ℝ) = Fintype.card V := by exact_mod_cast hcard_tot
    have h2R : (Fintype.card V : ℝ) ≤ 2 * (Gn.card : ℝ) := by linarith
    exact_mod_cast h2R
  -- Probabilistic shift covering: `m := ⌈N * n * L0 * log2 q⌉ + 1` shifts cover `V`!
  let m : ℕ := Nat.ceil ((N : ℝ) * (n : ℝ) * (L0 : ℝ) * log2 (Fintype.card Fq : ℝ)) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_gt : (Fintype.card V : ℝ) < (2 : ℝ) ^ m := by
    have hcardV : Fintype.card V = (Fintype.card Fq) ^ (N * n * L0) := by
      have h1 : Fintype.card V = Fintype.card (Matrix (Fin N) (Fin (n * L0)) Fq) :=
        (Fintype.card_congr eV).symm
      rw [h1]
      change Fintype.card (Fin N → Fin (n * L0) → Fq) = _
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul]
      congr 1; ring
    have hlogV : log2 (Fintype.card V : ℝ) < (m : ℝ) := by
      rw [hcardV]; unfold log2; rw [Nat.cast_pow, Real.log_pow]
      have h1 : (N * n * L0 : ℕ) * Real.log (Fintype.card Fq : ℝ) / Real.log 2 =
          (N : ℝ) * (n : ℝ) * (L0 : ℝ) * (Real.log (Fintype.card Fq : ℝ) / Real.log 2) := by
        push_cast; ring
      rw [h1]
      have hceil := Nat.le_ceil ((N : ℝ) * (n : ℝ) * (L0 : ℝ) * (Real.log (Fintype.card Fq : ℝ) / Real.log 2))
      have : (m : ℝ) = (Nat.ceil ((N : ℝ) * (n : ℝ) * (L0 : ℝ) * log2 (Fintype.card Fq : ℝ)) : ℝ) + 1 := by
        unfold m; push_cast; ring
      unfold log2 at this; linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlt := (div_lt_iff₀ hlog2_pos).mp hlogV
    have hexp := Real.exp_lt_exp.mpr hlt
    rw [Real.exp_log (Nat.cast_pos.mpr Fintype.card_pos)] at hexp
    have h2m : Real.exp ((m : ℝ) * Real.log 2) = (2 : ℝ) ^ m := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rwa [h2m] at hexp
  -- Average number of uncovered `v ∈ V` over all shift tuples `a : Fin m → V` is `< 1`,
  -- so there exists `a : Fin m → V` covering ALL of `V`!
  have hcover : ∃ a : Fin m → V, ∀ v : V, ∃ j : Fin m, v - a j ∈ Gn := by
    by_contra hnone; push Not at hnone
    -- Every `a : Fin m → V` misses at least 1 element `v ∈ V`, so `∑ a, #{v | ∀ j, v - a j ∉ Gn} ≥ |V|^m`!
    have hLB : (Fintype.card V) ^ m ≤
        ∑ a : Fin m → V, (Finset.univ.filter fun v : V => ∀ j : Fin m, v - a j ∉ Gn).card := by
      have h1 : ∀ a : Fin m → V, 1 ≤ (Finset.univ.filter fun v : V => ∀ j : Fin m, v - a j ∉ Gn).card := by
        intro a; obtain ⟨v, hv⟩ := hnone a
        exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
      calc (Fintype.card V) ^ m
          = Fintype.card (Fin m → V) := by
              simp only [V, Fintype.card_fun, Fintype.card_fin]
        _ = ∑ _a : Fin m → V, (1 : ℕ) := by simp
        _ ≤ ∑ a : Fin m → V, (Finset.univ.filter fun v : V => ∀ j : Fin m, v - a j ∉ Gn).card :=
            Finset.sum_le_sum fun a _ => h1 a
    -- On the other hand, swapping the double sum gives `|V| * |Gnᶜ|^m`!
    have hUB : ∑ a : Fin m → V, (Finset.univ.filter fun v : V => ∀ j : Fin m, v - a j ∉ Gn).card =
        Fintype.card V * (Gnᶜ.card) ^ m := by
      have h1 : ∀ a : Fin m → V,
          (Finset.univ.filter fun v : V => ∀ j : Fin m, v - a j ∉ Gn).card =
          ∑ v : V, if ∀ j : Fin m, v - a j ∉ Gn then 1 else 0 := by
        intro a; rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      simp_rw [h1]
      rw [Finset.sum_comm]
      have hinner : ∀ v : V,
          (∑ a : Fin m → V, if ∀ j : Fin m, v - a j ∉ Gn then 1 else 0) = (Gnᶜ.card) ^ m := by
        intro v
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        let eA : {a : Fin m → V // ∀ j : Fin m, v - a j ∉ Gn} ≃ (Fin m → {u : V // u ∈ Gnᶜ}) :=
          { toFun := fun a j => ⟨v - a.1 j, Finset.mem_compl.mpr (a.2 j)⟩
            invFun := fun b => ⟨fun j => v - (b j).1, fun j => by
              have : v - (v - (b j).1) = (b j).1 := sub_sub_cancel v (b j).1
              rw [this]; exact Finset.mem_compl.mp (b j).2⟩
            left_inv := fun a => by apply Subtype.ext; funext j; exact sub_sub_cancel v (a.1 j)
            right_inv := fun b => by funext j; exact Subtype.ext (sub_sub_cancel v (b j).1) }
        have h2 : (Finset.univ.filter fun a : Fin m → V => ∀ j : Fin m, v - a j ∉ Gn).card =
            Fintype.card {a : Fin m → V // ∀ j : Fin m, v - a j ∉ Gn} := by
          rw [← Fintype.card_coe]
          exact Fintype.card_congr
            { toFun := fun a => ⟨a.1, (Finset.mem_filter.mp a.2).2⟩
              invFun := fun a => ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [h2, Fintype.card_congr eA, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [hUB] at hLB
    -- `|V|^m ≤ |V| * |Gnᶜ|^m` and `2 * |Gnᶜ| ≤ |V|` gives `2^m ≤ |V|`, contradicting `|V| < 2^m`!
    have hGnc_le : 2 * Gnᶜ.card ≤ Fintype.card V := by
      have htot : Gn.card + Gnᶜ.card = Fintype.card V := by
        rw [Finset.card_compl]; exact Nat.add_sub_of_le (Finset.card_le_univ Gn)
      omega
    have hpow : (2 : ℝ) ^ m * (Gnᶜ.card : ℝ) ^ m ≤ (Fintype.card V : ℝ) ^ m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hGnc_le) m
    have hLBR : (Fintype.card V : ℝ) ^ m ≤ (Fintype.card V : ℝ) * (Gnᶜ.card : ℝ) ^ m := by
      exact_mod_cast hLB
    have hGnc_pos : 0 < (Gnᶜ.card : ℝ) ^ m := by
      by_contra h0; push Not at h0
      have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) m
      nlinarith
    nlinarith
  obtain ⟨a, ha⟩ := hcover
  -- Build the shifted deterministic section `sTilde : DetSection inst (n * L0)`!
  let zShift : Fin m → (Fin n → Matrix (Fin K) (Fin L0) Fq) := fun j b =>
    sn (a j) b - sn 0 b
  let jIdx : V → Fin m := fun v => (ha v).choose
  let sTilde_V : V → (Fin n → Matrix (Fin K) (Fin L0) Fq) := fun v b =>
    sn (v - a (jIdx v)) b + zShift (jIdx v) b
  let sTilde : DetSection inst (n * L0) :=
    { hL := Nat.mul_pos hn_pos s.hL
      toFun := fun u => Matrix.of fun k p =>
        sTilde_V (eV u) (finProdFinEquiv.symm p).1 k (finProdFinEquiv.symm p).2
      ker_F := fun u => by
        ext i p
        simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, sTilde_V, zShift, sn]
        set b := (finProdFinEquiv.symm p).1
        set j0 := (finProdFinEquiv.symm p).2
        have h1 := congrFun (congrFun (s.ker_F ((eV u - a (jIdx (eV u))) b)) i) j0
        have h2 := congrFun (congrFun (s.ker_F (a (jIdx (eV u)) b)) i) j0
        have h3 := congrFun (congrFun (s.ker_F ((0 : V) b)) i) j0
        simp only [Matrix.mul_apply, Matrix.zero_apply] at h1 h2 h3
        trans (∑ k : Fin K, inst.F i k * s.toFun ((eV u - a (jIdx (eV u))) b) k j0) +
            ((∑ k : Fin K, inst.F i k * s.toFun (a (jIdx (eV u)) b) k j0) -
             (∑ k : Fin K, inst.F i k * s.toFun ((0 : V) b) k j0))
        · rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by
            simp only [Matrix.add_apply, Matrix.sub_apply]; ring
        · rw [h1, h2, h3]; ring
      sec_G := fun u => by
        ext i p
        simp only [Matrix.mul_apply, Matrix.of_apply, sTilde_V, zShift, sn]
        set b := (finProdFinEquiv.symm p).1
        set j0 := (finProdFinEquiv.symm p).2
        have h1 := congrFun (congrFun (s.sec_G ((eV u - a (jIdx (eV u))) b)) i) j0
        have h2 := congrFun (congrFun (s.sec_G (a (jIdx (eV u)) b)) i) j0
        have h3 := congrFun (congrFun (s.sec_G ((0 : V) b)) i) j0
        simp only [Matrix.mul_apply] at h1 h2 h3
        trans (∑ k : Fin K, inst.G i k * s.toFun ((eV u - a (jIdx (eV u))) b) k j0) +
            ((∑ k : Fin K, inst.G i k * s.toFun (a (jIdx (eV u)) b) k j0) -
             (∑ k : Fin K, inst.G i k * s.toFun ((0 : V) b) k j0))
        · rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by
            simp only [Matrix.add_apply, Matrix.sub_apply]; ring
        · rw [h1, h2, h3]
          change (eV u b i j0 - a (jIdx (eV u)) b i j0) + (a (jIdx (eV u)) b i j0 - 0) = u i p
          rw [sub_zero, sub_add_cancel]
          change u i (finProdFinEquiv (b, j0)) = u i p
          congr 1; exact finProdFinEquiv.apply_symm_apply p }
  -- Image size of `sTilde_k` is at most `m * |Tk k| ≤ m * 2^(n * (H2(Pk k) + ε_bits))`!
  let L_Z : Fin K → ℕ := fun k =>
    Nat.ceil (log2 ((sectionToScheme inst sTilde).keySupportCard k : ℝ) / log2 (Fintype.card Fq : ℝ))
  refine ⟨n, hn_pos, sTilde, L_Z, fun k => ?_, fun k => ?_⟩
  · -- `keySupportCard k ≤ q^(L_Z k)`!
    have hcard_pos : 0 < (sectionToScheme inst sTilde).keySupportCard k := by
      by_contra h0
      have hemp : (Finset.univ.filter fun zk => ((sectionToScheme inst sTilde).keyDist.map fun z => z k).pmf zk ≠ 0) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
      have hsum0 : ∑ zk, ((sectionToScheme inst sTilde).keyDist.map fun z => z k).pmf zk = 0 := by
        apply Finset.sum_eq_zero; intro zk _
        by_contra hne
        have : zk ∈ Finset.univ.filter fun zk => ((sectionToScheme inst sTilde).keyDist.map fun z => z k).pmf zk ≠ 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
      linarith [((sectionToScheme inst sTilde).keyDist.map fun z => z k).sum_one]
    have hceil : log2 ((sectionToScheme inst sTilde).keySupportCard k : ℝ) / log2 (Fintype.card Fq : ℝ) ≤ (L_Z k : ℝ) :=
      Nat.le_ceil _
    have h1 := (div_le_iff₀ hlog_pos).mp hceil
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold log2 at h1
    have h2 : Real.log ((sectionToScheme inst sTilde).keySupportCard k : ℝ) ≤ (L_Z k : ℝ) * Real.log (Fintype.card Fq : ℝ) := by
      have := mul_le_mul_of_nonneg_right h1 (le_of_lt hlog2_pos)
      field_simp [ne_of_gt hlog2_pos] at this; linarith
    have h3 := Real.exp_le_exp.mpr h2
    rw [Real.exp_log (Nat.cast_pos.mpr hcard_pos), Real.exp_nat_mul,
      Real.exp_log (Nat.cast_pos.mpr Fintype.card_pos)] at h3
    exact_mod_cast h3
  · -- `L_Z k / (n * L0) ≤ s.coordEntropyVec k + ε`!
    -- Bound `keySupportCard k ≤ m * (Tk k).card`!
    have hsupp_le : (sectionToScheme inst sTilde).keySupportCard k ≤ m * (Tk k).card := by
      let eOut : (Fin n → (Fin L0 → Fq)) ≃ (Fin (n * L0) → Fq) :=
        { toFun := fun v p => v (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
          invFun := fun w b j => w (finProdFinEquiv (b, j))
          left_inv := fun v => by ext b j; simp only [Equiv.symm_apply_apply]
          right_inv := fun w => by ext p; simp only [Prod.mk.eta, Equiv.apply_symm_apply] }
      let imgSet : Finset (Fin (n * L0) → Fq) :=
        Finset.univ.biUnion fun j : Fin m =>
          (Tk k).image fun y => eOut (fun b => y b + zShift j b k)
      have hsub : (Finset.univ.filter fun zk : Fin (n * L0) → Fq => ((sectionToScheme inst sTilde).keyDist.map fun z => z k).pmf zk ≠ 0) ⊆ imgSet := by
        intro zk hzk
        have hzk' : ((ProbDist.uniform (α := Matrix (Fin N) (Fin (n * L0)) Fq)).map fun u => sTilde.toFun u k).pmf zk ≠ 0 := by
          have h1 := (Finset.mem_filter.mp hzk).2
          have hmap : ((sectionToScheme inst sTilde).keyDist.map fun z => z k) =
              (ProbDist.uniform (α := Matrix (Fin N) (Fin (n * L0)) Fq)).map fun u => sTilde.toFun u k :=
            map_comp_eq (ProbDist.uniform (α := Matrix (Fin N) (Fin (n * L0)) Fq)) sTilde.toFun (fun z => z k)
          rwa [← hmap]
        obtain ⟨u, hu⟩ : ∃ u : Matrix (Fin N) (Fin (n * L0)) Fq, sTilde.toFun u k = zk := by
          by_contra hnone; push Not at hnone
          apply hzk'; simp only [ProbDist.map]; apply Finset.sum_eq_zero; intro u _; exact if_neg (hnone u)
        have hmem_img : zk ∈ (Tk k).image fun y => eOut (fun b => y b + zShift (jIdx (eV u)) b k) := by
          refine Finset.mem_image.mpr ⟨fun b => sn (eV u - a (jIdx (eV u))) b k, ?_, ?_⟩
          · have hgood := (ha (eV u)).choose_spec
            exact (Finset.mem_filter.mp hgood).2 k
          · rw [← hu]; funext p; rfl
        exact Finset.mem_biUnion.mpr ⟨jIdx (eV u), Finset.mem_univ _, hmem_img⟩
      calc (sectionToScheme inst sTilde).keySupportCard k
          ≤ imgSet.card := Finset.card_le_card hsub
        _ ≤ ∑ j : Fin m, ((Tk k).image fun y => eOut (fun b => y b + zShift j b k)).card := Finset.card_biUnion_le
        _ ≤ ∑ _j : Fin m, (Tk k).card := Finset.sum_le_sum fun j _ => Finset.card_image_le
        _ = m * (Tk k).card := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hTk_le : ((Tk k).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy (Pk k) + ε_bits)) :=
      weakTypicalSet_card_le (Pk k) n ε_bits
    have hsupp_R : ((sectionToScheme inst sTilde).keySupportCard k : ℝ) ≤
        (m : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy (Pk k) + ε_bits)) := by
      calc ((sectionToScheme inst sTilde).keySupportCard k : ℝ)
          ≤ (m : ℝ) * ((Tk k).card : ℝ) := by exact_mod_cast hsupp_le
        _ ≤ (m : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy (Pk k) + ε_bits)) :=
            mul_le_mul_of_nonneg_left hTk_le (Nat.cast_nonneg m)
    have hcard_pos : 0 < (sectionToScheme inst sTilde).keySupportCard k := by
      by_contra h0
      have hemp : (Finset.univ.filter fun zk => ((sectionToScheme inst sTilde).keyDist.map fun z => z k).pmf zk ≠ 0) = ∅ :=
        Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h0)
      have hsum0 : ∑ zk, ((sectionToScheme inst sTilde).keyDist.map fun z => z k).pmf zk = 0 := by
        apply Finset.sum_eq_zero; intro zk _
        by_contra hne
        have : zk ∈ Finset.univ.filter fun zk => ((sectionToScheme inst sTilde).keyDist.map fun z => z k).pmf zk ≠ 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
      linarith [((sectionToScheme inst sTilde).keyDist.map fun z => z k).sum_one]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_supp : Real.log ((sectionToScheme inst sTilde).keySupportCard k : ℝ) ≤
        Real.log (m : ℝ) + (n : ℝ) * (shannonEntropy (Pk k) + ε_bits) * Real.log 2 := by
      have h1 := Real.log_le_log (Nat.cast_pos.mpr hcard_pos) hsupp_R
      rw [Real.log_mul (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)) (by positivity),
        Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h1
      exact h1
    -- Bound `Real.log (m : ℝ) + Real.log q ≤ (n : ℝ) * ε_bits * Real.log 2` using `n ≥ n1 > C0 / B`!
    have hm_le : (m : ℝ) ≤ (A + 2) * (n : ℝ) := by
      have hceil_lt : (Nat.ceil ((N : ℝ) * (n : ℝ) * (L0 : ℝ) * log2 (Fintype.card Fq : ℝ)) : ℝ) <
          (N : ℝ) * (n : ℝ) * (L0 : ℝ) * log2 (Fintype.card Fq : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hn1' : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn_pos
      have hm_eq : (m : ℝ) = (Nat.ceil ((N : ℝ) * (n : ℝ) * (L0 : ℝ) * log2 (Fintype.card Fq : ℝ)) : ℝ) + 1 := by
        unfold m; push_cast; ring
      unfold A; nlinarith
    have hlogm : Real.log (m : ℝ) + Real.log (Fintype.card Fq : ℝ) ≤ (n : ℝ) * ε_bits * Real.log 2 / 2 := by
      have h1 : Real.log (m : ℝ) ≤ Real.log ((A + 2) * (n : ℝ)) :=
        Real.log_le_log (Nat.cast_pos.mpr hm_pos) hm_le
      have h2 : Real.log ((A + 2) * (n : ℝ)) = Real.log ((A + 2) / B) + Real.log (B * (n : ℝ)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        congr 1; field_simp [ne_of_gt hB_pos]
      have h3 : Real.log (B * (n : ℝ)) ≤ B * (n : ℝ) := by
        have := Real.log_le_sub_one_of_pos (mul_pos hB_pos (Nat.cast_pos.mpr hn_pos)); linarith
      have hn_gt_C0 : C0 / B < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hn1 (Nat.cast_le.mpr hn_ge_n1))
      have hC0_lt : C0 < B * (n : ℝ) := by
        have := (div_lt_iff₀ hB_pos).mp hn_gt_C0; linarith
      have hB2 : 2 * B * (n : ℝ) = (n : ℝ) * ε_bits * Real.log 2 / 2 := by unfold B; ring
      unfold C0 at hC0_lt
      linarith
    -- Combine: `L_Z k ≤ log_q |supp| + 1 ≤ n * (H_q(Pk) + ε * L0)`!
    have hLZ_lt : (L_Z k : ℝ) <
        log2 ((sectionToScheme inst sTilde).keySupportCard k : ℝ) / log2 (Fintype.card Fq : ℝ) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (by
        unfold log2; exact div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hcard_pos)) (le_of_lt hlog2_pos))
        (le_of_lt hlog_pos))
    have hq_pos : 0 < Real.log (Fintype.card Fq : ℝ) :=
      Real.log_pos (by have : (2 : ℝ) ≤ Fintype.card Fq := Nat.cast_le.mpr hq2; linarith)
    have hlog_div : log2 ((sectionToScheme inst sTilde).keySupportCard k : ℝ) / log2 (Fintype.card Fq : ℝ) =
        Real.log ((sectionToScheme inst sTilde).keySupportCard k : ℝ) / Real.log (Fintype.card Fq : ℝ) := by
      unfold log2; field_simp [ne_of_gt hlog2_pos]
    rw [hlog_div] at hLZ_lt
    have hnum_le : Real.log ((sectionToScheme inst sTilde).keySupportCard k : ℝ) + Real.log (Fintype.card Fq : ℝ) ≤
        ((n * L0 : ℕ) : ℝ) * (s.coordEntropyVec k + ε) * Real.log (Fintype.card Fq : ℝ) := by
      have hH_eq : shannonEntropy (Pk k) * Real.log 2 =
          s.coordEntropyVec k * (L0 : ℝ) * Real.log (Fintype.card Fq : ℝ) := by
        unfold DetSection.coordEntropyVec Hq H2 Pk log2
        field_simp [ne_of_gt hL0_pos, ne_of_gt hlog2_pos, ne_of_gt hq_pos]
      have hε_eq : ε_bits * Real.log 2 = (ε / 2) * (L0 : ℝ) * Real.log (Fintype.card Fq : ℝ) := by
        unfold ε_bits log2; field_simp [ne_of_gt hlog2_pos]
      have hcast_nL : ((n * L0 : ℕ) : ℝ) = (n : ℝ) * (L0 : ℝ) := Nat.cast_mul n L0
      rw [hcast_nL]
      have hcomb : (n : ℝ) * (shannonEntropy (Pk k) + ε_bits) * Real.log 2 + (n : ℝ) * ε_bits * Real.log 2 / 2 ≤
          (n : ℝ) * (L0 : ℝ) * (s.coordEntropyVec k + ε) * Real.log (Fintype.card Fq : ℝ) := by
        have h1 : (n : ℝ) * (shannonEntropy (Pk k) + ε_bits) * Real.log 2 =
            (n : ℝ) * (shannonEntropy (Pk k) * Real.log 2) + (n : ℝ) * (ε_bits * Real.log 2) := by ring
        have h2 : (n : ℝ) * ε_bits * Real.log 2 / 2 = (n : ℝ) * (ε_bits * Real.log 2) / 2 := by ring
        rw [h1, h2, hH_eq, hε_eq]
        have hnn : 0 ≤ (n : ℝ) * (L0 : ℝ) * ε * Real.log (Fintype.card Fq : ℝ) := by positivity
        linarith
      linarith
    have hLZ_le : (L_Z k : ℝ) ≤ ((n * L0 : ℕ) : ℝ) * (s.coordEntropyVec k + ε) := by
      have hdiv := (div_le_iff₀ hq_pos).mpr hnum_le
      have h1 : Real.log ((sectionToScheme inst sTilde).keySupportCard k : ℝ) / Real.log (Fintype.card Fq : ℝ) + 1 =
          (Real.log ((sectionToScheme inst sTilde).keySupportCard k : ℝ) + Real.log (Fintype.card Fq : ℝ)) /
          Real.log (Fintype.card Fq : ℝ) := by field_simp [ne_of_gt hq_pos]
      have h2 : (Real.log ((sectionToScheme inst sTilde).keySupportCard k : ℝ) + Real.log (Fintype.card Fq : ℝ)) /
          Real.log (Fintype.card Fq : ℝ) ≤ ((n * L0 : ℕ) : ℝ) * (s.coordEntropyVec k + ε) := hdiv
      linarith
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos hn_pos s.hL))).mpr (by linarith)

/-- **Proposition 1(a) (Fixed-Length Individual and Joint Capacity Equivalence):**
`R_{ind,fix}^*(F, G) = R_ind^*(F, G)` and `R_{joint,fix}^*(F, G) = R_joint^*(F, G)`. -/
theorem prop_foundations_a_fix (inst : VLSAInstance Fq M N K) :
    inst.R_ind_fix = inst.R_ind ∧ inst.R_joint_fix = inst.R_joint := by
  have ⟨hsub_ind, hsub_joint⟩ := achievableFix_sub_achievable inst
  constructor
  · apply Set.Subset.antisymm
    · exact closure_mono hsub_ind
    · rw [prop_foundations_a_ind]
      rintro R ⟨R', hR', hR'_le⟩
      rw [VLSAInstance.R_ind_fix, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨h, hh, hdist⟩ := Metric.mem_closure_iff.mp hR' (ε / 2) (by linarith)
      obtain ⟨L0, s, rfl⟩ := hh
      obtain ⟨n, hn, sTilde, L_Z, hcard, hrate⟩ := detSection_asymptotic_fixed_length inst s (ε := ε / 2) (by linarith)
      refine ⟨fun k => s.coordEntropyVec k + ε / 2 + (R k - R' k), ?_, ?_⟩
      · refine ⟨n * L0, sectionToScheme inst sTilde, L_Z, hcard, fun k => ?_⟩
        linarith [hrate k, hR'_le k]
      · rw [dist_pi_lt_iff (by linarith : 0 < ε / 2)] at hdist
        rw [dist_pi_lt_iff hε]
        intro k
        have hk := hdist k
        rw [Real.dist_eq] at hk ⊢
        have : R k - (s.coordEntropyVec k + ε / 2 + (R k - R' k)) = (R' k - s.coordEntropyVec k) - ε / 2 := by ring
        rw [this]
        have habs := abs_sub (R' k - s.coordEntropyVec k) (ε / 2)
        rw [abs_of_pos (by linarith : 0 < ε / 2)] at habs
        linarith
  · apply Set.Subset.antisymm
    · exact closure_mono hsub_joint
    · rw [prop_foundations_a_joint]
      rintro ⟨RX, RZ, RS⟩ ⟨hRX, hRZ, hRS⟩
      rw [prop_foundations_a_ind] at hRZ
      obtain ⟨R', hR', hR'_le⟩ := hRZ
      rw [VLSAInstance.R_joint_fix, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨h, hh, hdist⟩ := Metric.mem_closure_iff.mp hR' (ε / 2) (by linarith)
      obtain ⟨L0, s, rfl⟩ := hh
      obtain ⟨n, hn, sTilde, L_Z, hcard, hrate⟩ := detSection_asymptotic_fixed_length inst s (ε := ε / 2) (by linarith)
      refine ⟨(RX, fun k => s.coordEntropyVec k + ε / 2 + (RZ k - R' k), RS), ?_, ?_⟩
      · refine ⟨n * L0, sectionToScheme inst sTilde, fun _ => n * L0, L_Z, N * (n * L0),
          fun k => ?_, hcard, ?_,
          fun k => by
            have hne : ((n * L0 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos hn s.hL))
            rw [div_self hne]; exact hRX k,
          fun k => by linarith [hrate k, hR'_le k],
          by
            have hne : ((n * L0 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.mul_pos hn s.hL))
            rw [Nat.cast_mul, mul_div_cancel_right₀ _ hne]; exact hRS⟩
        · -- `msgSupportCard k ≤ |Fin (n * L0) → Fq| = q^(n * L0)`
          calc (sectionToScheme inst sTilde).msgSupportCard k
              ≤ Fintype.card (Fin (n * L0) → Fq) := Finset.card_le_univ _
            _ = (Fintype.card Fq) ^ (n * L0) := by rw [Fintype.card_fun, Fintype.card_fin]
        · -- `totalKeySupportCard ≤ |im(sTilde)| ≤ |Fq^{N × (n * L0)}| = q^(N * (n * L0))`
          classical
          have hsub : (Finset.univ.filter fun z : Matrix (Fin K) (Fin (n * L0)) Fq =>
              ((ProbDist.uniform (α := Matrix (Fin N) (Fin (n * L0)) Fq)).map sTilde.toFun).pmf z ≠ 0) ⊆
              Finset.univ.image sTilde.toFun := by
            intro z hz
            have hz' := (Finset.mem_filter.mp hz).2
            obtain ⟨u, rfl⟩ : ∃ u, sTilde.toFun u = z := by
              by_contra hnone; push Not at hnone
              apply hz'; simp only [ProbDist.map]; apply Finset.sum_eq_zero; intro u _; exact if_neg (hnone u)
            exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
          have hcard_eq : (sectionToScheme inst sTilde).totalKeySupportCard =
              (Finset.univ.filter fun z : Matrix (Fin K) (Fin (n * L0)) Fq =>
                ((ProbDist.uniform (α := Matrix (Fin N) (Fin (n * L0)) Fq)).map sTilde.toFun).pmf z ≠ 0).card := by
            unfold ValidVLSAScheme.totalKeySupportCard sectionToScheme
            congr 1
          rw [hcard_eq]
          calc (Finset.univ.filter fun z : Matrix (Fin K) (Fin (n * L0)) Fq =>
                ((ProbDist.uniform (α := Matrix (Fin N) (Fin (n * L0)) Fq)).map sTilde.toFun).pmf z ≠ 0).card
              ≤ (Finset.univ.image sTilde.toFun).card := Finset.card_le_card hsub
            _ ≤ Fintype.card (Matrix (Fin N) (Fin (n * L0)) Fq) := Finset.card_image_le
            _ = (Fintype.card Fq) ^ (N * (n * L0)) := by
                change Fintype.card (Fin N → Fin (n * L0) → Fq) = _
                rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, mul_comm]
      · rw [Prod.dist_eq, max_lt_iff]
        refine ⟨by simpa [dist_self] using hε, ?_⟩
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨?_, by simpa [dist_self] using hε⟩
        rw [dist_pi_lt_iff (by linarith : 0 < ε / 2)] at hdist
        rw [dist_pi_lt_iff hε]
        intro k
        have hk := hdist k
        rw [Real.dist_eq] at hk ⊢
        have : RZ k - (s.coordEntropyVec k + ε / 2 + (RZ k - R' k)) = (R' k - s.coordEntropyVec k) - ε / 2 := by ring
        rw [this]
        have habs := abs_sub (R' k - s.coordEntropyVec k) (ε / 2)
        rw [abs_of_pos (by linarith : 0 < ε / 2)] at habs
        linarith

end Prop1aJointAndFixedLength

end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry
