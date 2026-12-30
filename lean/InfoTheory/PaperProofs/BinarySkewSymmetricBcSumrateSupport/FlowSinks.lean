import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.FlowIdentities
import InfoTheory.PaperProofs.InsertionDeletionJensenViolationsSupport.SubadditivityAndBracket

/-! # Forward and backward chain-rule edge sinks -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge
open InfoTheory.PaperProofs.InsertionDeletionJensenViolations (probDist_map_pair_fst probDist_map_pair_snd)

/-! ### Forward/Backward Edge-Sink Inequalities, Joint Sink, and Operational Flow Converse -/

/-- Prefix slice `u^{<k}` for `k : ℕ`: `some (u j)` for `j < k`, `none` otherwise. -/
def prefixSlice {U : Type*} {n : ℕ} (k : ℕ) (u : Fin n → U) : Fin n → Option U :=
  fun j => if j.1 < k then some (u j) else none

/-- Suffix slice `v^{≥k}` for `k : ℕ`: `some (v j)` for `k ≤ j`, `none` otherwise. -/
def suffixSlice {V : Type*} {n : ℕ} (k : ℕ) (v : Fin n → V) : Fin n → Option V :=
  fun j => if k ≤ j.1 then some (v j) else none

/-- Helper: `I(A; C) ≤ I(B; C)` whenever `A = φ(B)` is a deterministic function of `B`. -/
lemma mutualInfo_map_left_le {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (Q : ProbDist (B × C)) (φ : B → A) :
    mutualInfo (Q.map (fun bc => (φ bc.1, bc.2))) ≤ mutualInfo Q :=
  Known.Certificates.BroadcastChannel.mi_map_left_le Q φ

/-- **Theorem 2, forward chain-rule edge-sink inequality:**
`I(M; U^n) + Σ_U ≤ ∑_{i=1}^n I(M, W_{uv, i}; U_i)`. -/
theorem forward_edge_sink_le {M U V : Type*} [Fintype M] [Fintype U] [Fintype V] {n : ℕ}
    (P : ProbDist (M × (Fin n → U) × (Fin n → V))) :
    mutualInfo (P.map (fun t => (t.1, t.2.1))) + seqTotalCorr (P.map (fun t => t.2.1)) ≤
      ∑ i : Fin n, mutualInfo (P.map (fun t => ((t.1, hybridCtx i t.2.1 t.2.2), t.2.1 i))) := by
  classical
  -- Step 1: Telescope H(M, U^n) - H(M) = ∑_i (H(M, U^{<i+1}) - H(M, U^{<i}))
  have hSupport : Nonempty (M × (Fin n → U) × (Fin n → V)) := by
    by_contra h
    haveI : IsEmpty (M × (Fin n → U) × (Fin n → V)) := not_nonempty_iff.mp h
    simpa using P.sum_one
  let t₀ := Classical.choice hSupport
  let S : ℕ → ℝ := fun k => shannonEntropy (P.map (fun t => (t.1, prefixSlice k t.2.1)))
  have hpair_eq : ∀ i : Fin n,
      shannonEntropy (P.map (fun t => ((t.1, prefixSlice i.1 t.2.1), t.2.1 i))) = S (i.1 + 1) := by
    intro i
    dsimp only [S]
    let ψ : (M × (Fin n → Option U)) × U → M × (Fin n → Option U) := fun p =>
      (p.1.1, fun j => if j = i then some p.2 else p.1.2 j)
    let φ : M × (Fin n → Option U) → (M × (Fin n → Option U)) × U := fun p =>
      ((p.1, fun j => if j = i then none else p.2 j),
       match p.2 i with
       | some u => u
       | none => t₀.2.1 i)
    have h1 : P.map (fun t => (t.1, prefixSlice (i.1 + 1) t.2.1)) =
        (P.map (fun t => ((t.1, prefixSlice i.1 t.2.1), t.2.1 i))).map ψ := by
      rw [Bridge.map_comp_eq]; congr 1; funext t; ext1
      · rfl
      · funext j; simp only [ψ, prefixSlice, Function.comp_def]
        by_cases hji : j = i
        · subst hji; simp
        · rw [if_neg hji]
          have hne : j.1 ≠ i.1 := Fin.val_ne_of_ne hji
          have : (j.1 < i.1 + 1) ↔ (j.1 < i.1) := by omega
          simp [this]
    have h2 : P.map (fun t => ((t.1, prefixSlice i.1 t.2.1), t.2.1 i)) =
        (P.map (fun t => (t.1, prefixSlice (i.1 + 1) t.2.1))).map φ := by
      rw [Bridge.map_comp_eq]; congr 1; funext t; ext1
      · ext1
        · rfl
        · funext j; simp only [φ, prefixSlice, Function.comp_def]
          by_cases hji : j = i
          · subst hji; simp
          · rw [if_neg hji]
            have hne : j.1 ≠ i.1 := Fin.val_ne_of_ne hji
            have : (j.1 < i.1 + 1) ↔ (j.1 < i.1) := by omega
            simp [this]
      · simp [φ, prefixSlice]
    exact le_antisymm
      (by rw [h2]; exact Bridge.shannonEntropy_map_le _ _)
      (by rw [h1]; exact Bridge.shannonEntropy_map_le _ _)
  have hSn : S n = shannonEntropy (P.map (fun t => (t.1, t.2.1))) := by
    dsimp only [S]
    have h1 : P.map (fun t => (t.1, prefixSlice n t.2.1)) =
        (P.map (fun t => (t.1, t.2.1))).map (fun p => (p.1, fun j => some (p.2 j))) := by
      rw [Bridge.map_comp_eq]; congr 1; funext t; ext1
      · rfl
      · funext j; simp [prefixSlice]
    have h2 : P.map (fun t => (t.1, t.2.1)) =
        (P.map (fun t => (t.1, prefixSlice n t.2.1))).map
          (fun p => (p.1, fun j => match p.2 j with
            | some u => u
            | none => t₀.2.1 j)) := by
      rw [Bridge.map_comp_eq]; congr 1; funext t; ext1
      · rfl
      · funext j; simp [prefixSlice]
    exact le_antisymm
      (by rw [h1]; exact Bridge.shannonEntropy_map_le _ _)
      (by rw [h2]; exact Bridge.shannonEntropy_map_le _ _)
  have hS0 : S 0 = shannonEntropy (P.map (fun t => t.1)) := by
    dsimp only [S]
    have h1 : P.map (fun t => (t.1, prefixSlice 0 t.2.1)) =
        (P.map (fun t => t.1)).map (fun m => (m, fun _ : Fin n => (none : Option U))) := by
      rw [Bridge.map_comp_eq]
      congr 1
    have h2 : P.map (fun t => t.1) = (P.map (fun t => (t.1, prefixSlice 0 t.2.1))).map Prod.fst := by
      rw [Bridge.map_comp_eq]; rfl
    exact le_antisymm
      (by rw [h1]; exact Bridge.shannonEntropy_map_le _ _)
      (by rw [h2]; exact Bridge.shannonEntropy_map_le _ _)
  -- Step 2: Exact chain rule I(M; U^n) + Σ_U = ∑_i I(M, U^{<i}; U_i)
  have hchain : mutualInfo (P.map (fun t => (t.1, t.2.1))) + seqTotalCorr (P.map (fun t => t.2.1)) =
      ∑ i : Fin n, mutualInfo (P.map (fun t => ((t.1, prefixSlice i.1 t.2.1), t.2.1 i))) := by
    have hterm : ∀ i : Fin n,
        mutualInfo (P.map (fun t => ((t.1, prefixSlice i.1 t.2.1), t.2.1 i))) =
        shannonEntropy (P.map (fun t => t.2.1 i)) - (S (i.1 + 1) - S i.1) := by
      intro i
      unfold mutualInfo
      rw [probDist_map_pair_fst, probDist_map_pair_snd, hpair_eq i]
      dsimp only [S]
      ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Fin.sum_univ_eq_sum_range (fun k => S (k + 1) - S k) n,
      Finset.sum_range_sub S n, hSn, hS0]
    unfold mutualInfo seqTotalCorr
    rw [probDist_map_pair_fst, probDist_map_pair_snd]
    simp only [Bridge.map_comp_eq, Function.comp_def]
    ring
  -- Step 3: Data processing: (M, U^{<i}) is a function of (M, W_{uv, i})
  rw [hchain]
  refine Finset.sum_le_sum fun i _ => ?_
  let proj : M × (Fin n → Option (U ⊕ V)) → M × (Fin n → Option U) := fun p =>
    (p.1, fun j => if j.1 < i.1 then match p.2 j with | some (Sum.inl u) => some u | _ => none else none)
  have hproj : P.map (fun t => ((t.1, prefixSlice i.1 t.2.1), t.2.1 i)) =
      (P.map (fun t => ((t.1, hybridCtx i t.2.1 t.2.2), t.2.1 i))).map (fun bc => (proj bc.1, bc.2)) := by
    rw [Bridge.map_comp_eq]; congr 1; funext t; ext1
    · ext1
      · rfl
      · funext j; simp only [proj, prefixSlice, hybridCtx, Function.comp_def]
        by_cases hlt : j.1 < i.1 <;> simp [hlt]
    · rfl
  rw [hproj]
  exact mutualInfo_map_left_le _ proj

/-- **Theorem 2, backward chain-rule edge-sink inequality:**
`I(M; V^n) + Σ_V ≤ ∑_{i=1}^n I(M, W_{uv, i}; V_i)`. -/
theorem backward_edge_sink_le {M U V : Type*} [Fintype M] [Fintype U] [Fintype V] {n : ℕ}
    (P : ProbDist (M × (Fin n → U) × (Fin n → V))) :
    mutualInfo (P.map (fun t => (t.1, t.2.2))) + seqTotalCorr (P.map (fun t => t.2.2)) ≤
      ∑ i : Fin n, mutualInfo (P.map (fun t => ((t.1, hybridCtx i t.2.1 t.2.2), t.2.2 i))) := by
  classical
  -- Reverse coordinates i ↦ Fin.rev i and apply forward_edge_sink_le!
  let revU : (Fin n → U) ≃ (Fin n → U) :=
    { toFun := fun u j => u j.rev, invFun := fun u j => u j.rev,
      left_inv := fun u => funext fun j => by simp,
      right_inv := fun u => funext fun j => by simp }
  let revV : (Fin n → V) ≃ (Fin n → V) :=
    { toFun := fun v j => v j.rev, invFun := fun v j => v j.rev,
      left_inv := fun v => funext fun j => by simp,
      right_inv := fun v => funext fun j => by simp }
  let P' : ProbDist (M × (Fin n → V) × (Fin n → U)) :=
    P.map (fun t => (t.1, revV t.2.2, revU t.2.1))
  have hfwd := forward_edge_sink_le P'
  have hMI : mutualInfo (P'.map (fun t => (t.1, t.2.1))) = mutualInfo (P.map (fun t => (t.1, t.2.2))) := by
    rw [show P'.map (fun t => (t.1, t.2.1)) = (P.map (fun t => (t.1, t.2.2))).map (fun p => (p.1, revV p.2)) by
      simp only [P', Bridge.map_comp_eq]; rfl]
    exact mutualInfo_map_equiv _ (Equiv.refl M) revV
  have hTC : seqTotalCorr (P'.map (fun t => t.2.1)) = seqTotalCorr (P.map (fun t => t.2.2)) := by
    unfold seqTotalCorr
    have h1 : P'.map (fun t => t.2.1) = (P.map (fun t => t.2.2)).map revV := by
      simp only [P', Bridge.map_comp_eq]; rfl
    rw [h1, Bridge.shannonEntropy_map_equiv revV]
    congr 1
    simp only [Bridge.map_comp_eq, Function.comp_def, revV]
    exact Fintype.sum_equiv Fin.revPerm _ _ (fun i => rfl)
  have hRHS : (∑ i : Fin n, mutualInfo (P'.map (fun t => ((t.1, hybridCtx i t.2.1 t.2.2), t.2.1 i)))) =
      ∑ i : Fin n, mutualInfo (P.map (fun t => ((t.1, hybridCtx i t.2.1 t.2.2), t.2.2 i))) := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    let eCtx : (Fin n → Option (V ⊕ U)) ≃ (Fin n → Option (U ⊕ V)) :=
      { toFun := fun f j => (f j.rev).map Sum.swap
        invFun := fun f j => (f j.rev).map Sum.swap
        left_inv := fun f => funext fun j => by
          simp only [Fin.rev_rev]
          cases f j <;> simp
        right_inv := fun f => funext fun j => by
          simp only [Fin.rev_rev]
          cases f j <;> simp }
    have hmap : P'.map (fun t => ((t.1, hybridCtx i t.2.1 t.2.2), t.2.1 i)) =
        (P.map (fun t => ((t.1, hybridCtx i.rev t.2.1 t.2.2), t.2.2 i.rev))).map
          (fun p => ((p.1.1, eCtx.symm p.1.2), p.2)) := by
      simp only [P', Bridge.map_comp_eq]
      congr 1; funext t; ext1
      · ext1
        · rfl
        · funext j; simp only [eCtx, hybridCtx, revU, revV, Function.comp_def, Equiv.coe_fn_symm_mk]
          have h1 : (j.1 < i.1) ↔ (i.rev.1 < j.rev.1) := by simp [Fin.val_rev] <;> omega
          have h2 : (i.1 < j.1) ↔ (j.rev.1 < i.rev.1) := by simp [Fin.val_rev] <;> omega
          by_cases hj1 : j.1 < i.1
          · have hj1' : i.rev.1 < j.rev.1 := h1.mp hj1
            have hj2' : ¬ (j.rev.1 < i.rev.1) := not_lt.mpr hj1'.le
            simp only [ite_eq_left hj1, ite_eq_right hj2', ite_eq_left hj1', Option.map_some, Sum.swap_inr]
            rfl
          · by_cases hj2 : i.1 < j.1
            · have hj2' : j.rev.1 < i.rev.1 := h2.mp hj2
              simp only [ite_eq_right hj1, ite_eq_left hj2, ite_eq_left hj2', Option.map_some, Sum.swap_inl]
              rfl
            · have hj1' : ¬ (i.rev.1 < j.rev.1) := fun h => hj1 (h1.mpr h)
              have hj2' : ¬ (j.rev.1 < i.rev.1) := fun h => hj2 (h2.mpr h)
              simp only [ite_eq_right hj1, ite_eq_right hj2, ite_eq_right hj2', ite_eq_right hj1', Option.map_none]
      · rfl
    rw [hmap]
    exact mutualInfo_map_equiv _ (Equiv.prodCongr (Equiv.refl M) eCtx.symm) (Equiv.refl V)
  linarith


end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.forward_edge_sink_le,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.backward_edge_sink_le] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
