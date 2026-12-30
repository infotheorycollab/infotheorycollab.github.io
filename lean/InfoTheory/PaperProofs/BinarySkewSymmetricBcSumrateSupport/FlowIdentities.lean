import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.ConcaveEnvelope
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.BlackwellConvexity
import InfoTheory.PaperProofs.BsscSumRateWindow

/-! # Csiszár sum identities and the multi-auxiliary flow balance -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge

/-! ### Prefix/Suffix Projections and `n`-Letter Subadditivity Gap `Σ_U` -/

/-- Total correlation (subadditivity gap) `Σ_U = ∑_{i=1}^n H(U_i) - H(U^n)`. -/
noncomputable def seqTotalCorr {U : Type*} [Fintype U] {n : ℕ} (P : ProbDist (Fin n → U)) : ℝ :=
  (∑ i : Fin n, shannonEntropy (P.map (fun u => u i))) - shannonEntropy P

/-- `Σ_U ≥ 0` by subadditivity of Shannon entropy (induction on `n`). -/
theorem seqTotalCorr_nonneg {U : Type*} [Fintype U] :
    ∀ {n : ℕ} (P : ProbDist (Fin n → U)), 0 ≤ seqTotalCorr P := by
  intro n
  induction n with
  | zero =>
    intro P
    unfold seqTotalCorr
    simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_sub, neg_nonneg]
    have huniq : ∀ f : Fin 0 → U, f = Fin.elim0 := fun f => funext fun i => i.elim0
    have h1 : P.pmf Fin.elim0 = 1 := by
      have hs := P.sum_one
      rw [Finset.sum_eq_single Fin.elim0] at hs
      · exact hs
      · intro b _ hb; exact absurd (huniq b) hb
      · intro h; exact absurd (Finset.mem_univ _) h
    unfold shannonEntropy
    rw [Finset.sum_eq_single Fin.elim0]
    · rw [h1, Known.Certificates.BinarySkewSymmetricBc.negPLogP_one]
    · intro b _ hb; exact absurd (huniq b) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ n ih =>
    intro P
    unfold seqTotalCorr
    let e : (Fin (n + 1) → U) ≃ (Fin n → U) × U :=
      { toFun := fun u => (fun i => u i.castSucc, u (Fin.last n))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun u => by
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp [Fin.snoc]
          · simp [Fin.snoc]
        right_inv := fun ⟨a, b⟩ => by
          ext i <;> simp [Fin.snoc] }
    have hsub := Bridge.shannonEntropy_subadd (P.map e)
    rw [Bridge.shannonEntropy_map_equiv e P] at hsub
    have hfst : (P.map e).fst = P.map (fun u (i : Fin n) => u i.castSucc) := by
      classical
      cases h : (P.map e).fst with | mk pmf _ _ =>
      congr 1; funext a
      have : pmf a = (P.map e).fst.pmf a := by rw [h]
      rw [this]
      simp only [ProbDist.fst, ProbDist.map, e]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases ha : (fun i : Fin n => u i.castSucc) = a
      · rw [if_pos ha]
        rw [Finset.sum_eq_single (u (Fin.last n))]
        · simp [ha]
        · intro b _ hb; simp [hb.symm]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · rw [if_neg ha]
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [ha]
    have hsnd : (P.map e).snd = P.map (fun u => u (Fin.last n)) := by
      classical
      cases h : (P.map e).snd with | mk pmf _ _ =>
      congr 1; funext b
      have : pmf b = (P.map e).snd.pmf b := by rw [h]
      rw [this]
      simp only [ProbDist.snd, ProbDist.map, e]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hb : u (Fin.last n) = b
      · rw [if_pos hb]
        rw [Finset.sum_eq_single (fun i : Fin n => u i.castSucc)]
        · simp [hb]
        · intro a _ ha; simp [ha.symm]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · rw [if_neg hb]
        refine Finset.sum_eq_zero fun a _ => ?_
        simp [hb]
    rw [hfst, hsnd] at hsub
    have hih := ih (P.map (fun u (i : Fin n) => u i.castSucc))
    unfold seqTotalCorr at hih
    have hsum_cast : (∑ i : Fin n, shannonEntropy ((P.map (fun u (j : Fin n) => u j.castSucc)).map (fun v => v i))) =
        ∑ i : Fin n, shannonEntropy (P.map (fun u => u i.castSucc)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Bridge.map_comp_eq]; rfl
    rw [hsum_cast] at hih
    rw [Fin.sum_univ_castSucc]
    linarith

/-- Hybrid prefix-suffix type for coordinate `k : Fin (n + 1)`: coordinates `< k` come from `U`,
coordinates `≥ k` come from `V`. -/
def hybridSlice {U V : Type*} {n : ℕ} (k : ℕ) (u : Fin n → U) (v : Fin n → V) :
    (Fin n → U ⊕ V) :=
  fun j => if j.1 < k then Sum.inl (u j) else Sum.inr (v j)

/-- Hybrid context `W_{uv, i} = (U^{<i}, V^{>i})` at coordinate `i : Fin n`:
returns `some (inl (u j))` for `j < i`, `some (inr (v j))` for `j > i`, and `none` for `j = i`. -/
def hybridCtx {U V : Type*} {n : ℕ} (i : Fin n) (u : Fin n → U) (v : Fin n → V) :
    (Fin n → Option (U ⊕ V)) :=
  fun j => if j.1 < i.1 then some (Sum.inl (u j))
           else if i.1 < j.1 then some (Sum.inr (v j))
           else none

/-- Key bijection: `(U_i, W_{uv, i})` has the same Shannon entropy as `hybridSlice (i + 1)`. -/
lemma entropy_pair_u_hybridCtx {U V : Type*} [Fintype U] [Fintype V] {n : ℕ}
    (P : ProbDist ((Fin n → U) × (Fin n → V))) (i : Fin n) :
    shannonEntropy (P.map (fun uv => (uv.1 i, hybridCtx i uv.1 uv.2))) =
    shannonEntropy (P.map (fun uv => hybridSlice (i.1 + 1) uv.1 uv.2)) := by
  classical
  -- Show both maps have identical fibers via an explicit injection/bijection on the image
  let f : (Fin n → U) × (Fin n → V) → U × (Fin n → Option (U ⊕ V)) :=
    fun uv => (uv.1 i, hybridCtx i uv.1 uv.2)
  let g : (Fin n → U) × (Fin n → V) → (Fin n → U ⊕ V) :=
    fun uv => hybridSlice (i.1 + 1) uv.1 uv.2
  -- Define a right inverse / bijection between the two codomains on the support
  -- Even simpler: map g(uv) ↦ f(uv) via a deterministic function φ, and f(uv) ↦ g(uv) via ψ!
  -- By shannonEntropy_map_le in both directions, H(f) = H(g)!
  let ψ : U × (Fin n → Option (U ⊕ V)) → (Fin n → U ⊕ V) := fun p j =>
    if j = i then Sum.inl p.1
    else match p.2 j with
      | some x => x
      | none => Sum.inl p.1
  let φ : (Fin n → U ⊕ V) → U × (Fin n → Option (U ⊕ V)) := fun s =>
    (match s i with | Sum.inl u => u | Sum.inr _ => (P.map (fun uv => uv.1 i)).pmf |> fun _ =>
      -- We need an element of U; wait, U is nonempty if P exists, let's get it from P!
      -- Actually, even better: just prove `shannonEntropy_map_eq_of_fiber_equiv` or use `Classical.arbitrary`!
      Classical.choice (by
        by_contra h
        haveI : IsEmpty U := not_nonempty_iff.mp h
        have hsum := P.sum_one
        have : IsEmpty ((Fin n → U) × (Fin n → V)) :=
          ⟨fun p => IsEmpty.false (p.1 i)⟩
        simp [Fintype.sum_empty] at hsum),
     fun j => if j = i then none else some (s j))
  have hψf : ∀ uv, ψ (f uv) = g uv := by
    intro uv; funext j
    simp only [ψ, f, g, hybridCtx, hybridSlice]
    by_cases hji : j = i
    · subst hji; simp
    · rw [if_neg hji]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
      · simp [hlt, Nat.lt_succ_of_lt hlt]
      · have h1 : ¬ (j.1 < i.1) := not_lt.mpr hgt.le
        have h2 : ¬ (j.1 < i.1 + 1) := by omega
        simp [h1, hgt, h2]
  have hφg : ∀ uv, φ (g uv) = f uv := by
    intro uv
    ext1
    · simp [φ, g, f, hybridSlice]
    · funext j
      simp only [φ, g, f, hybridSlice, hybridCtx]
      by_cases hji : j = i
      · subst hji; simp
      · simp only [hji, ↓reduceIte]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · have h1 : ¬ (j.1 < i.1) := not_lt.mpr hgt.le
          have h2 : ¬ (j.1 < i.1 + 1) := by omega
          simp [h1, hgt, h2]
  have h1 : P.map g = (P.map f).map ψ := by rw [Bridge.map_comp_eq]; congr 1; funext uv; exact (hψf uv).symm
  have h2 : P.map f = (P.map g).map φ := by rw [Bridge.map_comp_eq]; congr 1; funext uv; exact (hφg uv).symm
  exact le_antisymm
    (by rw [h2]; exact Bridge.shannonEntropy_map_le φ (P.map g))
    (by rw [h1]; exact Bridge.shannonEntropy_map_le ψ (P.map f))

/-- Key bijection: `(V_i, W_{uv, i})` has the same Shannon entropy as `hybridSlice i`. -/
lemma entropy_pair_v_hybridCtx {U V : Type*} [Fintype U] [Fintype V] {n : ℕ}
    (P : ProbDist ((Fin n → U) × (Fin n → V))) (i : Fin n) :
    shannonEntropy (P.map (fun uv => (uv.2 i, hybridCtx i uv.1 uv.2))) =
    shannonEntropy (P.map (fun uv => hybridSlice i.1 uv.1 uv.2)) := by
  classical
  let f : (Fin n → U) × (Fin n → V) → V × (Fin n → Option (U ⊕ V)) :=
    fun uv => (uv.2 i, hybridCtx i uv.1 uv.2)
  let g : (Fin n → U) × (Fin n → V) → (Fin n → U ⊕ V) :=
    fun uv => hybridSlice i.1 uv.1 uv.2
  let ψ : V × (Fin n → Option (U ⊕ V)) → (Fin n → U ⊕ V) := fun p j =>
    if j = i then Sum.inr p.1
    else match p.2 j with
      | some x => x
      | none => Sum.inr p.1
  let φ : (Fin n → U ⊕ V) → V × (Fin n → Option (U ⊕ V)) := fun s =>
    (match s i with
      | Sum.inr v => v
      | Sum.inl _ =>
        Classical.choice (by
          by_contra h
          haveI : IsEmpty V := not_nonempty_iff.mp h
          have hsum := P.sum_one
          have : IsEmpty ((Fin n → U) × (Fin n → V)) :=
            ⟨fun p => IsEmpty.false (p.2 i)⟩
          simp [Fintype.sum_empty] at hsum),
     fun j => if j = i then none else some (s j))
  have hψf : ∀ uv, ψ (f uv) = g uv := by
    intro uv; funext j
    simp only [ψ, f, g, hybridCtx, hybridSlice]
    by_cases hji : j = i
    · subst hji; simp
    · rw [if_neg hji]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
      · simp [hlt]
      · have h1 : ¬ (j.1 < i.1) := not_lt.mpr hgt.le
        simp [h1, hgt]
  have hφg : ∀ uv, φ (g uv) = f uv := by
    intro uv
    ext1
    · simp [φ, g, f, hybridSlice]
    · funext j
      simp only [φ, g, f, hybridSlice, hybridCtx]
      by_cases hji : j = i
      · subst hji; simp
      · simp only [hji, ↓reduceIte]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
        · simp [hlt]
        · have h1 : ¬ (j.1 < i.1) := not_lt.mpr hgt.le
          simp [h1, hgt]
  have h1 : P.map g = (P.map f).map ψ := by rw [Bridge.map_comp_eq]; congr 1; funext uv; exact (hψf uv).symm
  have h2 : P.map f = (P.map g).map φ := by rw [Bridge.map_comp_eq]; congr 1; funext uv; exact (hφg uv).symm
  exact le_antisymm
    (by rw [h2]; exact Bridge.shannonEntropy_map_le φ (P.map g))
    (by rw [h1]; exact Bridge.shannonEntropy_map_le ψ (P.map f))

/-- Same entropy bijection with an extra message variable `M` carried along:
`H(M, U_i, W_{uv, i}) = H(M, hybridSlice (i + 1))`. -/
lemma entropy_triple_m_u_hybridCtx {M U V : Type*} [Fintype M] [Fintype U] [Fintype V] {n : ℕ}
    (P : ProbDist (M × (Fin n → U) × (Fin n → V))) (i : Fin n) :
    shannonEntropy (P.map (fun t => (t.1, t.2.1 i, hybridCtx i t.2.1 t.2.2))) =
    shannonEntropy (P.map (fun t => (t.1, hybridSlice (i.1 + 1) t.2.1 t.2.2))) := by
  classical
  let f : M × (Fin n → U) × (Fin n → V) → M × U × (Fin n → Option (U ⊕ V)) :=
    fun t => (t.1, t.2.1 i, hybridCtx i t.2.1 t.2.2)
  let g : M × (Fin n → U) × (Fin n → V) → M × (Fin n → U ⊕ V) :=
    fun t => (t.1, hybridSlice (i.1 + 1) t.2.1 t.2.2)
  let ψ : M × U × (Fin n → Option (U ⊕ V)) → M × (Fin n → U ⊕ V) := fun p =>
    (p.1, fun j => if j = i then Sum.inl p.2.1 else match p.2.2 j with | some x => x | none => Sum.inl p.2.1)
  let φ : M × (Fin n → U ⊕ V) → M × U × (Fin n → Option (U ⊕ V)) := fun p =>
    (p.1,
     match p.2 i with
      | Sum.inl u => u
      | Sum.inr _ =>
        Classical.choice (by
          by_contra h
          haveI : IsEmpty U := not_nonempty_iff.mp h
          have hsum := P.sum_one
          have : IsEmpty (M × (Fin n → U) × (Fin n → V)) := ⟨fun t => IsEmpty.false (t.2.1 i)⟩
          simp [Fintype.sum_empty] at hsum),
     fun j => if j = i then none else some (p.2 j))
  have hψf : ∀ t, ψ (f t) = g t := by
    intro t; ext1
    · rfl
    · funext j; simp only [ψ, f, g, hybridCtx, hybridSlice]
      by_cases hji : j = i
      · subst hji; simp
      · rw [if_neg hji]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
        · simp [hlt, Nat.lt_succ_of_lt hlt]
        · have h1 : ¬ (j.1 < i.1) := not_lt.mpr hgt.le
          have h2 : ¬ (j.1 < i.1 + 1) := by omega
          simp [h1, hgt, h2]
  have hφg : ∀ t, φ (g t) = f t := by
    intro t; ext1
    · rfl
    · ext1
      · simp [φ, g, f, hybridSlice]
      · funext j; simp only [φ, g, f, hybridSlice, hybridCtx]
        by_cases hji : j = i
        · subst hji; simp
        · rw [if_neg hji]
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
          · simp [hlt, Nat.lt_succ_of_lt hlt]
          · have h1 : ¬ (j.1 < i.1) := not_lt.mpr hgt.le
            have h2 : ¬ (j.1 < i.1 + 1) := by omega
            simp [h1, hgt, h2]
  have h1 : P.map g = (P.map f).map ψ := by rw [Bridge.map_comp_eq]; congr 1; funext t; exact (hψf t).symm
  have h2 : P.map f = (P.map g).map φ := by rw [Bridge.map_comp_eq]; congr 1; funext t; exact (hφg t).symm
  exact le_antisymm
    (by rw [h2]; exact Bridge.shannonEntropy_map_le φ (P.map g))
    (by rw [h1]; exact Bridge.shannonEntropy_map_le ψ (P.map f))

/-- `H(M, V_i, W_{uv, i}) = H(M, hybridSlice i)`. -/
lemma entropy_triple_m_v_hybridCtx {M U V : Type*} [Fintype M] [Fintype U] [Fintype V] {n : ℕ}
    (P : ProbDist (M × (Fin n → U) × (Fin n → V))) (i : Fin n) :
    shannonEntropy (P.map (fun t => (t.1, t.2.2 i, hybridCtx i t.2.1 t.2.2))) =
    shannonEntropy (P.map (fun t => (t.1, hybridSlice i.1 t.2.1 t.2.2))) := by
  classical
  let f : M × (Fin n → U) × (Fin n → V) → M × V × (Fin n → Option (U ⊕ V)) :=
    fun t => (t.1, t.2.2 i, hybridCtx i t.2.1 t.2.2)
  let g : M × (Fin n → U) × (Fin n → V) → M × (Fin n → U ⊕ V) :=
    fun t => (t.1, hybridSlice i.1 t.2.1 t.2.2)
  let ψ : M × V × (Fin n → Option (U ⊕ V)) → M × (Fin n → U ⊕ V) := fun p =>
    (p.1, fun j => if j = i then Sum.inr p.2.1 else match p.2.2 j with | some x => x | none => Sum.inr p.2.1)
  let φ : M × (Fin n → U ⊕ V) → M × V × (Fin n → Option (U ⊕ V)) := fun p =>
    (p.1,
     match p.2 i with
      | Sum.inr v => v
      | Sum.inl _ =>
        Classical.choice (by
          by_contra h
          haveI : IsEmpty V := not_nonempty_iff.mp h
          have hsum := P.sum_one
          have : IsEmpty (M × (Fin n → U) × (Fin n → V)) := ⟨fun t => IsEmpty.false (t.2.2 i)⟩
          simp [Fintype.sum_empty] at hsum),
     fun j => if j = i then none else some (p.2 j))
  have hψf : ∀ t, ψ (f t) = g t := by
    intro t; ext1
    · rfl
    · funext j; simp only [ψ, f, g, hybridCtx, hybridSlice]
      by_cases hji : j = i
      · subst hji; simp
      · rw [if_neg hji]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
        · simp [hlt]
        · have h1 : ¬ (j.1 < i.1) := not_lt.mpr hgt.le
          simp [h1, hgt]
  have hφg : ∀ t, φ (g t) = f t := by
    intro t; ext1
    · rfl
    · ext1
      · simp [φ, g, f, hybridSlice]
      · funext j; simp only [φ, g, f, hybridSlice, hybridCtx]
        by_cases hji : j = i
        · subst hji; simp
        · rw [if_neg hji]
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with hlt | hgt
          · simp [hlt]
          · have h1 : ¬ (j.1 < i.1) := not_lt.mpr hgt.le
            simp [h1, hgt]
  have h1 : P.map g = (P.map f).map ψ := by rw [Bridge.map_comp_eq]; congr 1; funext t; exact (hψf t).symm
  have h2 : P.map f = (P.map g).map φ := by rw [Bridge.map_comp_eq]; congr 1; funext t; exact (hφg t).symm
  exact le_antisymm
    (by rw [h2]; exact Bridge.shannonEntropy_map_le φ (P.map g))
    (by rw [h1]; exact Bridge.shannonEntropy_map_le ψ (P.map f))

/-- **Csiszár's Sum Identity (exact `n`-letter discrete form):**
For any finite `M, U, V`, blocklength `n`, and joint distribution `P` of `(M, U^n, V^n)`,
`∑_{i=1}^n (I(M; U_i | U^{<i}, V^{>i}) - I(M; V_i | U^{<i}, V^{>i})) = I(M; U^n) - I(M; V^n)`. -/
theorem csiszar_sum_identity {M U V : Type*} [Fintype M] [Fintype U] [Fintype V] {n : ℕ}
    (P : ProbDist (M × (Fin n → U) × (Fin n → V))) :
    (∑ i : Fin n,
      (condMutualInfo (P.map (fun t => (t.1, t.2.1 i, hybridCtx i t.2.1 t.2.2))) -
       condMutualInfo (P.map (fun t => (t.1, t.2.2 i, hybridCtx i t.2.1 t.2.2))))) =
    mutualInfo (P.map (fun t => (t.1, t.2.1))) -
    mutualInfo (P.map (fun t => (t.1, t.2.2))) := by
  let S : ℕ → ℝ := fun k =>
    shannonEntropy (P.map (fun t => hybridSlice k t.2.1 t.2.2)) -
    shannonEntropy (P.map (fun t => (t.1, hybridSlice k t.2.1 t.2.2)))
  have hterm : ∀ i : Fin n,
      condMutualInfo (P.map (fun t => (t.1, t.2.1 i, hybridCtx i t.2.1 t.2.2))) -
      condMutualInfo (P.map (fun t => (t.1, t.2.2 i, hybridCtx i t.2.1 t.2.2))) =
      S (i.1 + 1) - S i.1 := by
    intro i
    unfold condMutualInfo
    simp only [Bridge.map_comp_eq]
    have h1 : shannonEntropy (P.map (fun t => (t.2.1 i, hybridCtx i t.2.1 t.2.2))) =
        shannonEntropy (P.map (fun t => hybridSlice (i.1 + 1) t.2.1 t.2.2)) := by
      have h := entropy_pair_u_hybridCtx (P.map (fun t => t.2)) i
      rw [Bridge.map_comp_eq, Bridge.map_comp_eq] at h
      exact h
    have h2 : shannonEntropy (P.map (fun t => (t.2.2 i, hybridCtx i t.2.1 t.2.2))) =
        shannonEntropy (P.map (fun t => hybridSlice i.1 t.2.1 t.2.2)) := by
      have h := entropy_pair_v_hybridCtx (P.map (fun t => t.2)) i
      rw [Bridge.map_comp_eq, Bridge.map_comp_eq] at h
      exact h
    have h3 := entropy_triple_m_u_hybridCtx P i
    have h4 := entropy_triple_m_v_hybridCtx P i
    dsimp only [S]
    change (shannonEntropy (P.map (fun t => (t.1, hybridCtx i t.2.1 t.2.2))) +
            shannonEntropy (P.map (fun t => (t.2.1 i, hybridCtx i t.2.1 t.2.2))) -
            shannonEntropy (P.map (fun t => (t.1, t.2.1 i, hybridCtx i t.2.1 t.2.2))) -
            shannonEntropy (P.map (fun t => hybridCtx i t.2.1 t.2.2))) -
           (shannonEntropy (P.map (fun t => (t.1, hybridCtx i t.2.1 t.2.2))) +
            shannonEntropy (P.map (fun t => (t.2.2 i, hybridCtx i t.2.1 t.2.2))) -
            shannonEntropy (P.map (fun t => (t.1, t.2.2 i, hybridCtx i t.2.1 t.2.2))) -
            shannonEntropy (P.map (fun t => hybridCtx i t.2.1 t.2.2))) = _
    rw [h1, h2, h3, h4]
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => S (k + 1) - S k) n, Finset.sum_range_sub S n]
  -- Evaluate S n and S 0 via entropy invariance under injection Sum.inl / Sum.inr
  have hSn_1 : shannonEntropy (P.map (fun t => hybridSlice n t.2.1 t.2.2)) =
      shannonEntropy (P.map (fun t => t.2.1)) := by
    have h1 : P.map (fun t => hybridSlice n t.2.1 t.2.2) =
        (P.map (fun t => t.2.1)).map (fun u j => (Sum.inl (u j) : U ⊕ V)) := by
      rw [Bridge.map_comp_eq]; congr 1; funext t; funext j; simp [hybridSlice, j.2]
    have h2 : P.map (fun t => t.2.1) =
        (P.map (fun t => hybridSlice n t.2.1 t.2.2)).map
          (fun s j => match s j with
            | Sum.inl u => u
            | Sum.inr _ => Classical.choice (by
                by_contra h
                haveI : IsEmpty U := not_nonempty_iff.mp h
                have hsum := P.sum_one
                have : IsEmpty (M × (Fin n → U) × (Fin n → V)) := ⟨fun t => IsEmpty.false (t.2.1 j)⟩
                simp [Fintype.sum_empty] at hsum)) := by
      rw [Bridge.map_comp_eq]; congr 1; funext t; funext j; simp [hybridSlice, j.2]
    exact le_antisymm
      (by rw [h1]; exact Bridge.shannonEntropy_map_le _ _)
      (by rw [h2]; exact Bridge.shannonEntropy_map_le _ _)
  have hS0_1 : shannonEntropy (P.map (fun t => hybridSlice 0 t.2.1 t.2.2)) =
      shannonEntropy (P.map (fun t => t.2.2)) := by
    have h1 : P.map (fun t => hybridSlice 0 t.2.1 t.2.2) =
        (P.map (fun t => t.2.2)).map (fun v j => (Sum.inr (v j) : U ⊕ V)) := by
      rw [Bridge.map_comp_eq]; exact congrArg (fun fn => P.map fn) (by funext t j; simp [hybridSlice])
    have h2 : P.map (fun t => t.2.2) =
        (P.map (fun t => hybridSlice 0 t.2.1 t.2.2)).map
          (fun s j => match s j with
            | Sum.inr v => v
            | Sum.inl _ => Classical.choice (by
                by_contra h
                have : IsEmpty V := not_nonempty_iff.mp h
                have hsum := P.sum_one
                have : IsEmpty (M × (Fin n → U) × (Fin n → V)) := ⟨fun t => IsEmpty.false (t.2.2 j)⟩
                simp at hsum)) := by
      rw [Bridge.map_comp_eq]; exact congrArg (fun fn => P.map fn) (by funext t j; simp [hybridSlice])
    exact le_antisymm
      (by rw [h1]; exact Bridge.shannonEntropy_map_le _ _)
      (by rw [h2]; exact Bridge.shannonEntropy_map_le _ _)
  have hSn_2 : shannonEntropy (P.map (fun t => (t.1, hybridSlice n t.2.1 t.2.2))) =
      shannonEntropy (P.map (fun t => (t.1, t.2.1))) := by
    have h1 : P.map (fun t => (t.1, hybridSlice n t.2.1 t.2.2)) =
        (P.map (fun t => (t.1, t.2.1))).map (fun p => (p.1, fun j => (Sum.inl (p.2 j) : U ⊕ V))) := by
      rw [Bridge.map_comp_eq]
      exact congrArg (fun fn => P.map fn) (by funext t; exact Prod.ext rfl (by funext j; simp [hybridSlice, j.2]))
    have h2 : P.map (fun t => (t.1, t.2.1)) =
        (P.map (fun t => (t.1, hybridSlice n t.2.1 t.2.2))).map
          (fun p => (p.1, fun j => match p.2 j with
            | Sum.inl u => u
            | Sum.inr _ => Classical.choice (by
                by_contra h
                have : IsEmpty U := not_nonempty_iff.mp h
                have hsum := P.sum_one
                have : IsEmpty (M × (Fin n → U) × (Fin n → V)) := ⟨fun t => IsEmpty.false (t.2.1 j)⟩
                simp at hsum))) := by
      rw [Bridge.map_comp_eq]
      exact congrArg (fun fn => P.map fn) (by funext t; exact Prod.ext rfl (by funext j; simp [hybridSlice, j.2]))
    exact le_antisymm
      (by rw [h1]; exact Bridge.shannonEntropy_map_le _ _)
      (by rw [h2]; exact Bridge.shannonEntropy_map_le _ _)
  have hS0_2 : shannonEntropy (P.map (fun t => (t.1, hybridSlice 0 t.2.1 t.2.2))) =
      shannonEntropy (P.map (fun t => (t.1, t.2.2))) := by
    have h1 : P.map (fun t => (t.1, hybridSlice 0 t.2.1 t.2.2)) =
        (P.map (fun t => (t.1, t.2.2))).map (fun p => (p.1, fun j => (Sum.inr (p.2 j) : U ⊕ V))) := by
      rw [Bridge.map_comp_eq]
      exact congrArg (fun fn => P.map fn) (by funext t; exact Prod.ext rfl (by funext j; simp [hybridSlice]))
    have h2 : P.map (fun t => (t.1, t.2.2)) =
        (P.map (fun t => (t.1, hybridSlice 0 t.2.1 t.2.2))).map
          (fun p => (p.1, fun j => match p.2 j with
            | Sum.inr v => v
            | Sum.inl _ => Classical.choice (by
                by_contra h
                have : IsEmpty V := not_nonempty_iff.mp h
                have hsum := P.sum_one
                have : IsEmpty (M × (Fin n → U) × (Fin n → V)) := ⟨fun t => IsEmpty.false (t.2.2 j)⟩
                simp at hsum))) := by
      rw [Bridge.map_comp_eq]
      exact congrArg (fun fn => P.map fn) (by funext t; exact Prod.ext rfl (by funext j; simp [hybridSlice]))
    exact le_antisymm
      (by rw [h1]; exact Bridge.shannonEntropy_map_le _ _)
      (by rw [h2]; exact Bridge.shannonEntropy_map_le _ _)
  have hfst_eq : (P.map (fun t => (t.1, t.2.1))).fst = (P.map (fun t => (t.1, t.2.2))).fst := by
    classical
    refine probDist_eq_of_pmf_eq fun m => ?_
    simp only [ProbDist.fst, ProbDist.map]
    rw [Finset.sum_comm]
    symm; rw [Finset.sum_comm]; symm
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hm : t.1 = m
    · rw [Finset.sum_eq_single t.2.1, Finset.sum_eq_single t.2.2]
      · simp [hm]
      · intro v _ hv; simp [hv.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro u _ hu; simp [hu.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp [hm]
  have hsnd1 : (P.map (fun t => (t.1, t.2.1))).snd = P.map (fun t => t.2.1) := by
    classical
    cases h : (P.map (fun t => (t.1, t.2.1))).snd with | mk p1 _ _ =>
    congr 1; funext u
    have hp1 : p1 u = (P.map (fun t => (t.1, t.2.1))).snd.pmf u := by rw [h]
    rw [hp1]
    simp only [ProbDist.snd, ProbDist.map]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hu : t.2.1 = u
    · rw [if_pos hu, Finset.sum_eq_single t.1]
      · simp [hu]
      · intro m _ hm; simp [hm.symm]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg hu]; refine Finset.sum_eq_zero fun m _ => by simp [hu]
  have hsnd2 : (P.map (fun t => (t.1, t.2.2))).snd = P.map (fun t => t.2.2) := by
    classical
    cases h : (P.map (fun t => (t.1, t.2.2))).snd with | mk p1 _ _ =>
    congr 1; funext v
    have hp1 : p1 v = (P.map (fun t => (t.1, t.2.2))).snd.pmf v := by rw [h]
    rw [hp1]
    simp only [ProbDist.snd, ProbDist.map]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hv : t.2.2 = v
    · rw [if_pos hv, Finset.sum_eq_single t.1]
      · simp [hv]
      · intro m _ hm; simp [hm.symm]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [if_neg hv]; refine Finset.sum_eq_zero fun m _ => by simp [hv]
  dsimp only [S]
  rw [hSn_1, hSn_2, hS0_1, hS0_2]
  unfold mutualInfo
  rw [hfst_eq, hsnd1, hsnd2]
  ring

/-- **Unconditional hybrid identity:**
`∑_{i=1}^n (I(W_{uv, i}; U_i) - I(W_{uv, i}; V_i)) = Σ_U - Σ_V`. -/
theorem hybrid_totalCorr_identity {U V : Type*} [Fintype U] [Fintype V] {n : ℕ}
    (P : ProbDist ((Fin n → U) × (Fin n → V))) :
    (∑ i : Fin n,
      (mutualInfo (P.map (fun uv => (uv.1 i, hybridCtx i uv.1 uv.2))) -
       mutualInfo (P.map (fun uv => (uv.2 i, hybridCtx i uv.1 uv.2))))) =
    seqTotalCorr (P.map Prod.fst) - seqTotalCorr (P.map Prod.snd) := by
  let S : ℕ → ℝ := fun k => shannonEntropy (P.map (fun uv => hybridSlice k uv.1 uv.2))
  have hterm : ∀ i : Fin n,
      mutualInfo (P.map (fun uv => (uv.1 i, hybridCtx i uv.1 uv.2))) -
      mutualInfo (P.map (fun uv => (uv.2 i, hybridCtx i uv.1 uv.2))) =
      (shannonEntropy (P.map (fun uv => uv.1 i)) - shannonEntropy (P.map (fun uv => uv.2 i))) -
      (S (i.1 + 1) - S i.1) := by
    intro i
    unfold mutualInfo
    have hf1 : (P.map (fun uv => (uv.1 i, hybridCtx i uv.1 uv.2))).fst = P.map (fun uv => uv.1 i) := by
      classical
      cases h : (P.map (fun uv => (uv.1 i, hybridCtx i uv.1 uv.2))).fst with | mk p1 _ _ =>
      congr 1; funext u
      have hp1 : p1 u = (P.map (fun uv => (uv.1 i, hybridCtx i uv.1 uv.2))).fst.pmf u := by rw [h]
      rw [hp1]; simp only [ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun uv _ => ?_
      by_cases hu : uv.1 i = u
      · rw [if_pos hu, Finset.sum_eq_single (hybridCtx i uv.1 uv.2)]
        · simp [hu]
        · intro c _ hc; simp [hc.symm]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · rw [if_neg hu]; refine Finset.sum_eq_zero fun c _ => by simp [hu]
    have hf2 : (P.map (fun uv => (uv.2 i, hybridCtx i uv.1 uv.2))).fst = P.map (fun uv => uv.2 i) := by
      classical
      cases h : (P.map (fun uv => (uv.2 i, hybridCtx i uv.1 uv.2))).fst with | mk p1 _ _ =>
      congr 1; funext v
      have hp1 : p1 v = (P.map (fun uv => (uv.2 i, hybridCtx i uv.1 uv.2))).fst.pmf v := by rw [h]
      rw [hp1]; simp only [ProbDist.fst, ProbDist.map]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun uv _ => ?_
      by_cases hv : uv.2 i = v
      · rw [if_pos hv, Finset.sum_eq_single (hybridCtx i uv.1 uv.2)]
        · simp [hv]
        · intro c _ hc; simp [hc.symm]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · rw [if_neg hv]; refine Finset.sum_eq_zero fun c _ => by simp [hv]
    have hs_eq : (P.map (fun uv => (uv.1 i, hybridCtx i uv.1 uv.2))).snd =
        (P.map (fun uv => (uv.2 i, hybridCtx i uv.1 uv.2))).snd := by
      classical
      refine probDist_eq_of_pmf_eq fun c => ?_
      simp only [ProbDist.snd, ProbDist.map]
      rw [Finset.sum_comm]; symm; rw [Finset.sum_comm]; symm
      refine Finset.sum_congr rfl fun uv _ => ?_
      by_cases hc : hybridCtx i uv.1 uv.2 = c
      · rw [Finset.sum_eq_single (uv.1 i), Finset.sum_eq_single (uv.2 i)]
        · simp [hc]
        · intro v _ hv; simp [hv.symm]
        · intro h'; exact absurd (Finset.mem_univ _) h'
        · intro u _ hu; simp [hu.symm]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      · simp [hc]
    rw [hf1, hf2, hs_eq, entropy_pair_u_hybridCtx P i, entropy_pair_v_hybridCtx P i]
    dsimp only [S]; ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun k => S (k + 1) - S k) n, Finset.sum_range_sub S n]
  have hSn : S n = shannonEntropy (P.map Prod.fst) := by
    dsimp only [S]
    have h1 : P.map (fun uv => hybridSlice n uv.1 uv.2) =
        (P.map Prod.fst).map (fun u j => (Sum.inl (u j) : U ⊕ V)) := by
      rw [Bridge.map_comp_eq]; congr 1; funext uv; funext j; simp [hybridSlice, j.2]
    have h2 : P.map Prod.fst =
        (P.map (fun uv => hybridSlice n uv.1 uv.2)).map
          (fun s j => match s j with
            | Sum.inl u => u
            | Sum.inr _ => Classical.choice (by
                by_contra h
                haveI : IsEmpty U := not_nonempty_iff.mp h
                have hsum := P.sum_one
                have : IsEmpty ((Fin n → U) × (Fin n → V)) := ⟨fun uv => IsEmpty.false (uv.1 j)⟩
                simp [Fintype.sum_empty] at hsum)) := by
      rw [Bridge.map_comp_eq]; congr 1; funext uv; funext j; simp [hybridSlice, j.2]
    exact le_antisymm
      (by rw [h1]; exact Bridge.shannonEntropy_map_le _ _)
      (by rw [h2]; exact Bridge.shannonEntropy_map_le _ _)
  have hS0 : S 0 = shannonEntropy (P.map Prod.snd) := by
    dsimp only [S]
    have h1 : P.map (fun uv => hybridSlice 0 uv.1 uv.2) =
        (P.map Prod.snd).map (fun v j => (Sum.inr (v j) : U ⊕ V)) := by
      rw [Bridge.map_comp_eq]; exact congrArg (fun fn => P.map fn) (by funext uv j; simp [hybridSlice])
    have h2 : P.map Prod.snd =
        (P.map (fun uv => hybridSlice 0 uv.1 uv.2)).map
          (fun s j => match s j with
            | Sum.inr v => v
            | Sum.inl _ => Classical.choice (by
                by_contra h
                have : IsEmpty V := not_nonempty_iff.mp h
                have hsum := P.sum_one
                have : IsEmpty ((Fin n → U) × (Fin n → V)) := ⟨fun uv => IsEmpty.false (uv.2 j)⟩
                simp at hsum)) := by
      rw [Bridge.map_comp_eq]; exact congrArg (fun fn => P.map fn) (by funext uv j; simp [hybridSlice])
    exact le_antisymm
      (by rw [h1]; exact Bridge.shannonEntropy_map_le _ _)
      (by rw [h2]; exact Bridge.shannonEntropy_map_le _ _)
  rw [hSn, hS0]
  unfold seqTotalCorr
  simp only [Bridge.map_comp_eq, Function.comp_def]
  ring

/-! ### Flow Parameters, Specialization to `F_{G, K, λ}`, and Symmetry at `t = 1/2` -/

/-- Valid multi-auxiliary flow parameters on a finite node set `V` containing two distinguished
receivers `uY, uZ : V`, satisfying conditions (i) (`eq:flow_msg`) and (ii) (`eq:flow_bal`)
of Theorem 2 (`thm:flow_converse`). -/
structure FlowParams (V : Type*) [Fintype V] [DecidableEq V] (uY uZ : V) where
  mu : V → ℝ
  f : Fin 2 → V → V → ℝ
  s : Fin 2 → V → V → ℝ
  t : Fin 2 → V → V → ℝ
  g : Fin 2 → V → V → ℝ
  mu_nonneg : ∀ u, 0 ≤ mu u
  f_nonneg : ∀ r u v, 0 ≤ f r u v
  s_nonneg : ∀ r u v, 0 ≤ s r u v
  t_nonneg : ∀ r u v, 0 ≤ t r u v
  f_diag : ∀ r u, f r u u = 0
  s_diag : ∀ r u, s r u u = 0
  t_diag : ∀ r u, t r u u = 0
  g_diag : ∀ r u, g r u u = 0
  /-- Condition (i): Message-flow inequalities (`eq:flow_msg`). -/
  msg_flow : ∀ (r : Fin 2) (u : V),
    (if u = (if r = 0 then uY else uZ) then (1 : ℝ) else 0) ≤
      mu u + ∑ v : V, (f r u v + s r u v + t r v u - f r v u)
  /-- Condition (ii): Leftover balance (`eq:flow_bal`). -/
  leftover_bal : ∀ u : V,
    ∑ r : Fin 2, ∑ v : V, (g r v u - t r v u - g r u v - s r u v) ≤ mu u

/-- **Theorem 2, algebraic `n`-letter flow combination inequality:**
For any valid `FlowParams`, nonnegative `I(M_r; u^n)`, `Σ_u ≥ 0`, and quantities satisfying
the joint-sink, Csiszár-sum, and forward/backward edge-sink relations,
`I(M_1; Y^n) + I(M_2; Z^n)` is bounded above by the sum of single-letterized sink and edge terms
with all `Σ_u` terms eliminated! -/
theorem flow_algebraic_master {V : Type*} [Fintype V] [DecidableEq V] {uY uZ : V}
    (fp : FlowParams V uY uZ)
    (IM : Fin 2 → V → ℝ) (hIM_nn : ∀ r u, 0 ≤ IM r u)
    (Sigma : V → ℝ) (hSigma_nn : ∀ u, 0 ≤ Sigma u)
    (sinkSum : V → ℝ) (hsink : ∀ u, IM 0 u + IM 1 u ≤ sinkSum u - Sigma u)
    (edgeCsiszar : Fin 2 → V → V → ℝ)
    (hCsiszar : ∀ r u v,
      fp.f r u v * (IM r u - IM r v) = edgeCsiszar r u v + fp.g r u v * (Sigma v - Sigma u))
    (edgeFwd : Fin 2 → V → V → ℝ)
    (hFwd : ∀ r u v, fp.s r u v * IM r u ≤ edgeFwd r u v - fp.s r u v * Sigma u)
    (edgeBwd : Fin 2 → V → V → ℝ)
    (hBwd : ∀ r u v, fp.t r u v * IM r v ≤ edgeBwd r u v - fp.t r u v * Sigma v) :
    IM 0 uY + IM 1 uZ ≤
      (∑ u : V, fp.mu u * sinkSum u) +
      ∑ r : Fin 2, ∑ u : V, ∑ v : V, (edgeCsiszar r u v + edgeFwd r u v + edgeBwd r u v) := by
  -- Step 1: Message-flow inequality bounds IM 0 uY + IM 1 uZ
  have hstep1 : IM 0 uY + IM 1 uZ ≤
      ∑ r : Fin 2, ∑ u : V,
        (fp.mu u + ∑ v : V, (fp.f r u v + fp.s r u v + fp.t r v u - fp.f r v u)) * IM r u := by
    have h1 : IM 0 uY + IM 1 uZ =
        ∑ r : Fin 2, ∑ u : V, (if u = (if r = 0 then uY else uZ) then (1 : ℝ) else 0) * IM r u := by
      simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
    rw [h1]
    refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun u _ => ?_
    exact mul_le_mul_of_nonneg_right (fp.msg_flow r u) (hIM_nn r u)
  -- Step 2: Rearrange double sums by swapping (u, v) on the f(v, u) and t(v, u) terms
  have hrearr :
      (∑ r : Fin 2, ∑ u : V,
        (fp.mu u + ∑ v : V, (fp.f r u v + fp.s r u v + fp.t r v u - fp.f r v u)) * IM r u) =
      (∑ u : V, fp.mu u * (IM 0 u + IM 1 u)) +
      (∑ r : Fin 2, ∑ u : V, ∑ v : V,
        (fp.f r u v * (IM r u - IM r v) + fp.s r u v * IM r u + fp.t r u v * IM r v)) := by
    have hmu : (∑ r : Fin 2, ∑ u : V, fp.mu u * IM r u) = ∑ u : V, fp.mu u * (IM 0 u + IM 1 u) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => by simp [Fin.sum_univ_two]; ring
    have hedge : ∀ r : Fin 2,
        (∑ u : V, (∑ v : V, (fp.f r u v + fp.s r u v + fp.t r v u - fp.f r v u)) * IM r u) =
        ∑ u : V, ∑ v : V, (fp.f r u v * (IM r u - IM r v) + fp.s r u v * IM r u + fp.t r u v * IM r v) := by
      intro r
      have hL : (∑ u : V, (∑ v : V, (fp.f r u v + fp.s r u v + fp.t r v u - fp.f r v u)) * IM r u) =
          (∑ u : V, ∑ v : V, fp.f r u v * IM r u) + (∑ u : V, ∑ v : V, fp.s r u v * IM r u) +
          (∑ u : V, ∑ v : V, fp.t r v u * IM r u) - (∑ u : V, ∑ v : V, fp.f r v u * IM r u) := by
        simp_rw [Finset.sum_mul, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hR : (∑ u : V, ∑ v : V, (fp.f r u v * (IM r u - IM r v) + fp.s r u v * IM r u + fp.t r u v * IM r v)) =
          (∑ u : V, ∑ v : V, fp.f r u v * IM r u) - (∑ u : V, ∑ v : V, fp.f r u v * IM r v) +
          (∑ u : V, ∑ v : V, fp.s r u v * IM r u) + (∑ u : V, ∑ v : V, fp.t r u v * IM r v) := by
        simp_rw [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hswap_t : (∑ u : V, ∑ v : V, fp.t r v u * IM r u) = ∑ u : V, ∑ v : V, fp.t r u v * IM r v :=
        Finset.sum_comm
      have hswap_f : (∑ u : V, ∑ v : V, fp.f r v u * IM r u) = ∑ u : V, ∑ v : V, fp.f r u v * IM r v :=
        Finset.sum_comm
      rw [hL, hR, hswap_t, hswap_f]
      ring
    calc (∑ r : Fin 2, ∑ u : V,
            (fp.mu u + ∑ v : V, (fp.f r u v + fp.s r u v + fp.t r v u - fp.f r v u)) * IM r u)
        = (∑ r : Fin 2, ∑ u : V, fp.mu u * IM r u) +
          (∑ r : Fin 2, ∑ u : V, (∑ v : V, (fp.f r u v + fp.s r u v + fp.t r v u - fp.f r v u)) * IM r u) := by
            simp_rw [add_mul, Finset.sum_add_distrib]
      _ = (∑ u : V, fp.mu u * (IM 0 u + IM 1 u)) +
          (∑ r : Fin 2, ∑ u : V, ∑ v : V,
            (fp.f r u v * (IM r u - IM r v) + fp.s r u v * IM r u + fp.t r u v * IM r v)) := by
            rw [hmu]
            congr 1
            exact Finset.sum_congr rfl fun r _ => hedge r
  -- Step 3: Substitute joint-sink, Csiszár, forward, and backward bounds
  have hstep2 :
      (∑ u : V, fp.mu u * (IM 0 u + IM 1 u)) +
      (∑ r : Fin 2, ∑ u : V, ∑ v : V,
        (fp.f r u v * (IM r u - IM r v) + fp.s r u v * IM r u + fp.t r u v * IM r v)) ≤
      (∑ u : V, fp.mu u * (sinkSum u - Sigma u)) +
      (∑ r : Fin 2, ∑ u : V, ∑ v : V,
        ((edgeCsiszar r u v + fp.g r u v * (Sigma v - Sigma u)) +
         (edgeFwd r u v - fp.s r u v * Sigma u) +
         (edgeBwd r u v - fp.t r u v * Sigma v))) := by
    refine add_le_add ?_ ?_
    · exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hsink u) (fp.mu_nonneg u)
    · refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      have h1 := hCsiszar r u v
      have h2 := hFwd r u v
      have h3 := hBwd r u v
      linarith
  -- Step 4: Collect Sigma_u terms and apply leftover balance (≤ 0)
  have hsigma_le :
      (∑ u : V, fp.mu u * (-Sigma u)) +
      (∑ r : Fin 2, ∑ u : V, ∑ v : V,
        (fp.g r u v * (Sigma v - Sigma u) - fp.s r u v * Sigma u - fp.t r u v * Sigma v)) ≤ 0 := by
    have hcollect :
        (∑ u : V, fp.mu u * (-Sigma u)) +
        (∑ r : Fin 2, ∑ u : V, ∑ v : V,
          (fp.g r u v * (Sigma v - Sigma u) - fp.s r u v * Sigma u - fp.t r u v * Sigma v)) =
        ∑ u : V, ((∑ r : Fin 2, ∑ v : V, (fp.g r v u - fp.t r v u - fp.g r u v - fp.s r u v)) - fp.mu u) * Sigma u := by
      have h1 : ∀ r : Fin 2,
          (∑ u : V, ∑ v : V, (fp.g r u v * (Sigma v - Sigma u) - fp.s r u v * Sigma u - fp.t r u v * Sigma v)) =
          ∑ u : V, (∑ v : V, (fp.g r v u - fp.t r v u - fp.g r u v - fp.s r u v)) * Sigma u := by
        intro r
        have hL : (∑ u : V, ∑ v : V, (fp.g r u v * (Sigma v - Sigma u) - fp.s r u v * Sigma u - fp.t r u v * Sigma v)) =
            (∑ u : V, ∑ v : V, fp.g r u v * Sigma v) - (∑ u : V, ∑ v : V, fp.g r u v * Sigma u) -
            (∑ u : V, ∑ v : V, fp.s r u v * Sigma u) - (∑ u : V, ∑ v : V, fp.t r u v * Sigma v) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        have hR : (∑ u : V, (∑ v : V, (fp.g r v u - fp.t r v u - fp.g r u v - fp.s r u v)) * Sigma u) =
            (∑ u : V, ∑ v : V, fp.g r v u * Sigma u) - (∑ u : V, ∑ v : V, fp.t r v u * Sigma u) -
            (∑ u : V, ∑ v : V, fp.g r u v * Sigma u) - (∑ u : V, ∑ v : V, fp.s r u v * Sigma u) := by
          simp_rw [Finset.sum_mul, sub_mul, Finset.sum_sub_distrib]
        have hsg : (∑ u : V, ∑ v : V, fp.g r u v * Sigma v) = ∑ u : V, ∑ v : V, fp.g r v u * Sigma u :=
          Finset.sum_comm
        have hst : (∑ u : V, ∑ v : V, fp.t r u v * Sigma v) = ∑ u : V, ∑ v : V, fp.t r v u * Sigma u :=
          Finset.sum_comm
        rw [hL, hR, hsg, hst]
        ring
      simp_rw [h1]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun r u => (∑ v : V, (fp.g r v u - fp.t r v u - fp.g r u v - fp.s r u v)) * Sigma u)]
      simp_rw [← Finset.sum_mul]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hcollect]
    refine Finset.sum_nonpos fun u _ => ?_
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [fp.leftover_bal u]) (hSigma_nn u)
  -- Combine Steps 1-4
  have hsplit :
      (∑ u : V, fp.mu u * (sinkSum u - Sigma u)) +
      (∑ r : Fin 2, ∑ u : V, ∑ v : V,
        ((edgeCsiszar r u v + fp.g r u v * (Sigma v - Sigma u)) +
         (edgeFwd r u v - fp.s r u v * Sigma u) +
         (edgeBwd r u v - fp.t r u v * Sigma v))) =
      ((∑ u : V, fp.mu u * sinkSum u) +
       ∑ r : Fin 2, ∑ u : V, ∑ v : V, (edgeCsiszar r u v + edgeFwd r u v + edgeBwd r u v)) +
      ((∑ u : V, fp.mu u * (-Sigma u)) +
       (∑ r : Fin 2, ∑ u : V, ∑ v : V,
         (fp.g r u v * (Sigma v - Sigma u) - fp.s r u v * Sigma u - fp.t r u v * Sigma v))) := by
    have hs1 : (∑ u : V, fp.mu u * (sinkSum u - Sigma u)) =
        (∑ u : V, fp.mu u * sinkSum u) + (∑ u : V, fp.mu u * (-Sigma u)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun u _ => by ring
    have hs2 : (∑ r : Fin 2, ∑ u : V, ∑ v : V,
        ((edgeCsiszar r u v + fp.g r u v * (Sigma v - Sigma u)) +
         (edgeFwd r u v - fp.s r u v * Sigma u) +
         (edgeBwd r u v - fp.t r u v * Sigma v))) =
        (∑ r : Fin 2, ∑ u : V, ∑ v : V, (edgeCsiszar r u v + edgeFwd r u v + edgeBwd r u v)) +
        (∑ r : Fin 2, ∑ u : V, ∑ v : V,
          (fp.g r u v * (Sigma v - Sigma u) - fp.s r u v * Sigma u - fp.t r u v * Sigma v)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    rw [hs1, hs2]; ring
  linarith

/-- The 4-node `{Y, Z, G, K}` vertex set for the specialization of Theorem 2 to `F_{G, K, λ}`. -/
inductive TwoAuxNode
  | Y | Z | G | K
  deriving DecidableEq

instance : Fintype TwoAuxNode where
  elems := {.Y, .Z, .G, .K}
  complete x := by cases x <;> simp

/-- **Theorem 2, specialization to `F_{G, K, λ}` (`eq:fgk_lam_converse`):**
For any `λ ∈ [0, 1]`, the parameter choice
`μ_G = μ_K = (1 - λ)/2`, `f_1(Y, G) = f_2(Z, K) = 1`, `g_1(Y, G) = g_2(Z, K) = (1 + λ)/2`,
`f_1(G, K) = g_1(G, K) = f_2(K, G) = g_2(K, G) = (1 - λ)/2`, `s_1(G, K) = s_2(K, G) = λ`
(all others `0`) satisfies conditions (i) and (ii) of `FlowParams` identically. -/
noncomputable def twoAuxFlowParams (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    FlowParams TwoAuxNode TwoAuxNode.Y TwoAuxNode.Z where
  mu u := match u with | .G => (1 - lam) / 2 | .K => (1 - lam) / 2 | _ => 0
  f r u v :=
    if r = 0 then
      match u, v with
      | .Y, .G => 1
      | .G, .K => (1 - lam) / 2
      | _, _ => 0
    else
      match u, v with
      | .Z, .K => 1
      | .K, .G => (1 - lam) / 2
      | _, _ => 0
  s r u v :=
    if r = 0 then (match u, v with | .G, .K => lam | _, _ => 0)
    else (match u, v with | .K, .G => lam | _, _ => 0)
  t _ _ _ := 0
  g r u v :=
    if r = 0 then
      match u, v with
      | .Y, .G => (1 + lam) / 2
      | .G, .K => (1 - lam) / 2
      | _, _ => 0
    else
      match u, v with
      | .Z, .K => (1 + lam) / 2
      | .K, .G => (1 - lam) / 2
      | _, _ => 0
  mu_nonneg u := by cases u <;> simp <;> linarith
  f_nonneg r u v := by fin_cases r <;> cases u <;> cases v <;> simp <;> linarith
  s_nonneg r u v := by fin_cases r <;> cases u <;> cases v <;> simp <;> linarith
  t_nonneg _ _ _ := le_rfl
  f_diag r u := by fin_cases r <;> cases u <;> simp
  s_diag r u := by fin_cases r <;> cases u <;> simp
  t_diag _ _ := rfl
  g_diag r u := by fin_cases r <;> cases u <;> simp
  msg_flow r u := by
    have hsum : ∀ (h : TwoAuxNode → ℝ),
        ∑ v : TwoAuxNode, h v = h .Y + h .Z + h .G + h .K := fun h => by
      have : (Finset.univ : Finset TwoAuxNode) = {.Y, .Z, .G, .K} := by decide
      rw [this]; simp [add_assoc]
    fin_cases r <;> cases u <;> simp only [hsum] <;> norm_num <;> linarith
  leftover_bal u := by
    have hsum : ∀ (h : TwoAuxNode → ℝ),
        ∑ v : TwoAuxNode, h v = h .Y + h .Z + h .G + h .K := fun h => by
      have : (Finset.univ : Finset TwoAuxNode) = {.Y, .Z, .G, .K} := by decide
      rw [this]; simp [add_assoc]
    cases u <;> simp only [Fin.sum_univ_two, hsum] <;> norm_num <;> linarith

/-- Concavity of `F_{G, K, λ}` in the input prior, inheriting concavity of both receiver
mutual informations. -/
theorem funcFGKlam_mix_le {k : ℕ} (IY IZ : ProbDist (BoolVec k) → ℝ)
    (hIY_ab : BddAbove (Set.range IY)) (hIY_bl : BddBelow (Set.range IY))
    (hIZ_ab : BddAbove (Set.range IZ)) (hIZ_bl : BddBelow (Set.range IZ))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (νG νK : BlackwellMeasure k)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (p q : ProbDist (BoolVec k))
    (hY : α * IY p + (1 - α) * IY q ≤ IY (ProbDist.mix α hα0 hα1 p q))
    (hZ : α * IZ p + (1 - α) * IZ q ≤ IZ (ProbDist.mix α hα0 hα1 p q)) :
    α * funcFGKlam IY IZ lam νG νK p + (1 - α) * funcFGKlam IY IZ lam νG νK q ≤
      funcFGKlam IY IZ lam νG νK (ProbDist.mix α hα0 hα1 p q) := by
  have hm : 0 ≤ (1 - lam) / 2 := by linarith
  have hp : 0 ≤ (1 + lam) / 2 := by linarith
  have hbdd_G : BddAbove (Set.range (fun q => ((1 - lam) / 2) * (IY q - blackwellMI νG q) +
      concaveEnv (fun r => blackwellMI νG r - IY r) q)) := by
    obtain ⟨M1, hM1⟩ := bddAbove_sub_of_bdd hIY_ab (blackwellMI_bddBelow νG)
    obtain ⟨M2, hM2⟩ := concaveEnv_bddAbove (bddAbove_sub_of_bdd (blackwellMI_bddAbove νG) hIY_bl)
    exact ⟨((1 - lam) / 2) * M1 + M2, by
      rintro _ ⟨q, rfl⟩
      exact add_le_add (mul_le_mul_of_nonneg_left (hM1 ⟨q, rfl⟩) hm) (hM2 ⟨q, rfl⟩)⟩
  have hbdd_K : BddAbove (Set.range (fun q => ((1 - lam) / 2) * (IZ q - blackwellMI νK q) +
      concaveEnv (fun r => blackwellMI νK r - IZ r) q)) := by
    obtain ⟨M1, hM1⟩ := bddAbove_sub_of_bdd hIZ_ab (blackwellMI_bddBelow νK)
    obtain ⟨M2, hM2⟩ := concaveEnv_bddAbove (bddAbove_sub_of_bdd (blackwellMI_bddAbove νK) hIZ_bl)
    exact ⟨((1 - lam) / 2) * M1 + M2, by
      rintro _ ⟨q, rfl⟩
      exact add_le_add (mul_le_mul_of_nonneg_left (hM1 ⟨q, rfl⟩) hm) (hM2 ⟨q, rfl⟩)⟩
  have hbdd_KG : BddAbove (Set.range (fun q => ((1 - lam) / 2) * blackwellMI νK q -
      ((1 + lam) / 2) * blackwellMI νG q)) :=
    ⟨((1 - lam) / 2) * (2 : ℝ) ^ k, by
      rintro _ ⟨q, rfl⟩
      exact (sub_le_self _ (mul_nonneg hp (blackwellMI_nonneg νG q))).trans
        (mul_le_mul_of_nonneg_left (blackwellMI_le νK q) hm)⟩
  have hbdd_GK : BddAbove (Set.range (fun q => ((1 - lam) / 2) * blackwellMI νG q -
      ((1 + lam) / 2) * blackwellMI νK q)) :=
    ⟨((1 - lam) / 2) * (2 : ℝ) ^ k, by
      rintro _ ⟨q, rfl⟩
      exact (sub_le_self _ (mul_nonneg hp (blackwellMI_nonneg νK q))).trans
        (mul_le_mul_of_nonneg_left (blackwellMI_le νG q) hm)⟩
  have hc1 := concaveEnv_concave hbdd_G hα0 hα1 p q
  have hc2 := concaveEnv_concave hbdd_K hα0 hα1 p q
  have hc3 := concaveEnv_concave hbdd_KG hα0 hα1 p q
  have hc4 := concaveEnv_concave hbdd_GK hα0 hα1 p q
  have hYZ := mul_le_mul_of_nonneg_left (add_le_add hY hZ) hp
  unfold funcFGKlam
  nlinarith only [hYZ, hc1, hc2, hc3, hc4]

/-- Input complementation preserves `F_{G, K, λ}` when both receiver and auxiliary legs
are paired by the skew symmetry. -/
theorem funcFGKlam_skew_symm (IY IZ : ProbDist (BoolVec 1) → ℝ)
    (hskew : ∀ p, IZ p = IY (p.map (fun x i => !(x i))))
    (lam : ℝ) (νG νK : BlackwellMeasure 1)
    (hmirror : ∀ p, blackwellMI νK p = blackwellMI νG (p.map (fun x i => !(x i))))
    (p : ProbDist (BoolVec 1)) :
    funcFGKlam IY IZ lam νG νK (p.map (fun x i => !(x i))) = funcFGKlam IY IZ lam νG νK p := by
  let flip : BoolVec 1 ≃ BoolVec 1 :=
    { toFun := fun x i => !(x i)
      invFun := fun x i => !(x i)
      left_inv := fun x => funext fun i => Bool.not_not (x i)
      right_inv := fun x => funext fun i => Bool.not_not (x i) }
  have hflip_inv : ∀ q : ProbDist (BoolVec 1), (q.map flip).map flip = q := by
    intro q; rw [Bridge.map_comp_eq]
    have : (flip ∘ flip) = id := funext fun x => funext fun i => Bool.not_not (x i)
    rw [this]
    classical
    refine probDist_eq_of_pmf_eq fun x => ?_
    unfold ProbDist.map; dsimp only
    rw [Finset.sum_eq_single x]
    · simp
    · intro a _ ha; exact if_neg ha
    · intro h'; exact absurd (Finset.mem_univ _) h'
  change funcFGKlam IY IZ lam νG νK (p.map flip) = funcFGKlam IY IZ lam νG νK p
  have hskew' : ∀ q, IZ q = IY (q.map flip) := hskew
  have hmirror' : ∀ q, blackwellMI νK q = blackwellMI νG (q.map flip) := hmirror
  unfold funcFGKlam
  dsimp only
  have hIY' : IY (p.map flip) = IZ p := (hskew' p).symm
  have hIZ' : IZ (p.map flip) = IY p := by rw [hskew', hflip_inv]
  have h1 : concaveEnv (fun q => ((1 - lam) / 2) * (IY q - blackwellMI νG q) +
        concaveEnv (fun r => blackwellMI νG r - IY r) q) (p.map flip) =
      concaveEnv (fun q => ((1 - lam) / 2) * (IZ q - blackwellMI νK q) +
        concaveEnv (fun r => blackwellMI νK r - IZ r) q) p := by
    rw [← concaveEnv_map_equiv flip]
    congr 1; funext q
    rw [← concaveEnv_map_equiv flip]
    have hsub : (fun r => blackwellMI νG (r.map flip) - IY (r.map flip)) =
        (fun r => blackwellMI νK r - IZ r) := by
      funext r; rw [hmirror' r, hskew' r]
    rw [hsub, ← hmirror' q, ← hskew' q]
  have h2 : concaveEnv (fun q => ((1 - lam) / 2) * (IZ q - blackwellMI νK q) +
        concaveEnv (fun r => blackwellMI νK r - IZ r) q) (p.map flip) =
      concaveEnv (fun q => ((1 - lam) / 2) * (IY q - blackwellMI νG q) +
        concaveEnv (fun r => blackwellMI νG r - IY r) q) p := by
    rw [← concaveEnv_map_equiv flip]
    congr 1; funext q
    rw [← concaveEnv_map_equiv flip]
    have hsub : (fun r => blackwellMI νK (r.map flip) - IZ (r.map flip)) =
        (fun r => blackwellMI νG r - IY r) := by
      funext r; rw [hmirror', hskew', hflip_inv]
    rw [hsub, hmirror', hskew', hflip_inv]
  have h3 : concaveEnv (fun q => ((1 - lam) / 2) * blackwellMI νK q -
        ((1 + lam) / 2) * blackwellMI νG q) (p.map flip) =
      concaveEnv (fun q => ((1 - lam) / 2) * blackwellMI νG q -
        ((1 + lam) / 2) * blackwellMI νK q) p := by
    rw [← concaveEnv_map_equiv flip]
    congr 1; funext q
    rw [hmirror', hflip_inv, ← hmirror' q]
  have h4 : concaveEnv (fun q => ((1 - lam) / 2) * blackwellMI νG q -
        ((1 + lam) / 2) * blackwellMI νK q) (p.map flip) =
      concaveEnv (fun q => ((1 - lam) / 2) * blackwellMI νK q -
        ((1 + lam) / 2) * blackwellMI νG q) p := by
    rw [← concaveEnv_map_equiv flip]
    congr 1; funext q
    rw [hmirror', hflip_inv, ← hmirror' q]
  rw [hIY', hIZ', h1, h2, h3, h4]
  ring

/-- **Theorem 2, concavity and symmetry of `F_{G, \bar G, λ}` at `t = 1/2`:**
For any skew-symmetric binary-input channel (`IY(1-t) = IZ(t)`) and mirror auxiliary pair
(`IK(t) = IG(1-t)`), the functional `F_{G, \bar G, λ}` is concave and symmetric on `ProbDist Bool`,
so `max_{p ∈ ProbDist Bool} F_{G, \bar G, λ}(p) = F_{G, \bar G, λ}(Bern(1/2))`. -/
theorem funcFGKlam_le_uniform_of_skew_mirror
    (IY IZ : ProbDist (BoolVec 1) → ℝ)
    (hIY_ab : BddAbove (Set.range IY)) (hIY_bl : BddBelow (Set.range IY))
    (hIZ_ab : BddAbove (Set.range IZ)) (hIZ_bl : BddBelow (Set.range IZ))
    (hIY_conc : ∀ p₁ p₂, (1 / 2 : ℝ) * IY p₁ + (1 / 2 : ℝ) * IY p₂ ≤
      IY (ProbDist.mix (1 / 2) (by norm_num) (by norm_num) p₁ p₂))
    (hIZ_conc : ∀ p₁ p₂, (1 / 2 : ℝ) * IZ p₁ + (1 / 2 : ℝ) * IZ p₂ ≤
      IZ (ProbDist.mix (1 / 2) (by norm_num) (by norm_num) p₁ p₂))
    (hskew : ∀ p, IZ p = IY (p.map (fun x i => !(x i))))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (νG νK : BlackwellMeasure 1)
    (hmirror : ∀ p, blackwellMI νK p = blackwellMI νG (p.map (fun x i => !(x i))))
    (p : ProbDist (BoolVec 1)) :
    funcFGKlam IY IZ lam νG νK p ≤ funcFGKlam IY IZ lam νG νK ProbDist.uniform := by
  let flip : BoolVec 1 ≃ BoolVec 1 :=
    { toFun := fun x i => !(x i)
      invFun := fun x i => !(x i)
      left_inv := fun x => funext fun i => Bool.not_not (x i)
      right_inv := fun x => funext fun i => Bool.not_not (x i) }
  -- Mix (1/2) p + (1/2) (p.map flip) = ProbDist.uniform
  have hmix_unif : ProbDist.mix (1 / 2) (by norm_num) (by norm_num) p (p.map flip) =
      ProbDist.uniform := by
    classical
    refine probDist_eq_of_pmf_eq fun x => ?_
    have hflip_pmf : (p.map flip).pmf x = p.pmf (flip x) := by
      unfold ProbDist.map; dsimp only
      rw [Finset.sum_eq_single (flip x)]
      · simp [flip]
      · intro a _ ha; rw [ite_eq_right]; intro h'; exact ha (by rw [← h']; funext i; simp [flip])
      · intro h'; exact absurd (Finset.mem_univ _) h'
    simp only [ProbDist.mix, ProbDist.uniform, hflip_pmf, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one, Nat.cast_ofNat]
    have hsum : p.pmf x + p.pmf (flip x) = 1 := by
      have hs := p.sum_one
      have hcard : (Finset.univ : Finset (BoolVec 1)) = {x, flip x} := by
        ext y; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        by_cases hy : y 0 = x 0
        · left; funext i; fin_cases i; exact hy
        · right; funext i; fin_cases i; simp only [flip]
          cases hy0 : y 0 <;> cases hx0 : x 0 <;> simp_all
      have hne : x ≠ flip x := by
        intro h'; have := congrFun h' 0; simp [flip] at this
      rw [hcard, Finset.sum_pair hne] at hs
      exact hs
    linarith
  -- Apply concavity of each term of funcFGKlam
  have havg := funcFGKlam_mix_le IY IZ hIY_ab hIY_bl hIZ_ab hIZ_bl hlam0 hlam1 νG νK
    (α := 1 / 2) (by norm_num) (by norm_num) p (p.map flip)
    (by simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hIY_conc p (p.map flip))
    (by simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] using hIZ_conc p (p.map flip))
  have hsymm : funcFGKlam IY IZ lam νG νK (p.map flip) = funcFGKlam IY IZ lam νG νK p :=
    funcFGKlam_skew_symm IY IZ hskew lam νG νK hmirror p
  rw [hmix_unif, hsymm] at havg
  linarith

/-- The mirror-pair maximum in Theorem 2 is attained at the uniform input. -/
theorem funcFGKlam_uniform_isGreatest_of_skew_mirror
    (IY IZ : ProbDist (BoolVec 1) → ℝ)
    (hIY_ab : BddAbove (Set.range IY)) (hIY_bl : BddBelow (Set.range IY))
    (hIZ_ab : BddAbove (Set.range IZ)) (hIZ_bl : BddBelow (Set.range IZ))
    (hIY_conc : ∀ p₁ p₂, (1 / 2 : ℝ) * IY p₁ + (1 / 2 : ℝ) * IY p₂ ≤
      IY (ProbDist.mix (1 / 2) (by norm_num) (by norm_num) p₁ p₂))
    (hIZ_conc : ∀ p₁ p₂, (1 / 2 : ℝ) * IZ p₁ + (1 / 2 : ℝ) * IZ p₂ ≤
      IZ (ProbDist.mix (1 / 2) (by norm_num) (by norm_num) p₁ p₂))
    (hskew : ∀ p, IZ p = IY (p.map (fun x i => !(x i))))
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (νG νK : BlackwellMeasure 1)
    (hmirror : ∀ p, blackwellMI νK p = blackwellMI νG (p.map (fun x i => !(x i)))) :
    IsGreatest (Set.range (funcFGKlam IY IZ lam νG νK)) (funcFGKlam IY IZ lam νG νK ProbDist.uniform) := by
  refine ⟨⟨ProbDist.uniform, rfl⟩, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact funcFGKlam_le_uniform_of_skew_mirror IY IZ hIY_ab hIY_bl hIZ_ab hIZ_bl hIY_conc hIZ_conc
    hskew hlam0 hlam1 νG νK hmirror p

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.csiszar_sum_identity,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.hybrid_totalCorr_identity,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.flow_algebraic_master,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.twoAuxFlowParams,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.funcFGKlam_uniform_isGreatest_of_skew_mirror] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
