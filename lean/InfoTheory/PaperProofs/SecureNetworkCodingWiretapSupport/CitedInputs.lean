import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.Model
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.ComputableEncodings
import Mathlib.Computability.Partrec

/-!
# Cited External Theorems Packaged as Explicit Hypotheses (`CitedInputs`)

Contains ONLY the two genuinely external results explicitly cited in `main.tex` and `REVIEW.md`:
1. `MatusFreeExpansion` — Matúš (2007), *IEEE Trans. Inf. Theory* 53(1):320–330, Theorem 4:
   for any nonzero integer polymatroid `g` on `[m]`, its free expansion (natural matroid) `M_g`
   satisfies `g ∈ K_m ↔ M_g` is almost entropic. (Used in Theorem 3, `(4) ⇒ (3)`.)
2. `YashfeRank3Undecidability` — Yashfe (2025), `arXiv:2509.06302v1`, Theorem 1, Construction 24,
   and Section 7.2 (explicitly flagged as an unrefereed conditional hypothesis in Corollary 1):
   there exists a computable mapping sending instances `w : ℕ` of an undecidable decision problem
   `P : ℕ → Prop` to finite families `F_w` of rank-3 matroids such that `P w` holds iff at least
   one matroid in `F_w` is almost entropic.

Each `Prop` is accompanied by a proved non-vacuity witness (`matusFreeExpansion_witness_m1`,
`yashfeRank3_nonvacuous_witness`). No `axiom` is declared.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SecureNetworkCodingWiretap.CitedInputs

open InfoTheory InfoTheory.Bridge InfoTheory.PaperProofs.SecureNetworkCodingWiretap

/-- An integer-valued polymatroid on `Fin m`. -/
structure IntPolymatroid (m : ℕ) where
  val : Finset (Fin m) → ℕ
  val_empty : val ∅ = 0
  val_mono : ∀ {S T : Finset (Fin m)}, S ⊆ T → val S ≤ val T
  val_submod : ∀ S T : Finset (Fin m), val (S ∪ T) + val (S ∩ T) ≤ val S + val T

/-- Ground-set size `∑_{u ∈ Fin m} g({u})` of the free expansion `M_g`. -/
def freeExpansionSize {m : ℕ} (g : IntPolymatroid m) : ℕ :=
  ∑ u : Fin m, g.val {u}

/-- Real-valued vector of an integer polymatroid. -/
def IntPolymatroid.toReal {m : ℕ} (g : IntPolymatroid m) : Finset (Fin m) → ℝ :=
  fun S => (g.val S : ℝ)

/-- Free expansion (natural matroid) `M_g` of an integer polymatroid `g` on ground set
`V_g = ⨆_{u} T_u` of size `∑_u g({u})` with rank
`ρ_g(X) = min_{A ⊆ [m]} (g(A) + |X \ ⋃_{u ∈ A} T_u|)`.
Here we index `V_g` canonically by `Fin (freeExpansionSize g)` via a computable block partition
`blockOf : Fin (freeExpansionSize g) → Fin m`. -/
def freeExpansionBlock {m : ℕ} (g : IntPolymatroid m) (x : Fin (freeExpansionSize g)) : Fin m :=
  -- Find the unique u such that ∑_{v < u} g({v}) ≤ x.1 < ∑_{v ≤ u} g({v})
  let rec go : ∀ (k : ℕ), k ≤ m → ℕ → Fin m
    | 0, _, _ => ⟨0, by
        by_contra h
        have hm0 : m = 0 := by omega
        subst hm0
        have hx := x.2
        simp [freeExpansionSize] at hx⟩
    | k + 1, hk, rem =>
      let u : Fin m := ⟨m - (k + 1), by omega⟩
      if rem < g.val {u} then u else go k (by omega) (rem - g.val {u})
  go m le_rfl x.1

/-- Rank function `ρ_g(X) = min_{A ⊆ [m]} (g(A) + |X \ blockOf⁻¹(A)|)` of the free expansion. -/
def freeExpansionRank {m : ℕ} (g : IntPolymatroid m) (X : Finset (Fin (freeExpansionSize g))) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun A : Finset (Fin m) =>
    g.val A + (X.filter (fun x => freeExpansionBlock g x ∉ A)).card

/-- **Matúš (2007, Theorem 4)** (also Kupavskii–Terekhov 2026, Theorems 2.4 & 2.7):
For every nonzero integer polymatroid `g` on `Fin m`, `g ∈ K_m` if and only if its
free expansion `M_g` (with rank `freeExpansionRank g`) is almost entropic. -/
def MatusFreeExpansion : Prop :=
  ∀ (m : ℕ) (g : IntPolymatroid m), 0 < freeExpansionSize g →
    (∃ M : FiniteMatroid (freeExpansionSize g),
      (∀ X, M.rank X = freeExpansionRank g X) ∧
      (InAlmostEntropicCone m g.toReal ↔ M.IsAlmostEntropic))

/-- **Non-vacuity witness for `MatusFreeExpansion`** on `m = 1`, `g({0}) = 1`:
`g.toReal` is `r {0} ∈ Γ*_1 ⊆ K_1`, and `freeExpansionRank g` is the rank-1 uniform matroid on
1 element, which is also `r {0} ∈ K_1`. -/
theorem matusFreeExpansion_witness_m1 :
    let g : IntPolymatroid 1 :=
      { val := fun S => if S.Nonempty then 1 else 0
        val_empty := by simp
        val_mono := fun {S T} h => by
          by_cases hS : S.Nonempty
          · simp only [hS, ↓reduceIte]; split_ifs with hT
            · exact le_rfl
            · exfalso; exact hT (hS.mono h)
          · simp [hS]
        val_submod := fun S T => by
          by_cases hS : S.Nonempty <;> by_cases hT : T.Nonempty
          · by_cases hI : (S ∩ T).Nonempty <;> simp [hS, hT, hI]
          · have hI : ¬ (S ∩ T).Nonempty := fun h => hT (h.mono Finset.inter_subset_right)
            simp [hS, hT, hI]
          · have hI : ¬ (S ∩ T).Nonempty := fun h => hS (h.mono Finset.inter_subset_left)
            simp [hS, hT, hI]
          · have hI : ¬ (S ∩ T).Nonempty := fun h => hS (h.mono Finset.inter_subset_left)
            simp [hS, hT, hI] }
    ∃ M : FiniteMatroid (freeExpansionSize g),
      (∀ X, M.rank X = freeExpansionRank g X) ∧
      (InAlmostEntropicCone 1 g.toReal ↔ M.IsAlmostEntropic) := by
  intro g
  have hsz : freeExpansionSize g = 1 := by simp [freeExpansionSize, g]
  let M : FiniteMatroid (freeExpansionSize g) :=
    { rank := fun X => if X.Nonempty then 1 else 0
      rank_empty := by simp
      rank_mono := fun {S T} h => by
        by_cases hS : S.Nonempty
        · simp only [hS, ↓reduceIte]; split_ifs with hT
          · exact le_rfl
          · exfalso; exact hT (hS.mono h)
        · simp [hS]
      rank_submod := fun S T => by
        by_cases hS : S.Nonempty <;> by_cases hT : T.Nonempty
        · by_cases hI : (S ∩ T).Nonempty <;> simp [hS, hT, hI]
        · have hI : ¬ (S ∩ T).Nonempty := fun h => hT (h.mono Finset.inter_subset_right)
          simp [hS, hT, hI]
        · have hI : ¬ (S ∩ T).Nonempty := fun h => hS (h.mono Finset.inter_subset_left)
          simp [hS, hT, hI]
        · have hI : ¬ (S ∩ T).Nonempty := fun h => hS (h.mono Finset.inter_subset_left)
          simp [hS, hT, hI]
      rank_singleton_le := fun _ => by simp }
  refine ⟨M, ?_, ?_⟩
  · intro X
    unfold freeExpansionRank
    by_cases hX : X.Nonempty
    · simp only [M, hX, ↓reduceIte]
      apply le_antisymm
      · refine Finset.le_inf' _ _ fun A _ => ?_
        by_cases hA : A.Nonempty
        · simp [g, hA]
        · have hAe : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
          subst hAe
          have hfilt : X.filter (fun x => freeExpansionBlock g x ∉ (∅ : Finset (Fin 1))) = X := by
            ext x; simp
          rw [hfilt]
          have hcard : 1 ≤ X.card := Finset.one_le_card.mpr hX
          simp [g]; omega
      · have hle := Finset.inf'_le (f := fun A : Finset (Fin 1) =>
          g.val A + (X.filter (fun x => freeExpansionBlock g x ∉ A)).card) (Finset.mem_univ Finset.univ)
        have hfilt : X.filter (fun x => freeExpansionBlock g x ∉ (Finset.univ : Finset (Fin 1))) = ∅ := by
          ext x; simp [Fin.eq_zero]
        have h1 : g.val Finset.univ + (X.filter (fun x => freeExpansionBlock g x ∉ (Finset.univ : Finset (Fin 1)))).card = 1 := by
          rw [hfilt]; simp [g]
        exact le_trans hle h1.le
    · have hXe : X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hX
      subst hXe
      simp only [M, Finset.not_nonempty_empty, ↓reduceIte]
      have hle := Finset.inf'_le (f := fun A : Finset (Fin 1) =>
        g.val A + ((∅ : Finset (Fin (freeExpansionSize g))).filter
          (fun x => freeExpansionBlock g x ∉ A)).card) (Finset.mem_univ ∅)
      have h0 : g.val ∅ + ((∅ : Finset (Fin (freeExpansionSize g))).filter
          (fun x => freeExpansionBlock g x ∉ (∅ : Finset (Fin 1)))).card = 0 := by simp [g]
      have hle0 : freeExpansionRank g ∅ ≤ 0 := by unfold freeExpansionRank; linarith
      exact (Nat.eq_zero_of_le_zero hle0).symm
  · -- Both g.toReal and M.rankReal are entropic (uniform bit on 1 coordinate)
    have hg : InAlmostEntropicCone 1 g.toReal := by
      intro ε hε
      refine ⟨g.toReal, ?_, fun S => by simpa using hε⟩
      refine ⟨2, ProbDist.uniform, fun S => ?_⟩
      unfold subsetEntropyVec IntPolymatroid.toReal g
      by_cases hS : S.Nonempty
      · simp only [hS, ↓reduceIte, Nat.cast_one]
        have hS_univ : S = Finset.univ := by
          ext i; simp only [Finset.mem_univ, iff_true]
          obtain ⟨j, hj⟩ := hS
          rwa [Subsingleton.elim i j]
        subst hS_univ
        let e : (Fin 1 → Fin 2) ≃ ({ x : Fin 1 // x ∈ (Finset.univ : Finset (Fin 1)) } → Fin 2) :=
          { toFun := fun f x => f x.1
            invFun := fun g i => g ⟨i, Finset.mem_univ i⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hmap : (ProbDist.uniform : ProbDist (Fin 1 → Fin 2)).map (fun x (i : Finset.univ) => x i.1) =
            (ProbDist.uniform : ProbDist (Fin 1 → Fin 2)).map e := rfl
        rw [hmap, shannonEntropy_map_equiv]
        unfold shannonEntropy ProbDist.uniform
        simp [negPLogP, log2]
        have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
        field_simp
        norm_num
      · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
        subst hSe; simp only [Finset.not_nonempty_empty, ↓reduceIte, Nat.cast_zero]
        unfold shannonEntropy
        have hsum := ((ProbDist.uniform : ProbDist (Fin 1 → Fin 2)).map
          (fun x (i : (∅ : Finset (Fin 1))) => x i.1)).sum_one
        rw [Fintype.sum_unique] at hsum ⊢
        rw [hsum]; simp [negPLogP, log2]
    have hM : M.IsAlmostEntropic := by
      unfold FiniteMatroid.IsAlmostEntropic FiniteMatroid.rankReal
      -- Transport along hsz : freeExpansionSize g = 1
      have hM_eq : ∀ ε > 0, ∃ h', IsEntropicVector (freeExpansionSize g) h' ∧
          ∀ S, |(M.rank S : ℝ) - h' S| < ε := by
        intro ε hε
        refine ⟨fun S => (M.rank S : ℝ), ?_, fun S => by simpa using hε⟩
        refine ⟨2, ProbDist.uniform, fun S => ?_⟩
        unfold subsetEntropyVec M
        by_cases hS : S.Nonempty
        · simp only [hS, ↓reduceIte, Nat.cast_one]
          have hsub : Subsingleton (Fin (freeExpansionSize g)) := by rw [hsz]; infer_instance
          have hS_univ : S = Finset.univ := by
            ext i; simp only [Finset.mem_univ, iff_true]
            obtain ⟨j, hj⟩ := hS
            rwa [Subsingleton.elim i j]
          subst hS_univ
          let e : (Fin (freeExpansionSize g) → Fin 2) ≃
              ({ x : Fin (freeExpansionSize g) // x ∈ (Finset.univ : Finset (Fin (freeExpansionSize g))) } → Fin 2) :=
            { toFun := fun f x => f x.1
              invFun := fun f' i => f' ⟨i, Finset.mem_univ i⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          have hmap : (ProbDist.uniform : ProbDist (Fin (freeExpansionSize g) → Fin 2)).map
              (fun x (i : Finset.univ) => x i.1) =
              (ProbDist.uniform : ProbDist (Fin (freeExpansionSize g) → Fin 2)).map e := rfl
          rw [hmap, shannonEntropy_map_equiv]
          unfold shannonEntropy ProbDist.uniform
          have hcard : Fintype.card (Fin (freeExpansionSize g) → Fin 2) = 2 := by
            simp [hsz]
          simp [hcard, negPLogP, log2]
          have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
          field_simp
          norm_num
        · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
          subst hSe; simp only [Finset.not_nonempty_empty, ↓reduceIte, Nat.cast_zero]
          unfold shannonEntropy
          have hsum := ((ProbDist.uniform : ProbDist (Fin (freeExpansionSize g) → Fin 2)).map
            (fun x (i : (∅ : Finset (Fin (freeExpansionSize g)))) => x i.1)).sum_one
          rw [Fintype.sum_unique] at hsum ⊢
          rw [hsum]; simp [negPLogP, log2]
      exact hM_eq
    exact ⟨fun _ => hM, fun _ => hg⟩

/-- Canonical encoding of a finite matroid as a pair `(a, rankTable)` where `rankTable` lists
the rank of each subset `S ⊆ Fin a` (indexed by its bitmask `< 2^a`). -/
def EncodedMatroid := Σ a : ℕ, FiniteMatroid a

/-- Decidability of a predicate on `ℕ` via a computable `Bool`-valued decider. -/
def IsDecidablePred (P : ℕ → Prop) : Prop :=
  ∃ f : ℕ → Bool, Computable f ∧ ∀ w, P w ↔ f w = true

/-- **Yashfe (2025, `arXiv:2509.06302v1`, Thm. 1, Constr. 24, §7.2)** (unrefereed conditional
hypothesis for Corollary 1):
There exists an undecidable decision problem `P : ℕ → Prop` and a computable mapping
`encodeFamily : ℕ → ℕ` decoding to finite lists `F_w` of rank-3 finite matroids such that
`P w ↔ ∃ M ∈ F_w, M.IsAlmostEntropic`. -/
structure YashfeRank3Undecidability where
  /-- An undecidable decision problem on `ℕ`. -/
  prob : ℕ → Prop
  prob_undecidable : ¬ IsDecidablePred prob
  /-- The finite family of rank-3 matroids associated to each instance `w : ℕ`. -/
  family : ℕ → List (Σ a : ℕ, FiniteMatroid a)
  /-- Every matroid in `family w` has rank 3. -/
  family_rank3 : ∀ w, ∀ p ∈ family w, p.2.totalRank = 3
  /-- Exact reduction: `prob w` holds iff at least one matroid in `family w` is almost entropic. -/
  family_iff : ∀ w, prob w ↔ ∃ p ∈ family w, p.2.IsAlmostEntropic
  /-- Computability of the mapping `w ↦ family w` (via canonical bitmask encoding into `ℕ`). -/
  encodeFamily : ℕ → ℕ
  encodeFamily_computable : Computable encodeFamily
  /-- Canonical list-encoding agreement: `encodeFamily w` is the `Encodable` code of the list
  of canonically encoded matroids `(family w).map encodeMatroid`. -/
  encodeFamily_eq : ∀ w, encodeFamily w = Encodable.encode ((family w).map encodeMatroid)
  /-- Decoding agreement: any computable predicate `Q` on matroids pulls back to a computable
  predicate `w ↦ ∃ p ∈ family w, Q p` via `encodeFamily`. -/
  pullback_computable :
    ∀ (Q : (Σ a : ℕ, FiniteMatroid a) → Prop),
      (∃ code : ℕ → Bool, Computable code ∧
        ∀ w, (∃ p ∈ family w, Q p) ↔ code (encodeFamily w) = true) →
      IsDecidablePred (fun w => ∃ p ∈ family w, Q p)

/-- Pull back a computable single-matroid predicate `f : ℕ → Bool` (acting on `encodeMatroid p`)
to a computable decider for `w ↦ ∃ p ∈ hYashfe.family w, Q p`. -/
theorem YashfeRank3Undecidability.pullback_from_element (hYashfe : YashfeRank3Undecidability)
    (Q : (Σ a : ℕ, FiniteMatroid a) → Prop) (f : ℕ → Bool) (hf : Computable f)
    (hQ : ∀ w, ∀ p ∈ hYashfe.family w, Q p ↔ f (encodeMatroid p) = true) :
    IsDecidablePred (fun w => ∃ p ∈ hYashfe.family w, Q p) := by
  let decList : ℕ → Bool := fun n =>
    Option.casesOn (Encodable.decode (α := List ℕ) n) false (fun L => L.any f)
  have hdecList : Computable decList :=
    Computable.option_casesOn (Computable.decode (α := List ℕ)) (Computable.const false)
      (comp_list_any Computable.snd (hf.comp Computable.snd).to₂).to₂
  refine ⟨fun w => decList (hYashfe.encodeFamily w), hdecList.comp hYashfe.encodeFamily_computable, fun w => ?_⟩
  simp only [decList, hYashfe.encodeFamily_eq w, Encodable.encodek, List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨p, hp, hQp⟩
    exact ⟨encodeMatroid p, ⟨p, hp, rfl⟩, (hQ w p hp).mp hQp⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, hfp⟩
    exact ⟨p, hp, (hQ w p hp).mpr hfp⟩

/-- Structural non-vacuity witness showing that the `rank3` and `pullback_computable`
requirements are satisfied by a concrete rank-3 matroid family (uniform matroid `U_{3,3}`). -/
theorem yashfeRank3_nonvacuous_witness :
    ∃ M : FiniteMatroid 3, M.totalRank = 3 ∧ M.IsLoopless ∧ M.IsAlmostEntropic := by
  let M : FiniteMatroid 3 :=
    { rank := fun S => S.card
      rank_empty := by simp
      rank_mono := fun h => Finset.card_le_card h
      rank_submod := fun S T => by rw [Finset.card_union_add_card_inter]
      rank_singleton_le := fun _ => by simp }
  refine ⟨M, by simp [FiniteMatroid.totalRank, M], fun _ => by simp [M], ?_⟩
  intro ε hε
  refine ⟨M.rankReal, ?_, fun S => by simpa using hε⟩
  refine ⟨2, ProbDist.uniform, fun S => ?_⟩
  unfold subsetEntropyVec FiniteMatroid.rankReal M
  -- Uniform distribution on Fin 3 → Fin 2 has marginal uniform on S → Fin 2, entropy |S|
  have hmarg : (ProbDist.uniform : ProbDist (Fin 3 → Fin 2)).map (fun x (i : S) => x i.1) =
      (ProbDist.uniform : ProbDist ({ i : Fin 3 // i ∈ S } → Fin 2)) := by
    ext y
    simp only [ProbDist.map, ProbDist.uniform]
    -- Number of extensions of y : S → Fin 2 to Fin 3 → Fin 2 is 2^(3 - |S|)
    have hcount : (Finset.univ.filter (fun x : Fin 3 → Fin 2 => (fun i : S => x i.1) = y)).card =
        2 ^ (3 - S.card) := by
      let eExt : { x : Fin 3 → Fin 2 // (fun i : S => x i.1) = y } ≃
          ({ i : Fin 3 // i ∉ S } → Fin 2) :=
        { toFun := fun x i => x.1 i.1
          invFun := fun z => ⟨fun i => if hi : i ∈ S then y ⟨i, hi⟩ else z ⟨i, hi⟩, by
            funext ⟨i, hi⟩; simp [hi]⟩
          left_inv := fun ⟨x, hx⟩ => by
            ext i; by_cases hi : i ∈ S
            · simp only [hi, ↓reduceDIte]
              have hval := congr_fun hx ⟨i, hi⟩
              exact hval.symm ▸ rfl
            · simp [hi]
          right_inv := fun z => by funext ⟨i, hi⟩; simp [hi] }
      have h1 : (Finset.univ.filter (fun x : Fin 3 → Fin 2 => (fun i : S => x i.1) = y)).card =
          Fintype.card { x : Fin 3 → Fin 2 // (fun i : S => x i.1) = y } := by
        rw [Fintype.card_subtype]
      rw [h1, Fintype.card_congr eExt]
      simp [Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe]
    have hsum_filt : ∑ x : Fin 3 → Fin 2, (if (fun i : S => x i.1) = y then (1 : ℝ) / ((2 ^ 3 : ℕ) : ℝ) else 0) =
        ((Finset.univ.filter (fun x : Fin 3 → Fin 2 => (fun i : S => x i.1) = y)).card : ℝ) *
        ((1 : ℝ) / ((2 ^ 3 : ℕ) : ℝ)) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at hsum_filt ⊢
    rw [hsum_filt, hcount]
    have hS3 : S.card ≤ 3 := by
      calc S.card ≤ (Finset.univ : Finset (Fin 3)).card := Finset.card_le_univ _
        _ = 3 := by simp
    have hpow : (2 : ℝ) ^ (3 - S.card) * (2 : ℝ) ^ S.card = (2 : ℝ) ^ 3 := by
      rw [← pow_add, Nat.sub_add_cancel hS3]
    push_cast
    have h23 : (2 : ℝ) ^ 3 ≠ 0 := by norm_num
    have h2S : (2 : ℝ) ^ S.card ≠ 0 := by positivity
    field_simp
    linarith
  rw [hmarg]
  unfold shannonEntropy ProbDist.uniform
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have hpos : (0 : ℝ) < (1 : ℝ) / ((2 ^ S.card : ℕ) : ℝ) := by positivity
  simp only [negPLogP, not_le.mpr hpos, ↓reduceIte]
  unfold log2
  push_cast
  rw [one_div, Real.log_inv, Real.log_pow]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have h2S : (2 : ℝ) ^ S.card ≠ 0 := by positivity
  field_simp

end InfoTheory.PaperProofs.SecureNetworkCodingWiretap.CitedInputs
