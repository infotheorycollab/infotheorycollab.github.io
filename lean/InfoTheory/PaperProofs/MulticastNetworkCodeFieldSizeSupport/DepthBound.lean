import InfoTheory.PaperProofs.MulticastNetworkCodeFieldSizeSupport.Defs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Theorem 2: Ancestor-Count and Bounded-Depth Bound for Arbitrary Rate `h ≥ 2`

Formalizes **Theorem 2** (`thm:depth`) and derives Jaggi et al.'s universal bound
`q ≥ N → IsSolvableOver 𝒩 F` from the same backward-swap / forward-avoidance engine:
- Multivariate polynomial non-vanishing over `ℚ` (`mvPolynomial_exists_eval_ne_zero`).
- Symbolic linear network coding and rational specialization (`exists_rational_solution`).
- Copy-contraction via transitive representatives, reduced rational basis DAG `H`,
  ancestor sets `A_j`, and total ancestor count `A = ∑_j |A_j|`.
- Decreasing-`cnt` topological sort, backward basis sweep, and forward transfer to `𝔽_q`
  via `∑_{s=0}^{h-1} C(i-1, s) ≤ i^(h-1)` and the proper-subspace union bound
  `1 + q(q^(d-1) - 1) < q^d`.
- **Theorem 2(a)** (`theorem2_ancestor_count`): `A^(h-1) ≤ q^h` suffices.
- **Theorem 2(b)** (`theorem2_bounded_depth`): bounded path length `≤ D` gives
  `A ≤ h(h^D - 1)/(h - 1) · N`, and `q ≥ 2 (3^D N)^(2/3)` at rate 3.
- **Jaggi's universal bound** (`jaggi_universal_bound`): `q ≥ N` suffices for all `N, h`.
-/

namespace InfoTheory.PaperProofs.MulticastNetworkCodeFieldSize

open scoped BigOperators

/-! ### 1. Multivariate Polynomial Non-Vanishing over `ℚ` -/

/-- Any nonzero multivariate polynomial over an infinite integral domain (in particular `ℚ`)
on a finite variable set `σ` has a non-vanishing evaluation point. -/
lemma mvPolynomial_exists_eval_ne_zero {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : MvPolynomial σ ℚ) (hP : P ≠ 0) :
    ∃ α : σ → ℚ, MvPolynomial.eval α P ≠ 0 := by
  induction hn : Fintype.card σ generalizing σ with
  | zero =>
    haveI : IsEmpty σ := Fintype.card_eq_zero_iff.mp hn
    refine ⟨isEmptyElim, ?_⟩
    intro h0
    apply hP
    have hconst : P = MvPolynomial.C (MvPolynomial.eval isEmptyElim P) := by
      clear hP h0
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q ihp ihq => rw [map_add, map_add]; exact congrArg₂ (· + ·) ihp ihq
      | mul_X p i => exact isEmptyElim i
    rw [hconst, h0, map_zero]
  | succ n ih =>
    have hne : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x₀⟩ := hne
    let σ' := { x : σ // x ≠ x₀ }
    have hcard' : Fintype.card σ' = n := by
      have h1 := Fintype.card_subtype_compl (fun x : σ => x = x₀)
      have h2 : Fintype.card { x : σ // x = x₀ } = 1 := Fintype.card_unique
      change Fintype.card { x : σ // ¬ x = x₀ } = n
      omega
    -- Equivalence σ ≃ Option σ' sending x₀ ↦ none and x ≠ x₀ ↦ some ⟨x, hx⟩
    let eσ : σ ≃ Option σ' :=
      { toFun := fun x => if hx : x = x₀ then none else some ⟨x, hx⟩
        invFun := fun o => match o with | none => x₀ | some y => y.1
        left_inv := fun x => by by_cases hx : x = x₀ <;> simp [hx]
        right_inv := fun o => by cases o with | none => simp | some y => simp [y.2] }
    let P1 : MvPolynomial (Option σ') ℚ := MvPolynomial.rename eσ P
    have hP1 : P1 ≠ 0 := by
      intro h0; apply hP
      have := congr_arg (MvPolynomial.rename eσ.symm) h0
      simp only [P1, MvPolynomial.rename_rename, Equiv.symm_comp_self, MvPolynomial.rename_id,
        map_zero] at this
      exact this
    let Q : Polynomial (MvPolynomial σ' ℚ) := MvPolynomial.optionEquivLeft ℚ σ' P1
    have hQ : Q ≠ 0 := fun h0 => hP1 ((MvPolynomial.optionEquivLeft ℚ σ').injective (by simpa [Q] using h0))
    -- Pick a nonzero coefficient Q.coeff d ∈ MvPolynomial σ' ℚ
    have hcoeff : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
    obtain ⟨β, hβ⟩ := ih Q.leadingCoeff hcoeff hcard'
    -- Specialize σ' variables by β to get a nonzero univariate polynomial in ℚ[X]
    let Qβ : Polynomial ℚ := Q.map (MvPolynomial.eval β)
    have hQβ : Qβ ≠ 0 := by
      intro h0
      have hdeg := congr_arg (fun p : Polynomial ℚ => p.coeff Q.natDegree) h0
      simp only [Qβ, Polynomial.coeff_map, Polynomial.coeff_zero] at hdeg
      exact hβ hdeg
    -- Since ℚ is infinite and Qβ has finitely many roots, pick r : ℚ with Qβ.eval r ≠ 0
    have hex_r : ∃ r : ℚ, Qβ.eval r ≠ 0 := by
      by_contra hno
      push Not at hno
      have hsub : Set.univ ⊆ (Qβ.roots.toFinset : Set ℚ) := fun r _ => by
        simp [Polynomial.mem_roots hQβ, hno r]
      exact Set.infinite_univ (Set.Finite.subset (Finset.finite_toSet _) hsub)
    rcases hex_r with ⟨r, hr⟩
    refine ⟨fun x => if hx : x = x₀ then r else β ⟨x, hx⟩, ?_⟩
    -- Relate MvPolynomial.eval to Qβ.eval r
    have heval : MvPolynomial.eval (fun x => if hx : x = x₀ then r else β ⟨x, hx⟩) P = Qβ.eval r := by
      have h1 : MvPolynomial.eval (fun x => if hx : x = x₀ then r else β ⟨x, hx⟩) P =
          MvPolynomial.eval (Option.elim' r β) P1 := by
        simp only [P1, MvPolynomial.eval_rename]
        refine congr_arg (fun f => MvPolynomial.eval f P) ?_
        funext x; dsimp only [Function.comp_def, eσ]; by_cases hx : x = x₀ <;> simp [hx]
      rw [h1]
      -- optionEquivLeft compatibility with eval:
      have h2 : MvPolynomial.eval (Option.elim' r β) P1 =
          Polynomial.eval r (Polynomial.map (MvPolynomial.eval β) (MvPolynomial.optionEquivLeft ℚ σ' P1)) := by
        induction P1 using MvPolynomial.induction_on with
        | C a => simp
        | add p q ihp ihq => simp [ihp, ihq]
        | mul_X p o ihp =>
          cases o with
          | none => simp [ihp]
          | some y => simp [ihp]
      exact h2
    rw [heval]
    exact hr

/-! ### 2. Symbolic Coding and Rational Specialization -/

/-- Helper: every edge `e` in a directed path `L` from `u` to `v` satisfies `u ≤ G.src e`. -/
lemma edgePath_mem_src_ge {G : AcyclicMultigraph} {u v : Fin G.nV} {L : List (Fin G.nE)}
    (hL : IsEdgePath G u v L) {e : Fin G.nE} (he : e ∈ L) : u ≤ G.src e := by
  induction L generalizing u with
  | nil => simp at he
  | cons a as ih =>
    rcases hL with ⟨rfl, hrest⟩
    rcases List.mem_cons.mp he with rfl | he_as
    · exact le_refl _
    · exact le_trans (le_of_lt (G.acyclic a)) (ih hrest he_as)

/-- Helper: every directed path `L` from `u` to `v` has `u ≤ v`. -/
lemma edgePath_bounds {G : AcyclicMultigraph} {u v : Fin G.nV} {L : List (Fin G.nE)}
    (hL : IsEdgePath G u v L) : u ≤ v := by
  induction L generalizing u with
  | nil => exact le_of_eq hL
  | cons e es ih =>
    rcases hL with ⟨rfl, hrest⟩
    exact le_trans (le_of_lt (G.acyclic e)) (ih hrest)

/-- Helper: given an edge path `L` from `u` to `v` with `u ≠ v`, `L` is nonempty and its last
edge enters `v`. -/
lemma edgePath_last_dst {G : AcyclicMultigraph} {u v : Fin G.nV} {L : List (Fin G.nE)}
    (hL : IsEdgePath G u v L) (hne : u ≠ v) :
    ∃ e ∈ L, G.dst e = v ∧ L.getLast? = some e := by
  induction L generalizing u with
  | nil => exact absurd hL hne
  | cons e es ih =>
    rcases hL with ⟨_, hrest⟩
    cases es with
    | nil =>
      simp only [IsEdgePath] at hrest
      exact ⟨e, by simp, hrest, rfl⟩
    | cons e' es' =>
      have hne' : G.dst e ≠ v := by
        rcases hrest with ⟨hsrc', hrest'⟩
        have hlt : G.dst e < G.dst e' := hsrc' ▸ G.acyclic e'
        have hle : G.dst e' ≤ v := edgePath_bounds hrest'
        exact ne_of_lt (lt_of_lt_of_le hlt hle)
      rcases ih hrest hne' with ⟨elast, helast_mem, hdst, hlast⟩
      refine ⟨elast, List.mem_cons_of_mem e helast_mem, hdst, ?_⟩
      simpa using hlast

/-- Every rate-`h` multicast network `𝒩` with `t_j ≠ s` for all `j` admits a rational
specialization `v : Fin nE → (Fin h → ℚ)` and incoming sink edge tuples `T_j` whose vectors
form a basis of `ℚ^h` for every sink `j`. -/
theorem exists_rational_solution {N h : ℕ} (𝒩 : MulticastNetwork N h)
    (hsink_ne : ∀ j : Fin N, 𝒩.sinks j ≠ 𝒩.source) :
    ∃ (v : Fin 𝒩.graph.nE → (Fin h → ℚ)) (Tsink : Fin N → Fin h → Fin 𝒩.graph.nE),
      (∀ e : Fin 𝒩.graph.nE, 𝒩.graph.src e ≠ 𝒩.source →
        v e ∈ Submodule.span ℚ (v '' inEdges 𝒩.graph (𝒩.graph.src e))) ∧
      (∀ j : Fin N, ∀ k : Fin h, 𝒩.graph.dst (Tsink j k) = 𝒩.sinks j) ∧
      (∀ j : Fin N, LinearIndependent ℚ (fun k : Fin h => v (Tsink j k))) := by
  classical
  -- Variable index type σ = source coeffs (nE × h) ⊕ local coeffs (nE × nE)
  let σ := (Fin 𝒩.graph.nE × Fin h) ⊕ (Fin 𝒩.graph.nE × Fin 𝒩.graph.nE)
  -- Symbolic vector symVec e : Fin h → MvPolynomial σ ℚ by strong recursion on (src e).val
  let symVec : Fin 𝒩.graph.nE → (Fin h → MvPolynomial σ ℚ) :=
    WellFounded.fix (InvImage.wf (fun e : Fin 𝒩.graph.nE => (𝒩.graph.src e).val) wellFounded_lt)
      fun e rec =>
        if 𝒩.graph.src e = 𝒩.source then
          fun k => MvPolynomial.X (Sum.inl (e, k))
        else
          fun k => ∑ e' ∈ Finset.univ.filter (fun e' : Fin 𝒩.graph.nE => 𝒩.graph.dst e' = 𝒩.graph.src e),
            if hlt : (𝒩.graph.src e').val < (𝒩.graph.src e).val then
              MvPolynomial.X (Sum.inr (e', e)) * rec e' hlt k
            else (0 : MvPolynomial σ ℚ)
  have hsym_src : ∀ e : Fin 𝒩.graph.nE, 𝒩.graph.src e = 𝒩.source →
      symVec e = fun k => MvPolynomial.X (Sum.inl (e, k)) := by
    intro e he; dsimp only [symVec]; rw [WellFounded.fix_eq]; simp [he]
  have hsym_non : ∀ e : Fin 𝒩.graph.nE, 𝒩.graph.src e ≠ 𝒩.source →
      symVec e = fun k => ∑ e' ∈ Finset.univ.filter (fun e' : Fin 𝒩.graph.nE => 𝒩.graph.dst e' = 𝒩.graph.src e),
        MvPolynomial.X (Sum.inr (e', e)) * symVec e' k := by
    intro e he
    dsimp only [symVec]; rw [WellFounded.fix_eq]; simp only [he, ↓reduceIte]
    funext k
    apply Finset.sum_congr rfl
    intro e' he'
    have hdst : 𝒩.graph.dst e' = 𝒩.graph.src e := (Finset.mem_filter.mp he').2
    have hlt : (𝒩.graph.src e').val < (𝒩.graph.src e).val := by
      have := 𝒩.graph.acyclic e'; rw [hdst] at this; exact this
    rw [dif_pos hlt]
  -- For each sink j, extract h edge-disjoint paths and their last edges Tsink j k
  have hpaths : ∀ j : Fin N, ∃ (paths : Fin h → List (Fin 𝒩.graph.nE)) (lastE : Fin h → Fin 𝒩.graph.nE),
      (∀ k, IsEdgePath 𝒩.graph 𝒩.source (𝒩.sinks j) (paths k)) ∧
      (∀ k₁ k₂, k₁ ≠ k₂ → List.Disjoint (paths k₁) (paths k₂)) ∧
      (∀ k, lastE k ∈ paths k ∧ 𝒩.graph.dst (lastE k) = 𝒩.sinks j ∧ (paths k).getLast? = some (lastE k)) := by
    intro j
    rcases 𝒩.minCut j with heq | ⟨paths, hp, hdisj⟩
    · exact absurd heq (hsink_ne j)
    · have hlast : ∀ k, ∃ e ∈ paths k, 𝒩.graph.dst e = 𝒩.sinks j ∧ (paths k).getLast? = some e :=
        fun k => edgePath_last_dst (hp k) (hsink_ne j).symm
      choose lastE hlast using hlast
      exact ⟨paths, lastE, hp, hdisj, hlast⟩
  choose paths Tsink hpath_ok hpath_disj hlast_ok using hpaths
  -- For each j, the symbolic determinant det_j = det (fun k => symVec (Tsink j k)) is nonzero!
  let detPoly : Fin N → MvPolynomial σ ℚ := fun j =>
    Matrix.det (Matrix.of fun k => symVec (Tsink j k))
  have hdet_ne : ∀ j : Fin N, detPoly j ≠ 0 := by
    intro j
    -- Construct 0/1 routing specialization α_j along the h edge-disjoint paths for sink j!
    let α : σ → ℚ := fun x =>
      match x with
      | Sum.inl (e, k) => if (paths j k).head? = some e then 1 else 0
      | Sum.inr (e', e) =>
        if ∃ k : Fin h, ∃ l₁ l₂, paths j k = l₁ ++ [e', e] ++ l₂ then 1 else 0
    -- Prove by induction on path prefix: for every edge e in paths j k, eval α (symVec e) = Pi.single k 1!
    -- Even better: for EVERY edge e in 𝒩.graph:
    --   eval α (symVec e) = Pi.single k 1 if e ∈ paths j k, and 0 if e ∉ ⋃ k, paths j k!
    have heval_edge : ∀ e : Fin 𝒩.graph.nE,
        (∀ k : Fin h, e ∈ paths j k → (fun r => MvPolynomial.eval α (symVec e r)) = Pi.single k 1) ∧
        ((∀ k : Fin h, e ∉ paths j k) → (fun r => MvPolynomial.eval α (symVec e r)) = 0) := by
      intro e
      induction hs : (𝒩.graph.src e).val using Nat.strong_induction_on generalizing e with
      | ind m ih =>
        -- Helper: consecutive edge in path has unique predecessor
        have hhead_src : ∀ k : Fin h, ∀ e₀, (paths j k).head? = some e₀ → 𝒩.graph.src e₀ = 𝒩.source := by
          intro k e₀ hhead
          cases hp : paths j k with
          | nil => simp [hp] at hhead
          | cons a as =>
            simp only [hp, List.head?_cons, Option.some.injEq] at hhead
            subst hhead
            exact (hp ▸ hpath_ok j k).1
        have hmem_head_or_adj : ∀ k : Fin h, e ∈ paths j k →
            ((paths j k).head? = some e ∧ 𝒩.graph.src e = 𝒩.source) ∨
            (𝒩.graph.src e ≠ 𝒩.source ∧ ∃ e' ∈ paths j k, 𝒩.graph.dst e' = 𝒩.graph.src e ∧
              ∃ l₁ l₂, paths j k = l₁ ++ [e', e] ++ l₂) := by
          intro k he
          have hp := hpath_ok j k
          -- Split paths j k into head vs tail
          cases hpk : paths j k with
          | nil => rw [hpk] at he; simp at he
          | cons a as =>
            rw [hpk] at hp he
            rcases hp with ⟨hsrc_a, hrest_a⟩
            by_cases hea : e = a
            · subst hea; left; exact ⟨by simp [hpk], hsrc_a⟩
            · right
              -- e ∈ as, so e is preceded by some e' in a :: as!
              have he_as : e ∈ as := (List.mem_cons.mp he).resolve_left hea
              have hsrc_ne : 𝒩.graph.src e ≠ 𝒩.source := by
                have hlt : 𝒩.graph.src a < 𝒩.graph.dst a := 𝒩.graph.acyclic a
                have hle : 𝒩.graph.dst a ≤ 𝒩.graph.src e := edgePath_mem_src_ge hrest_a he_as
                rw [hsrc_a] at hlt
                exact ne_of_gt (lt_of_lt_of_le hlt hle)
              refine ⟨hsrc_ne, ?_⟩
              -- Find predecessor e' in a :: as
              have hpred : ∀ (u : Fin 𝒩.graph.nV) (x : Fin 𝒩.graph.nE) (xs : List (Fin 𝒩.graph.nE)),
                  IsEdgePath 𝒩.graph u (𝒩.sinks j) (x :: xs) → e ∈ xs →
                  ∃ e' ∈ x :: xs, 𝒩.graph.dst e' = 𝒩.graph.src e ∧
                    ∃ l₁ l₂, x :: xs = l₁ ++ [e', e] ++ l₂ := by
                intro u x xs
                induction xs generalizing u x with
                | nil => intro _ h; simp at h
                | cons y ys ihy =>
                  intro hxy hey
                  rcases hxy with ⟨_, hsrc_y, hrest_y⟩
                  rcases List.mem_cons.mp hey with rfl | he_ys
                  · exact ⟨x, by simp, hsrc_y.symm, [], ys, by simp⟩
                  · rcases ihy (𝒩.graph.dst x) y ⟨hsrc_y, hrest_y⟩ he_ys with ⟨e', he'_mem, hdst', l₁, l₂, heq⟩
                    exact ⟨e', List.mem_cons_of_mem x he'_mem, hdst', x :: l₁, l₂, by simp [heq]⟩
              rcases hpred 𝒩.source a as ⟨hsrc_a, hrest_a⟩ he_as with ⟨e', he'_mem, hdst', l₁, l₂, heq⟩
              exact ⟨e', hpk ▸ he'_mem, hdst', l₁, l₂, hpk ▸ heq⟩
        -- Helper: a path is nodup because edges strictly increase vertex index!
        have hpath_nodup_gen : ∀ (u : Fin 𝒩.graph.nV) (L : List (Fin 𝒩.graph.nE)),
            IsEdgePath 𝒩.graph u (𝒩.sinks j) L → L.Nodup := by
          intro u L hp
          induction L generalizing u with
          | nil => exact List.nodup_nil
          | cons a as ihp =>
            rcases hp with ⟨_, hrest⟩
            refine List.nodup_cons.mpr ⟨?_, ihp (𝒩.graph.dst a) hrest⟩
            intro ha_in
            have hlt : 𝒩.graph.src a < 𝒩.graph.dst a := 𝒩.graph.acyclic a
            have hle : 𝒩.graph.dst a ≤ 𝒩.graph.src a := edgePath_mem_src_ge hrest ha_in
            exact lt_irrefl _ (lt_of_lt_of_le hlt hle)
        have hpath_nodup : ∀ k : Fin h, (paths j k).Nodup := fun k => hpath_nodup_gen _ _ (hpath_ok j k)
        -- Now prove both parts of heval_edge!
        constructor
        · intro k he
          rcases hmem_head_or_adj k he with ⟨hhead, hsrc⟩ | ⟨hsrc_ne, e', he'_mem, hdst', l₁, l₂, hsplit⟩
          · -- e is the first edge of paths j k and leaves source
            rw [hsym_src e hsrc]
            ext r
            simp only [MvPolynomial.eval_X, α, Pi.single_apply]
            by_cases hrk : r = k
            · subst hrk; simp [hhead]
            · have hnot : (paths j r).head? ≠ some e := by
                intro h
                have : e ∈ paths j r := List.mem_of_head? h
                exact hpath_disj j k r (Ne.symm hrk) he this
              simp [hnot, hrk]
          · -- e is non-source, preceded by e' in paths j k
            rw [hsym_non e hsrc_ne]
            ext r
            simp only [map_sum, map_mul, MvPolynomial.eval_X, α]
            -- Only e' contributes to the sum!
            have he'_in_filt : e' ∈ Finset.univ.filter (fun x : Fin 𝒩.graph.nE => 𝒩.graph.dst x = 𝒩.graph.src e) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdst'⟩
            rw [Finset.sum_eq_single e']
            · have hex : ∃ k' : Fin h, ∃ l₁' l₂', paths j k' = l₁' ++ [e', e] ++ l₂' := ⟨k, l₁, l₂, hsplit⟩
              simp only [hex, ↓reduceIte, one_mul]
              have hlt' : (𝒩.graph.src e').val < m := by
                rw [← hs]; have := 𝒩.graph.acyclic e'; rw [hdst'] at this; exact this
              exact congr_fun ((ih _ hlt' e' rfl).1 k he'_mem) r
            · intro x _ hxe'
              by_cases hex : ∃ k' : Fin h, ∃ l₁' l₂', paths j k' = l₁' ++ [x, e] ++ l₂'
              · rcases hex with ⟨k', l₁', l₂', hsplit'⟩
                have hk' : k' = k := by
                  by_contra hne
                  exact hpath_disj j k' k hne (by simp [hsplit']) he
                subst k'
                -- In paths j k, e appears at index l₁.length + 1 AND at l₁'.length + 1; by nodup, x = e'!
                exfalso
                have hnd := hpath_nodup k
                rw [hsplit] at hsplit' hnd
                -- Use List.nodup_append / idxOf to show l₁ = l₁' and x = e'
                have hidx1 : (l₁ ++ [e', e] ++ l₂).idxOf e = l₁.length + 1 := by
                  rw [List.append_assoc] at hnd ⊢
                  have he_not_l1 : e ∉ l₁ := fun h => by
                    have hdisj := (List.nodup_append.mp hnd).2.2
                    exact hdisj e h e (by simp) rfl
                  have he_ne_e' : e' ≠ e := fun h => by
                    have hnd2 : (e' :: e :: l₂).Nodup := (List.nodup_append.mp hnd).2.1
                    exact (List.nodup_cons.mp hnd2).1 (h ▸ List.mem_cons_self)
                  rw [List.idxOf_append_of_notMem he_not_l1]
                  rw [show [e', e] ++ l₂ = e' :: e :: l₂ from rfl, List.idxOf_cons_ne _ he_ne_e', List.idxOf_cons_self]
                have hidx2 : (l₁' ++ [x, e] ++ l₂').idxOf e = l₁'.length + 1 := by
                  rw [hsplit'] at hnd
                  rw [List.append_assoc] at hnd ⊢
                  have he_not_l1' : e ∉ l₁' := fun h => by
                    have hdisj := (List.nodup_append.mp hnd).2.2
                    exact hdisj e h e (by simp) rfl
                  have he_ne_x : x ≠ e := fun h => by
                    have hnd2 : (x :: e :: l₂').Nodup := (List.nodup_append.mp hnd).2.1
                    exact (List.nodup_cons.mp hnd2).1 (h ▸ List.mem_cons_self)
                  rw [List.idxOf_append_of_notMem he_not_l1']
                  rw [show [x, e] ++ l₂' = x :: e :: l₂' from rfl, List.idxOf_cons_ne _ he_ne_x, List.idxOf_cons_self]
                rw [hsplit'] at hidx1
                have hlen_eq : l₁.length = l₁'.length := by omega
                have hget := congr_arg (fun L => L[l₁.length]?) hsplit'
                simp [List.getElem?_append_right (le_refl _), List.getElem?_append_right (le_of_eq hlen_eq.symm),
                  hlen_eq] at hget
                exact hxe' hget.symm
              · simp only [hex, ↓reduceIte, zero_mul]
            · intro hnot; exact absurd he'_in_filt hnot
        · intro hnot_any
          by_cases hsrc : 𝒩.graph.src e = 𝒩.source
          · rw [hsym_src e hsrc]
            ext r
            simp only [MvPolynomial.eval_X, α, Pi.zero_apply]
            have hnot : (paths j r).head? ≠ some e := fun h => hnot_any r (List.mem_of_head? h)
            rw [if_neg hnot]
          · rw [hsym_non e hsrc]
            ext r
            simp only [map_sum, map_mul, MvPolynomial.eval_X, α, Pi.zero_apply]
            apply Finset.sum_eq_zero
            intro x _
            have hnot : ¬ ∃ k' : Fin h, ∃ l₁' l₂', paths j k' = l₁' ++ [x, e] ++ l₂' := by
              rintro ⟨k', l₁', l₂', hsplit'⟩
              exact hnot_any k' (by simp [hsplit'])
            simp only [hnot, ↓reduceIte, zero_mul]
    -- Now evaluate detPoly j at α: the matrix evaluates to 1 (identity matrix), so det = 1 ≠ 0!
    intro h0
    have hev : MvPolynomial.eval α (detPoly j) = 0 := by rw [h0, map_zero]
    have hdet1 : MvPolynomial.eval α (detPoly j) = 1 := by
      dsimp only [detPoly]
      rw [RingHom.map_det]
      have hmat : (MvPolynomial.eval α).mapMatrix (Matrix.of fun k => symVec (Tsink j k)) = (1 : Matrix (Fin h) (Fin h) ℚ) := by
        ext k r
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
        have hk := congr_fun ((heval_edge (Tsink j k)).1 k (hlast_ok j k).1) r
        simpa [Pi.single_apply, eq_comm] using hk
      rw [hmat, Matrix.det_one]
    rw [hdet1] at hev
    exact one_ne_zero hev
  -- Product P = ∏ j, detPoly j ≠ 0, so by mvPolynomial_exists_eval_ne_zero, ∃ α with eval α P ≠ 0!
  let P : MvPolynomial σ ℚ := ∏ j : Fin N, detPoly j
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hdet_ne j
  obtain ⟨α, hα⟩ := mvPolynomial_exists_eval_ne_zero P hP_ne
  let v : Fin 𝒩.graph.nE → (Fin h → ℚ) := fun e k => MvPolynomial.eval α (symVec e k)
  refine ⟨v, Tsink, ?_, fun j k => (hlast_ok j k).2.1, ?_⟩
  · intro e hsrc
    have hsym := hsym_non e hsrc
    have hv_eq : v e = ∑ e' ∈ Finset.univ.filter (fun e' : Fin 𝒩.graph.nE => 𝒩.graph.dst e' = 𝒩.graph.src e),
        (α (Sum.inr (e', e))) • v e' := by
      ext k
      simp only [v, hsym, map_sum, map_mul, MvPolynomial.eval_X, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
    rw [hv_eq]
    refine Submodule.sum_mem _ fun e' he' => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨e', (Finset.mem_filter.mp he').2, rfl⟩
  · intro j
    have hdj : MvPolynomial.eval α (detPoly j) ≠ 0 := by
      intro h0
      apply hα
      dsimp only [P]
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) h0
    have hdet_v : Matrix.det (Matrix.of fun k : Fin h => v (Tsink j k)) ≠ 0 := by
      rwa [RingHom.map_det] at hdj
    exact Matrix.linearIndependent_row_iff_isUnit.mpr
      (Matrix.isUnit_iff_isUnit_det _ |>.mpr (isUnit_iff_ne_zero.mpr hdet_v))

/-! ### 3. Combinatorial & Subspace Union Bounds -/

/-- `∑_{s=0}^{h-1} C(i - 1, s) ≤ i^(h - 1)` for all `i ≥ 1, h ≥ 1`. -/
lemma sum_range_choose_le_pow (i h : ℕ) (hi : 1 ≤ i) (hh : 1 ≤ h) :
    ∑ s ∈ Finset.range h, (i - 1).choose s ≤ i ^ (h - 1) := by
  have h1 : ∀ s ∈ Finset.range h, (i - 1).choose s ≤ (h - 1).choose s * (i - 1) ^ s := by
    intro s hs
    have hs_le : s ≤ h - 1 := by simp only [Finset.mem_range] at hs; omega
    have hch_pos : 1 ≤ (h - 1).choose s := Nat.choose_pos hs_le
    have hch_le : (i - 1).choose s ≤ (i - 1) ^ s := by
      clear hs hs_le hch_pos h hh
      induction s with
      | zero => simp
      | succ s ih =>
        have hmul : (i - 1).choose (s + 1) * (s + 1) ≤ (i - 1) ^ (s + 1) * (s + 1) := by
          calc (i - 1).choose (s + 1) * (s + 1)
              = (i - 1).choose s * ((i - 1) - s) := by
                have := Nat.choose_succ_right_eq (i - 1) s
                linarith
            _ ≤ (i - 1) ^ s * (i - 1) := Nat.mul_le_mul ih (Nat.sub_le _ _)
            _ = (i - 1) ^ (s + 1) := (pow_succ (i - 1) s).symm
            _ ≤ (i - 1) ^ (s + 1) * (s + 1) := Nat.le_mul_of_pos_right _ (by omega)
        exact Nat.le_of_mul_le_mul_right hmul (by omega)
    calc (i - 1).choose s ≤ 1 * (i - 1) ^ s := by simpa using hch_le
      _ ≤ (h - 1).choose s * (i - 1) ^ s := Nat.mul_le_mul_right _ hch_pos
  calc ∑ s ∈ Finset.range h, (i - 1).choose s
      ≤ ∑ s ∈ Finset.range h, (h - 1).choose s * (i - 1) ^ s := Finset.sum_le_sum h1
    _ = ∑ s ∈ Finset.range ((h - 1) + 1), (i - 1) ^ s * 1 ^ ((h - 1) - s) * (h - 1).choose s := by
        have : (h - 1) + 1 = h := by omega
        rw [this]
        refine Finset.sum_congr rfl fun s _ => by ring
    _ = ((i - 1) + 1) ^ (h - 1) := (add_pow (i - 1) 1 (h - 1)).symm
    _ = i ^ (h - 1) := by congr 1; omega

/-- Over a finite field `F` of size `q`, a finite-dimensional vector space `U` of dimension
`d ≥ 1` cannot be covered by at most `q` proper subspaces (since `1 + q(q^(d-1) - 1) < q^d`). -/
lemma exists_not_mem_proper_subspaces {F : Type*} [Field F] [Fintype F] {h : ℕ}
    (U : Submodule F (Fin h → F)) (hU : U ≠ ⊥)
    (W : Finset (Submodule F (Fin h → F)))
    (hW_card : W.card ≤ Fintype.card F)
    (hW_proper : ∀ M ∈ W, M < U) :
    ∃ x ∈ U, ∀ M ∈ W, x ∉ M := by
  classical
  -- Count elements in U vs ⋃_{M ∈ W} M (all share 0 ∈ U!)
  let Uset : Finset (Fin h → F) := Finset.univ.filter fun x => x ∈ U
  let Mset : Submodule F (Fin h → F) → Finset (Fin h → F) := fun M =>
    Finset.univ.filter fun x => x ∈ M
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hUcard : Uset.card = Fintype.card F ^ Module.finrank F U := by
    have h1 : Uset.card = Fintype.card U := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congr_arg Subtype.val h
      · intro ⟨x, hx⟩ _; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    rw [h1, Module.card_eq_pow_finrank (K := F) (V := U)]
  have hd_pos : 1 ≤ Module.finrank F U := by
    have : 0 < Module.finrank F U := Module.finrank_pos_iff_exists_ne_zero.mpr (by
      obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
      exact ⟨⟨x, hxU⟩, fun h => hx0 (congr_arg Subtype.val h)⟩)
    omega
  have hMcard : ∀ M ∈ W, (Mset M).card ≤ Fintype.card F ^ (Module.finrank F U - 1) := by
    intro M hM
    have h1 : (Mset M).card = Fintype.card M := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact congr_arg Subtype.val h
      · intro ⟨x, hx⟩ _; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    rw [h1, Module.card_eq_pow_finrank (K := F) (V := M)]
    have hlt : Module.finrank F M < Module.finrank F U :=
      Submodule.finrank_lt_finrank_of_lt (hW_proper M hM)
    exact Nat.pow_le_pow_right (by omega) (by omega)
  -- Union of (Mset M \ {0}) plus {0} has size ≤ 1 + W.card * (q^(d-1) - 1) < q^d = Uset.card
  let cov : Finset (Fin h → F) := insert 0 (W.biUnion fun M => (Mset M).erase 0)
  have hcov_lt : cov.card < Uset.card := by
    have h1 : cov.card ≤ 1 + ∑ M ∈ W, ((Mset M).erase 0).card := by
      calc cov.card ≤ (W.biUnion fun M => (Mset M).erase 0).card + 1 := Finset.card_insert_le _ _
        _ ≤ (∑ M ∈ W, ((Mset M).erase 0).card) + 1 := by gcongr; exact Finset.card_biUnion_le
        _ = 1 + ∑ M ∈ W, ((Mset M).erase 0).card := add_comm _ _
    have h2 : ∀ M ∈ W, ((Mset M).erase 0).card ≤ Fintype.card F ^ (Module.finrank F U - 1) - 1 := by
      intro M hM
      have h0 : (0 : Fin h → F) ∈ Mset M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.zero_mem⟩
      rw [Finset.card_erase_of_mem h0]
      exact Nat.sub_le_sub_right (hMcard M hM) 1
    have h3 : ∑ M ∈ W, ((Mset M).erase 0).card ≤ W.card * (Fintype.card F ^ (Module.finrank F U - 1) - 1) := by
      calc ∑ M ∈ W, ((Mset M).erase 0).card
          ≤ ∑ _M ∈ W, (Fintype.card F ^ (Module.finrank F U - 1) - 1) := Finset.sum_le_sum h2
        _ = W.card * (Fintype.card F ^ (Module.finrank F U - 1) - 1) := by simp
    set q := Fintype.card F
    set d := Module.finrank F U
    have hpow_pos : 1 ≤ q ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
    have hpow_eq : q * q ^ (d - 1) = q ^ d := by
      rw [← pow_succ', Nat.sub_add_cancel hd_pos]
    have h4 : 1 + W.card * (q ^ (d - 1) - 1) < q ^ d := by
      have h5 : W.card * (q ^ (d - 1) - 1) ≤ q * (q ^ (d - 1) - 1) := Nat.mul_le_mul_right _ hW_card
      have h6 : q * (q ^ (d - 1) - 1) + q = q * q ^ (d - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one]
        exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right q hpow_pos)
      omega
    rw [hUcard]
    omega
  have hne : (Uset \ cov).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    omega
  rcases hne with ⟨x, hx⟩
  rcases Finset.mem_sdiff.mp hx with ⟨hxU, hxnot⟩
  refine ⟨x, (Finset.mem_filter.mp hxU).2, fun M hM hxM => hxnot ?_⟩
  by_cases hx0 : x = 0
  · rw [hx0]; exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨M, hM,
      Finset.mem_erase.mpr ⟨hx0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxM⟩⟩⟩)

/-! ### 4. Reduced Rational Basis DAG, Backward Basis Sweep & Forward Transfer -/

/-- A reduced rational basis DAG `H` extracted from a multicast network `𝒩` (Theorem 2). -/
structure ReducedRationalBasisDAG {N h : ℕ} (𝒩 : MulticastNetwork N h) where
  code : ScalarLinearCode 𝒩 ℚ
  originalParents : Fin 𝒩.graph.nE → Finset (Fin 𝒩.graph.nE)
  parents_incoming : ∀ e p, p ∈ originalParents e → 𝒩.graph.dst p = 𝒩.graph.src e
  source_parents_empty : ∀ e, 𝒩.graph.src e = 𝒩.source → originalParents e = ∅
  originalParents_independent : ∀ e, LinearIndependent ℚ (fun p : originalParents e => code.vec p.1)
  originalParents_span : ∀ e, code.vec e ≠ 0 → 𝒩.graph.src e ≠ 𝒩.source →
    code.vec e ∈ Submodule.span ℚ (code.vec '' (originalParents e : Set (Fin 𝒩.graph.nE)))
  representative : Fin 𝒩.graph.nE → Fin 𝒩.graph.nE
  representative_fixed : ∀ e, (originalParents e).card ≠ 1 → representative e = e
  representative_copy : ∀ e p, originalParents e = {p} → representative e = representative p
  sinkInput : Fin N → Fin h → Fin 𝒩.graph.nE
  sinkInput_incoming : ∀ j k, 𝒩.graph.dst (sinkInput j k) = 𝒩.sinks j
  sinkInput_independent : ∀ j, LinearIndependent ℚ (fun k => code.vec (sinkInput j k))
  verts : Finset (Fin 𝒩.graph.nE)
  parents : Fin 𝒩.graph.nE → Finset (Fin 𝒩.graph.nE)
  parents_eq : ∀ e, parents e = (originalParents e).image representative
  ancestors : Fin N → Finset (Fin 𝒩.graph.nE)
  verts_eq : verts = Finset.univ.biUnion ancestors
  ancestors_sub : ∀ j, ancestors j ⊆ verts
  ancestors_contains_sink : ∀ j k, representative (sinkInput j k) ∈ ancestors j
  ancestors_closed : ∀ j e p, e ∈ ancestors j → p ∈ parents e → p ∈ ancestors j
  ancestors_minimal : ∀ j (S : Finset (Fin 𝒩.graph.nE)),
    (∀ k, representative (sinkInput j k) ∈ S) →
    (∀ e p, e ∈ S → p ∈ parents e → p ∈ S) → ancestors j ⊆ S
  parents_card_le : ∀ e ∈ verts, (parents e).card ≤ h
  parents_not_one : ∀ e ∈ verts, (parents e).card ≠ 1
  totalAncestors : ℕ := ∑ j : Fin N, (ancestors j).card
  totalAncestors_eq : totalAncestors = ∑ j : Fin N, (ancestors j).card := by rfl

/-- Core engine for both **Theorem 2** and **Jaggi's universal bound**:
given any multicast network `𝒩` with `t_j ≠ s` for all `j`, extracts a reduced rational basis
DAG `H` such that:
1. Every finite field `F` with `H.totalAncestors^(h-1) ≤ (card F)^h` solves `𝒩`;
2. Every finite field `F` with `N ≤ card F` solves `𝒩` (Jaggi et al.);
3. If every `s`–`t_j` path in `𝒩.graph` has at most `D ≥ 1` edges, then
   `H.totalAncestors ≤ (h * (h^D - 1) / (h - 1)) * N`. -/
theorem rational_basis_dag_transfer.{u} {N h : ℕ} (hh : 2 ≤ h) (𝒩 : MulticastNetwork N h)
    (hsink_ne : ∀ j : Fin N, 𝒩.sinks j ≠ 𝒩.source) :
    ∃ H : ReducedRationalBasisDAG 𝒩,
      (∀ (F : Type u) [Field F] [Fintype F],
        H.totalAncestors ^ (h - 1) ≤ Fintype.card F ^ h → IsSolvableOver 𝒩 F) ∧
      (∀ (F : Type u) [Field F] [Fintype F],
        N ≤ Fintype.card F → IsSolvableOver 𝒩 F) ∧
      (∀ D : ℕ, 1 ≤ D →
        (∀ j : Fin N, ∀ L, IsEdgePath 𝒩.graph 𝒩.source (𝒩.sinks j) L → L.length ≤ D) →
        H.totalAncestors ≤ (h * (h ^ D - 1) / (h - 1)) * N) := by
  classical
  -- Step 1: Rational specialization
  obtain ⟨v, Tsink, hv_span, hT_dst, hT_li⟩ := exists_rational_solution 𝒩 hsink_ne
  -- Step 2: For each edge e with v e ≠ 0 and src e ≠ source, pick inclusion-minimal B0 e ⊆ inEdges (src e)
  -- with v e ∈ span ℚ (v '' B0 e). By minimality, v is ℚ-linearly independent on B0 e, so |B0 e| ≤ h!
  have hmin_basis : ∀ e : Fin 𝒩.graph.nE, v e ≠ 0 → 𝒩.graph.src e ≠ 𝒩.source →
      ∃ B : Finset (Fin 𝒩.graph.nE),
        (∀ p ∈ B, 𝒩.graph.dst p = 𝒩.graph.src e) ∧
        v e ∈ Submodule.span ℚ (v '' (B : Set (Fin 𝒩.graph.nE))) ∧
        LinearIndependent ℚ (fun p : B => v p.1) ∧
        B.card ≤ h := by
    intro e hve hsrc
    -- Among all subsets S ⊆ inEdges(src e) spanning v e, pick one of minimum cardinality
    let inF : Finset (Fin 𝒩.graph.nE) := Finset.univ.filter fun p => 𝒩.graph.dst p = 𝒩.graph.src e
    have hinF_span : v e ∈ Submodule.span ℚ (v '' (inF : Set (Fin 𝒩.graph.nE))) := by
      have h1 := hv_span e hsrc
      have hset : (inF : Set (Fin 𝒩.graph.nE)) = inEdges 𝒩.graph (𝒩.graph.src e) := by
        ext p; simp [inF, inEdges]
      rwa [hset]
    let valid : Finset (Finset (Fin 𝒩.graph.nE)) :=
      inF.powerset.filter fun S => v e ∈ Submodule.span ℚ (v '' (S : Set (Fin 𝒩.graph.nE)))
    have hval_ne : valid.Nonempty := ⟨inF, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hinF_span⟩⟩
    obtain ⟨B, hB_mem, hB_min⟩ := valid.exists_min_image Finset.card hval_ne
    have hB_sub : B ⊆ inF := Finset.mem_powerset.mp (Finset.mem_filter.mp hB_mem).1
    have hB_span : v e ∈ Submodule.span ℚ (v '' (B : Set (Fin 𝒩.graph.nE))) := (Finset.mem_filter.mp hB_mem).2
    -- Prove LinearIndependent ℚ (fun p : B => v p.1) by minimality of B.card!
    have hB_li : LinearIndependent ℚ (fun p : B => v p.1) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨p₀, hp₀⟩
      -- Express v p₀ as linear combination of B.erase p₀, contradicting minimality of B!
      have hp0_span : v p₀.1 ∈ Submodule.span ℚ (v '' ((B.erase p₀.1 : Finset _) : Set (Fin 𝒩.graph.nE))) := by
        have hsum : g p₀ • v p₀.1 + ∑ p ∈ Finset.univ.erase p₀, g p • v p.1 = 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₀)] at hg; exact hg
        have hvp0 : v p₀.1 = ∑ p ∈ Finset.univ.erase p₀, (-(g p₀)⁻¹ * g p) • v p.1 := by
          have h1 : g p₀ • v p₀.1 = -(∑ p ∈ Finset.univ.erase p₀, g p • v p.1) := eq_neg_of_add_eq_zero_left hsum
          calc v p₀.1 = (g p₀)⁻¹ • (g p₀ • v p₀.1) := by rw [smul_smul, inv_mul_cancel₀ hp₀, one_smul]
            _ = (g p₀)⁻¹ • (-(∑ p ∈ Finset.univ.erase p₀, g p • v p.1)) := by rw [h1]
            _ = ∑ p ∈ Finset.univ.erase p₀, (-(g p₀)⁻¹ * g p) • v p.1 := by
              rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun p _ => by rw [smul_smul, neg_mul, neg_smul]
        rw [hvp0]
        refine Submodule.sum_mem _ fun p hp => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        have hne : p.1 ≠ p₀.1 := fun h => (Finset.mem_erase.mp hp).1 (Subtype.ext h)
        exact ⟨p.1, Finset.mem_erase.mpr ⟨hne, p.2⟩, rfl⟩
      have hspan_er : v e ∈ Submodule.span ℚ (v '' ((B.erase p₀.1 : Finset _) : Set (Fin 𝒩.graph.nE))) := by
        have hsub : v '' (B : Set (Fin 𝒩.graph.nE)) ⊆
            (Submodule.span ℚ (v '' ((B.erase p₀.1 : Finset _) : Set (Fin 𝒩.graph.nE))) : Set (Fin h → ℚ)) := by
          rintro _ ⟨q, hq, rfl⟩
          by_cases hqp : q = p₀.1
          · rw [hqp]; exact hp0_span
          · exact Submodule.subset_span ⟨q, Finset.mem_erase.mpr ⟨hqp, hq⟩, rfl⟩
        exact Submodule.span_le.mpr hsub hB_span
      have her_valid : B.erase p₀.1 ∈ valid :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hB_sub), hspan_er⟩
      have hle := hB_min (B.erase p₀.1) her_valid
      have hlt := Finset.card_erase_lt_of_mem p₀.2
      omega
    have hB_card : B.card ≤ h := by
      have h1 := hB_li.fintype_card_le_finrank
      simpa [Module.finrank_pi] using h1
    exact ⟨B, fun p hp => (Finset.mem_filter.mp (hB_sub hp)).2, hB_span, hB_li, hB_card⟩
  let B0 : Fin 𝒩.graph.nE → Finset (Fin 𝒩.graph.nE) := fun e =>
    if h1 : v e ≠ 0 ∧ 𝒩.graph.src e ≠ 𝒩.source then (hmin_basis e h1.1 h1.2).choose else ∅
  have hB0_dst : ∀ e p, p ∈ B0 e → 𝒩.graph.dst p = 𝒩.graph.src e := by
    intro e p hp; dsimp only [B0] at hp; split_ifs at hp with h1
    · exact (hmin_basis e h1.1 h1.2).choose_spec.1 p hp
    · simp at hp
  have hB0_span : ∀ e, v e ≠ 0 → 𝒩.graph.src e ≠ 𝒩.source →
      v e ∈ Submodule.span ℚ (v '' (B0 e : Set (Fin 𝒩.graph.nE))) := fun e h1 h2 => by
    have hB0_eq : B0 e = (hmin_basis e h1 h2).choose := dif_pos ⟨h1, h2⟩
    rw [hB0_eq]
    exact (hmin_basis e h1 h2).choose_spec.2.1
  have hB0_li : ∀ e, LinearIndependent ℚ (fun p : B0 e => v p.1) := by
    intro e
    by_cases h1 : v e ≠ 0 ∧ 𝒩.graph.src e ≠ 𝒩.source
    · have hB0_eq : B0 e = (hmin_basis e h1.1 h1.2).choose := dif_pos h1
      have hli := (hmin_basis e h1.1 h1.2).choose_spec.2.2.1
      exact hli.comp (fun p : B0 e => (⟨p.1, hB0_eq ▸ p.2⟩ : (hmin_basis e h1.1 h1.2).choose))
        (fun a b h => Subtype.ext (by simpa using congr_arg Subtype.val h))
    · have hB0_eq : B0 e = ∅ := by simp [B0, h1]
      haveI : IsEmpty (B0 e) := by rw [hB0_eq]; infer_instance
      exact linearIndependent_empty_type
  have hB0_card : ∀ e, (B0 e).card ≤ h := by
    intro e; dsimp only [B0]; split_ifs with h1
    · exact (hmin_basis e h1.1 h1.2).choose_spec.2.2.2
    · simp
  -- Step 3: Copy contraction via transitive representative `rep e` (strong recursion on (src e).val)
  let rep : Fin 𝒩.graph.nE → Fin 𝒩.graph.nE :=
    WellFounded.fix (InvImage.wf (fun e : Fin 𝒩.graph.nE => (𝒩.graph.src e).val) wellFounded_lt)
      fun e rec =>
        if h1 : (B0 e).card = 1 then
          let p := (Finset.card_eq_one.mp h1).choose
          have hp : p ∈ B0 e := by rw [(Finset.card_eq_one.mp h1).choose_spec]; exact Finset.mem_singleton_self p
          rec p (by have := 𝒩.graph.acyclic p; rw [hB0_dst e p hp] at this; exact this)
        else e
  have hrep_non1 : ∀ e, (B0 e).card ≠ 1 → rep e = e := by
    intro e h; dsimp only [rep]; rw [WellFounded.fix_eq]; simp [h]
  have hrep_one : ∀ e (h1 : (B0 e).card = 1),
      rep e = rep (Finset.card_eq_one.mp h1).choose := by
    intro e h1; dsimp only [rep]; rw [WellFounded.fix_eq]; simp [h1]
  have hrep_prop : ∀ e : Fin 𝒩.graph.nE,
      (B0 (rep e)).card ≠ 1 ∧
      𝒩.graph.src (rep e) ≤ 𝒩.graph.src e ∧
      (v e ≠ 0 → ∃ c : ℚ, c ≠ 0 ∧ v e = c • v (rep e)) := by
    intro e
    induction hs : (𝒩.graph.src e).val using Nat.strong_induction_on generalizing e with
    | ind m ih =>
      by_cases h1 : (B0 e).card = 1
      · set p := (Finset.card_eq_one.mp h1).choose
        have hp_eq : B0 e = {p} := (Finset.card_eq_one.mp h1).choose_spec
        have hp_mem : p ∈ B0 e := by rw [hp_eq]; simp
        have hlt : (𝒩.graph.src p).val < m := by
          rw [← hs]; have := 𝒩.graph.acyclic p; rw [hB0_dst e p hp_mem] at this; exact this
        rcases ih _ hlt p rfl with ⟨hcard_p, hsrc_p, hsc_p⟩
        rw [hrep_one e h1]
        refine ⟨hcard_p, le_trans hsrc_p (le_of_lt (by rw [← hB0_dst e p hp_mem]; exact 𝒩.graph.acyclic p)), ?_⟩
        intro hve
        have hsrc_ne : 𝒩.graph.src e ≠ 𝒩.source := by
          intro heq; dsimp only [B0] at h1; simp [heq] at h1
        have hsp := hB0_span e hve hsrc_ne
        rw [hp_eq] at hsp
        simp only [Finset.coe_singleton, Set.image_singleton, Submodule.mem_span_singleton] at hsp
        rcases hsp with ⟨c1, hc1⟩
        have hc1_ne : c1 ≠ 0 := fun h => hve (by rw [← hc1, h, zero_smul])
        have hvp_ne : v p ≠ 0 := fun h => hve (by rw [← hc1, h, smul_zero])
        rcases hsc_p hvp_ne with ⟨c2, hc2, hvp_eq⟩
        exact ⟨c1 * c2, mul_ne_zero hc1_ne hc2, by rw [← hc1, hvp_eq, smul_smul]⟩
      · rw [hrep_non1 e h1]
        exact ⟨h1, le_refl _, fun _ => ⟨1, one_ne_zero, by simp⟩⟩
  -- Define contracted parents B' e = (B0 e).image rep, and sink sets T'_j = Finset.univ.image (fun k => rep (Tsink j k))
  let B' : Fin 𝒩.graph.nE → Finset (Fin 𝒩.graph.nE) := fun e => (B0 e).image rep
  have hB'_lt : ∀ e p, p ∈ B' e → 𝒩.graph.src p < 𝒩.graph.src e := by
    intro e p hp
    rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
    exact lt_of_le_of_lt (hrep_prop q).2.1 (by rw [← hB0_dst e q hq]; exact 𝒩.graph.acyclic q)
  have hB'_span : ∀ e, v e ≠ 0 → 𝒩.graph.src e ≠ 𝒩.source →
      v e ∈ Submodule.span ℚ (v '' (B' e : Set (Fin 𝒩.graph.nE))) := by
    intro e hve hsrc
    have hsp := hB0_span e hve hsrc
    have hsub : v '' (B0 e : Set (Fin 𝒩.graph.nE)) ⊆
        (Submodule.span ℚ (v '' (B' e : Set (Fin 𝒩.graph.nE))) : Set (Fin h → ℚ)) := by
      rintro _ ⟨q, hq, rfl⟩
      have hvq : v q ≠ 0 := (hB0_li e).ne_zero ⟨q, hq⟩
      rcases (hrep_prop q).2.2 hvq with ⟨c, _, hcq⟩
      rw [hcq]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨rep q, Finset.mem_image_of_mem rep hq, rfl⟩)
    exact Submodule.span_le.mpr hsub hsp
  have hB'_card_le : ∀ e, (B' e).card ≤ h := fun e =>
    le_trans Finset.card_image_le (hB0_card e)
  have hB'_not_one : ∀ e, (B0 e).card ≠ 1 → (B' e).card ≠ 1 := by
    intro e hne1 hcard1
    -- If |(B0 e).image rep| = 1 while |B0 e| ≥ 2, two distinct q₁, q₂ ∈ B0 e share rep,
    -- so v q₁ and v q₂ are both nonzero multiples of v (rep q₁), contradicting hB0_li e!
    by_cases h0 : (B0 e).card = 0
    · dsimp only [B'] at hcard1; rw [Finset.card_eq_zero.mp h0] at hcard1; simp at hcard1
    · have hge2 : 2 ≤ (B0 e).card := by omega
      obtain ⟨T2, hT2sub, hT2card⟩ := Finset.exists_subset_card_eq hge2
      rw [Finset.card_eq_two] at hT2card
      rcases hT2card with ⟨q1, q2, hq12, rfl⟩
      have hq1 : q1 ∈ B0 e := hT2sub (by simp)
      have hq2 : q2 ∈ B0 e := hT2sub (by simp)
      obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard1
      have hr1 : rep q1 = r := Finset.mem_singleton.mp (hr ▸ Finset.mem_image_of_mem rep hq1)
      have hr2 : rep q2 = r := Finset.mem_singleton.mp (hr ▸ Finset.mem_image_of_mem rep hq2)
      rcases (hrep_prop q1).2.2 ((hB0_li e).ne_zero ⟨q1, hq1⟩) with ⟨c1, hc1, hcq1⟩
      rcases (hrep_prop q2).2.2 ((hB0_li e).ne_zero ⟨q2, hq2⟩) with ⟨c2, hc2, hcq2⟩
      rw [hr1] at hcq1; rw [hr2] at hcq2
      -- c2 • v q1 - c1 • v q2 = 0 contradicts LinearIndependent (hB0_li e)!
      have hdep := Fintype.linearIndependent_iff.mp (hB0_li e)
        (fun x : B0 e => if x.1 = q1 then c2 else if x.1 = q2 then -c1 else 0)
        (by
          rw [Finset.sum_eq_add ⟨q1, hq1⟩ ⟨q2, hq2⟩ (fun h => hq12 (congr_arg Subtype.val h))]
          · simp only [↓reduceIte, hq12.symm, hcq1, hcq2, smul_smul]
            ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
          · intro x _ hx
            have h1 : x.1 ≠ q1 := fun h => hx.1 (Subtype.ext h)
            have h2 : x.1 ≠ q2 := fun h => hx.2 (Subtype.ext h)
            simp [h1, h2]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro h; exact absurd (Finset.mem_univ _) h)
      have := hdep ⟨q1, hq1⟩
      simp at this
      exact hc2 this
  -- Step 4: Ancestor sets A_j (computed by fixpoint / reachability in B')
  -- Define AncestorOf x y inductively: y ∈ AncestorOf x if y = x or ∃ z ∈ B' x, y ∈ AncestorOf z
  let ancOf : Fin 𝒩.graph.nE → Finset (Fin 𝒩.graph.nE) :=
    WellFounded.fix (InvImage.wf (fun e : Fin 𝒩.graph.nE => (𝒩.graph.src e).val) wellFounded_lt)
      fun e rec =>
        insert e ((B' e).attach.biUnion fun p => rec p.1 (hB'_lt e p.1 p.2))
  have hanc_eq : ∀ e, ancOf e = insert e ((B' e).biUnion ancOf) := by
    intro e
    dsimp only [ancOf]
    rw [WellFounded.fix_eq]
    ext x
    simp
  have hanc_self : ∀ e, e ∈ ancOf e := fun e => by rw [hanc_eq]; exact Finset.mem_insert_self _ _
  have hanc_step : ∀ e p, p ∈ B' e → ancOf p ⊆ ancOf e := fun e p hp x hx => by
    rw [hanc_eq e]; exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨p, hp, hx⟩)
  let Tsink' : Fin N → Finset (Fin 𝒩.graph.nE) := fun j =>
    Finset.univ.image (fun k : Fin h => rep (Tsink j k))
  let A_j : Fin N → Finset (Fin 𝒩.graph.nE) := fun j => (Tsink' j).biUnion ancOf
  let VH : Finset (Fin 𝒩.graph.nE) := Finset.univ.biUnion A_j
  -- Upward closure of A_j: if y ∈ A_j and x ∈ B' y, then x ∈ A_j!
  have hAj_up : ∀ j y x, y ∈ A_j j → x ∈ B' y → x ∈ A_j j := by
    intro j y x hy hxy
    -- Prove ancOf is transitive: y ∈ ancOf r → ancOf y ⊆ ancOf r
    have htrans : ∀ r y, y ∈ ancOf r → ancOf y ⊆ ancOf r := by
      intro r
      induction hs : (𝒩.graph.src r).val using Nat.strong_induction_on generalizing r with
      | ind m ih =>
        intro y hy
        rw [hanc_eq r] at hy
        rcases Finset.mem_insert.mp hy with rfl | hbu
        · exact Finset.Subset.refl _
        · rcases Finset.mem_biUnion.mp hbu with ⟨p, hp, hyp⟩
          have hlt : (𝒩.graph.src p).val < m := by rw [← hs]; exact hB'_lt r p hp
          exact (ih _ hlt p rfl y hyp).trans (hanc_step r p hp)
    rcases Finset.mem_biUnion.mp hy with ⟨r, hr, hyr⟩
    exact Finset.mem_biUnion.mpr ⟨r, hr, htrans r y hyr (hanc_step y x hxy (hanc_self x))⟩
  -- Every e ∈ VH has (B0 e).card ≠ 1 and v e ≠ 0!
  have hVH_prop : ∀ e ∈ VH, (B0 e).card ≠ 1 ∧ v e ≠ 0 := by
    have hanc_prop : ∀ r, (B0 r).card ≠ 1 → v r ≠ 0 → ∀ e ∈ ancOf r, (B0 e).card ≠ 1 ∧ v e ≠ 0 := by
      intro r
      induction hs : (𝒩.graph.src r).val using Nat.strong_induction_on generalizing r with
      | ind m ih =>
        intro hr1 hvr e he
        rw [hanc_eq r] at he
        rcases Finset.mem_insert.mp he with rfl | hbu
        · exact ⟨hr1, hvr⟩
        · rcases Finset.mem_biUnion.mp hbu with ⟨p, hp, hep⟩
          rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
          have hvq : v q ≠ 0 := (hB0_li r).ne_zero ⟨q, hq⟩
          rcases (hrep_prop q).2.2 hvq with ⟨c, hc, hcq⟩
          have hvrep : v (rep q) ≠ 0 := fun h => hvq (by rw [hcq, h, smul_zero])
          have hlt : (𝒩.graph.src (rep q)).val < m := by rw [← hs]; exact hB'_lt r (rep q) hp
          exact ih _ hlt (rep q) rfl (hrep_prop q).1 hvrep e hep
    intro e he
    rcases Finset.mem_biUnion.mp he with ⟨j, _, heA⟩
    rcases Finset.mem_biUnion.mp heA with ⟨r, hr, her⟩
    rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
    have hvk : v (Tsink j k) ≠ 0 := (hT_li j).ne_zero k
    rcases (hrep_prop (Tsink j k)).2.2 hvk with ⟨c, _, hck⟩
    have hvrep : v (rep (Tsink j k)) ≠ 0 := fun h => hvk (by rw [hck, h, smul_zero])
    exact hanc_prop (rep (Tsink j k)) (hrep_prop _).1 hvrep e her
  -- Also Tsink' j is ℚ-linearly independent (size h)!
  have hTsink'_li : ∀ j : Fin N, LinearIndependent ℚ (fun x : Tsink' j => v x.1) := by
    intro j
    -- Since rep (Tsink j k) is a nonzero multiple of v (Tsink j k), the map k ↦ rep (Tsink j k) is injective!
    have hinj : Function.Injective (fun k : Fin h => rep (Tsink j k)) := by
      intro k1 k2 heq
      by_contra hne
      rcases (hrep_prop (Tsink j k1)).2.2 ((hT_li j).ne_zero k1) with ⟨c1, hc1, h1⟩
      rcases (hrep_prop (Tsink j k2)).2.2 ((hT_li j).ne_zero k2) with ⟨c2, hc2, h2⟩
      have heq' : rep (Tsink j k1) = rep (Tsink j k2) := heq
      rw [heq'] at h1
      have hdep := Fintype.linearIndependent_iff.mp (hT_li j)
        (fun k => if k = k1 then c2 else if k = k2 then -c1 else 0)
        (by
          rw [Finset.sum_eq_add k1 k2 hne]
          · simp only [↓reduceIte, Ne.symm hne, h1, h2, smul_smul]
            ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
          · intro k _ hk; simp [hk.1, hk.2]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro h; exact absurd (Finset.mem_univ _) h)
      have := hdep k1; simp at this; exact hc2 this
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 : ∀ k : Fin h, ∃ c : ℚ, c ≠ 0 ∧ v (Tsink j k) = c • v (rep (Tsink j k)) :=
      fun k => (hrep_prop (Tsink j k)).2.2 ((hT_li j).ne_zero k)
    choose c hc hceq using h1
    have hsum : ∑ k : Fin h, (g ⟨rep (Tsink j k), Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩ * (c k)⁻¹) • v (Tsink j k) = 0 := by
      have hrew : (∑ k : Fin h, (g ⟨rep (Tsink j k), Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩ * (c k)⁻¹) • v (Tsink j k)) =
          ∑ x : Tsink' j, g x • v x.1 := by
        refine Finset.sum_bij (fun k _ => ⟨rep (Tsink j k), Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro k1 _ k2 _ h; exact hinj (congr_arg Subtype.val h)
        · intro ⟨x, hx⟩ _; rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩; exact ⟨k, Finset.mem_univ _, rfl⟩
        · intro k _
          rw [hceq k, smul_smul, mul_assoc, inv_mul_cancel₀ (hc k), mul_one]
      rw [hrew]; exact hg
    have hzero := Fintype.linearIndependent_iff.mp (hT_li j) _ hsum
    intro ⟨x, hx⟩
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    have := hzero k
    exact (mul_eq_zero.mp this).resolve_right (inv_ne_zero (hc k))
  have hAj_minimal (j : Fin N) (S : Finset (Fin 𝒩.graph.nE))
      (hTs : ∀ k, rep (Tsink j k) ∈ S)
      (hclosed : ∀ e p, e ∈ S → p ∈ B' e → p ∈ S) : A_j j ⊆ S := by
    have hsub (e : Fin 𝒩.graph.nE) : e ∈ S → ancOf e ⊆ S := by
      induction he : (𝒩.graph.src e).val using Nat.strong_induction_on generalizing e with
      | ind n ih =>
        intro heS x hx
        rw [hanc_eq e] at hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact heS
        · obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
          have hlt : (𝒩.graph.src p).val < n := he ▸ hB'_lt e p hp
          exact ih _ hlt p rfl (hclosed e p heS hp) hx
    intro e he
    obtain ⟨p, hp, hep⟩ := Finset.mem_biUnion.mp he
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hp
    exact hsub _ (hTs k) hep
  have hdecode (j : Fin N) (_ : 𝒩.sinks j ≠ 𝒩.source) :
      Submodule.span ℚ (v '' inEdges 𝒩.graph (𝒩.sinks j)) = ⊤ := by
    have htop : Submodule.span ℚ (Set.range fun k : Fin h => v (Tsink j k)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card (hT_li j), Module.finrank_pi, Fintype.card_fin]
    rw [eq_top_iff, ← htop]
    apply Submodule.span_mono
    rintro _ ⟨k, rfl⟩
    exact ⟨Tsink j k, hT_dst j k, rfl⟩
  let H : ReducedRationalBasisDAG 𝒩 :=
    { code := ⟨v, hv_span, hdecode⟩
      originalParents := B0
      parents_incoming := hB0_dst
      source_parents_empty := fun e he => by simp [B0, he]
      originalParents_independent := hB0_li
      originalParents_span := hB0_span
      representative := rep
      representative_fixed := hrep_non1
      representative_copy := fun e p hp => by
        have hc : (B0 e).card = 1 := by simp [hp]
        let q := (Finset.card_eq_one.mp hc).choose
        have hq : B0 e = {q} := (Finset.card_eq_one.mp hc).choose_spec
        have hmem : q ∈ B0 e := by rw [hq]; exact Finset.mem_singleton_self _
        have hchosen : q = p := Finset.mem_singleton.mp (hp ▸ hmem)
        rw [hrep_one e hc]
        exact congr_arg rep hchosen
      sinkInput := Tsink
      sinkInput_incoming := hT_dst
      sinkInput_independent := hT_li
      verts := VH
      parents := B'
      parents_eq := fun _ => rfl
      ancestors := A_j
      verts_eq := rfl
      ancestors_sub := fun j => Finset.subset_biUnion_of_mem A_j (Finset.mem_univ j)
      ancestors_contains_sink := fun j k => Finset.mem_biUnion.mpr
        ⟨rep (Tsink j k), Finset.mem_image_of_mem _ (Finset.mem_univ k), hanc_self _⟩
      ancestors_closed := hAj_up
      ancestors_minimal := hAj_minimal
      parents_card_le := fun e _ => hB'_card_le e
      parents_not_one := fun e he => hB'_not_one e (hVH_prop e he).1 }
  -- Step 5: Decreasing-cnt topological sort of VH
  let cnt : Fin 𝒩.graph.nE → ℕ := fun x => (Finset.univ.filter fun j : Fin N => x ∈ A_j j).card
  have hsum_cnt : ∑ x ∈ VH, cnt x = H.totalAncestors := by
    rw [H.totalAncestors_eq]
    simp only [cnt, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (H.ancestors_sub j)]
  -- Order VH by decreasing cnt, ties broken by increasing (src x).val, then edge index x.val
  let leOrder : Fin 𝒩.graph.nE → Fin 𝒩.graph.nE → Prop := fun x y =>
    cnt y < cnt x ∨
    (cnt y = cnt x ∧ (𝒩.graph.src x).val < (𝒩.graph.src y).val) ∨
    (cnt y = cnt x ∧ (𝒩.graph.src x).val = (𝒩.graph.src y).val ∧ x.val ≤ y.val)
  have hle_total : Std.Total leOrder := ⟨fun a b => by dsimp only [leOrder]; omega⟩
  have hle_trans : IsTrans (Fin 𝒩.graph.nE) leOrder := ⟨fun a b c h1 h2 => by dsimp only [leOrder] at h1 h2 ⊢; omega⟩
  have hle_antisymm : Std.Antisymm leOrder := ⟨fun a b h1 h2 => by
    dsimp only [leOrder] at h1 h2; exact Fin.ext (by omega)⟩
  let uList : List (Fin 𝒩.graph.nE) := VH.sort leOrder
  set m := uList.length with hm_def
  have hu_nodup : uList.Nodup := VH.sort_nodup leOrder
  have hu_mem : ∀ x, x ∈ uList ↔ x ∈ VH := fun x => Finset.mem_sort leOrder
  have hu_sorted : uList.Pairwise leOrder := Finset.pairwise_sort VH leOrder
  let u : Fin m → Fin 𝒩.graph.nE := fun i => uList[i.val]'i.isLt
  have hu_inj : Function.Injective u := fun i j hij =>
    Fin.ext ((List.Nodup.getElem_inj_iff hu_nodup).mp hij)
  have hu_in_VH : ∀ i : Fin m, u i ∈ VH := fun i => (hu_mem _).mp (List.getElem_mem _)
  -- Monotonicity of cnt: if i ≤ j then cnt (u j) ≤ cnt (u i)
  have hcnt_anti : ∀ i j : Fin m, i.val ≤ j.val → cnt (u j) ≤ cnt (u i) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with h | hlt
    · have : i = j := Fin.ext h; rw [this]
    · have hle := List.pairwise_iff_getElem.mp hu_sorted i.val j.val i.isLt j.isLt hlt
      change leOrder (u i) (u j) at hle
      dsimp only [leOrder] at hle; omega
  -- Key bound: (i + 1) * cnt (u i) ≤ H.totalAncestors
  have hcnt_bound : ∀ i : Fin m, (i.val + 1) * cnt (u i) ≤ H.totalAncestors := by
    intro i
    let pref : Finset (Fin m) := Finset.univ.filter fun r : Fin m => r.val ≤ i.val
    have hpref_card : pref.card = i.val + 1 := by
      have hbij : pref.card = (Finset.range (i.val + 1)).card := by
        refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
        · intro r hr; simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          simp only [Finset.mem_range]; omega
        · intro r1 _ r2 _ h; exact Fin.ext h
        · intro k hk; simp only [Finset.mem_range] at hk
          have hi_lt : i.val < m := i.isLt
          have hk_lt : k < m := by omega
          exact ⟨⟨k, hk_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show k ≤ i.val by omega⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have hsum_pref : (i.val + 1) * cnt (u i) ≤ ∑ r ∈ pref, cnt (u r) := by
      calc (i.val + 1) * cnt (u i) = ∑ _r ∈ pref, cnt (u i) := by simp [hpref_card]
        _ ≤ ∑ r ∈ pref, cnt (u r) := Finset.sum_le_sum fun r hr =>
            hcnt_anti r i (Finset.mem_filter.mp hr).2
    have hsum_le : ∑ r ∈ pref, cnt (u r) ≤ ∑ x ∈ VH, cnt x := by
      rw [← Finset.sum_image (f := cnt) (g := u) (fun a _ b _ h => hu_inj h)]
      exact Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun r _ => hu_in_VH r)
    rw [← hsum_cnt]
    exact le_trans hsum_pref hsum_le
  -- Topological order property: if x ∈ B' (u i) then ∃ r < i, u r = x!
  have htopo : ∀ i : Fin m, ∀ x ∈ B' (u i), ∃ r : Fin m, r.val < i.val ∧ u r = x := by
    intro i x hx
    have hxVH : x ∈ VH := by
      rcases Finset.mem_biUnion.mp (hu_in_VH i) with ⟨j, _, huiA⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hAj_up j (u i) x huiA hx⟩
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem ((hu_mem x).mpr hxVH)
    refine ⟨⟨idx, hidx_lt⟩, ?_, hidx_eq⟩
    have hcnt_ge : cnt (u i) ≤ cnt x := by
      apply Finset.card_le_card
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAj_up j (u i) x (Finset.mem_filter.mp hj).2 hx⟩
    have hsrc_lt : (𝒩.graph.src x).val < (𝒩.graph.src (u i)).val := hB'_lt (u i) x hx
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with heq | hgt
    · have : x = u i := by rw [← hidx_eq]; exact congr_arg (fun t : Fin m => u t) (Fin.ext heq.symm)
      rw [this] at hsrc_lt; exact lt_irrefl _ hsrc_lt
    · have hle := List.pairwise_iff_getElem.mp hu_sorted i.val idx i.isLt hidx_lt hgt
      change leOrder (u i) (uList[idx]'hidx_lt) at hle
      rw [hidx_eq] at hle
      dsimp only [leOrder] at hle
      omega
  -- Prefix set of first k vertices: prefV k = {u r | r < k}
  let prefV (k : ℕ) : Finset (Fin 𝒩.graph.nE) :=
    (Finset.univ.filter fun r : Fin m => r.val < k).image u
  -- Step 6: Backward basis sweep
  have hsweep :
      ∃ (S : ∀ (t : ℕ), t ≤ m → Fin N → Finset (Fin 𝒩.graph.nE))
        (pChoice : Fin m → Fin N → Fin 𝒩.graph.nE),
        (∀ j, S m (le_refl m) j = Tsink' j) ∧
        (∀ t (htm : t ≤ m) (j : Fin N),
          S t htm j ⊆ A_j j ∩ prefV t ∧
          LinearIndependent ℚ (fun x : S t htm j => v x.1) ∧
          (S t htm j).card ≤ h) ∧
        (∀ (i : Fin m) (j : Fin N),
          let Si1 := S (i.val + 1) i.isLt j
          let Si := S i.val (le_of_lt i.isLt) j
          (u i ∉ Si1 → Si = Si1) ∧
          (u i ∈ Si1 → B' (u i) = ∅ → Si = Si1.erase (u i)) ∧
          (u i ∈ Si1 → (B' (u i)).Nonempty →
            pChoice i j ∈ B' (u i) ∧
            pChoice i j ∉ Si1.erase (u i) ∧
            Si = insert (pChoice i j) (Si1.erase (u i)))) := by
    suffices hgen : ∀ d : ℕ, d ≤ m →
        ∃ (S : ∀ (t : ℕ), m - d ≤ t → t ≤ m → Fin N → Finset (Fin 𝒩.graph.nE))
          (pChoice : ∀ (i : Fin m), m - d ≤ i.val → Fin N → Fin 𝒩.graph.nE),
          (∀ j, S m (by omega) (le_refl m) j = Tsink' j) ∧
          (∀ t (hkt : m - d ≤ t) (htm : t ≤ m) (j : Fin N),
            S t hkt htm j ⊆ A_j j ∩ prefV t ∧
            LinearIndependent ℚ (fun x : S t hkt htm j => v x.1) ∧
            (S t hkt htm j).card ≤ h) ∧
          (∀ (i : Fin m) (hki : m - d ≤ i.val) (j : Fin N),
            let Si1 := S (i.val + 1) (by omega) i.isLt j
            let Si := S i.val hki (le_of_lt i.isLt) j
            (u i ∉ Si1 → Si = Si1) ∧
            (u i ∈ Si1 → B' (u i) = ∅ → Si = Si1.erase (u i)) ∧
            (u i ∈ Si1 → (B' (u i)).Nonempty →
              pChoice i hki j ∈ B' (u i) ∧
              pChoice i hki j ∉ Si1.erase (u i) ∧
              Si = insert (pChoice i hki j) (Si1.erase (u i)))) by
      rcases hgen m (le_refl m) with ⟨Sfull, pFull, h1, h2, h3⟩
      exact ⟨fun t htm j => Sfull t (by omega) htm j, fun i j => pFull i (by omega) j,
        h1, fun t htm j => h2 t (by omega) htm j, fun i j => h3 i (by omega) j⟩
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      refine ⟨fun _ _ _ j => Tsink' j, fun i hi _ => absurd hi (not_le.mpr i.isLt),
        fun _ => rfl, ?_, fun i hi => absurd hi (not_le.mpr i.isLt)⟩
      intro t hmt htm j
      have hteq : t = m := by omega
      subst hteq
      refine ⟨?_, hTsink'_li j, ?_⟩
      · intro x hx
        have hxA : x ∈ A_j j := Finset.mem_biUnion.mpr ⟨x, hx, hanc_self x⟩
        have hxVH : x ∈ VH := H.ancestors_sub j hxA
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem ((hu_mem x).mpr hxVH)
        exact Finset.mem_inter.mpr ⟨hxA, Finset.mem_image.mpr ⟨⟨idx, hidx_lt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_lt⟩, hidx_eq⟩⟩
      · exact le_trans Finset.card_image_le (by simp)
    | succ d ih =>
      intro hdm
      rcases ih (by omega) with ⟨Sprev, pPrev, hSm, hSinv, hSstep⟩
      let i0 : Fin m := ⟨m - (d + 1), by omega⟩
      have hex_p : ∀ j : Fin N,
          let Si1 := Sprev (m - d) (le_refl _) (by omega) j
          u i0 ∈ Si1 → (B' (u i0)).Nonempty →
          ∃ p ∈ B' (u i0), p ∉ Si1.erase (u i0) ∧
            LinearIndependent ℚ (fun x : (insert p (Si1.erase (u i0)) : Finset (Fin 𝒩.graph.nE)) => v x.1) := by
        intro j Si1 hui hBne
        have hli := (hSinv (m - d) (le_refl _) (by omega) j).2.1
        have hve_ne : v (u i0) ≠ 0 := (hVH_prop (u i0) (hu_in_VH i0)).2
        have hsrc_ne : 𝒩.graph.src (u i0) ≠ 𝒩.source := by
          intro hsrc
          rcases hBne with ⟨p, hp⟩
          rcases Finset.mem_image.mp hp with ⟨q, hq, _⟩
          dsimp only [B0] at hq; simp [hsrc] at hq
        have hsp_ui : v (u i0) ∈ Submodule.span ℚ (v '' (B' (u i0) : Set (Fin 𝒩.graph.nE))) :=
          hB'_span (u i0) hve_ne hsrc_ne
        let P := Si1.erase (u i0)
        have hnot_sp : v (u i0) ∉ Submodule.span ℚ (v '' (P : Set (Fin 𝒩.graph.nE))) := by
          intro hmem
          rw [Finsupp.mem_span_image_iff_linearCombination] at hmem
          rcases hmem with ⟨l, hl, heq⟩
          rw [Finsupp.mem_supported] at hl
          have hdep := Fintype.linearIndependent_iff.mp hli
            (fun x : Si1 => if x.1 = u i0 then -1 else l x.1)
            (by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨u i0, hui⟩ : Si1))]
              simp only [↓reduceIte, neg_smul, one_smul]
              rw [← heq, Finsupp.linearCombination_apply, Finsupp.sum]
              have hsum_eq : ∑ x ∈ Finset.univ.erase (⟨u i0, hui⟩ : Si1),
                  (if x.1 = u i0 then (-1 : ℚ) else l x.1) • v x.1 =
                  ∑ p ∈ l.support, l p • v p := by
                have h1 : ∑ x ∈ Finset.univ.erase (⟨u i0, hui⟩ : Si1),
                    (if x.1 = u i0 then (-1 : ℚ) else l x.1) • v x.1 =
                    ∑ p ∈ P, l p • v p := by
                  refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
                  · intro x hx; exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h), x.2⟩
                  · intro x1 _ x2 _ h; exact Subtype.ext h
                  · intro p hp; exact ⟨⟨p, Finset.mem_of_mem_erase hp⟩,
                      Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hp).1 (congr_arg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
                  · intro x hx; have hne : x.1 ≠ u i0 := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h); simp [hne]
                rw [h1]
                exact (Finset.sum_subset (Finset.coe_subset.mp hl) fun p _ hp => by
                  rw [Finsupp.notMem_support_iff.mp hp, zero_smul]).symm
              rw [hsum_eq, neg_add_cancel])
          have := hdep ⟨u i0, hui⟩; simp at this
        have hex : ∃ p ∈ B' (u i0), v p ∉ Submodule.span ℚ (v '' (P : Set (Fin 𝒩.graph.nE))) := by
          by_contra hno; push Not at hno
          exact hnot_sp (Submodule.span_le.mpr (by rintro _ ⟨p, hp, rfl⟩; exact hno p hp) hsp_ui)
        rcases hex with ⟨p, hpB, hp_not_sp⟩
        have hp_not_P : p ∉ P := fun h => hp_not_sp (Submodule.subset_span ⟨p, h, rfl⟩)
        refine ⟨p, hpB, hp_not_P, ?_⟩
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hg_p : g ⟨p, Finset.mem_insert_self _ _⟩ = 0 := by
          by_contra hgp
          apply hp_not_sp
          let pSub : (insert p P : Finset (Fin 𝒩.graph.nE)) := ⟨p, Finset.mem_insert_self _ _⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pSub)] at hg
          have hvp : v p = ∑ x ∈ Finset.univ.erase pSub,
              (-(g pSub)⁻¹ * g x) • v x.1 := by
            have h1 := eq_neg_of_add_eq_zero_left hg
            calc v p = (g pSub)⁻¹ • (g pSub • v p) := by
                  rw [smul_smul, inv_mul_cancel₀ hgp, one_smul]
              _ = (g pSub)⁻¹ • (-(∑ x ∈ Finset.univ.erase pSub, g x • v x.1)) := by rw [h1]
              _ = _ := by
                rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun x _ => by rw [smul_smul, neg_mul, neg_smul]
          rw [hvp]
          refine Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
          have hne : x.1 ≠ p := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
          exact ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hne, rfl⟩
        let pSub : (insert p P : Finset (Fin 𝒩.graph.nE)) := ⟨p, Finset.mem_insert_self _ _⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pSub), hg_p, zero_smul, zero_add] at hg
        have hdep := Fintype.linearIndependent_iff.mp hli
          (fun x : Si1 => if hx : x.1 ∈ P then g ⟨x.1, Finset.mem_insert_of_mem hx⟩ else 0)
          (by
            rw [← hg]
            refine Finset.sum_bij_ne_zero (fun x hx _ => ⟨x.1, by
                have hne : x.1 ≠ p := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
                exact Finset.mem_of_mem_erase ((Finset.mem_insert.mp x.2).resolve_left hne)⟩)
              ?_ ?_ ?_ ?_ |>.symm
            · intro x hx _; exact Finset.mem_univ _
            · intro x1 _ _ x2 _ _ h; exact Subtype.ext (by simpa using congr_arg Subtype.val h)
            · intro x _ hxne
              have hxP : x.1 ∈ P := by by_contra h; simp [h] at hxne
              have hx_ne_p : x.1 ≠ p := fun h => hp_not_P (h ▸ hxP)
              refine ⟨⟨x.1, Finset.mem_insert_of_mem hxP⟩,
                Finset.mem_erase.mpr ⟨fun h => hx_ne_p (congr_arg Subtype.val h), Finset.mem_univ _⟩,
                by simpa [hxP] using hxne, Subtype.ext rfl⟩
            · intro x hx _
              have hne : x.1 ≠ p := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
              have hxP : x.1 ∈ P := (Finset.mem_insert.mp x.2).resolve_left hne
              simp [hxP])
        intro x
        by_cases hxp : x.1 = p
        · have : x = ⟨p, Finset.mem_insert_self _ _⟩ := Subtype.ext hxp
          rw [this]; exact hg_p
        · have hxP : x.1 ∈ P := (Finset.mem_insert.mp x.2).resolve_left hxp
          have := hdep ⟨x.1, Finset.mem_of_mem_erase hxP⟩
          simpa [hxP] using this
      let p0 : Fin N → Fin 𝒩.graph.nE := fun j =>
        let Si1 := Sprev (m - d) (le_refl _) (by omega) j
        if h1 : u i0 ∈ Si1 ∧ (B' (u i0)).Nonempty then (hex_p j h1.1 h1.2).choose else u i0
      let S0 : Fin N → Finset (Fin 𝒩.graph.nE) := fun j =>
        let Si1 := Sprev (m - d) (le_refl _) (by omega) j
        if h1 : u i0 ∉ Si1 then Si1
        else if h2 : (B' (u i0)).Nonempty then insert (p0 j) (Si1.erase (u i0))
        else Si1.erase (u i0)
      let Snew : ∀ (t : ℕ), m - (d + 1) ≤ t → t ≤ m → Fin N → Finset (Fin 𝒩.graph.nE) :=
        fun t hkt htm j =>
          if hle : m - d ≤ t then Sprev t hle htm j else S0 j
      let pNew : ∀ (i : Fin m), m - (d + 1) ≤ i.val → Fin N → Fin 𝒩.graph.nE :=
        fun i hki j =>
          if hle : m - d ≤ i.val then pPrev i hle j else p0 j
      refine ⟨Snew, pNew, ?_, ?_, ?_⟩
      · intro j; dsimp only [Snew]; rw [dif_pos (by omega)]; exact hSm j
      · intro t hkt htm j
        by_cases hle : m - d ≤ t
        · have hEq : Snew t hkt htm j = Sprev t hle htm j := dif_pos hle
          rw [hEq]
          exact hSinv t hle htm j
        · have hEq : Snew t hkt htm j = S0 j := dif_neg hle
          rw [hEq]
          have hteq : t = m - (d + 1) := by omega
          subst hteq
          set Si1 := Sprev (m - d) (le_refl _) (by omega) j
          rcases hSinv (m - d) (le_refl _) (by omega) j with ⟨hsub1, hli1, hcard1⟩
          have hi0_val : i0.val = m - (d + 1) := rfl
          have hsub_pref : ∀ x ∈ Si1, x ≠ u i0 → x ∈ A_j j ∩ prefV (m - (d + 1)) := by
            intro x hx hne
            rcases Finset.mem_inter.mp (hsub1 hx) with ⟨hxA, hxP⟩
            rcases Finset.mem_image.mp hxP with ⟨r, hr, rfl⟩
            have hr_lt : r.val < m - d := (Finset.mem_filter.mp hr).2
            have hr_ne : r.val ≠ i0.val := fun h => hne (congr_arg u (Fin.ext h))
            exact Finset.mem_inter.mpr ⟨hxA, Finset.mem_image.mpr ⟨r,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩⟩
          by_cases h1 : u i0 ∉ Si1
          · have hS0_eq : S0 j = Si1 := dif_pos h1
            rw [hS0_eq]
            exact ⟨fun x hx => hsub_pref x hx (fun h => h1 (h ▸ hx)), hli1, hcard1⟩
          · have hui : u i0 ∈ Si1 := not_not.mp h1
            by_cases h2 : (B' (u i0)).Nonempty
            · have hp_spec := (hex_p j hui h2).choose_spec
              have hp0_eq : p0 j = (hex_p j hui h2).choose := dif_pos ⟨hui, h2⟩
              have hS0_eq : S0 j = insert (p0 j) (Si1.erase (u i0)) := by
                dsimp only [S0]; rw [dif_neg h1, dif_pos h2]
              rw [hS0_eq, hp0_eq]
              refine ⟨?_, hp_spec.2.2, ?_⟩
              · intro x hx
                rcases Finset.mem_insert.mp hx with rfl | hxer
                · have huiA : u i0 ∈ A_j j := (Finset.mem_inter.mp (hsub1 hui)).1
                  have hpA : (hex_p j hui h2).choose ∈ A_j j := hAj_up j (u i0) _ huiA hp_spec.1
                  rcases htopo i0 _ hp_spec.1 with ⟨r, hri0, hr_eq⟩
                  exact Finset.mem_inter.mpr ⟨hpA, Finset.mem_image.mpr ⟨r,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, hr_eq⟩⟩
                · exact hsub_pref x (Finset.mem_of_mem_erase hxer) (Finset.ne_of_mem_erase hxer)
              · rw [Finset.card_insert_of_notMem hp_spec.2.1, Finset.card_erase_of_mem hui]
                have : 1 ≤ Si1.card := Finset.card_pos.mpr ⟨u i0, hui⟩
                have : Si1.card ≤ h := hcard1
                omega
            · have hS0_eq : S0 j = Si1.erase (u i0) := by
                dsimp only [S0]; rw [dif_neg h1, dif_neg h2]
              rw [hS0_eq]
              refine ⟨fun x hx => hsub_pref x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx), ?_, ?_⟩
              · exact hli1.comp (fun x : Si1.erase (u i0) => (⟨x.1, Finset.mem_of_mem_erase x.2⟩ : Si1))
                  (fun a b h => Subtype.ext (by simpa using congr_arg Subtype.val h))
              · exact le_trans (Finset.card_le_card (Finset.erase_subset _ _)) hcard1
      · intro i hki j
        by_cases hle : m - d ≤ i.val
        · have h1 : Snew (i.val + 1) (by omega) i.isLt j = Sprev (i.val + 1) (by omega) i.isLt j := by
            dsimp only [Snew]; rw [dif_pos (by omega)]
          have h2 : Snew i.val hki (le_of_lt i.isLt) j = Sprev i.val hle (le_of_lt i.isLt) j := by
            dsimp only [Snew]; rw [dif_pos hle]
          have h3 : pNew i hki j = pPrev i hle j := by dsimp only [pNew]; rw [dif_pos hle]
          simp only [h1, h2, h3]
          exact hSstep i hle j
        · have hi_eq : i = i0 := Fin.ext (by simp [i0]; omega)
          subst hi_eq
          have h1 : Snew (i0.val + 1) (by omega) i0.isLt j = Sprev (m - d) (le_refl _) (by omega) j := by
            dsimp only [Snew]; rw [dif_pos (by omega)]
            congr 1; simp [i0]; omega
          have h2 : Snew i0.val hki (le_of_lt i0.isLt) j = S0 j := by
            dsimp only [Snew]; rw [dif_neg hle]
          have h3 : pNew i0 hki j = p0 j := by dsimp only [pNew]; rw [dif_neg hle]
          simp only [h1, h2, h3]
          refine ⟨fun hnot => by simp [S0, hnot], fun hui hemp => by simp [S0, hui, hemp], fun hui hne => ?_⟩
          have hp_spec := (hex_p j hui hne).choose_spec
          have hp0_eq : p0 j = (hex_p j hui hne).choose := by simp [p0, hui, hne]
          exact ⟨hp0_eq ▸ hp_spec.1, hp0_eq ▸ hp_spec.2.1, by simp [S0, hui, hne]⟩
  obtain ⟨S, pChoice, hSm, hSinv, hSstep⟩ := hsweep
  -- Step 7: Forward transfer over ANY finite field F satisfying either A^(h-1) ≤ q^h OR N ≤ q!
  have hforward : ∀ (F : Type u) [Field F] [Fintype F],
      (H.totalAncestors ^ (h - 1) ≤ Fintype.card F ^ h ∨ N ≤ Fintype.card F) →
      IsSolvableOver 𝒩 F := by
    intro F _ _ hcond
    have hind_fwd : ∀ t : ℕ, (htm : t ≤ m) →
        ∃ w : Fin 𝒩.graph.nE → (Fin h → F),
          (∀ r : Fin m, r.val < t → (B' (u r)).Nonempty →
            w (u r) ∈ Submodule.span F (w '' (B' (u r) : Set (Fin 𝒩.graph.nE)))) ∧
          (∀ j : Fin N, LinearIndependent F (fun x : S t htm j => w x.1)) := by
      intro t
      induction t with
      | zero =>
        intro htm
        refine ⟨fun _ => 0, fun r hr => by omega, fun j => ?_⟩
        have hsub : S 0 htm j ⊆ A_j j ∩ prefV 0 := (hSinv 0 htm j).1
        have hemp : S 0 htm j = ∅ := by
          ext x; simp only [Finset.notMem_empty, iff_false]
          intro hx; have := (Finset.mem_inter.mp (hsub hx)).2
          simp [prefV] at this
        haveI : IsEmpty (S 0 htm j) := by rw [hemp]; infer_instance
        exact linearIndependent_empty_type
      | succ t ih =>
        intro htm
        rcases ih (by omega) with ⟨w, hw_span, hw_li⟩
        let i : Fin m := ⟨t, htm⟩
        let Ui : Submodule F (Fin h → F) :=
          if (B' (u i)).Nonempty then Submodule.span F (w '' (B' (u i) : Set (Fin 𝒩.graph.nE)))
          else ⊤
        let Ji : Finset (Fin N) := Finset.univ.filter fun j => u i ∈ S (t + 1) htm j
        let Pj : Fin N → Finset (Fin 𝒩.graph.nE) := fun j => (S (t + 1) htm j).erase (u i)
        have hproper : ∀ j ∈ Ji, Ui ⊓ Submodule.span F (w '' (Pj j : Set (Fin 𝒩.graph.nE))) < Ui := by
          intro j hj
          have hui : u i ∈ S (t + 1) htm j := (Finset.mem_filter.mp hj).2
          rw [lt_iff_le_and_ne]
          refine ⟨inf_le_left, fun heq => ?_⟩
          have hsub_le : Ui ≤ Submodule.span F (w '' (Pj j : Set (Fin 𝒩.graph.nE))) := by
            rw [← heq]; exact inf_le_right
          by_cases hBne : (B' (u i)).Nonempty
          · have hstep := (hSstep i j).2.2 hui hBne
            have hpB : pChoice i j ∈ B' (u i) := hstep.1
            have hpNotP : pChoice i j ∉ Pj j := hstep.2.1
            have hSi_eq : S t (by omega) j = insert (pChoice i j) (Pj j) := hstep.2.2
            have hwp_in : w (pChoice i j) ∈ Submodule.span F (w '' (Pj j : Set (Fin 𝒩.graph.nE))) :=
              hsub_le (by simp only [Ui, hBne, ↓reduceIte]; exact Submodule.subset_span ⟨pChoice i j, hpB, rfl⟩)
            rw [Finsupp.mem_span_image_iff_linearCombination] at hwp_in
            rcases hwp_in with ⟨l, hl, hleq⟩
            rw [Finsupp.mem_supported] at hl
            have hp_in_St : pChoice i j ∈ S t (by omega) j := hSi_eq ▸ Finset.mem_insert_self _ _
            have hdep := Fintype.linearIndependent_iff.mp (hw_li j)
              (fun x : S t (by omega) j => if x.1 = pChoice i j then -1 else l x.1)
              (by
                let pSub : S t (by omega) j := ⟨pChoice i j, hp_in_St⟩
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pSub)]
                simp only [pSub, ↓reduceIte, neg_smul, one_smul]
                rw [← hleq, Finsupp.linearCombination_apply, Finsupp.sum]
                have h1 : ∑ x ∈ Finset.univ.erase (⟨pChoice i j, hp_in_St⟩ : S t (by omega) j),
                    (if x.1 = pChoice i j then (-1 : F) else l x.1) • w x.1 =
                    ∑ p ∈ Pj j, l p • w p := by
                  refine Finset.sum_bij (fun x _ => x.1) ?_ ?_ ?_ ?_
                  · intro x hx
                    have hne : x.1 ≠ pChoice i j := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
                    exact (Finset.mem_insert.mp (hSi_eq ▸ x.2)).resolve_left hne
                  · intro x1 _ x2 _ h; exact Subtype.ext h
                  · intro p hp
                    have hne : p ≠ pChoice i j := fun h => hpNotP (h ▸ hp)
                    exact ⟨⟨p, hSi_eq ▸ Finset.mem_insert_of_mem hp⟩,
                      Finset.mem_erase.mpr ⟨fun h => hne (congr_arg Subtype.val h), Finset.mem_univ _⟩, rfl⟩
                  · intro x hx
                    have hne : x.1 ≠ pChoice i j := fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h)
                    simp [hne]
                rw [h1, ← Finset.sum_subset (Finset.coe_subset.mp hl) fun p _ hp => by
                  rw [Finsupp.notMem_support_iff.mp hp, zero_smul], neg_add_cancel])
            have := hdep ⟨pChoice i j, hp_in_St⟩; simp at this
          · simp only [Ui, hBne, ↓reduceIte] at hsub_le
            have htop : Submodule.span F (w '' (Pj j : Set (Fin 𝒩.graph.nE))) = ⊤ := top_le_iff.mp hsub_le
            have hfr1 : Module.finrank F (Submodule.span F (w '' (Pj j : Set (Fin 𝒩.graph.nE)))) = h := by
              rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin]
            have hfr2 : Module.finrank F (Submodule.span F (w '' (Pj j : Set (Fin 𝒩.graph.nE)))) ≤ (Pj j).card := by
              have himg : w '' (Pj j : Set (Fin 𝒩.graph.nE)) = Set.range (fun x : Pj j => w x.1) := by
                ext y; simp
              rw [himg]
              exact le_trans (finrank_span_le_card _) (by
                simpa using Finset.card_image_le (f := fun x : Pj j => w x.1) (s := (Pj j).attach))
            have hcard_le : (Pj j).card ≤ h - 1 := by
              have h1 := (hSinv (t + 1) htm j).2.2
              have hpos : 1 ≤ (S (t + 1) htm j).card := Finset.card_pos.mpr ⟨u i, hui⟩
              rw [Finset.card_erase_of_mem hui]; omega
            omega
        let forbW : Finset (Submodule F (Fin h → F)) :=
          Ji.image fun j => Ui ⊓ Submodule.span F (w '' (Pj j : Set (Fin 𝒩.graph.nE)))
        have hforb_le_q : forbW.card ≤ Fintype.card F := by
          rcases hcond with hA_cond | hN_cond
          · have hJi_le_cnt : Ji.card ≤ cnt (u i) := by
              apply Finset.card_le_card
              intro j hj
              have hui := (Finset.mem_filter.mp hj).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp ((hSinv (t + 1) htm j).1 hui)).1⟩
            have hK_le_cnt : forbW.card ≤ cnt (u i) := le_trans Finset.card_image_le hJi_le_cnt
            have hK_le_pow : forbW.card ≤ (t + 1) ^ (h - 1) := by
              have h1 : forbW.card ≤ (Ji.image Pj).card := by
                have heq : forbW = (Ji.image Pj).image (fun (P : Finset (Fin 𝒩.graph.nE)) => Ui ⊓ Submodule.span F (w '' (P : Set (Fin 𝒩.graph.nE)))) := by
                  ext M
                  simp only [forbW, Finset.mem_image]
                  constructor
                  · rintro ⟨j, hj, rfl⟩; exact ⟨Pj j, ⟨j, hj, rfl⟩, rfl⟩
                  · rintro ⟨P, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j, hj, rfl⟩
                rw [heq]; exact Finset.card_image_le
              have hsub_pow : Ji.image Pj ⊆ (Finset.range h).biUnion fun s => (prefV t).powersetCard s := by
                intro P hP
                rcases Finset.mem_image.mp hP with ⟨j, hj, rfl⟩
                have hui := (Finset.mem_filter.mp hj).2
                have hPcard : (Pj j).card < h := by
                  have hle := (hSinv (t + 1) htm j).2.2
                  rw [Finset.card_erase_of_mem hui]
                  have : 1 ≤ (S (t + 1) htm j).card := Finset.card_pos.mpr ⟨u i, hui⟩
                  omega
                have hPsub : Pj j ⊆ prefV t := by
                  intro x hx
                  have hx1 := (Finset.mem_inter.mp ((hSinv (t + 1) htm j).1 (Finset.mem_of_mem_erase hx))).2
                  rcases Finset.mem_image.mp hx1 with ⟨r, hr, rfl⟩
                  have hr_lt : r.val < t + 1 := (Finset.mem_filter.mp hr).2
                  have hr_ne : r.val ≠ t := fun h => (Finset.ne_of_mem_erase hx) (congr_arg u (Fin.ext h))
                  exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
                exact Finset.mem_biUnion.mpr ⟨(Pj j).card, Finset.mem_range.mpr hPcard,
                  Finset.mem_powersetCard.mpr ⟨hPsub, rfl⟩⟩
              have hpref_card : (prefV t).card = t := by
                rw [Finset.card_image_of_injective _ hu_inj]
                have hbij : (Finset.univ.filter fun r : Fin m => r.val < t).card = (Finset.range t).card := by
                  refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
                  · intro r hr; exact Finset.mem_range.mpr (Finset.mem_filter.mp hr).2
                  · intro r1 _ r2 _ h; exact Fin.ext h
                  · intro k hk; exact ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩
                rw [hbij, Finset.card_range]
              calc forbW.card ≤ (Ji.image Pj).card := h1
                _ ≤ ((Finset.range h).biUnion fun s => (prefV t).powersetCard s).card := Finset.card_le_card hsub_pow
                _ ≤ ∑ s ∈ Finset.range h, ((prefV t).powersetCard s).card := Finset.card_biUnion_le
                _ = ∑ s ∈ Finset.range h, t.choose s := by simp [Finset.card_powersetCard, hpref_card]
                _ ≤ (t + 1) ^ (h - 1) := by simpa using sum_range_choose_le_pow (t + 1) h (by omega) (by omega)
            have hpow_le : forbW.card ^ h ≤ Fintype.card F ^ h := by
              have h1 : forbW.card ^ h = forbW.card * forbW.card ^ (h - 1) := by
                rw [← pow_succ', Nat.sub_add_cancel (by omega)]
              calc forbW.card ^ h = forbW.card * forbW.card ^ (h - 1) := h1
                _ ≤ (t + 1) ^ (h - 1) * forbW.card ^ (h - 1) := Nat.mul_le_mul_right _ hK_le_pow
                _ = ((t + 1) * forbW.card) ^ (h - 1) := (mul_pow _ _ _).symm
                _ ≤ ((t + 1) * cnt (u i)) ^ (h - 1) := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hK_le_cnt) _
                _ ≤ H.totalAncestors ^ (h - 1) := Nat.pow_le_pow_left (hcnt_bound i) _
                _ ≤ Fintype.card F ^ h := hA_cond
            exact le_of_pow_le_pow_left₀ (by omega : h ≠ 0) (Nat.zero_le _) hpow_le
          · calc forbW.card ≤ Ji.card := Finset.card_image_le
              _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ Ji
              _ = N := Finset.card_fin N
              _ ≤ Fintype.card F := hN_cond
        have hex_vec : ∃ x ∈ Ui, ∀ M ∈ forbW, x ∉ M := by
          by_cases hJi : Ji.Nonempty
          · obtain ⟨j0, hj0⟩ := hJi
            have hUi_ne : Ui ≠ ⊥ := fun hbot => by
              have := hproper j0 hj0
              rw [hbot] at this
              exact not_lt_bot this
            exact exists_not_mem_proper_subspaces Ui hUi_ne forbW hforb_le_q (fun M hM => by
              rcases Finset.mem_image.mp hM with ⟨j, hj, rfl⟩
              exact hproper j hj)
          · rw [Finset.not_nonempty_iff_eq_empty] at hJi
            exact ⟨0, Ui.zero_mem, by simp [forbW, hJi]⟩
        rcases hex_vec with ⟨xNew, hxUi, hxAvoid⟩
        let w' := Function.update w (u i) xNew
        have hi_val : i.val = t := rfl
        have hw'_pref : ∀ x ∈ prefV t, w' x = w x := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
          have hne : u r ≠ u i := fun h => by
            have heq := congr_arg Fin.val (hu_inj h); have := (Finset.mem_filter.mp hr).2; omega
          exact Function.update_of_ne hne xNew w
        refine ⟨w', ?_, ?_⟩
        · intro r hr hBne
          by_cases hrt : r.val = t
          · have hri : r = i := Fin.ext hrt
            subst hri
            simp only [w', Function.update_self]
            have hmem : xNew ∈ Submodule.span F (w '' (B' (u i) : Set (Fin 𝒩.graph.nE))) := by
              simpa [Ui, hBne] using hxUi
            have himg : w '' (B' (u i) : Set (Fin 𝒩.graph.nE)) = w' '' (B' (u i) : Set (Fin 𝒩.graph.nE)) := by
              ext y; simp only [Set.mem_image, Finset.mem_coe]
              refine exists_congr fun p => and_congr_right fun hp => ?_
              rcases htopo i p hp with ⟨r', hr'i, rfl⟩
              rw [hw'_pref (u r') (Finset.mem_image.mpr ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'i⟩, rfl⟩)]
            rwa [← himg]
          · have hlt : r.val < t := by omega
            have hne : u r ≠ u i := fun h => by have := congr_arg Fin.val (hu_inj h); omega
            simp only [w', Function.update_of_ne hne]
            have hmem := hw_span r hlt hBne
            have himg : w '' (B' (u r) : Set (Fin 𝒩.graph.nE)) = w' '' (B' (u r) : Set (Fin 𝒩.graph.nE)) := by
              ext y; simp only [Set.mem_image, Finset.mem_coe]
              refine exists_congr fun p => and_congr_right fun hp => ?_
              rcases htopo r p hp with ⟨r', hr'r, rfl⟩
              rw [hw'_pref (u r') (Finset.mem_image.mpr ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hr'r hlt⟩, rfl⟩)]
            rwa [← himg]
        · intro j
          by_cases hui : u i ∈ S (t + 1) htm j
          · have hjJi : j ∈ Ji := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hui⟩
            have hPsub : Pj j ⊆ prefV t := by
              intro x hx
              have hx1 := (Finset.mem_inter.mp ((hSinv (t + 1) htm j).1 (Finset.mem_of_mem_erase hx))).2
              rcases Finset.mem_image.mp hx1 with ⟨r, hr, rfl⟩
              have hr_lt : r.val < t + 1 := (Finset.mem_filter.mp hr).2
              have hr_ne : r.val ≠ t := fun h => (Finset.ne_of_mem_erase hx) (congr_arg u (Fin.ext h))
              exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩
            have hP_li : LinearIndependent F (fun x : Pj j => w x.1) := by
              have hPsub_St : Pj j ⊆ S t (by omega) j := by
                by_cases hBne : (B' (u i)).Nonempty
                · rw [(hSstep i j).2.2 hui hBne |>.2.2]; exact Finset.subset_insert _ _
                · have hemp : B' (u i) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBne
                  rw [(hSstep i j).2.1 hui hemp]
              exact (hw_li j).comp (fun x : Pj j => (⟨x.1, hPsub_St x.2⟩ : S t (by omega) j))
                (fun a b h => Subtype.ext (by simpa using congr_arg Subtype.val h))
            have hxNew_not_sp : xNew ∉ Submodule.span F (w '' (Pj j : Set (Fin 𝒩.graph.nE))) := by
              intro hmem
              exact hxAvoid (Ui ⊓ Submodule.span F (w '' (Pj j : Set (Fin 𝒩.graph.nE))))
                (Finset.mem_image_of_mem _ hjJi) ⟨hxUi, hmem⟩
            rw [Fintype.linearIndependent_iff]
            intro g hg
            let uiSub : S (t + 1) htm j := ⟨u i, hui⟩
            have hgui : g uiSub = 0 := by
              by_contra hgnz
              apply hxNew_not_sp
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ uiSub)] at hg
              have h1 : xNew = ∑ x ∈ Finset.univ.erase uiSub,
                  (-(g uiSub)⁻¹ * g x) • w' x.1 := by
                have hneg := eq_neg_of_add_eq_zero_left hg
                have hwui : w' (u i) = xNew := Function.update_self _ _ _
                change g uiSub • w' (u i) = _ at hneg
                rw [hwui] at hneg
                calc xNew = (g uiSub)⁻¹ • (g uiSub • xNew) := by rw [smul_smul, inv_mul_cancel₀ hgnz, one_smul]
                  _ = (g uiSub)⁻¹ • (-(∑ x ∈ Finset.univ.erase uiSub, g x • w' x.1)) := by rw [hneg]
                  _ = _ := by
                    rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                    refine Finset.sum_congr rfl fun x _ => by rw [smul_smul, neg_mul, neg_smul]
              rw [h1]
              refine Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
              have hxP : x.1 ∈ Pj j := Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h), x.2⟩
              exact ⟨x.1, hxP, hw'_pref x.1 (hPsub hxP) |>.symm⟩
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ uiSub), hgui, zero_smul, zero_add] at hg
            have hdep := Fintype.linearIndependent_iff.mp hP_li
              (fun x : Pj j => g ⟨x.1, Finset.mem_of_mem_erase x.2⟩)
              (by
                rw [← hg]
                refine Finset.sum_bij (fun x _ => ⟨x.1, Finset.mem_of_mem_erase x.2⟩) ?_ ?_ ?_ ?_
                · intro x _; exact Finset.mem_erase.mpr ⟨fun h => (Finset.ne_of_mem_erase x.2) (congr_arg Subtype.val h), Finset.mem_univ _⟩
                · intro x1 _ x2 _ h; exact Subtype.ext (by simpa using congr_arg Subtype.val h)
                · intro x hx
                  have hxP : x.1 ∈ Pj j := Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hx).1 (Subtype.ext h), x.2⟩
                  exact ⟨⟨x.1, hxP⟩, Finset.mem_univ _, Subtype.ext rfl⟩
                · intro x _; rw [hw'_pref x.1 (hPsub x.2)])
            intro x
            by_cases hxu : x.1 = u i
            · have : x = uiSub := Subtype.ext hxu; rw [this]; exact hgui
            · exact hdep ⟨x.1, Finset.mem_erase.mpr ⟨hxu, x.2⟩⟩
          · have hSeq : S (t + 1) htm j = S t (by omega) j := ((hSstep i j).1 hui).symm
            have hsub : S (t + 1) htm j ⊆ prefV t := by
              rw [hSeq]; exact (hSinv t (by omega) j).1.trans Finset.inter_subset_right
            have hfun_eq : (fun x : S (t + 1) htm j => w' x.1) =
                (fun x : S (t + 1) htm j => w x.1) := funext fun x => hw'_pref x.1 (hsub x.2)
            rw [hfun_eq]
            exact (hw_li j).comp (fun x : S (t + 1) htm j => (⟨x.1, Finset.mem_of_subset (le_of_eq hSeq) x.2⟩ : S t (by omega) j))
              (fun a b h => Subtype.ext (by simpa using congr_arg Subtype.val h))
    obtain ⟨w, hw_span, hw_li⟩ := hind_fwd m (le_refl m)
    let wG : Fin 𝒩.graph.nE → (Fin h → F) := fun e => if rep e ∈ VH then w (rep e) else 0
    refine ⟨⟨wG, ?_, ?_⟩⟩
    · intro e hsrc
      by_cases hmem : rep e ∈ VH
      · simp only [wG, hmem, ↓reduceIte]
        by_cases h1 : (B0 e).card = 1
        · set p := (Finset.card_eq_one.mp h1).choose
          have hp_mem : p ∈ B0 e := by rw [(Finset.card_eq_one.mp h1).choose_spec]; exact Finset.mem_singleton_self p
          have hrep_eq : rep e = rep p := hrep_one e h1
          apply Submodule.subset_span
          refine ⟨p, hB0_dst e p hp_mem, ?_⟩
          simp [wG, ← hrep_eq, hmem]
        · have hrep_eq : rep e = e := hrep_non1 e h1
          rw [hrep_eq] at hmem ⊢
          have hve : v e ≠ 0 := (hVH_prop e hmem).2
          have hB0_ne : (B0 e).Nonempty := by
            by_contra hemp
            have h0 : B0 e = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
            have hsp := hB0_span e hve hsrc
            rw [h0] at hsp; simp at hsp; exact hve hsp
          have hB'_ne : (B' e).Nonempty := hB0_ne.image rep
          obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem ((hu_mem e).mpr hmem)
          have hsp := hw_span ⟨idx, hidx_lt⟩ hidx_lt (by simpa [u, hidx_eq] using hB'_ne)
          simp only [u, hidx_eq] at hsp
          refine Submodule.span_mono ?_ hsp
          rintro _ ⟨q, hqB', rfl⟩
          rcases Finset.mem_image.mp hqB' with ⟨p, hpB0, rfl⟩
          have hpVH : rep p ∈ VH := by
            rcases Finset.mem_biUnion.mp hmem with ⟨j, _, heA⟩
            exact H.ancestors_sub j (hAj_up j e (rep p) heA hqB')
          exact ⟨p, hB0_dst e p hpB0, by simp [wG, hpVH]⟩
      · simp only [wG, hmem, ↓reduceIte]; exact Submodule.zero_mem _
    · intro j _
      have hli_j := hw_li j
      have hSm_j : S m (le_refl m) j = Tsink' j := hSm j
      have hcard_T' : (Tsink' j).card = h := by
        have hli_Q := hTsink'_li j
        have hspan_Q : Submodule.span ℚ (Set.range fun x : Tsink' j => v x.1) = ⊤ := by
          have htop : Submodule.span ℚ (Set.range fun k : Fin h => v (Tsink j k)) = ⊤ := by
            apply Submodule.eq_top_of_finrank_eq
            rw [finrank_span_eq_card (hT_li j), Module.finrank_pi, Fintype.card_fin]
          rw [eq_top_iff, ← htop]
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨k, rfl⟩
          dsimp only
          rcases (hrep_prop (Tsink j k)).2.2 ((hT_li j).ne_zero k) with ⟨c, _, hc⟩
          rw [hc]
          exact Submodule.smul_mem _ c (Submodule.subset_span ⟨⟨rep (Tsink j k), Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩, rfl⟩)
        have hfr := finrank_span_eq_card hli_Q
        rw [hspan_Q, finrank_top, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe] at hfr
        exact hfr.symm
      have htop_F : Submodule.span F (Set.range fun x : S m (le_refl m) j => w x.1) = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [finrank_span_eq_card hli_j, Module.finrank_pi, Fintype.card_fin, Fintype.card_coe, hSm_j, hcard_T']
      rw [eq_top_iff, ← htop_F]
      refine Submodule.span_mono ?_
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      rw [hSm_j] at hx
      rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
      have hmemVH : rep (Tsink j k) ∈ VH :=
        H.ancestors_sub j (Finset.mem_biUnion.mpr ⟨rep (Tsink j k),
          Finset.mem_image_of_mem _ (Finset.mem_univ k), hanc_self _⟩)
      exact ⟨Tsink j k, hT_dst j k, by simp [wG, hmemVH]⟩
  -- Step 8: Depth bound |A_j| ≤ h * (h^D - 1) / (h - 1) when every s–t_j path has ≤ D edges!
  have hdepth : ∀ D : ℕ, 1 ≤ D →
      (∀ j : Fin N, ∀ L, IsEdgePath 𝒩.graph 𝒩.source (𝒩.sinks j) L → L.length ≤ D) →
      H.totalAncestors ≤ (h * (h ^ D - 1) / (h - 1)) * N := by
    intro D hD hpath_le
    have hcat_path : ∀ {a b c : Fin 𝒩.graph.nV} {L1 L2 : List (Fin 𝒩.graph.nE)},
        IsEdgePath 𝒩.graph a b L1 → IsEdgePath 𝒩.graph b c L2 → IsEdgePath 𝒩.graph a c (L1 ++ L2) := by
      intro a b c L1 L2 h1 h2
      induction L1 generalizing a with
      | nil => simp only [IsEdgePath] at h1; simpa [h1] using h2
      | cons e es ih => rcases h1 with ⟨ha, hr⟩; exact ⟨ha, ih hr⟩
    have hreach : ∀ e : Fin 𝒩.graph.nE, v e ≠ 0 →
        ∃ L, IsEdgePath 𝒩.graph 𝒩.source (𝒩.graph.dst e) L ∧ 1 ≤ L.length := by
      intro e
      induction hs : (𝒩.graph.src e).val using Nat.strong_induction_on generalizing e with
      | ind s ih =>
        intro hve
        by_cases hsrc : 𝒩.graph.src e = 𝒩.source
        · exact ⟨[e], ⟨hsrc, rfl⟩, by simp⟩
        · have hB0_ne : (B0 e).Nonempty := by
            by_contra hemp
            have h0 : B0 e = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
            have hsp := hB0_span e hve hsrc
            rw [h0] at hsp; simp at hsp; exact hve hsp
          rcases hB0_ne with ⟨p, hp⟩
          have hvp : v p ≠ 0 := (hB0_li e).ne_zero ⟨p, hp⟩
          have hlt : (𝒩.graph.src p).val < s := by
            rw [← hs]; rw [← hB0_dst e p hp]; exact 𝒩.graph.acyclic p
          rcases ih _ hlt p rfl hvp with ⟨Lp, hLp, _⟩
          have hLp' : IsEdgePath 𝒩.graph 𝒩.source (𝒩.graph.src e) Lp := by
            rwa [hB0_dst e p hp] at hLp
          exact ⟨Lp ++ [e], hcat_path hLp' ⟨rfl, rfl⟩, by simp⟩
    have hrep_path : ∀ e : Fin 𝒩.graph.nE, v e ≠ 0 →
        ∃ L, IsEdgePath 𝒩.graph (𝒩.graph.dst (rep e)) (𝒩.graph.dst e) L := by
      intro e
      induction hs : (𝒩.graph.src e).val using Nat.strong_induction_on generalizing e with
      | ind s ih =>
        intro hve
        by_cases h1 : (B0 e).card = 1
        · set p := (Finset.card_eq_one.mp h1).choose
          have hp_mem : p ∈ B0 e := by rw [(Finset.card_eq_one.mp h1).choose_spec]; exact Finset.mem_singleton_self p
          have hvp : v p ≠ 0 := (hB0_li e).ne_zero ⟨p, hp_mem⟩
          have hlt : (𝒩.graph.src p).val < s := by
            rw [← hs]; rw [← hB0_dst e p hp_mem]; exact 𝒩.graph.acyclic p
          rcases ih _ hlt p rfl hvp with ⟨Lp, hLp⟩
          rw [hrep_one e h1]
          have hLp' : IsEdgePath 𝒩.graph (𝒩.graph.dst (rep p)) (𝒩.graph.src e) Lp := by
            rwa [hB0_dst e p hp_mem] at hLp
          exact ⟨Lp ++ [e], hcat_path hLp' ⟨rfl, rfl⟩⟩
        · rw [hrep_non1 e h1]; exact ⟨[], rfl⟩
    have hanc_card : ∀ (d : ℕ), 1 ≤ d → ∀ e ∈ VH,
        (∀ L, IsEdgePath 𝒩.graph 𝒩.source (𝒩.graph.dst e) L → L.length ≤ d) →
        (ancOf e).card ≤ ∑ r ∈ Finset.range d, h ^ r := by
      intro d
      induction d with
      | zero => intro h; omega
      | succ d ih =>
        intro _ e he hlen_e
        rw [hanc_eq e]
        by_cases hd0 : d = 0
        · subst hd0
          have hB'_emp : B' e = ∅ := by
            by_contra hne
            rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨p, hp⟩
            rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
            have hvq : v q ≠ 0 := (hB0_li e).ne_zero ⟨q, hq⟩
            rcases hreach q hvq with ⟨Lq, hLq, hLq1⟩
            have hLq' : IsEdgePath 𝒩.graph 𝒩.source (𝒩.graph.src e) Lq := by rwa [hB0_dst e q hq] at hLq
            have hLe : IsEdgePath 𝒩.graph 𝒩.source (𝒩.graph.dst e) (Lq ++ [e]) :=
              hcat_path hLq' ⟨rfl, rfl⟩
            have := hlen_e (Lq ++ [e]) hLe
            simp only [List.length_append, List.length_singleton] at this; omega
          rw [hB'_emp]; simp
        · have hd1 : 1 ≤ d := by omega
          have hper : ∀ p ∈ B' e, (ancOf p).card ≤ ∑ r ∈ Finset.range d, h ^ r := by
            intro p hp
            rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
            have hpVH : rep q ∈ VH := by
              rcases Finset.mem_biUnion.mp he with ⟨j, _, heA⟩
              exact H.ancestors_sub j (hAj_up j e (rep q) heA hp)
            apply ih hd1 (rep q) hpVH
            intro Lp hLp
            have hvq : v q ≠ 0 := (hB0_li e).ne_zero ⟨q, hq⟩
            rcases hrep_path q hvq with ⟨Lrq, hLrq⟩
            have hLrq' : IsEdgePath 𝒩.graph (𝒩.graph.dst (rep q)) (𝒩.graph.src e) Lrq := by
              rwa [hB0_dst e q hq] at hLrq
            have hLe1 : IsEdgePath 𝒩.graph 𝒩.source (𝒩.graph.src e) (Lp ++ Lrq) := hcat_path hLp hLrq'
            have hLe : IsEdgePath 𝒩.graph 𝒩.source (𝒩.graph.dst e) ((Lp ++ Lrq) ++ [e]) :=
              hcat_path hLe1 ⟨rfl, rfl⟩
            have hle := hlen_e _ hLe
            simp only [List.length_append, List.length_singleton] at hle
            omega
          calc (insert e ((B' e).biUnion ancOf)).card
              ≤ 1 + ((B' e).biUnion ancOf).card := by rw [add_comm]; exact Finset.card_insert_le _ _
            _ ≤ 1 + ∑ p ∈ B' e, (ancOf p).card := by gcongr; exact Finset.card_biUnion_le
            _ ≤ 1 + ∑ _p ∈ B' e, (∑ r ∈ Finset.range d, h ^ r) := by gcongr with p hp; exact hper p hp
            _ = 1 + (B' e).card * ∑ r ∈ Finset.range d, h ^ r := by simp
            _ ≤ 1 + h * ∑ r ∈ Finset.range d, h ^ r := by gcongr; exact hB'_card_le e
            _ = ∑ r ∈ Finset.range (d + 1), h ^ r := by
                rw [Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun r _ => (pow_succ' h r).symm
    have hgeom : h * (∑ r ∈ Finset.range D, h ^ r) = h * (h ^ D - 1) / (h - 1) := by
      have hsum_eq : (h - 1) * ∑ r ∈ Finset.range D, h ^ r = h ^ D - 1 := by
        have h1 : (∑ r ∈ Finset.range D, h ^ r) * (h - 1) = h ^ D - 1 := by
          clear hpath_le hanc_card hcat_path hrep_path hreach hforward hD
          induction D with
          | zero => simp
          | succ k ih =>
            rw [Finset.sum_range_succ, add_mul, ih]
            have hpow : 1 ≤ h ^ k := Nat.one_le_pow k h (by omega)
            have hmul : h ^ k * (h - 1) = h ^ (k + 1) - h ^ k := by
              rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
            rw [hmul]
            have hle : h ^ k ≤ h ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
        rw [mul_comm]; exact h1
      have hmul : h * (h ^ D - 1) = (h - 1) * (h * ∑ r ∈ Finset.range D, h ^ r) := by
        rw [← hsum_eq]; ring
      rw [hmul, Nat.mul_div_right _ (by omega : 0 < h - 1)]
    have hAj_le : ∀ j : Fin N, (A_j j).card ≤ h * (h ^ D - 1) / (h - 1) := by
      intro j
      rw [← hgeom]
      calc (A_j j).card ≤ ∑ e ∈ Tsink' j, (ancOf e).card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ Tsink' j, (∑ r ∈ Finset.range D, h ^ r) := by
            refine Finset.sum_le_sum fun e he => ?_
            rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩
            have heVH : rep (Tsink j k) ∈ VH :=
              H.ancestors_sub j (Finset.mem_biUnion.mpr ⟨rep (Tsink j k), he, hanc_self _⟩)
            apply hanc_card D hD (rep (Tsink j k)) heVH
            intro L hL
            rcases hrep_path (Tsink j k) ((hT_li j).ne_zero k) with ⟨Lrep, hLrep⟩
            have hLrep' : IsEdgePath 𝒩.graph (𝒩.graph.dst (rep (Tsink j k))) (𝒩.sinks j) Lrep := by
              rwa [hT_dst j k] at hLrep
            have htot := hpath_le j (L ++ Lrep) (hcat_path hL hLrep')
            simp only [List.length_append] at htot
            omega
        _ = (Tsink' j).card * ∑ r ∈ Finset.range D, h ^ r := by simp
        _ ≤ h * ∑ r ∈ Finset.range D, h ^ r := by
            gcongr; exact le_trans Finset.card_image_le (by simp)
    rw [H.totalAncestors_eq]
    calc ∑ j : Fin N, (A_j j).card ≤ ∑ _j : Fin N, (h * (h ^ D - 1) / (h - 1)) := Finset.sum_le_sum fun j _ => hAj_le j
      _ = (h * (h ^ D - 1) / (h - 1)) * N := by simp [mul_comm]
  exact ⟨H, fun F _ _ hA => hforward F (Or.inl hA), fun F _ _ hN => hforward F (Or.inr hN), hdepth⟩

/-! ### 5. Main Statements: Theorem 2 and Jaggi's Universal Bound -/

/-- **Theorem 2(a)** (`thm:depth`): For any rate-`h` multicast network `𝒩` (`h ≥ 2`, `t_j ≠ s`),
there exists a reduced rational basis DAG `H` of `𝒩` such that `𝒩` admits a scalar linear code
over every finite field `F` of size `q` satisfying `q ≥ A^{(h-1)/h}` (equivalently `A^(h-1) ≤ q^h`). -/
theorem theorem2_ancestor_count.{u} {N h : ℕ} (hh : 2 ≤ h) (𝒩 : MulticastNetwork N h)
    (hsink_ne : ∀ j : Fin N, 𝒩.sinks j ≠ 𝒩.source) :
    ∃ H : ReducedRationalBasisDAG 𝒩,
      ∀ (F : Type u) [Field F] [Fintype F],
        H.totalAncestors ^ (h - 1) ≤ Fintype.card F ^ h → IsSolvableOver 𝒩 F := by
  obtain ⟨H, hA, _, _⟩ := rational_basis_dag_transfer.{u} hh 𝒩 hsink_ne
  exact ⟨H, hA⟩

/-- **Theorem 2(b)** (`thm:depth`): If every `s`–`t_j` path in `𝒩` has at most `D ≥ 1` edges,
then `𝒩` admits a scalar linear code over every finite field `F` of size `q` satisfying
`((h * (h^D - 1) / (h - 1)) * N)^(h - 1) ≤ q^h`. In particular, at rate `h = 3`, every finite
field `F` with `2 * (3^D * N : ℝ)^(2/3 : ℝ) ≤ Fintype.card F` suffices. -/
theorem theorem2_bounded_depth.{u} {N h D : ℕ} (hh : 2 ≤ h) (hD : 1 ≤ D)
    (𝒩 : MulticastNetwork N h) (hsink_ne : ∀ j : Fin N, 𝒩.sinks j ≠ 𝒩.source)
    (hpath_le : ∀ j : Fin N, ∀ L, IsEdgePath 𝒩.graph 𝒩.source (𝒩.sinks j) L → L.length ≤ D) :
    (∀ (F : Type u) [Field F] [Fintype F],
      ((h * (h ^ D - 1) / (h - 1)) * N) ^ (h - 1) ≤ Fintype.card F ^ h →
      IsSolvableOver 𝒩 F) ∧
    (h = 3 → ∀ (F : Type u) [Field F] [Fintype F],
      2 * ((3 ^ D * N : ℝ) ^ ((2 : ℝ) / 3)) ≤ (Fintype.card F : ℝ) →
      IsSolvableOver 𝒩 F) := by
  obtain ⟨H, hA, _, hdep⟩ := rational_basis_dag_transfer.{u} hh 𝒩 hsink_ne
  have hAle := hdep D hD hpath_le
  refine ⟨fun F _ _ hq => hA F (le_trans (Nat.pow_le_pow_left hAle _) hq), ?_⟩
  intro hh3 F _ _ hq_real
  subst hh3
  apply hA F
  have hbase_nn : (0 : ℝ) ≤ (3 ^ D * N : ℝ) := by positivity
  have hcube : (2 * ((3 ^ D * N : ℝ) ^ ((2 : ℝ) / 3))) ^ 3 ≤ (Fintype.card F : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hq_real 3
  have hpow3 : (((3 ^ D * N : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ)) = (3 ^ D * N : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase_nn]
    norm_num
  have h8 : 8 * (3 ^ D * N : ℝ) ^ 2 ≤ (Fintype.card F : ℝ) ^ 3 := by
    calc 8 * (3 ^ D * N : ℝ) ^ 2 = 2 ^ 3 * (((3 ^ D * N : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ)) := by rw [hpow3]; ring
      _ = (2 * ((3 ^ D * N : ℝ) ^ ((2 : ℝ) / 3))) ^ 3 := by ring
      _ ≤ (Fintype.card F : ℝ) ^ 3 := hcube
  have h8_nat : 8 * (3 ^ D * N) ^ 2 ≤ Fintype.card F ^ 3 := by
    exact_mod_cast h8
  have hH_le : H.totalAncestors ≤ 3 * (3 ^ D - 1) / 2 * N := hAle
  have h32 : 2 * (3 * (3 ^ D - 1) / 2) ≤ 3 * 3 ^ D := by
    have : 2 * (3 * (3 ^ D - 1) / 2) ≤ 3 * (3 ^ D - 1) := Nat.mul_div_le _ 2
    have : 3 ^ D - 1 ≤ 3 ^ D := Nat.sub_le _ _
    omega
  have hsq : H.totalAncestors ^ 2 ≤ 8 * (3 ^ D * N) ^ 2 := by
    have h1 : 4 * H.totalAncestors ^ 2 ≤ 9 * (3 ^ D * N) ^ 2 := by
      have : 2 * H.totalAncestors ≤ 3 * (3 ^ D * N) := by
        calc 2 * H.totalAncestors ≤ 2 * (3 * (3 ^ D - 1) / 2 * N) := Nat.mul_le_mul_left 2 hH_le
          _ = (2 * (3 * (3 ^ D - 1) / 2)) * N := by ring
          _ ≤ (3 * 3 ^ D) * N := Nat.mul_le_mul_right N h32
          _ = 3 * (3 ^ D * N) := by ring
      nlinarith
    nlinarith
  exact le_trans hsq h8_nat

/-- **Jaggi et al. (2005) Universal Bound** (proved directly without external assumptions):
Every rate-`h` (`h ≥ 2`) multicast network `𝒩` with `N` sinks is solvable over every finite
field `F` of cardinality `q ≥ N`. -/
theorem jaggi_universal_bound.{u} {N h : ℕ} (hh : 2 ≤ h) (𝒩 : MulticastNetwork N h)
    (F : Type u) [Field F] [Fintype F] (hq : N ≤ Fintype.card F) :
    IsSolvableOver 𝒩 F := by
  classical
  let activeSinks : Finset (Fin N) := Finset.univ.filter fun j => 𝒩.sinks j ≠ 𝒩.source
  let eAct : Fin activeSinks.card ≃ activeSinks := (Fintype.equivFinOfCardEq (by simp)).symm
  let 𝒩' : MulticastNetwork activeSinks.card h :=
    { graph := 𝒩.graph
      source := 𝒩.source
      sinks := fun j => 𝒩.sinks (eAct j).1
      minCut := fun j => 𝒩.minCut (eAct j).1 }
  have hne' : ∀ j : Fin activeSinks.card, 𝒩'.sinks j ≠ 𝒩'.source :=
    fun j => (Finset.mem_filter.mp (eAct j).2).2
  have hcard_le : activeSinks.card ≤ Fintype.card F :=
    le_trans (by simpa using Finset.card_le_univ activeSinks) hq
  obtain ⟨_, _, hJaggi, _⟩ := rational_basis_dag_transfer.{u} hh 𝒩' hne'
  obtain ⟨C⟩ := hJaggi F hcard_le
  refine ⟨⟨C.vec, C.localSpan, fun j hj => ?_⟩⟩
  have hjA : j ∈ activeSinks := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  let j' : Fin activeSinks.card := eAct.symm ⟨j, hjA⟩
  have heq : 𝒩'.sinks j' = 𝒩.sinks j := by simp [𝒩', j']
  simpa [heq] using C.sinkDecode j' (hne' j')

/-- Consequence of `jaggi_universal_bound`: `qMin N h ≤ nextPrimePower N` for all `h ≥ 2`, `N ≥ 1`. -/
lemma qMin_le_nextPrimePower {N h : ℕ} (hN : 1 ≤ N) (hh : 2 ≤ h) :
    qMin N h ≤ nextPrimePower N := by
  have hne_pp : { q : ℕ | IsPrimePow q ∧ N ≤ q }.Nonempty := by
    obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes N
    exact ⟨p, hp.isPrimePow, hle⟩
  obtain ⟨hq_pp, hNq⟩ := Nat.sInf_mem hne_pp
  set q := nextPrimePower N
  rcases hq_pp with ⟨p, k, hp_prime, hk_pos, hpk⟩
  haveI : Fact (Nat.Prime p) := ⟨Nat.prime_iff.mpr hp_prime⟩
  letI : Fintype (GaloisField p k) := Fintype.ofFinite _
  have hcard_gf : Fintype.card (GaloisField p k) = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k (by omega), hpk]; rfl
  apply csSup_le
  · let G0 : AcyclicMultigraph := ⟨1, 0, Fin.elim0, Fin.elim0, fun e => Fin.elim0 e⟩
    let 𝒩0 : MulticastNetwork N h := ⟨G0, 0, fun _ => 0, fun _ => Or.inl rfl⟩
    exact ⟨qMinNet 𝒩0, 𝒩0, rfl⟩
  · rintro _ ⟨𝒩, rfl⟩
    apply Nat.sInf_le
    refine ⟨GaloisField p k, inferInstance, inferInstance, hcard_gf, ?_⟩
    exact jaggi_universal_bound.{0} hh 𝒩 (GaloisField p k) (by rw [hcard_gf]; exact hNq)

end InfoTheory.PaperProofs.MulticastNetworkCodeFieldSize
