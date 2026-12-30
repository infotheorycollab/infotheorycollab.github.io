import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.SingleSinkFlow
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Single-Sink Source-Tap Scalar Linear Code (Theorem 4 Core)

Proves:
1. **Schwartz–Zippel lemma** (`schwartz_zippel`) over any finite field `K`.
2. **Transfer matrix $T(\beta)$** over `K[β]` with degree bound `≤ L_path`, generic rank `F`,
   and generic `O \ Z`-rank `≥ U` via Menger's theorem (`menger_dag`).
3. **Existence of specialization `(β*, W*)`** over `GaloisField 2 m` for
   `2^m > |Z| * (F * L_path + F - U)` achieving `rank T = F` and
   `S + col(T_{O \ Z}) = col(T)` for all `Z ∈ Zs`.
4. **$Q = T^{-1}(S)$ subspace-complement scalar linear `WiretapCode`** over `GaloisField 2 m`
   achieving exact rate `U`, zero error, and exact perfect secrecy (`I(M; Y_Z) = 0`).
-/

namespace InfoTheory.PaperProofs.SecureNetworkCodingWiretap

open InfoTheory InfoTheory.Bridge Finset BigOperators Matrix
open scoped Topology

/-! ## 1. Schwartz–Zippel Lemma over Finite Fields -/

private lemma finSuccEquiv_leadingCoeff_totalDegree_add {n : ℕ} {K : Type*} [CommSemiring K] [DecidableEq K]
    (p : MvPolynomial (Fin (n + 1)) K) (hp : p ≠ 0) :
    let q := MvPolynomial.finSuccEquiv K n p
    q.natDegree + q.leadingCoeff.totalDegree ≤ p.totalDegree := by
  intro q
  have hq0 : q ≠ 0 := by
    intro h; apply hp; exact (MvPolynomial.finSuccEquiv K n).injective (by simpa [q] using h)
  have hlc0 : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
  -- Pick a monomial s in q.leadingCoeff.support achieving totalDegree
  have hsupp_ne : q.leadingCoeff.support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
  obtain ⟨s, hs_mem, hs_max⟩ := Finset.exists_max_image q.leadingCoeff.support
    (fun s => s.sum fun _ k => k) hsupp_ne
  have htd_eq : q.leadingCoeff.totalDegree = s.sum (fun _ k => k) := by
    unfold MvPolynomial.totalDegree
    apply le_antisymm
    · exact Finset.sup_le fun t ht => hs_max t ht
    · exact Finset.le_sup (f := fun t : Fin n →₀ ℕ => t.sum fun _ k => k) hs_mem
  rw [htd_eq]
  -- Consider monomial Finsupp.cons q.natDegree s in p
  let m : Fin (n + 1) →₀ ℕ := Finsupp.cons q.natDegree s
  have hm_coeff : p.coeff m ≠ 0 := by
    have hcoeff := MvPolynomial.finSuccEquiv_coeff_coeff (R := K) s p q.natDegree
    have hm_eq : m = Finsupp.cons q.natDegree s := rfl
    rw [hm_eq, ← hcoeff]
    change q.leadingCoeff.coeff s ≠ 0
    exact MvPolynomial.mem_support_iff.mp hs_mem
  have hm_mem : m ∈ p.support := MvPolynomial.mem_support_iff.mpr hm_coeff
  have hm_sum : m.sum (fun _ k => k) = q.natDegree + s.sum (fun _ k => k) := by
    simp [m, Finsupp.sum_cons]
  rw [← hm_sum]
  exact Finset.le_sup (f := fun t : Fin (n + 1) →₀ ℕ => t.sum fun _ k => k) hm_mem

/-- Schwartz–Zippel lemma for `Fin n` variables over a finite field `K`. -/
theorem schwartz_zippel_fin {K : Type*} [Field K] [Fintype K] [DecidableEq K] :
    ∀ (n : ℕ) (p : MvPolynomial (Fin n) K), p ≠ 0 → p.totalDegree < Fintype.card K →
      ∃ a : Fin n → K, MvPolynomial.eval a p ≠ 0
  | 0, p, hp, _ => by
    refine ⟨Fin.elim0, ?_⟩
    intro h0
    apply hp
    have heq := (MvPolynomial.isEmptyRingEquiv K (Fin 0)).symm_apply_apply p
    have hval : ∀ q : MvPolynomial (Fin 0) K, MvPolynomial.isEmptyRingEquiv K (Fin 0) q = MvPolynomial.eval Fin.elim0 q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a => simp
      | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | mul_X p₁ i _ => exact Fin.elim0 i
    rw [hval p, h0, map_zero] at heq
    exact heq.symm
  | n + 1, p, hp, hdeg => by
    let q := MvPolynomial.finSuccEquiv K n p
    have hq0 : q ≠ 0 := fun h => hp ((MvPolynomial.finSuccEquiv K n).injective (by simpa [q] using h))
    have hlc0 : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
    have hdeg_split : q.natDegree + q.leadingCoeff.totalDegree ≤ p.totalDegree :=
      finSuccEquiv_leadingCoeff_totalDegree_add p hp
    have hlc_deg : q.leadingCoeff.totalDegree < Fintype.card K := by omega
    obtain ⟨a', ha'⟩ := schwartz_zippel_fin n q.leadingCoeff hlc0 hlc_deg
    let r : Polynomial K := q.map (MvPolynomial.eval a')
    have hr_coeff : r.coeff q.natDegree = MvPolynomial.eval a' q.leadingCoeff := by
      simp only [r, Polynomial.coeff_map, Polynomial.leadingCoeff]
    have hr0 : r ≠ 0 := by
      intro h; rw [h, Polynomial.coeff_zero] at hr_coeff; exact ha' hr_coeff.symm
    have hr_deg : r.natDegree ≤ q.natDegree := Polynomial.natDegree_map_le
    have hroots_lt : r.roots.toFinset.card < Fintype.card K := by
      calc r.roots.toFinset.card ≤ r.roots.card := Multiset.toFinset_card_le _
        _ ≤ r.natDegree := Polynomial.card_roots' r
        _ ≤ q.natDegree := hr_deg
        _ < Fintype.card K := by omega
    have hne_univ : r.roots.toFinset ≠ Finset.univ := by
      intro h; rw [h, Finset.card_univ] at hroots_lt; exact lt_irrefl _ hroots_lt
    obtain ⟨a₀, ha₀_not⟩ : ∃ a₀ : K, a₀ ∉ r.roots.toFinset := by
      by_contra hall; push_neg at hall
      exact hne_univ (Finset.eq_univ_iff_forall.mpr hall)
    have hr_ne : r.eval a₀ ≠ 0 := by
      intro hev
      apply ha₀_not
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hr0]
      exact hev
    refine ⟨Fin.cons a₀ a', ?_⟩
    rw [MvPolynomial.eval_eq_eval_mv_eval']
    have hmap_eval : Polynomial.eval a₀ (Polynomial.map (MvPolynomial.eval a') q) = r.eval a₀ := rfl
    simpa [q, r, Polynomial.eval_map] using hr_ne

/-- **Schwartz–Zippel lemma** over any finite variable type `σ` and finite field `K`. -/
theorem schwartz_zippel {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K] [Fintype K] [DecidableEq K]
    (p : MvPolynomial σ K) (hp : p ≠ 0) (hdeg : p.totalDegree < Fintype.card K) :
    ∃ a : σ → K, MvPolynomial.eval a p ≠ 0 := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let p' : MvPolynomial (Fin (Fintype.card σ)) K := MvPolynomial.rename e p
  have hp' : p' ≠ 0 := by
    intro h; apply hp
    have := congrArg (MvPolynomial.rename e.symm) h
    simpa [p', MvPolynomial.rename_rename] using this
  have hdeg' : p'.totalDegree ≤ p.totalDegree := MvPolynomial.totalDegree_rename_le e p
  obtain ⟨a', ha'⟩ := schwartz_zippel_fin (Fintype.card σ) p' hp' (lt_of_le_of_lt hdeg' hdeg)
  refine ⟨a' ∘ e, ?_⟩
  rwa [← MvPolynomial.eval_rename]

/-! ## 2. Local Coding Indeterminates and Transfer Matrix `T(β)` -/

/-- Local coding indeterminate indices: pairs `(e_in, e_out)` meeting at a non-source node. -/
def LocalIdx (G : WiretapDAG) : Type :=
  { p : Fin G.numE × Fin G.numE // G.head p.1 = G.tail p.2 ∧ G.tail p.2 ≠ G.source }

instance (G : WiretapDAG) : Fintype (LocalIdx G) := by unfold LocalIdx; infer_instance
instance (G : WiretapDAG) : DecidableEq (LocalIdx G) := by unfold LocalIdx; infer_instance

/-- Maximum number of non-source edges on any directed path starting at `G.source` and ending
at edge `e`, or `none` if `e` is not reachable from `G.source`. -/
def sourceReachableEdgeDepth (G : WiretapDAG) (e : Fin G.numE) : Option ℕ :=
  if h : G.tail e = G.source then some 0
  else
    let s := (G.inEdges (G.tail e)).attach.image fun (e' : { x // x ∈ G.inEdges (G.tail e) }) =>
      have : G.topoOrd (G.tail e'.1) < G.topoOrd (G.tail e) := by
        have hh : G.head e'.1 = G.tail e := (Finset.mem_filter.mp e'.2).2
        exact lt_of_lt_of_eq (G.acyclic e'.1) (congrArg G.topoOrd hh)
      sourceReachableEdgeDepth G e'.1
    if ∃ o ∈ s, o.isSome then
      some (1 + s.sup fun o => o.getD 0)
    else
      none
termination_by G.topoOrd (G.tail e)

/-- Maximum number of non-source edges on any directed `s`–`t` path (`L_path`), with `0` if
no directed `s`–`t` path exists. Edges unreachable from `G.source` are ignored. -/
def maxNonSourcePathLen (G : WiretapDAG) (t : Fin G.numV) : ℕ :=
  (G.inEdges t).sup fun e => (sourceReachableEdgeDepth G e).getD 0

lemma sourceReachableEdgeDepth_source (G : WiretapDAG) (e : Fin G.numE) (hs : G.tail e = G.source) :
    sourceReachableEdgeDepth G e = some 0 := by
  rw [sourceReachableEdgeDepth]; simp [hs]

lemma sourceReachableEdgeDepth_none_imp_inEdges_none (G : WiretapDAG) (e : Fin G.numE)
    (hnone : sourceReachableEdgeDepth G e = none) :
    G.tail e ≠ G.source ∧
    ∀ e' ∈ G.inEdges (G.tail e), sourceReachableEdgeDepth G e' = none := by
  by_cases hs : G.tail e = G.source
  · rw [sourceReachableEdgeDepth_source G e hs] at hnone; cases hnone
  · refine ⟨hs, fun e' he' => ?_⟩
    rw [sourceReachableEdgeDepth] at hnone
    simp only [hs, ↓reduceDIte] at hnone
    split_ifs at hnone with hex
    push_neg at hex
    have hmem : sourceReachableEdgeDepth G e' ∈
        (G.inEdges (G.tail e)).attach.image (fun x => sourceReachableEdgeDepth G x.1) :=
      Finset.mem_image.mpr ⟨⟨e', he'⟩, Finset.mem_attach _ _, rfl⟩
    have hnot := hex _ hmem
    cases hval : sourceReachableEdgeDepth G e' with
    | none => rfl
    | some d => rw [hval] at hnot; simp at hnot

lemma sourceReachableEdgeDepth_relay_some (G : WiretapDAG) (e : Fin G.numE) (hs : G.tail e ≠ G.source)
    (e' : Fin G.numE) (he' : G.head e' = G.tail e) {d' : ℕ}
    (hd' : sourceReachableEdgeDepth G e' = some d') :
    ∃ d, sourceReachableEdgeDepth G e = some d ∧ d' + 1 ≤ d := by
  have hmem' : e' ∈ G.inEdges (G.tail e) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he'⟩
  have hmem : some d' ∈
      (G.inEdges (G.tail e)).attach.image (fun x => sourceReachableEdgeDepth G x.1) :=
    Finset.mem_image.mpr ⟨⟨e', hmem'⟩, Finset.mem_attach _ _, hd'⟩
  have hex : ∃ o ∈ (G.inEdges (G.tail e)).attach.image (fun x => sourceReachableEdgeDepth G x.1),
      o.isSome := ⟨some d', hmem, rfl⟩
  refine ⟨1 + ((G.inEdges (G.tail e)).attach.image (fun x => sourceReachableEdgeDepth G x.1)).sup
      (fun o => o.getD 0), ?_, ?_⟩
  · conv_lhs => rw [sourceReachableEdgeDepth]
    simp only [hs, ↓reduceDIte, hex, ↓reduceIte]
  · have hle : d' ≤ ((G.inEdges (G.tail e)).attach.image (fun x => sourceReachableEdgeDepth G x.1)).sup
        (fun o => o.getD 0) :=
      Finset.le_sup (f := fun o : Option ℕ => o.getD 0) hmem
    omega

/-- Symbolic transfer polynomial from source out-edge `e_s` to edge `e` over `K[β]`. -/
noncomputable def transferPoly (G : WiretapDAG) (K : Type*) [CommRing K]
    (e_s e : Fin G.numE) : MvPolynomial (LocalIdx G) K :=
  if h : G.tail e = G.source then
    if e = e_s then 1 else 0
  else
    ∑ e' ∈ (G.inEdges (G.tail e)).attach,
      have : G.topoOrd (G.tail e'.1) < G.topoOrd (G.tail e) := by
        have hh : G.head e'.1 = G.tail e := (Finset.mem_filter.mp e'.2).2
        exact lt_of_lt_of_eq (G.acyclic e'.1) (congrArg G.topoOrd hh)
      MvPolynomial.X ⟨(e'.1, e), (Finset.mem_filter.mp e'.2).2, h⟩ *
        transferPoly G K e_s e'.1
termination_by G.topoOrd (G.tail e)

lemma transferPoly_source (G : WiretapDAG) (K : Type*) [CommRing K]
    (e_s e : Fin G.numE) (hs : G.tail e = G.source) :
    transferPoly G K e_s e = if e = e_s then 1 else 0 := by
  rw [transferPoly]; simp [hs]

lemma transferPoly_relay (G : WiretapDAG) (K : Type*) [CommRing K]
    (e_s e : Fin G.numE) (hs : G.tail e ≠ G.source) :
    transferPoly G K e_s e =
      ∑ e' ∈ (G.inEdges (G.tail e)).attach,
        MvPolynomial.X ⟨(e'.1, e), (Finset.mem_filter.mp e'.2).2, hs⟩ *
          transferPoly G K e_s e'.1 := by
  conv_lhs => rw [transferPoly]
  simp only [hs, ↓reduceDIte]

/-- Any edge unreachable from `G.source` has identically zero transfer polynomial. -/
lemma transferPoly_eq_zero_of_unreachable (G : WiretapDAG) (K : Type*) [CommRing K]
    (e_s e : Fin G.numE) (hnone : sourceReachableEdgeDepth G e = none) :
    transferPoly G K e_s e = 0 := by
  induction hord : G.topoOrd (G.tail e) using Nat.strong_induction_on generalizing e with
  | ind k ih =>
    obtain ⟨hs, hin⟩ := sourceReachableEdgeDepth_none_imp_inEdges_none G e hnone
    rw [transferPoly_relay G K e_s e hs]
    refine Finset.sum_eq_zero fun e' _ => ?_
    have hlt : G.topoOrd (G.tail e'.1) < k := by
      rw [← hord]
      have hh : G.head e'.1 = G.tail e := (Finset.mem_filter.mp e'.2).2
      exact lt_of_lt_of_eq (G.acyclic e'.1) (congrArg G.topoOrd hh)
    rw [ih (G.topoOrd (G.tail e'.1)) hlt e'.1 (hin e'.1 e'.2) rfl, mul_zero]

/-- Every transfer polynomial `transferPoly G K e_s e` has total degree at most
`(sourceReachableEdgeDepth G e).getD 0` (and is `0` when `e` is unreachable from `G.source`). -/
lemma transferPoly_totalDegree_le (G : WiretapDAG) (K : Type*) [CommRing K]
    (e_s e : Fin G.numE) :
    (transferPoly G K e_s e).totalDegree ≤ (sourceReachableEdgeDepth G e).getD 0 := by
  induction hord : G.topoOrd (G.tail e) using Nat.strong_induction_on generalizing e with
  | ind k ih =>
    by_cases hs : G.tail e = G.source
    · rw [transferPoly_source G K e_s e hs, sourceReachableEdgeDepth_source G e hs]
      split_ifs <;> simp
    · cases hdep : sourceReachableEdgeDepth G e with
      | none =>
        rw [transferPoly_eq_zero_of_unreachable G K e_s e hdep]
        simp
      | some d =>
        rw [transferPoly_relay G K e_s e hs]
        have hsum_deg : ∀ {ι : Type} (s : Finset ι) (f : ι → MvPolynomial (LocalIdx G) K) (B : ℕ),
            (∀ x ∈ s, (f x).totalDegree ≤ B) → (∑ x ∈ s, f x).totalDegree ≤ B := by
          intro ι s f B hB
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ihs =>
            rw [Finset.sum_insert ha]
            exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le (hB a (Finset.mem_insert_self _ _))
              (ihs fun x hx => hB x (Finset.mem_insert_of_mem hx)))
        refine hsum_deg _ _ _ fun e' _ => ?_
        cases hdep' : sourceReachableEdgeDepth G e'.1 with
        | none =>
          rw [transferPoly_eq_zero_of_unreachable G K e_s e'.1 hdep', mul_zero]
          simp
        | some d' =>
          have hlt : G.topoOrd (G.tail e'.1) < k := by
            rw [← hord]
            have hh : G.head e'.1 = G.tail e := (Finset.mem_filter.mp e'.2).2
            exact lt_of_lt_of_eq (G.acyclic e'.1) (congrArg G.topoOrd hh)
          have hih := ih (G.topoOrd (G.tail e'.1)) hlt e'.1 rfl
          rw [hdep'] at hih
          have hmul := MvPolynomial.totalDegree_mul
            (MvPolynomial.X (R := K) (⟨(e'.1, e), (Finset.mem_filter.mp e'.2).2, hs⟩ : LocalIdx G))
            (transferPoly G K e_s e'.1)
          have hX : (MvPolynomial.X (R := K) (⟨(e'.1, e), (Finset.mem_filter.mp e'.2).2, hs⟩ : LocalIdx G)).totalDegree ≤ 1 := by
            rw [MvPolynomial.X]
            exact le_trans (MvPolynomial.totalDegree_monomial_le _ (1 : K)) (by simp [Finsupp.sum_single_index])
          obtain ⟨d₀, hd₀, hle⟩ := sourceReachableEdgeDepth_relay_some G e hs e'.1 (Finset.mem_filter.mp e'.2).2 hdep'
          rw [hdep] at hd₀; cases hd₀
          simp only [Option.getD_some] at hih ⊢
          exact le_trans hmul (le_trans (Nat.add_le_add hX hih) (by omega))

/-- Evaluating `transferPoly` at local coding coefficients `β : LocalIdx G → K` gives the
linear network-coding transfer coefficient from `e_s` to `e`. -/
noncomputable def evalTransfer (G : WiretapDAG) {K : Type*} [CommRing K]
    (β : LocalIdx G → K) (e_s e : Fin G.numE) : K :=
  MvPolynomial.eval β (transferPoly G K e_s e)

lemma evalTransfer_source (G : WiretapDAG) {K : Type*} [CommRing K]
    (β : LocalIdx G → K) (e_s e : Fin G.numE) (hs : G.tail e = G.source) :
    evalTransfer G β e_s e = if e = e_s then 1 else 0 := by
  unfold evalTransfer
  rw [transferPoly_source G K e_s e hs]
  split_ifs <;> simp

lemma evalTransfer_relay (G : WiretapDAG) {K : Type*} [CommRing K]
    (β : LocalIdx G → K) (e_s e : Fin G.numE) (hs : G.tail e ≠ G.source) :
    evalTransfer G β e_s e =
      ∑ e' ∈ (G.inEdges (G.tail e)).attach,
        β ⟨(e'.1, e), (Finset.mem_filter.mp e'.2).2, hs⟩ * evalTransfer G β e_s e'.1 := by
  unfold evalTransfer
  rw [transferPoly_relay G K e_s e hs, map_sum]
  refine Finset.sum_congr rfl fun e' _ => by
    rw [map_mul]
    have hX : MvPolynomial.eval β (MvPolynomial.X (R := K)
        (⟨(e'.1, e), (Finset.mem_filter.mp e'.2).2, hs⟩ : LocalIdx G)) =
        β ⟨(e'.1, e), (Finset.mem_filter.mp e'.2).2, hs⟩ := MvPolynomial.eval_X _
    rw [hX]

/-- The symbolic transfer matrix `T(β)` of size `|in(t)| × |out(s)|` over `K[β]`. -/
noncomputable def transferMatrixPoly (G : WiretapDAG) (K : Type*) [CommRing K] (t : Fin G.numV) :
    Matrix { e // e ∈ G.inEdges t } { e // e ∈ G.outEdges G.source } (MvPolynomial (LocalIdx G) K) :=
  fun e_t e_s => transferPoly G K e_s.1 e_t.1

/-- Evaluated transfer matrix `T(β*)` over `K`. -/
noncomputable def transferMatrixEval (G : WiretapDAG) {K : Type*} [CommRing K] (t : Fin G.numV)
    (β : LocalIdx G → K) :
    Matrix { e // e ∈ G.inEdges t } { e // e ∈ G.outEdges G.source } K :=
  fun e_t e_s => evalTransfer G β e_s.1 e_t.1

/-- Routing along `k` edge-disjoint directed `s`–`t` paths (with `inEdges s = ∅`) yields a `0/1`
specialization `β` such that `T(β)` restricted to the `k` start-edges and `k` end-edges is
the `k × k` identity matrix! -/
lemma exists_routing_identity_minor (G : WiretapDAG) (K : Type*) [CommRing K] [Nontrivial K]
    {t : Fin G.numV} (hst : G.source ≠ t) (hs_in : G.inEdges G.source = ∅)
    {k : ℕ} (paths : Fin k → List (Fin G.numE))
    (hpath : ∀ i, G.IsDirPath G.source t (paths i))
    (hdisj : ∀ i j, i ≠ j → ∀ e, e ∈ paths i → e ∉ paths j) :
    ∃ (β : LocalIdx G → K)
      (rows : Fin k → { e // e ∈ G.inEdges t })
      (cols : Fin k → { e // e ∈ G.outEdges G.source }),
      (∀ i j, evalTransfer G β (cols j).1 (rows i).1 = if i = j then 1 else 0) ∧
      (∀ i, (cols i).1 ∈ paths i) := by
  classical
  -- Every path i is nonempty since source ≠ t
  have hne : ∀ i, paths i ≠ [] := by
    intro i h; have := hpath i; rw [h] at this; exact hst this
  -- First edge of path i is in outEdges source; last edge of path i is in inEdges t
  have hfirst : ∀ i, (paths i).head (hne i) ∈ G.outEdges G.source := by
    intro i
    obtain ⟨e, es, hp⟩ := List.exists_cons_of_ne_nil (hne i)
    have h1 := hpath i; rw [hp] at h1
    simp only [hp, List.head_cons]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1⟩
  have hlast_prop : ∀ {u v : Fin G.numV} (p : List (Fin G.numE)) (hp : p ≠ []),
      G.IsDirPath u v p → G.head (p.getLast hp) = v := by
    intro u v p hp hdir
    induction p generalizing u with
    | nil => exact absurd rfl hp
    | cons e es ih =>
      cases es with
      | nil => exact hdir.2
      | cons e' es' => exact ih (List.cons_ne_nil _ _) hdir.2
  have hlast : ∀ i, (paths i).getLast (hne i) ∈ G.inEdges t := by
    intro i
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast_prop (paths i) (hne i) (hpath i)⟩
  let cols : Fin k → { e // e ∈ G.outEdges G.source } := fun i => ⟨(paths i).head (hne i), hfirst i⟩
  let rows : Fin k → { e // e ∈ G.inEdges t } := fun i => ⟨(paths i).getLast (hne i), hlast i⟩
  -- Define β(e₁, e₂) = 1 iff (e₁, e₂) are consecutive edges on some path i!
  let isConsec (p : List (Fin G.numE)) (e₁ e₂ : Fin G.numE) : Prop :=
    ∃ l₁ l₂ : List (Fin G.numE), p = l₁ ++ e₁ :: e₂ :: l₂
  let β : LocalIdx G → K := fun idx =>
    if ∃ i : Fin k, isConsec (paths i) idx.1.1 idx.1.2 then 1 else 0
  -- Key invariant: for every edge e and every j,
  -- evalTransfer G β (cols j).1 e = if e ∈ paths j then 1 else 0!
  have heval_eq : ∀ (j : Fin k) (e : Fin G.numE),
      evalTransfer G β (cols j).1 e = if e ∈ paths j then 1 else 0 := by
    intro j e
    induction hord : G.topoOrd (G.tail e) using Nat.strong_induction_on generalizing e with
    | ind d ih =>
      by_cases hs : G.tail e = G.source
      · rw [evalTransfer_source G β (cols j).1 e hs]
        -- Since inEdges source = ∅, the ONLY edge of paths j with tail = source is its head (cols j).1!
        have hiff : e = (cols j).1 ↔ e ∈ paths j := by
          constructor
          · rintro rfl; exact List.head_mem (hne j)
          · intro hmem
            cases hp : paths j with
            | nil => rw [hp] at hmem; cases hmem
            | cons e₀ es =>
              rw [hp] at hmem
              rcases List.mem_cons.mp hmem with rfl | htail_mem
              · simp [cols, hp]
              · -- Any edge in es has tail ≠ source (since head e' = tail e ⇒ e' ∈ inEdges source = ∅)
                exfalso
                have hdir := hpath j; rw [hp] at hdir
                have hreach : ∀ {u : Fin G.numV} {q : List (Fin G.numE)},
                    G.IsDirPath u t q → G.topoOrd G.source < G.topoOrd u →
                    ∀ e' ∈ q, G.tail e' ≠ G.source := by
                  intro u q hq hu e' he'
                  induction q generalizing u with
                  | nil => cases he'
                  | cons x xs ihq =>
                    rcases List.mem_cons.mp he' with rfl | hxs
                    · intro h; rw [← hq.1, h] at hu; omega
                    · exact ihq hq.2 (lt_trans hu (by rw [← hq.1]; exact G.acyclic x)) hxs
                have hu : G.topoOrd G.source < G.topoOrd (G.head e₀) := by
                  rw [← hdir.1]; exact G.acyclic e₀
                exact hreach hdir.2 hu e htail_mem hs
        by_cases h : e = (cols j).1
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (mt hiff.mpr h)]
      · rw [evalTransfer_relay G β (cols j).1 e hs]
        -- If e ∉ paths j, then for every e' ∈ inEdges (tail e), either e' ∉ paths j (eval = 0)
        -- or (e', e) is not consecutive on ANY path i (since e' ∈ paths j and paths are edge-disjoint,
        -- so if (e', e) were consecutive on path i then i = j, implying e ∈ paths j!).
        by_cases he_mem : e ∈ paths j
        · rw [if_pos he_mem]
          -- e is in paths j and tail e ≠ source, so e is NOT the first edge of paths j,
          -- hence there is a UNIQUE predecessor e_prev of e in paths j!
          have hnot_head : e ≠ (cols j).1 := fun h => by
            have := (cols j).2; simp [WiretapDAG.outEdges] at this; rw [h] at hs; exact hs this
          have hex_prev : ∃ e_prev : Fin G.numE, isConsec (paths j) e_prev e ∧ G.head e_prev = G.tail e := by
            have hdir := hpath j
            cases hp : paths j with
            | nil => rw [hp] at he_mem; cases he_mem
            | cons e₀ es =>
              rw [hp] at he_mem hdir
              have hne0 : e ≠ e₀ := fun h => hnot_head (by simp [cols, hp, h])
              have hes : e ∈ es := (List.mem_cons.mp he_mem).resolve_left hne0
              -- Induct on es to find predecessor
              have hfind : ∀ (prev : Fin G.numE) (q : List (Fin G.numE)),
                  G.IsDirPath (G.head prev) t q → e ∈ q →
                  ∃ e_prev, isConsec (prev :: q) e_prev e ∧ G.head e_prev = G.tail e := by
                intro prev q hq heq
                induction q generalizing prev with
                | nil => cases heq
                | cons x xs ihq =>
                  rcases List.mem_cons.mp heq with rfl | hxs
                  · exact ⟨prev, ⟨[], xs, rfl⟩, hq.1.symm⟩
                  · obtain ⟨ep, ⟨l₁, l₂, hl⟩, hh⟩ := ihq x hq.2 hxs
                    exact ⟨ep, ⟨prev :: l₁, l₂, by simp [hl]⟩, hh⟩
              exact hfind e₀ es hdir.2 hes
          obtain ⟨e_prev, hconsec, hhead_prev⟩ := hex_prev
          have hmem_in : e_prev ∈ G.inEdges (G.tail e) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhead_prev⟩
          rw [Finset.sum_eq_single ⟨e_prev, hmem_in⟩]
          · have hβ1 : β ⟨(e_prev, e), hhead_prev, hs⟩ = 1 := if_pos ⟨j, hconsec⟩
            have heprev_mem : e_prev ∈ paths j := by
              rcases hconsec with ⟨l₁, l₂, hl⟩; rw [hl]; simp
            have hlt : G.topoOrd (G.tail e_prev) < d := by
              rw [← hord, ← hhead_prev]; exact G.acyclic e_prev
            rw [hβ1, one_mul, ih (G.topoOrd (G.tail e_prev)) hlt e_prev rfl, if_pos heprev_mem]
          · intro e' _ hne_prev
            have hlt : G.topoOrd (G.tail e'.1) < d := by
              rw [← hord]; have hh : G.head e'.1 = G.tail e := (Finset.mem_filter.mp e'.2).2
              exact lt_of_lt_of_eq (G.acyclic e'.1) (congrArg G.topoOrd hh)
            rw [ih (G.topoOrd (G.tail e'.1)) hlt e'.1 rfl]
            by_cases he'j : e'.1 ∈ paths j
            · -- Show β(e'.1, e) = 0 since paths j is Nodup and e_prev is the unique predecessor of e!
              have hβ0 : β ⟨(e'.1, e), (Finset.mem_filter.mp e'.2).2, hs⟩ = 0 := by
                dsimp only [β]; rw [if_neg]; rintro ⟨i, l₁, l₂, hl⟩
                have hi : i = j := by
                  by_contra hij
                  exact hdisj i j hij e (by rw [hl]; simp) he_mem
                subst i
                -- Both e_prev and e'.1 immediately precede e in paths j (which is Nodup!)
                have hnodup := G.isDirPath_nodup (hpath j)
                rcases hconsec with ⟨m₁, m₂, hm⟩
                rw [hm] at hl hnodup
                have heq_prev : e_prev = e'.1 := by
                  -- In a Nodup list, the element immediately before e is unique!
                  have huniq : ∀ {L : List (Fin G.numE)} (_ : L.Nodup) {x y z : Fin G.numE}
                      {a₁ a₂ b₁ b₂ : List (Fin G.numE)},
                      L = a₁ ++ x :: z :: a₂ → L = b₁ ++ y :: z :: b₂ → x = y := by
                    intro L hL x y z a₁ a₂ b₁ b₂ h1 h2
                    have hlen : a₁.length = b₁.length := by
                      have hidx1 : L[a₁.length + 1]'(by rw [h1]; simp) = z := by simp [h1]
                      have hidx2 : L[b₁.length + 1]'(by rw [h2]; simp) = z := by simp [h2]
                      have hget : (⟨a₁.length + 1, by rw [h1]; simp⟩ : Fin L.length) =
                          ⟨b₁.length + 1, by rw [h2]; simp⟩ :=
                        List.nodup_iff_injective_getElem.mp hL (hidx1.trans hidx2.symm)
                      have := congrArg Fin.val hget; dsimp only at this; omega
                    have hx : L[a₁.length]'(by rw [h1]; simp) = x := by simp [h1]
                    have hy : L[b₁.length]'(by rw [h2]; simp) = y := by simp [h2]
                    have hget_eq : L[a₁.length]'(by rw [h1]; simp) = L[b₁.length]'(by rw [h2]; simp) := by
                      simp only [hlen]
                    exact hx.symm.trans (hget_eq.trans hy)
                  exact huniq hnodup rfl hl
                exact hne_prev (Subtype.ext heq_prev.symm)
              rw [hβ0, zero_mul]
            · rw [if_neg he'j, mul_zero]
          · intro h; exact absurd (Finset.mem_attach _ _) h
        · rw [if_neg he_mem]
          refine Finset.sum_eq_zero fun e' _ => ?_
          have hlt : G.topoOrd (G.tail e'.1) < d := by
            rw [← hord]; have hh : G.head e'.1 = G.tail e := (Finset.mem_filter.mp e'.2).2
            exact lt_of_lt_of_eq (G.acyclic e'.1) (congrArg G.topoOrd hh)
          rw [ih (G.topoOrd (G.tail e'.1)) hlt e'.1 rfl]
          by_cases he'j : e'.1 ∈ paths j
          · have hβ0 : β ⟨(e'.1, e), (Finset.mem_filter.mp e'.2).2, hs⟩ = 0 := by
              dsimp only [β]; rw [if_neg]; rintro ⟨i, l₁, l₂, hl⟩
              have hi : i = j := by
                by_contra hij
                exact hdisj i j hij e'.1 (by rw [hl]; simp) he'j
              subst i
              exact he_mem (by rw [hl]; simp)
            rw [hβ0, zero_mul]
          · rw [if_neg he'j, mul_zero]
  refine ⟨β, rows, cols, fun i j => ?_, fun i => List.head_mem (hne i)⟩
  rw [heval_eq j (rows i).1]
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl, if_pos (List.getLast_mem (hne i))]
  · rw [if_neg hij, if_neg (hdisj i j hij (rows i).1 (List.getLast_mem (hne i)))]

/-! ## 3. Cut-Set Upper Bound on Matrix Rank (`rank T(β) ≤ mincut`) -/

/-- For any specialization `β : LocalIdx G → K` over a field `K` and any `s`–`t` cut `A`
and subset `B ⊆ outEdges s`, the transfer matrix restricted to columns `B` has rank at most
`|(cutEdges A) \ (outEdges s \ B)|`. In particular:
- `rank (T(β)) ≤ minCut G s t`,
- `rank (T_{O \ Z}(β)) ≤ minCutWithout G Z s t` for any `Z ⊆ outEdges s`. -/
lemma transferMatrixEval_rank_le_cut (G : WiretapDAG) {K : Type*} [Field K]
    {t : Fin G.numV} (β : LocalIdx G → K)
    (A : Finset (Fin G.numV)) (hs : G.source ∈ A) (ht : t ∉ A)
    (Z : Finset (Fin G.numE)) (hZ : Z ⊆ G.outEdges G.source) :
    (transferMatrixEval G t β |>.submatrix id (fun e : { e // e ∈ G.outEdges G.source \ Z } =>
      ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩)).rank ≤ (G.cutEdges A \ Z).card := by
  classical
  -- Factor T_{O \ Z}(β) through K^{cutEdges A \ Z}:
  -- For every edge e with tail e ∉ A, define the linear map from K^{cutEdges A \ Z} to K
  -- by evaluating the DAG starting from the cut edges!
  -- Actually, even simpler: define `cutVal (x : (G.outEdges s \ Z) → K) (e : Fin G.numE) : K`
  -- as the linear combination of `x` propagating through the DAG; prove by induction on topoOrd
  -- that `cutVal x e` for `tail e ∉ A` depends ONLY on `(cutVal x e')_{e' ∈ cutEdges A \ Z}`!
  let val : ({ e // e ∈ G.outEdges G.source \ Z } → K) → Fin G.numE → K := fun x e =>
    ∑ e_s : { e // e ∈ G.outEdges G.source \ Z }, evalTransfer G β e_s.1 e * x e_s
  have hval_source : ∀ x e (hs_e : G.tail e = G.source),
      val x e = if h : e ∈ G.outEdges G.source \ Z then x ⟨e, h⟩ else 0 := by
    intro x e hs_e
    unfold val
    simp_rw [evalTransfer_source G β _ e hs_e]
    by_cases h : e ∈ G.outEdges G.source \ Z
    · rw [dif_pos h, Finset.sum_eq_single ⟨e, h⟩]
      · simp
      · intro e_s _ hne; rw [if_neg (fun heq => hne (Subtype.ext heq.symm)), zero_mul]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [dif_neg h]
      refine Finset.sum_eq_zero fun e_s _ => ?_
      have hne : e ≠ e_s.1 := fun heq => h (heq ▸ e_s.2)
      rw [if_neg hne, zero_mul]
  have hval_relay : ∀ x e (hs_e : G.tail e ≠ G.source),
      val x e = ∑ e' ∈ (G.inEdges (G.tail e)).attach,
        β ⟨(e'.1, e), (Finset.mem_filter.mp e'.2).2, hs_e⟩ * val x e'.1 := by
    intro x e hs_e
    unfold val
    simp_rw [evalTransfer_relay G β _ e hs_e, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e_s _ => by ring
  -- Linear map `cutProj : ({ e // e ∈ O \ Z } → K) →ₗ[K] ({ e // e ∈ cutEdges A \ Z } → K)`
  let cutProj : ({ e // e ∈ G.outEdges G.source \ Z } → K) →ₗ[K] ({ e // e ∈ G.cutEdges A \ Z } → K) :=
    { toFun := fun x e => val x e.1
      map_add' := fun x y => by
        funext e; simp [val, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        funext e; simp only [val, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e_s _ => by ring }
  -- Show ker(cutProj) ⊆ ker(M.mulVecLin)!
  set M := (transferMatrixEval G t β).submatrix id (fun e : { e // e ∈ G.outEdges G.source \ Z } =>
    ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩)
  have hker_sub : LinearMap.ker cutProj ≤ LinearMap.ker M.mulVecLin := by
    intro x hx
    have hcut0 : ∀ e ∈ G.cutEdges A \ Z, val x e = 0 := fun e he => congr_fun hx ⟨e, he⟩
    have hcut_all0 : ∀ e ∈ G.cutEdges A, val x e = 0 := by
      intro e he
      by_cases heZ : e ∈ Z
      · have htail_s : G.tail e = G.source := (Finset.mem_filter.mp (hZ heZ)).2
        rw [hval_source x e htail_s, dif_neg (fun h => (Finset.mem_sdiff.mp h).2 heZ)]
      · exact hcut0 e (Finset.mem_sdiff.mpr ⟨he, heZ⟩)
    have houtside0 : ∀ e : Fin G.numE, G.tail e ∉ A → val x e = 0 := by
      intro e
      induction hord : G.topoOrd (G.tail e) using Nat.strong_induction_on generalizing e with
      | ind d ih =>
        intro htail
        have hne : G.tail e ≠ G.source := fun h => htail (h ▸ hs)
        rw [hval_relay x e hne]
        refine Finset.sum_eq_zero fun e' _ => ?_
        have hhead' : G.head e'.1 = G.tail e := (Finset.mem_filter.mp e'.2).2
        by_cases ht' : G.tail e'.1 ∈ A
        · rw [hcut_all0 e'.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht', hhead'.symm ▸ htail⟩), mul_zero]
        · rw [ih (G.topoOrd (G.tail e'.1)) (by rw [← hord]; exact lt_of_lt_of_eq (G.acyclic e'.1) (congrArg G.topoOrd hhead')) e'.1 rfl ht', mul_zero]
    rw [LinearMap.mem_ker]
    funext e_t
    change ∑ e_s : { e // e ∈ G.outEdges G.source \ Z }, evalTransfer G β e_s.1 e_t.1 * x e_s = 0
    have hhead : G.head e_t.1 = t := (Finset.mem_filter.mp e_t.2).2
    by_cases htail : G.tail e_t.1 ∈ A
    · exact hcut_all0 e_t.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htail, hhead.symm ▸ ht⟩)
    · exact houtside0 e_t.1 htail
  -- By rank-nullity: rank M = dim(domain) - dim(ker M) ≤ dim(domain) - dim(ker cutProj) = dim(range cutProj) ≤ |cutEdges A \ Z|!
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker cutProj
  have h3 : Module.finrank K (LinearMap.ker cutProj) ≤ Module.finrank K (LinearMap.ker M.mulVecLin) :=
    Submodule.finrank_mono hker_sub
  have h4 : Module.finrank K (LinearMap.range cutProj) ≤ (G.cutEdges A \ Z).card := by
    calc Module.finrank K (LinearMap.range cutProj)
        ≤ Module.finrank K ({ e // e ∈ G.cutEdges A \ Z } → K) := Submodule.finrank_le _
      _ = (G.cutEdges A \ Z).card := by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  change Module.finrank K (LinearMap.range M.mulVecLin) ≤ (G.cutEdges A \ Z).card
  omega

/-! ## 4. Nonzero `F × F` Minor `p_Z(β, W)` and Specialization `(β*, W*)` -/

set_option maxHeartbeats 800000 in
/-- Existence of a specialization `(β*, W*)` over `K = GaloisField 2 m` (when
`2^m > |Zs| * (F * L_path + F - U)`) such that `rank T(β*) = F`,
`dim(col(T(β*) W*)) = F - U`, and `col(T(β*) W*) + col(T_{O \ Z}(β*)) = col(T(β*))`
for every `Z ∈ G.wiretaps`. -/
theorem exists_single_sink_specialization (G : WiretapDAG) (t : Fin G.numV)
    (ht : t ∈ G.sinks) (hs_in : G.inEdges G.source = ∅)
    (hZ_sub : ∀ Z ∈ G.wiretaps, Z ⊆ G.outEdges G.source)
    (m : ℕ) (hm : 0 < m)
    (hfield : G.wiretaps.card *
      (G.minCut G.source t (fun h => G.source_not_sink (h ▸ ht)) * maxNonSourcePathLen G t +
       G.minCut G.source t (fun h => G.source_not_sink (h ▸ ht)) -
       G.edgeRemovalBound t (fun h => G.source_not_sink (h ▸ ht))) < 2 ^ m) :
    let K := GaloisField 2 m
    let hst : G.source ≠ t := fun h => G.source_not_sink (h ▸ ht)
    let F := G.minCut G.source t hst
    let U := G.edgeRemovalBound t hst
    ∃ (β : LocalIdx G → K)
      (W : Matrix { e // e ∈ G.outEdges G.source } (Fin (F - U)) K),
      let T := transferMatrixEval G t β
      let S := LinearMap.range (T * W).mulVecLin
      T.rank = F ∧
      Module.finrank K S = F - U ∧
      S ≤ LinearMap.range T.mulVecLin ∧
      ∀ Z ∈ G.wiretaps,
        S ⊔ LinearMap.range ((T.submatrix id (fun e : { e // e ∈ G.outEdges G.source \ Z } =>
          ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩)).mulVecLin) = LinearMap.range T.mulVecLin := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : NeZero m := ⟨hm.ne'⟩
  let K := GaloisField 2 m
  letI : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = 2 ^ m := Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 m hm.ne')
  set hst : G.source ≠ t := fun h => G.source_not_sink (h ▸ ht)
  set F := G.minCut G.source t hst
  set U := G.edgeRemovalBound t hst
  set Lpath := maxNonSourcePathLen G t
  have hUF : U ≤ F := G.edgeRemovalBound_le_minCut t hst
  -- Joint variable space: LocalIdx G ⊕ ({ e // e ∈ outEdges s } × Fin (F - U))
  let Var := LocalIdx G ⊕ ({ e // e ∈ G.outEdges G.source } × Fin (F - U))
  let embβ : MvPolynomial (LocalIdx G) K →+* MvPolynomial Var K := (MvPolynomial.rename Sum.inl).toRingHom
  let Tpoly : Matrix { e // e ∈ G.inEdges t } { e // e ∈ G.outEdges G.source } (MvPolynomial Var K) :=
    fun e_t e_s => embβ (transferPoly G K e_s.1 e_t.1)
  let Wpoly : Matrix { e // e ∈ G.outEdges G.source } (Fin (F - U)) (MvPolynomial Var K) :=
    fun e_s j => MvPolynomial.X (Sum.inr (e_s, j))
  -- For each Z ∈ G.wiretaps, form M_Z(β, W) = [ T(β) W | T_{O \ Z}(β) ]
  let Mpoly (Z : Finset (Fin G.numE)) :
      Matrix { e // e ∈ G.inEdges t } (Fin (F - U) ⊕ { e // e ∈ G.outEdges G.source \ Z }) (MvPolynomial Var K) :=
    fun e_t col => match col with
      | Sum.inl j => (Tpoly * Wpoly) e_t j
      | Sum.inr e_s => Tpoly e_t ⟨e_s.1, (Finset.mem_sdiff.mp e_s.2).1⟩
  -- Step 1: Work in fraction field R_frac := FractionRing (MvPolynomial (LocalIdx G) K)
  let Polyβ := MvPolynomial (LocalIdx G) K
  let Fracβ := FractionRing Polyβ
  let toFrac : Polyβ →+* Fracβ := algebraMap Polyβ Fracβ
  let Tfrac : Matrix { e // e ∈ G.inEdges t } { e // e ∈ G.outEdges G.source } Fracβ :=
    (transferMatrixPoly G K t).map toFrac
  -- Prove rank(Tfrac) = F!
  have hTfrac_rank_ge : F ≤ Tfrac.rank := by
    obtain ⟨paths, hpaths, _, hdisj⟩ := menger_dag G ∅ hst hs_in
    obtain ⟨β₀, rows, cols, hid, _⟩ := exists_routing_identity_minor G K hst hs_in paths hpaths hdisj
    -- The F × F submatrix of transferMatrixPoly indexed by (rows, cols) has det evaluating to 1 at β₀!
    let subP : Matrix (Fin F) (Fin F) Polyβ := (transferMatrixPoly G K t).submatrix rows cols
    have hdet_eval : MvPolynomial.eval β₀ subP.det = 1 := by
      rw [RingHom.map_det]
      have hmat : (MvPolynomial.eval β₀).mapMatrix subP = (1 : Matrix (Fin F) (Fin F) K) := by
        ext i j
        simp only [subP, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, transferMatrixPoly, Matrix.one_apply]
        exact hid i j
      rw [hmat, Matrix.det_one]
    have hdet_ne : subP.det ≠ 0 := fun h => by rw [h, map_zero] at hdet_eval; exact zero_ne_one hdet_eval
    have hdet_frac_ne : (Tfrac.submatrix rows cols).det ≠ 0 := by
      have h1 : (Tfrac.submatrix rows cols).det = toFrac subP.det := by
        rw [RingHom.map_det]; rfl
      rw [h1]
      exact fun h => hdet_ne (IsFractionRing.injective Polyβ Fracβ (by rwa [map_zero]))
    -- A matrix with a nonzero F × F minor has rank ≥ F!
    have hlin : LinearIndependent Fracβ (fun j : Fin F => fun r => (Tfrac.submatrix id cols) r j) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hmul : (Tfrac.submatrix rows cols).mulVec g = 0 := by
        funext i
        have hi := congr_fun hg (rows i)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
        change (Tfrac.submatrix rows cols).mulVec g i = 0
        rw [← hi]
        simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have hunit : IsUnit (Tfrac.submatrix rows cols).det := isUnit_iff_ne_zero.mpr hdet_frac_ne
      have hg0 : g = 0 := by
        let A : Matrix (Fin F) (Fin F) Fracβ := Tfrac.submatrix rows cols
        let g' : Fin F → Fracβ := g
        have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hunit
        have hmul' : A *ᵥ g' = 0 := hmul
        have h1 : (A⁻¹ * A) *ᵥ g' = 0 := by
          rw [← Matrix.mulVec_mulVec, hmul', Matrix.mulVec_zero]
        rw [hinv, Matrix.one_mulVec] at h1
        exact h1
      exact congr_fun hg0
    have hle_span : Module.finrank Fracβ (Submodule.span Fracβ (Set.range (fun j : Fin F => fun r => (Tfrac.submatrix id cols) r j))) ≤
        Tfrac.rank := by
      refine Submodule.finrank_mono ?_
      rw [Submodule.span_le]
      rintro v ⟨j, rfl⟩
      refine ⟨Pi.single (cols j) 1, ?_⟩
      funext e_t; simp [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.single_apply, Finset.sum_ite_eq']; rfl
    rw [finrank_span_eq_card hlin, Fintype.card_fin] at hle_span
    exact hle_span
  -- Also prove rank(Tfrac) ≤ F via cut-set!
  have hTfrac_rank_le : Tfrac.rank ≤ F := by
    obtain ⟨A, hsA, htA, hA⟩ := G.exists_minCutWithout ∅ hst
    -- Apply transferMatrixEval_rank_le_cut over Fracβ with β = toFrac ∘ X!
    have hcut := transferMatrixEval_rank_le_cut G (K := Fracβ) (t := t)
      (fun idx => toFrac (MvPolynomial.X idx)) A hsA htA ∅ (Finset.empty_subset _)
    have hcard_eq : (G.cutEdges A \ ∅).card = F := hA
    rw [hcard_eq] at hcut
    -- Show Tfrac has the same entries as transferMatrixEval over Fracβ
    have hentry : ∀ e_s e, toFrac (transferPoly G K e_s e) =
        evalTransfer G (fun idx => toFrac (MvPolynomial.X idx)) e_s e := by
      intro e_s e
      induction hord : G.topoOrd (G.tail e) using Nat.strong_induction_on generalizing e with
      | ind d ih =>
        by_cases hs : G.tail e = G.source
        · rw [transferPoly_source G K e_s e hs, evalTransfer_source G _ e_s e hs]
          split_ifs <;> simp
        · rw [transferPoly_relay G K e_s e hs, evalTransfer_relay G _ e_s e hs, map_sum]
          refine Finset.sum_congr rfl fun e' _ => ?_
          rw [map_mul, ih (G.topoOrd (G.tail e'.1)) (by
            rw [← hord]; have hh := (Finset.mem_filter.mp e'.2).2
            exact lt_of_lt_of_eq (G.acyclic e'.1) (congrArg G.topoOrd hh)) e'.1 rfl]
    -- The submatrix on outEdges s \ ∅ is equivalent to Tfrac
    have hrank_eq : Tfrac.rank =
        ((transferMatrixEval G t (fun idx => toFrac (MvPolynomial.X idx))).submatrix id
          (fun e : { e // e ∈ G.outEdges G.source \ ∅ } => ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩)).rank := by
      have hrange_eq : LinearMap.range Tfrac.mulVecLin =
          LinearMap.range ((transferMatrixEval G t (fun idx => toFrac (MvPolynomial.X idx))).submatrix id
            (fun e : { e // e ∈ G.outEdges G.source \ ∅ } => ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩)).mulVecLin := by
        apply Submodule.ext; intro v
        simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
        constructor
        · rintro ⟨x, rfl⟩
          refine ⟨fun e => x ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩, ?_⟩
          funext e_t; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
            Tfrac, Matrix.map_apply, transferMatrixPoly, transferMatrixEval]
          refine Finset.sum_bij (fun e _ => ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext (congrArg Subtype.val h))
            (fun b _ => ⟨⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, Finset.notMem_empty _⟩⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
            (fun a _ => by simp only [hentry])
        · rintro ⟨x, rfl⟩
          refine ⟨fun e => x ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, Finset.notMem_empty _⟩⟩, ?_⟩
          funext e_t; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
            Tfrac, Matrix.map_apply, transferMatrixPoly, transferMatrixEval]
          refine Finset.sum_bij (fun e _ => ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, Finset.notMem_empty _⟩⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext (congrArg Subtype.val h))
            (fun b _ => ⟨⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
            (fun a _ => by simp only [hentry])
      rw [Matrix.rank, Matrix.rank, hrange_eq]
    rw [hrank_eq]; exact hcut
  have hTfrac_rank : Tfrac.rank = F := le_antisymm hTfrac_rank_le hTfrac_rank_ge
  -- Step 2: For each Z ∈ G.wiretaps, find a nonzero F × F minor p_Z(β, W) of Mpoly Z
  -- with totalDegree ≤ F * L_path + F - U!
  have hex_minor : ∀ Z ∈ G.wiretaps, ∃ pZ : MvPolynomial Var K,
      pZ ≠ 0 ∧ pZ.totalDegree ≤ F * Lpath + (F - U) ∧
      ∀ (β : LocalIdx G → K) (W : Matrix { e // e ∈ G.outEdges G.source } (Fin (F - U)) K),
        MvPolynomial.eval (Sum.elim β (fun p => W p.1 p.2)) pZ ≠ 0 →
        F ≤ (Matrix.of fun (e_t : { e // e ∈ G.inEdges t })
            (col : Fin (F - U) ⊕ { e // e ∈ G.outEdges G.source \ Z }) =>
            match col with
            | Sum.inl j => (transferMatrixEval G t β * W) e_t j
            | Sum.inr e_s => transferMatrixEval G t β e_t ⟨e_s.1, (Finset.mem_sdiff.mp e_s.2).1⟩).rank := by
    intro Z hZ
    -- By Menger in G - Z, rank(Tfrac_{O \ Z}) ≥ minCutWithout G Z s t ≥ U!
    set Uz := G.minCutWithout Z G.source t hst
    have hUz_ge : U ≤ Uz := Finset.inf'_le _ hZ
    let TfracZ : Matrix { e // e ∈ G.inEdges t } { e // e ∈ G.outEdges G.source \ Z } Fracβ :=
      Tfrac.submatrix id (fun e => ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩)
    have hTfracZ_rank_ge : U ≤ TfracZ.rank := by
      obtain ⟨paths, hpaths, hnotZ, hdisj⟩ := menger_dag G Z hst hs_in
      obtain ⟨β₀, rows, cols, hid, hcol_mem⟩ := exists_routing_identity_minor G K hst hs_in paths hpaths hdisj
      let colsZ : Fin U → { e // e ∈ G.outEdges G.source \ Z } := fun i =>
        let i' : Fin Uz := ⟨i.1, lt_of_lt_of_le i.2 hUz_ge⟩
        ⟨(cols i').1, Finset.mem_sdiff.mpr ⟨(cols i').2, hnotZ i' _ (hcol_mem i')⟩⟩
      let rowsU : Fin U → { e // e ∈ G.inEdges t } := fun i => rows ⟨i.1, lt_of_lt_of_le i.2 hUz_ge⟩
      let subP : Matrix (Fin U) (Fin U) Polyβ :=
        (transferMatrixPoly G K t).submatrix rowsU (fun i => ⟨(colsZ i).1, (Finset.mem_sdiff.mp (colsZ i).2).1⟩)
      have hdet_eval : MvPolynomial.eval β₀ subP.det = 1 := by
        rw [RingHom.map_det]
        have hmat : (MvPolynomial.eval β₀).mapMatrix subP = (1 : Matrix (Fin U) (Fin U) K) := by
          ext i j
          simp only [subP, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, transferMatrixPoly,
            Matrix.one_apply, rowsU, colsZ]
          change evalTransfer G β₀ (cols ⟨j.1, _⟩).1 (rows ⟨i.1, _⟩).1 = _
          rw [hid]
          by_cases hij : i = j
          · subst hij; simp
          · have hv : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
            simp [hij, Fin.ext_iff, hv]
        rw [hmat, Matrix.det_one]
      have hdet_ne : subP.det ≠ 0 := fun h => by rw [h, map_zero] at hdet_eval; exact zero_ne_one hdet_eval
      have hdet_frac_ne : (TfracZ.submatrix rowsU colsZ).det ≠ 0 := by
        have h1 : (TfracZ.submatrix rowsU colsZ).det = toFrac subP.det := by
          rw [RingHom.map_det]; rfl
        rw [h1]
        exact fun h => hdet_ne (IsFractionRing.injective Polyβ Fracβ (by rwa [map_zero]))
      have hlin : LinearIndependent Fracβ (fun j : Fin U => fun r => (TfracZ.submatrix id colsZ) r j) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hmul : (TfracZ.submatrix rowsU colsZ).mulVec g = 0 := by
          funext i
          have hi := congr_fun hg (rowsU i)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
          change (TfracZ.submatrix rowsU colsZ).mulVec g i = 0
          rw [← hi]
          simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
          exact Finset.sum_congr rfl fun j _ => mul_comm _ _
        have hunit : IsUnit (TfracZ.submatrix rowsU colsZ).det := isUnit_iff_ne_zero.mpr hdet_frac_ne
        have hg0 : g = 0 := by
          let A : Matrix (Fin U) (Fin U) Fracβ := TfracZ.submatrix rowsU colsZ
          let g' : Fin U → Fracβ := g
          have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hunit
          have hmul' : A *ᵥ g' = 0 := hmul
          have h1 : (A⁻¹ * A) *ᵥ g' = 0 := by
            rw [← Matrix.mulVec_mulVec, hmul', Matrix.mulVec_zero]
          rw [hinv, Matrix.one_mulVec] at h1
          exact h1
        exact congr_fun hg0
      have hle_span : Module.finrank Fracβ (Submodule.span Fracβ (Set.range (fun j : Fin U => fun r => (TfracZ.submatrix id colsZ) r j))) ≤
          TfracZ.rank := by
        refine Submodule.finrank_mono ?_
        rw [Submodule.span_le]
        rintro v ⟨j, rfl⟩
        refine ⟨Pi.single (colsZ j) 1, ?_⟩
        funext e_t; simp [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.single_apply, Finset.sum_ite_eq']
      rw [finrank_span_eq_card hlin, Fintype.card_fin] at hle_span
      exact hle_span
    -- Since range(TfracZ) ≤ range(Tfrac), finrank(range Tfrac) = F, finrank(range TfracZ) ≥ U,
    -- there exists a complement S_Z of range(TfracZ) inside range(Tfrac) of dim ≤ F - U!
    have hsub_range : LinearMap.range TfracZ.mulVecLin ≤ LinearMap.range Tfrac.mulVecLin := by
      rintro v ⟨x, rfl⟩
      refine ⟨fun e_s => if h : e_s.1 ∈ G.outEdges G.source \ Z then x ⟨e_s.1, h⟩ else 0, ?_⟩
      funext e_t
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, TfracZ, Matrix.submatrix_apply, id_eq]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e_s : { e // e ∈ G.outEdges G.source } => e_s.1 ∈ G.outEdges G.source \ Z)]
      have hzero : ∑ e_s ∈ Finset.univ.filter (fun e_s : { e // e ∈ G.outEdges G.source } => e_s.1 ∉ G.outEdges G.source \ Z),
          Tfrac e_t e_s * (if h : e_s.1 ∈ G.outEdges G.source \ Z then x ⟨e_s.1, h⟩ else 0) = 0 := by
        refine Finset.sum_eq_zero fun e_s he_s => ?_
        rw [dif_neg (Finset.mem_filter.mp he_s).2, mul_zero]
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun e_s _ => ⟨e_s.1, (Finset.mem_sdiff.mp e_s.2).1⟩)
        (fun e_s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e_s.2⟩)
        (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : { e // e ∈ G.outEdges G.source } → Fin G.numE) h))
        (fun b hb => ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
        (fun a _ => by simp only [a.2, ↓reduceDIte])
    -- Pick a complement of range(TfracZ) inside range(Tfrac) via Submodule.exists_isCompl
    let subInRange : Submodule Fracβ (LinearMap.range Tfrac.mulVecLin) :=
      (LinearMap.range TfracZ.mulVecLin).comap (LinearMap.range Tfrac.mulVecLin).subtype
    obtain ⟨compInRange, hcompl⟩ := Submodule.exists_isCompl subInRange
    haveI : Module.Finite Fracβ (LinearMap.range Tfrac.mulVecLin) :=
      Module.Finite.of_injective (LinearMap.range Tfrac.mulVecLin).subtype Subtype.val_injective
    haveI : Module.Finite Fracβ compInRange :=
      Module.Finite.of_injective compInRange.subtype Subtype.val_injective
    haveI : Module.Free Fracβ compInRange := Module.Free.of_divisionRing Fracβ compInRange
    have hfin_comp : Module.finrank Fracβ compInRange ≤ F - U := by
      have hadd := Submodule.finrank_add_eq_of_isCompl hcompl
      have htot : Module.finrank Fracβ (LinearMap.range Tfrac.mulVecLin) = F := hTfrac_rank
      have hsub_fin : Module.finrank Fracβ subInRange = TfracZ.rank := by
        have hmap : subInRange.map (LinearMap.range Tfrac.mulVecLin).subtype = LinearMap.range TfracZ.mulVecLin :=
          Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype])
        rw [← Submodule.finrank_map_subtype_eq _ subInRange, hmap]; rfl
      omega
    -- Pick a spanning list of F - U vectors in compInRange, lift each through Tfrac to get Wfrac!
    let bComp := Module.finBasis Fracβ compInRange
    have hcomp_card : Module.finrank Fracβ compInRange ≤ F - U := hfin_comp
    let Wfrac : Matrix { e // e ∈ G.outEdges G.source } (Fin (F - U)) Fracβ :=
      fun e_s j =>
        if h : j.1 < Module.finrank Fracβ compInRange then
          ((bComp ⟨j.1, h⟩).1.2).choose e_s
        else 0
    -- Form Mfrac := [ Tfrac * Wfrac | TfracZ ] and show range(Mfrac) = range(Tfrac), so rank(Mfrac) = F!
    let Mfrac : Matrix { e // e ∈ G.inEdges t } (Fin (F - U) ⊕ { e // e ∈ G.outEdges G.source \ Z }) Fracβ :=
      fun e_t col => match col with
        | Sum.inl j => (Tfrac * Wfrac) e_t j
        | Sum.inr e_s => TfracZ e_t e_s
    have hMfrac_rank : Mfrac.rank = F := by
      have hrange : LinearMap.range Mfrac.mulVecLin = LinearMap.range Tfrac.mulVecLin := by
        apply le_antisymm
        · rintro v ⟨x, rfl⟩
          -- Split x into Sum.inl and Sum.inr parts
          have hsplit : Mfrac.mulVec x = (Tfrac * Wfrac).mulVec (fun j => x (Sum.inl j)) +
              TfracZ.mulVec (fun e => x (Sum.inr e)) := by
            funext e_t
            simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Mfrac]
          rw [Matrix.mulVecLin_apply, hsplit]
          refine Submodule.add_mem _ ?_ (hsub_range ⟨fun e => x (Sum.inr e), rfl⟩)
          rw [← Matrix.mulVec_mulVec]
          exact ⟨Wfrac.mulVec (fun j => x (Sum.inl j)), rfl⟩
        · intro v hv
          have hv' : (⟨v, hv⟩ : LinearMap.range Tfrac.mulVecLin) ∈ subInRange ⊔ compInRange := by
            rw [hcompl.sup_eq_top]; exact Submodule.mem_top
          rcases Submodule.mem_sup.mp hv' with ⟨u₁, hu₁, u₂, hu₂, hsum⟩
          have hv_eq : v = u₁.1 + u₂.1 := (congrArg Subtype.val hsum).symm
          rw [hv_eq]
          -- u₁.1 ∈ range TfracZ
          obtain ⟨xZ, hxZ⟩ := hu₁
          -- u₂ ∈ compInRange = span(bComp), so u₂.1 ∈ range(Tfrac * Wfrac)
          have hu₂_mem : u₂.1 ∈ LinearMap.range (Tfrac * Wfrac).mulVecLin := by
            let c : Fin (Module.finrank Fracβ compInRange) → Fracβ := bComp.repr ⟨u₂, hu₂⟩
            refine ⟨fun j => if h : j.1 < Module.finrank Fracβ compInRange then c ⟨j.1, h⟩ else 0, ?_⟩
            have hlin : u₂ = ∑ i : Fin (Module.finrank Fracβ compInRange), c i • (bComp i).1 := by
              have hrep := congrArg Subtype.val (bComp.sum_repr ⟨u₂, hu₂⟩)
              simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hrep.symm
            have hval_u2 : u₂.1 = ∑ i : Fin (Module.finrank Fracβ compInRange), c i • (bComp i).1.1 := by
              have := congrArg Subtype.val hlin
              simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using this
            rw [hval_u2]
            funext e_t
            simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul, Matrix.mul_apply]
            have hcol : ∀ j : Fin (F - U), (h : j.1 < Module.finrank Fracβ compInRange) →
                (Tfrac * Wfrac) e_t j = (bComp ⟨j.1, h⟩).1.1 e_t := by
              intro j hj
              have hspec := ((bComp ⟨j.1, hj⟩).1.2).choose_spec
              have := congr_fun hspec e_t
              rw [← this, Matrix.mul_apply]
              simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Wfrac, hj, ↓reduceDIte]
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (F - U) => j.1 < Module.finrank Fracβ compInRange)]
            have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin (F - U) => ¬ j.1 < Module.finrank Fracβ compInRange),
                (∑ x, Tfrac e_t x * Wfrac x j) * (if h : j.1 < Module.finrank Fracβ compInRange then c ⟨j.1, h⟩ else 0) = 0 := by
              refine Finset.sum_eq_zero fun j hj => by rw [dif_neg (Finset.mem_filter.mp hj).2, mul_zero]
            rw [hzero, add_zero]
            refine Finset.sum_bij (fun i _ => ⟨i.1, lt_of_lt_of_le i.2 hcomp_card⟩)
              (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
              (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun j hj => ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun i _ => by
                simp only [i.2, ↓reduceDIte]
                have := hcol ⟨i.1, lt_of_lt_of_le i.2 hcomp_card⟩ i.2
                simp only [Matrix.mul_apply] at this
                rw [this, mul_comm]) |>.symm
          obtain ⟨xW, hxW⟩ := hu₂_mem
          refine ⟨Sum.elim xW xZ, ?_⟩
          funext e_t
          have h1 := congr_fun hxW e_t
          have h2 := congr_fun hxZ e_t
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at h1 h2
          change (∑ col, Mfrac e_t col * Sum.elim xW xZ col) = u₁.1 e_t + u₂.1 e_t
          rw [Fintype.sum_sum_type]
          simp only [Sum.elim_inl, Sum.elim_inr, Mfrac]
          rw [h1, h2, add_comm]; rfl
      change Module.finrank Fracβ (LinearMap.range Mfrac.mulVecLin) = F
      rw [hrange]; exact hTfrac_rank
    -- Since rank(Mfrac) = F, there exist F rows and F columns of Mfrac whose F × F submatrix has nonzero det!
    have hex_sub : ∃ (rows : Fin F → { e // e ∈ G.inEdges t })
        (cols : Fin F → (Fin (F - U) ⊕ { e // e ∈ G.outEdges G.source \ Z })),
        (Mfrac.submatrix rows cols).det ≠ 0 ∧
        Function.Injective cols := by
      -- Pick F linearly independent columns of Mfrac
      have hspan : Submodule.span Fracβ (Set.range (fun col => fun e => Mfrac e col)) = LinearMap.range Mfrac.mulVecLin := by
        apply le_antisymm
        · rw [Submodule.span_le]; rintro _ ⟨col, rfl⟩
          exact ⟨Pi.single col 1, by funext e; simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_ite_eq']⟩
        · rintro _ ⟨x, rfl⟩
          have : Mfrac.mulVec x = ∑ col, x col • (fun e => Mfrac e col) := by
            funext e; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            exact Finset.sum_congr rfl fun col _ => mul_comm _ _
          rw [Matrix.mulVecLin_apply, this]
          exact Submodule.sum_mem _ fun col _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨col, rfl⟩)
      obtain ⟨sCols, hsCols_sub, hsCols_span, hsCols_lin⟩ := exists_linearIndependent Fracβ (Set.range (fun col => fun e => Mfrac e col))
      have hfin_s : Module.finrank Fracβ (Submodule.span Fracβ sCols) = F := by
        rw [hsCols_span, hspan]; exact hMfrac_rank
      have hsCols_fin : sCols.Finite := Set.Finite.subset (Set.finite_range _) hsCols_sub
      have hcard_s : hsCols_fin.toFinset.card = F := by
        letI : Fintype sCols := hsCols_fin.fintype
        have h1 := finrank_span_set_eq_card hsCols_lin
        rw [hfin_s] at h1
        have h2 : sCols.toFinset = hsCols_fin.toFinset := by ext x; simp
        rw [← h2]; exact h1.symm
      let eCols : Fin F ≃ hsCols_fin.toFinset := (Fintype.equivFinOfCardEq (by simp [hcard_s])).symm
      let cols : Fin F → (Fin (F - U) ⊕ { e // e ∈ G.outEdges G.source \ Z }) := fun j =>
        (hsCols_sub (hsCols_fin.mem_toFinset.mp (eCols j).2)).choose
      have hcols_spec : ∀ j, (fun e => Mfrac e (cols j)) = (eCols j).1 := fun j =>
        (hsCols_sub (hsCols_fin.mem_toFinset.mp (eCols j).2)).choose_spec
      have hcols_inj : Function.Injective cols := by
        intro j₁ j₂ hEq
        have h1 : (eCols j₁).1 = (eCols j₂).1 := by rw [← hcols_spec j₁, ← hcols_spec j₂, hEq]
        exact eCols.injective (Subtype.ext h1)
      have hcols_lin : LinearIndependent Fracβ (fun j : Fin F => (fun e => Mfrac e (cols j))) := by
        have h1 : LinearIndependent Fracβ (fun j : Fin F => (eCols j).1) :=
          hsCols_lin.comp (fun j => (⟨(eCols j).1, hsCols_fin.mem_toFinset.mp (eCols j).2⟩ : sCols))
            (fun j₁ j₂ h => eCols.injective (Subtype.ext (congrArg (Subtype.val : sCols → _) h)))
        convert h1 using 1; funext j; exact hcols_spec j
      -- Now Mfrac.submatrix id cols has rank F, so its transpose has rank F, hence F linearly independent rows!
      let Acol : Matrix { e // e ∈ G.inEdges t } (Fin F) Fracβ := Mfrac.submatrix id cols
      have hAcol_rank : Acol.rank = F := by
        have h1 : LinearMap.range Acol.mulVecLin = Submodule.span Fracβ (Set.range (fun j : Fin F => (fun e => Mfrac e (cols j)))) := by
          apply le_antisymm
          · rintro _ ⟨x, rfl⟩
            have : Acol.mulVec x = ∑ j, x j • (fun e => Mfrac e (cols j)) := by
              funext e; simp only [Acol, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
                Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              exact Finset.sum_congr rfl fun j _ => mul_comm _ _
            rw [Matrix.mulVecLin_apply, this]
            exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
          · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
            exact ⟨Pi.single j 1, by funext e; simp [Acol, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.single_apply, Finset.sum_ite_eq']⟩
        change Module.finrank Fracβ (LinearMap.range Acol.mulVecLin) = F
        rw [h1, finrank_span_eq_card hcols_lin, Fintype.card_fin]
      have hAcolT_rank : Acolᵀ.rank = F := by rw [Matrix.rank_transpose, hAcol_rank]
      -- Pick F linearly independent columns of Acolᵀ (= rows of Acol)
      obtain ⟨sRows, hsRows_sub, hsRows_lin, hsRows_span⟩ : ∃ sRows ⊆ Set.range (fun i => Acol i),
          LinearIndependent Fracβ ((↑) : sRows → (Fin F → Fracβ)) ∧
          Submodule.span Fracβ sRows = LinearMap.range Acolᵀ.mulVecLin := by
        obtain ⟨s, hs_sub, hsp, hs_lin⟩ := exists_linearIndependent Fracβ (Set.range (fun i => Acol i))
        have hspanT : Submodule.span Fracβ (Set.range (fun i => Acol i)) = LinearMap.range Acolᵀ.mulVecLin := by
          apply le_antisymm
          · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
            exact ⟨Pi.single i 1, by funext j; simp [Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_ite_eq']⟩
          · rintro _ ⟨x, rfl⟩
            have : Acolᵀ.mulVec x = ∑ i, x i • Acol i := by
              funext j
              simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
              exact Finset.sum_congr rfl fun i _ => mul_comm _ _
            rw [Matrix.mulVecLin_apply, this]
            exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        exact ⟨s, hs_sub, hs_lin, hsp.trans hspanT⟩
      have hsRows_fin : sRows.Finite := Set.Finite.subset (Set.finite_range _) hsRows_sub
      have hcard_r : hsRows_fin.toFinset.card = F := by
        letI : Fintype sRows := hsRows_fin.fintype
        have h1 := finrank_span_set_eq_card hsRows_lin
        rw [hsRows_span] at h1
        have h2 : sRows.toFinset = hsRows_fin.toFinset := by ext x; simp
        change Module.finrank Fracβ (LinearMap.range Acolᵀ.mulVecLin) = F at hAcolT_rank
        rw [← h2]; omega
      let eRows : Fin F ≃ hsRows_fin.toFinset := (Fintype.equivFinOfCardEq (by simp [hcard_r])).symm
      let rows : Fin F → { e // e ∈ G.inEdges t } := fun i =>
        (hsRows_sub (hsRows_fin.mem_toFinset.mp (eRows i).2)).choose
      have hrows_spec : ∀ i, Acol (rows i) = (eRows i).1 := fun i =>
        (hsRows_sub (hsRows_fin.mem_toFinset.mp (eRows i).2)).choose_spec
      have hrows_lin : LinearIndependent Fracβ (Mfrac.submatrix rows cols).row := by
        have h1 : LinearIndependent Fracβ (fun i : Fin F => (eRows i).1) :=
          hsRows_lin.comp (fun i => (⟨(eRows i).1, hsRows_fin.mem_toFinset.mp (eRows i).2⟩ : sRows))
            (fun i₁ i₂ h => eRows.injective (Subtype.ext (congrArg (Subtype.val : sRows → _) h)))
        convert h1 using 1; funext i; exact hrows_spec i
      refine ⟨rows, cols, ?_, hcols_inj⟩
      intro hdet0
      have hnot : ¬ LinearIndependent Fracβ (Mfrac.submatrix rows cols).row := by
        rw [Matrix.linearIndependent_row_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
        exact not_not.mpr hdet0
      exact hnot hrows_lin
    obtain ⟨rows, cols, hdet_frac_ne, hcols_inj⟩ := hex_sub
    -- Set pZ := ((Mpoly Z).submatrix rows cols).det ∈ MvPolynomial Var K
    let pZ : MvPolynomial Var K := ((Mpoly Z).submatrix rows cols).det
    refine ⟨pZ, ?_, ?_, ?_⟩
    · -- pZ ≠ 0 because evaluating pZ at (toFrac ∘ X, Wfrac) gives (Mfrac.submatrix rows cols).det ≠ 0!
      intro hpZ0
      let ev : MvPolynomial Var K →+* Fracβ :=
        MvPolynomial.eval₂Hom (toFrac.comp MvPolynomial.C)
          (Sum.elim (fun idx => toFrac (MvPolynomial.X idx)) (fun p => Wfrac p.1 p.2))
      have hev_eq : ev pZ = (Mfrac.submatrix rows cols).det := by
        unfold pZ
        rw [RingHom.map_det]
        congr 1; ext i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply]
        dsimp only [Mpoly, Mfrac]
        have hev_rename : ∀ p : MvPolynomial (LocalIdx G) K,
            ev (MvPolynomial.rename Sum.inl p) = toFrac p := by
          have hhom : ev.comp (MvPolynomial.rename Sum.inl).toRingHom = toFrac := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp [ev]
            · intro idx; simp [ev]
          intro p; exact congrFun (congrArg DFunLike.coe hhom) p
        cases hcol : cols j with
        | inl j' =>
          dsimp only
          rw [Matrix.mul_apply, Matrix.mul_apply]
          simp only [map_sum, map_mul, Tpoly, Wpoly, embβ, ev, MvPolynomial.eval₂Hom_X', Sum.elim_inr]
          refine Finset.sum_congr rfl fun e_s _ => ?_
          congr 1
          exact hev_rename (transferPoly G K e_s.1 (rows i).1)
        | inr e_s =>
          simp only [Tpoly, embβ, TfracZ, Matrix.submatrix_apply, id_eq, Tfrac, Matrix.map_apply, transferMatrixPoly]
          exact hev_rename (transferPoly G K e_s.1 (rows i).1)
      rw [hpZ0, map_zero] at hev_eq
      exact hdet_frac_ne hev_eq.symm
    · -- Degree bound: pZ.totalDegree ≤ F * Lpath + (F - U)
      -- Each column j with cols j = Sum.inl _ has entries of degree ≤ Lpath + 1;
      -- each column j with cols j = Sum.inr _ has entries of degree ≤ Lpath;
      -- since cols is injective, at most (F - U) columns have Sum.inl!
      have hsum_deg : ∀ {ι : Type} (s : Finset ι) (f : ι → MvPolynomial Var K),
          (∑ x ∈ s, f x).totalDegree ≤ s.sup (fun x => (f x).totalDegree) := by
        intro ι s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs =>
          rw [Finset.sum_insert ha, Finset.sup_insert]
          exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le_max_left _ ihs)
      have hprod_deg_var : ∀ {ι : Type} (s : Finset ι) (f : ι → MvPolynomial Var K),
          (∏ x ∈ s, f x).totalDegree ≤ ∑ x ∈ s, (f x).totalDegree := by
        intro ι s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ihs =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ihs _)
      have hentry_deg : ∀ (i j : Fin F),
          (((Mpoly Z).submatrix rows cols) i j).totalDegree ≤
            Lpath + if (cols j).isLeft then 1 else 0 := by
        intro i j
        simp only [Matrix.submatrix_apply]
        dsimp only [Mpoly]
        have hdep_le : (sourceReachableEdgeDepth G (rows i).1).getD 0 ≤ Lpath :=
          Finset.le_sup (f := fun e => (sourceReachableEdgeDepth G e).getD 0) (rows i).2
        cases hcol : cols j with
        | inl j' =>
          simp only [Sum.isLeft_inl, ↓reduceIte, Matrix.mul_apply, Tpoly, Wpoly, embβ]
          refine le_trans (hsum_deg _ _) (Finset.sup_le fun e_s _ => ?_)
          have h1 := MvPolynomial.totalDegree_mul
            (MvPolynomial.rename Sum.inl (transferPoly G K e_s.1 (rows i).1))
            (MvPolynomial.X (R := K) (Sum.inr (e_s, j')))
          have h2 := MvPolynomial.totalDegree_rename_le (Sum.inl : LocalIdx G → Var) (transferPoly G K e_s.1 (rows i).1)
          have h3 := transferPoly_totalDegree_le G K e_s.1 (rows i).1
          have h4 : (MvPolynomial.X (R := K) (Sum.inr (e_s, j') : Var)).totalDegree ≤ 1 := by
            rw [MvPolynomial.X]; exact le_trans (MvPolynomial.totalDegree_monomial_le _ _) (by simp)
          change ((MvPolynomial.rename (Sum.inl : LocalIdx G → Var) (transferPoly G K e_s.1 (rows i).1)) *
            MvPolynomial.X (R := K) (Sum.inr (e_s, j'))).totalDegree ≤ Lpath + 1
          omega
        | inr e_s =>
          simp only [Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte, add_zero, Tpoly, embβ]
          have h2 := MvPolynomial.totalDegree_rename_le (Sum.inl : LocalIdx G → Var) (transferPoly G K e_s.1 (rows i).1)
          have h3 := transferPoly_totalDegree_le G K e_s.1 (rows i).1
          change (MvPolynomial.rename (Sum.inl : LocalIdx G → Var) (transferPoly G K e_s.1 (rows i).1)).totalDegree ≤ Lpath
          omega
      unfold pZ
      rw [Matrix.det_apply]
      refine le_trans (hsum_deg _ _) (Finset.sup_le fun σ _ => ?_)
      have hsmul : (Equiv.Perm.sign σ • ∏ i : Fin F, ((Mpoly Z).submatrix rows cols) (σ i) i).totalDegree ≤
          (∏ i : Fin F, ((Mpoly Z).submatrix rows cols) (σ i) i).totalDegree := by
        cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
        | inl h => simp [h]
        | inr h => simp [h, Units.smul_def, MvPolynomial.totalDegree_neg]
      refine le_trans hsmul (le_trans (hprod_deg_var _ _) ?_)
      calc ∑ i : Fin F, (((Mpoly Z).submatrix rows cols) (σ i) i).totalDegree
          ≤ ∑ i : Fin F, (Lpath + if (cols i).isLeft then 1 else 0) :=
            Finset.sum_le_sum fun i _ => hentry_deg (σ i) i
        _ = F * Lpath + (Finset.univ.filter (fun i : Fin F => (cols i).isLeft)).card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, Finset.sum_boole, Nat.cast_id]
        _ ≤ F * Lpath + (F - U) := by
            gcongr
            -- Inject { i : Fin F // (cols i).isLeft } into Fin (F - U)
            have hcard_sub : (Finset.univ.filter (fun i : Fin F => (cols i).isLeft)).card =
                Fintype.card { i : Fin F // (cols i).isLeft } := (Fintype.card_subtype _).symm
            rw [hcard_sub]
            let fLeft : { i : Fin F // (cols i).isLeft } → Fin (F - U) := fun ⟨i, hi⟩ =>
              match h : cols i with
              | Sum.inl j => j
              | Sum.inr _ => absurd h (by simp [Sum.isLeft] at hi; intro heq; rw [heq] at hi; cases hi)
            have hfLeft_eq : ∀ x : { i : Fin F // (cols i).isLeft }, Sum.inl (fLeft x) = cols x.1 := by
              intro ⟨i, hi⟩
              dsimp only [fLeft]
              split
              · rename_i j heq; exact heq.symm
              · rename_i e heq; rw [heq] at hi; simp at hi
            have hfLeft_inj : Function.Injective fLeft := by
              intro x₁ x₂ hEq
              apply Subtype.ext; apply hcols_inj
              rw [← hfLeft_eq x₁, ← hfLeft_eq x₂, hEq]
            simpa using Fintype.card_le_of_injective fLeft hfLeft_inj
    · -- Nonzero evaluation of pZ at (β, W) implies rank ≥ F!
      intro β W hev_ne
      set M_ev := Matrix.of fun (e_t : { e // e ∈ G.inEdges t })
          (col : Fin (F - U) ⊕ { e // e ∈ G.outEdges G.source \ Z }) =>
        match col with
        | Sum.inl j => (transferMatrixEval G t β * W) e_t j
        | Sum.inr e_s => transferMatrixEval G t β e_t ⟨e_s.1, (Finset.mem_sdiff.mp e_s.2).1⟩
      have hdet_ev : (M_ev.submatrix rows cols).det =
          MvPolynomial.eval (Sum.elim β (fun p => W p.1 p.2)) pZ := by
        unfold pZ
        rw [RingHom.map_det]
        congr 1; ext i j
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply]
        dsimp only [Mpoly, M_ev, Matrix.of_apply]
        have hev_ren : ∀ p : MvPolynomial (LocalIdx G) K,
            MvPolynomial.eval (Sum.elim β (fun (p : { e // e ∈ G.outEdges G.source } × Fin (F - U)) => W p.1 p.2))
              (MvPolynomial.rename Sum.inl p) =
            MvPolynomial.eval β p := by
          have hhom : (MvPolynomial.eval (Sum.elim β (fun (p : { e // e ∈ G.outEdges G.source } × Fin (F - U)) => W p.1 p.2))).comp
              (MvPolynomial.rename Sum.inl).toRingHom = MvPolynomial.eval β := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp
            · intro idx; simp
          intro p; exact congrFun (congrArg DFunLike.coe hhom) p
        cases hcol : cols j with
        | inl j' =>
          dsimp only
          rw [Matrix.mul_apply, Matrix.mul_apply]
          simp only [map_sum, map_mul, Tpoly, Wpoly, embβ, MvPolynomial.eval_X, Sum.elim_inr]
          refine Finset.sum_congr rfl fun e_s _ => ?_
          congr 1; exact (hev_ren (transferPoly G K e_s.1 (rows i).1)).symm
        | inr e_s =>
          dsimp only [Tpoly, embβ]
          exact (hev_ren (transferPoly G K e_s.1 (rows i).1)).symm
      rw [← hdet_ev] at hev_ne
      have hlin : LinearIndependent K (fun j : Fin F => fun r => (M_ev.submatrix id cols) r j) := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hmul : (M_ev.submatrix rows cols).mulVec g = 0 := by
          funext i
          have hi := congr_fun hg (rows i)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
          change (M_ev.submatrix rows cols).mulVec g i = 0
          rw [← hi]
          simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
          exact Finset.sum_congr rfl fun j _ => mul_comm _ _
        have hunit : IsUnit (M_ev.submatrix rows cols).det := isUnit_iff_ne_zero.mpr hev_ne
        have hg0 : g = 0 := by
          have hinv := Matrix.nonsing_inv_mul (M_ev.submatrix rows cols) hunit
          have h1 : ((M_ev.submatrix rows cols)⁻¹ * (M_ev.submatrix rows cols)) *ᵥ g = 0 := by
            rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]
          rwa [hinv, Matrix.one_mulVec] at h1
        exact congr_fun hg0
      have hle_span : Module.finrank K (Submodule.span K (Set.range (fun j : Fin F => fun r => (M_ev.submatrix id cols) r j))) ≤
          M_ev.rank := by
        refine Submodule.finrank_mono ?_
        rw [Submodule.span_le]
        rintro v ⟨j, rfl⟩
        refine ⟨Pi.single (cols j) 1, ?_⟩
        funext e_t; simp [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.single_apply, Finset.sum_ite_eq']
      rw [finrank_span_eq_card hlin, Fintype.card_fin] at hle_span
      exact hle_span
  -- Step 3: Multiply p_Z over all Z ∈ G.wiretaps and apply Schwartz–Zippel!
  let pOf (Z : Finset (Fin G.numE)) (hZ : Z ∈ G.wiretaps) : MvPolynomial Var K := (hex_minor Z hZ).choose
  let P : MvPolynomial Var K := ∏ Z ∈ G.wiretaps.attach, pOf Z.1 Z.2
  have hP_ne : P ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun Z _ => (hex_minor Z.1 Z.2).choose_spec.1
  have hP_deg : P.totalDegree < Fintype.card K := by
    have hprod_deg : ∀ {ι : Type} (s : Finset ι) (f : ι → MvPolynomial Var K),
        (∏ x ∈ s, f x).totalDegree ≤ ∑ x ∈ s, (f x).totalDegree := by
      intro ι s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ihs =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        exact le_trans (MvPolynomial.totalDegree_mul _ _) (Nat.add_le_add_left ihs _)
    rw [hcardK]
    calc P.totalDegree
        ≤ ∑ Z ∈ G.wiretaps.attach, (pOf Z.1 Z.2).totalDegree := hprod_deg _ _
      _ ≤ ∑ _Z ∈ G.wiretaps.attach, (F * Lpath + (F - U)) :=
          Finset.sum_le_sum fun Z _ => (hex_minor Z.1 Z.2).choose_spec.2.1
      _ = G.wiretaps.card * (F * Lpath + (F - U)) := by simp
      _ < 2 ^ m := by
          have : F * Lpath + (F - U) = F * Lpath + F - U := by omega
          rw [this]; exact hfield
  obtain ⟨a, ha_ne⟩ := schwartz_zippel P hP_ne hP_deg
  let β : LocalIdx G → K := fun idx => a (Sum.inl idx)
  let W : Matrix { e // e ∈ G.outEdges G.source } (Fin (F - U)) K := fun e_s j => a (Sum.inr (e_s, j))
  have ha_eq : a = Sum.elim β (fun p => W p.1 p.2) := by
    funext v; cases v <;> rfl
  have hpZ_ne : ∀ Z (hZ : Z ∈ G.wiretaps), MvPolynomial.eval (Sum.elim β (fun p => W p.1 p.2)) (pOf Z hZ) ≠ 0 := by
    intro Z hZ h0
    apply ha_ne
    rw [ha_eq]
    unfold P
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_attach _ ⟨Z, hZ⟩) h0
  -- Step 4: Deduce rank T = F, dim S = F - U, S ≤ range T, and S ⊔ range(T_{O \ Z}) = range T!
  set T := transferMatrixEval G t β
  set S := LinearMap.range (T * W).mulVecLin
  have hS_le_T : S ≤ LinearMap.range T.mulVecLin := by
    rintro v ⟨x, rfl⟩
    exact ⟨W.mulVec x, by simp [Matrix.mulVec_mulVec]⟩
  have hTZ_le_T : ∀ Z : Finset (Fin G.numE),
      LinearMap.range ((T.submatrix id (fun e : { e // e ∈ G.outEdges G.source \ Z } =>
        ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩)).mulVecLin) ≤ LinearMap.range T.mulVecLin := by
    intro Z
    rintro v ⟨x, rfl⟩
    refine ⟨fun e_s => if h : e_s.1 ∈ G.outEdges G.source \ Z then x ⟨e_s.1, h⟩ else 0, ?_⟩
    funext e_t
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e_s : { e // e ∈ G.outEdges G.source } => e_s.1 ∈ G.outEdges G.source \ Z)]
    have hzero : ∑ e_s ∈ Finset.univ.filter (fun e_s : { e // e ∈ G.outEdges G.source } => e_s.1 ∉ G.outEdges G.source \ Z),
        T e_t e_s * (if h : e_s.1 ∈ G.outEdges G.source \ Z then x ⟨e_s.1, h⟩ else 0) = 0 := by
      refine Finset.sum_eq_zero fun e_s he_s => by rw [dif_neg (Finset.mem_filter.mp he_s).2, mul_zero]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun e_s _ => ⟨e_s.1, (Finset.mem_sdiff.mp e_s.2).1⟩)
      (fun e_s _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e_s.2⟩)
      (fun _ _ _ _ h => Subtype.ext (congrArg (Subtype.val : { e // e ∈ G.outEdges G.source } → Fin G.numE) h))
      (fun b hb => ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
      (fun a _ => by simp only [a.2, ↓reduceDIte])
  have hsup_ge : ∀ Z ∈ G.wiretaps,
      F ≤ Module.finrank K ↥(S ⊔ LinearMap.range ((T.submatrix id (fun e : { e // e ∈ G.outEdges G.source \ Z } =>
        ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩)).mulVecLin)) := by
    intro Z hZ
    have hrank := (hex_minor Z hZ).choose_spec.2.2 β W (hpZ_ne Z hZ)
    have hrange_eq : LinearMap.range (Matrix.of fun (e_t : { e // e ∈ G.inEdges t })
        (col : Fin (F - U) ⊕ { e // e ∈ G.outEdges G.source \ Z }) =>
        match col with
        | Sum.inl j => (T * W) e_t j
        | Sum.inr e_s => T e_t ⟨e_s.1, (Finset.mem_sdiff.mp e_s.2).1⟩).mulVecLin =
        S ⊔ LinearMap.range ((T.submatrix id (fun e : { e // e ∈ G.outEdges G.source \ Z } =>
          ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩)).mulVecLin) := by
      apply le_antisymm
      · rintro v ⟨x, rfl⟩
        rw [Submodule.mem_sup]
        refine ⟨(T * W).mulVec (fun j => x (Sum.inl j)), ⟨fun j => x (Sum.inl j), rfl⟩,
          (T.submatrix id _).mulVec (fun e => x (Sum.inr e)), ⟨fun e => x (Sum.inr e), rfl⟩, ?_⟩
        funext e_t; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      · refine sup_le ?_ ?_
        · rintro v ⟨x, rfl⟩; refine ⟨Sum.elim x 0, ?_⟩
          funext e_t
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
            Sum.elim_inl, Sum.elim_inr, Matrix.of_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
        · rintro v ⟨x, rfl⟩; refine ⟨Sum.elim 0 x, ?_⟩
          funext e_t
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
            Sum.elim_inl, Sum.elim_inr, Matrix.of_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
          rfl
    change F ≤ Module.finrank K ↥(LinearMap.range _) at hrank
    rw [hrange_eq] at hrank; exact hrank
  have hT_le_F : T.rank ≤ F := by
    obtain ⟨A, hsA, htA, hA⟩ := G.exists_minCutWithout ∅ hst
    have hcut := transferMatrixEval_rank_le_cut G (t := t) β A hsA htA ∅ (Finset.empty_subset _)
    have hcard_eq : (G.cutEdges A \ ∅).card = F := hA
    rw [hcard_eq] at hcut
    have hrank_eq : T.rank =
        (T.submatrix id (fun e : { e // e ∈ G.outEdges G.source \ ∅ } => ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩)).rank := by
      have hrange_eq : LinearMap.range T.mulVecLin =
          LinearMap.range (T.submatrix id (fun e : { e // e ∈ G.outEdges G.source \ ∅ } =>
            ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩)).mulVecLin := by
        apply Submodule.ext; intro v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
        constructor
        · rintro ⟨x, rfl⟩; refine ⟨fun e => x ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩, ?_⟩
          funext e_t; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
          refine Finset.sum_bij (fun e _ => ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext (congrArg Subtype.val h))
            (fun b _ => ⟨⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, Finset.notMem_empty _⟩⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
            (fun _ _ => rfl)
        · rintro ⟨x, rfl⟩; refine ⟨fun e => x ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, Finset.notMem_empty _⟩⟩, ?_⟩
          funext e_t; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
          refine Finset.sum_bij (fun e _ => ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, Finset.notMem_empty _⟩⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext (congrArg Subtype.val h))
            (fun b _ => ⟨⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
            (fun _ _ => rfl)
      rw [Matrix.rank, Matrix.rank, hrange_eq]
    rw [hrank_eq]; exact hcut
  obtain ⟨Z₀, hZ₀⟩ := G.wiretaps_nonempty
  have hT_ge_F : F ≤ T.rank :=
    le_trans (hsup_ge Z₀ hZ₀) (Submodule.finrank_mono (sup_le hS_le_T (hTZ_le_T Z₀)))
  have hT_rank : T.rank = F := le_antisymm hT_le_F hT_ge_F
  have hsup_eq : ∀ Z ∈ G.wiretaps,
      S ⊔ LinearMap.range ((T.submatrix id (fun e : { e // e ∈ G.outEdges G.source \ Z } =>
        ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩)).mulVecLin) = LinearMap.range T.mulVecLin := by
    intro Z hZ
    have hle : S ⊔ LinearMap.range ((T.submatrix id (fun e : { e // e ∈ G.outEdges G.source \ Z } =>
        ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩)).mulVecLin) ≤ LinearMap.range T.mulVecLin :=
      sup_le hS_le_T (hTZ_le_T Z)
    have hT_fin : Module.finrank K (LinearMap.range T.mulVecLin) = F := hT_rank
    exact Submodule.eq_of_le_of_finrank_eq hle
      (le_antisymm (Submodule.finrank_mono hle) (by rw [hT_fin]; exact hsup_ge Z hZ))
  -- Finally, dim S = F - U: ≤ F - U (since W has F - U columns), ≥ F - U (by taking minimizer Z* with minCut = U)
  have hS_le : Module.finrank K S ≤ F - U := by
    calc Module.finrank K S
        ≤ Module.finrank K (Fin (F - U) → K) := LinearMap.finrank_range_le _
      _ = F - U := by simp
  have hS_ge : F - U ≤ Module.finrank K S := by
    obtain ⟨Zstar, hZstar, hU_eq⟩ := Finset.exists_mem_eq_inf' G.wiretaps_nonempty
      (fun Z => G.minCutWithout Z G.source t hst)
    obtain ⟨Astar, hsA, htA, hA_eq⟩ := G.exists_minCutWithout Zstar hst
    have hTZ_le_U : (T.submatrix id (fun e : { e // e ∈ G.outEdges G.source \ Zstar } =>
        ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩)).rank ≤ U := by
      have hcut := transferMatrixEval_rank_le_cut G (t := t) β Astar hsA htA Zstar (hZ_sub Zstar hZstar)
      rwa [hA_eq, ← hU_eq] at hcut
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq S
      (LinearMap.range ((T.submatrix id (fun e : { e // e ∈ G.outEdges G.source \ Zstar } =>
        ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩)).mulVecLin))
    rw [hsup_eq Zstar hZstar] at hadd
    change Module.finrank K (LinearMap.range T.mulVecLin) = F at hT_rank
    change Module.finrank K (LinearMap.range _) ≤ U at hTZ_le_U
    omega
  exact ⟨β, W, hT_rank, le_antisymm hS_le hS_ge, hS_le_T, hsup_eq⟩

/-! ## 5. Subspace-Complement `Q = T^{-1}(S)` Scalar Linear Wiretap Code -/

/-- Equivalence between `GaloisField 2 m` and `Fin m → Bool`. -/
noncomputable def galoisFieldEquivBits (m : ℕ) (hm : 0 < m) :
    GaloisField 2 m ≃ (Fin m → Bool) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : NeZero m := ⟨hm.ne'⟩
  letI : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  have h1 : Fintype.card (GaloisField 2 m) = 2 ^ m := Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 m hm.ne')
  have h2 : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
  exact Fintype.equivOfCardEq (h1.trans h2.symm)

/-- A blocklength-`m` wiretap code on `G` with `2^(m * U)` messages is **scalar linear** over
`K = GaloisField 2 m` if there exist bijections identifying `Fin m → Bool` with `K`, messages
with `Fin U → K`, and source randomness with `Fin d → K` (for some `d : ℕ`) under which every
source encoder, every relay function, and every sink decoder is `K`-linear. -/
def WiretapCode.IsScalarLinearOverGF2 {G : WiretapDAG} {m U : ℕ} (hm : 0 < m)
    (c : WiretapCode G m (2 ^ (m * U))) : Prop :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : NeZero m := ⟨hm.ne'⟩
  let K := GaloisField 2 m
  ∃ (d : ℕ) (eBits : K ≃ (Fin m → Bool))
    (eMsg : Fin (2 ^ (m * U)) ≃ (Fin U → K))
    (eKey : Fin c.numRand ≃ (Fin d → K))
    (Lsrc : ∀ e : Fin G.numE, G.tail e = G.source → ((Fin U → K) × (Fin d → K)) →ₗ[K] K)
    (Lrel : ∀ e : Fin G.numE, G.tail e ≠ G.source →
      ({ e' : Fin G.numE // G.head e' = G.tail e } → K) →ₗ[K] K)
    (Ldec : ∀ s, s ∈ G.sinks →
      ({ e' : Fin G.numE // G.head e' = s } → K) →ₗ[K] (Fin U → K)),
    (∀ msg r e hs, c.sourceEnc msg r e hs = eBits (Lsrc e hs (eMsg msg, eKey r))) ∧
    (∀ e hs y, c.relay e hs y = eBits (Lrel e hs (fun e' => eBits.symm (y e'.1 e'.2)))) ∧
    (∀ s hs y, c.dec s hs y = eMsg.symm (Ldec s hs (fun e' => eBits.symm (y e'.1 e'.2))))

/-- **Theorem 4 (Source-Edge Tap Case):**
For any single-sink unit-capacity DAG `G` with `inEdges s = ∅` and wiretaps `Z ⊆ outEdges s`,
and any `m ≥ 1` with `2^m > |Zs| * (F * L_path + F - U)`, there exists a blocklength-`m`
scalar linear `WiretapCode` over `GaloisField 2 m` with `K = 2^(m * U)` messages, zero
decoding error at `t`, and exact perfect secrecy (`wiretapLeakage Z = 0` for all `Z ∈ G.wiretaps`).
Consequently, `C_s^p(G) ≥ U`. -/
theorem singleSink_sourceTap_achievability (G : WiretapDAG) (t : Fin G.numV)
    (ht : t ∈ G.sinks) (hsingle : G.sinks = {t}) (hs_in : G.inEdges G.source = ∅)
    (hZ_sub : ∀ Z ∈ G.wiretaps, Z ⊆ G.outEdges G.source)
    (m : ℕ) (hm : 0 < m)
    (hfield : G.wiretaps.card *
      (G.minCut G.source t (fun h => G.source_not_sink (h ▸ ht)) * maxNonSourcePathLen G t +
       G.minCut G.source t (fun h => G.source_not_sink (h ▸ ht)) -
       G.edgeRemovalBound t (fun h => G.source_not_sink (h ▸ ht))) < 2 ^ m) :
    let U := G.edgeRemovalBound t (fun h => G.source_not_sink (h ▸ ht))
    ∃ c : WiretapCode G m (2 ^ (m * U)),
      c.IsScalarLinearOverGF2 hm ∧
      (∀ t' (ht' : t' ∈ G.sinks), c.sinkErrorProb t' ht' = 0) ∧
      (∀ Z ∈ G.wiretaps, c.wiretapLeakage Z = 0) := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : NeZero m := ⟨hm.ne'⟩
  let K := GaloisField 2 m
  letI : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = 2 ^ m := Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 m hm.ne')
  set hst : G.source ≠ t := fun h => G.source_not_sink (h ▸ ht)
  set F := G.minCut G.source t hst
  set U := G.edgeRemovalBound t hst
  set N := (G.outEdges G.source).card
  obtain ⟨β, W, hT_rank, hS_dim, hS_le_T, hsup_eq⟩ :=
    exists_single_sink_specialization G t ht hs_in hZ_sub m hm hfield
  set T := transferMatrixEval G t β
  set S := LinearMap.range (T * W).mulVecLin
  -- Define source key space Q = T^{-1}(S)
  let Q : Submodule K ({ e // e ∈ G.outEdges G.source } → K) := S.comap T.mulVecLin
  have hQ_dim : Module.finrank K Q = N - U := by
    have hmap : Q.map T.mulVecLin = S := Submodule.map_comap_eq_of_le hS_le_T
    have hker_le : LinearMap.ker T.mulVecLin ≤ Q := by
      intro x hx; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx; show T.mulVec x ∈ S; rw [hx]; exact S.zero_mem
    -- Rank-nullity on T.mulVecLin restricted to Q: dim Q = dim(Q.map T) + dim(ker T)
    have h1 := LinearMap.finrank_range_add_finrank_ker (T.mulVecLin.domRestrict Q)
    have hr1 : LinearMap.range (T.mulVecLin.domRestrict Q) = S := by
      rw [← hmap]; ext v; simp [Submodule.mem_map]
    have hk1 : Module.finrank K (LinearMap.ker (T.mulVecLin.domRestrict Q)) =
        Module.finrank K (LinearMap.ker T.mulVecLin) := by
      have heq : (LinearMap.ker (T.mulVecLin.domRestrict Q)).map Q.subtype = LinearMap.ker T.mulVecLin := by
        ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.coe_subtype]
        constructor
        · rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy
        · intro hx; exact ⟨⟨x, hker_le hx⟩, hx, rfl⟩
      rw [← heq, Submodule.finrank_map_subtype_eq Q _]
    have htot := LinearMap.finrank_range_add_finrank_ker T.mulVecLin
    have hdom : Module.finrank K ({ e // e ∈ G.outEdges G.source } → K) = N := by simp [N]
    have hUF : U ≤ F := G.edgeRemovalBound_le_minCut t hst
    have hT_fin : Module.finrank K (LinearMap.range T.mulVecLin) = F := hT_rank
    have hFN : F ≤ N := by
      rw [← hT_fin]
      calc Module.finrank K (LinearMap.range T.mulVecLin)
          ≤ Module.finrank K ({ e // e ∈ G.outEdges G.source } → K) := LinearMap.finrank_range_le _
        _ = N := hdom
    have hS_fin : Module.finrank K S = F - U := hS_dim
    rw [hr1, hk1, hS_fin] at h1
    rw [hT_fin, hdom] at htot
    change F - U + Module.finrank K (LinearMap.ker T.mulVecLin) = Module.finrank K Q at h1
    change F + Module.finrank K (LinearMap.ker T.mulVecLin) = N at htot
    omega
  -- Choose complement R_S of S inside range T (dim R_S = U)
  let S_in_T : Submodule K (LinearMap.range T.mulVecLin) := S.comap (LinearMap.range T.mulVecLin).subtype
  obtain ⟨R_in_T, hSR_compl⟩ := Submodule.exists_isCompl S_in_T
  haveI : Module.Finite K (LinearMap.range T.mulVecLin) :=
    Module.Finite.of_injective (LinearMap.range T.mulVecLin).subtype Subtype.val_injective
  haveI : Module.Finite K R_in_T :=
    Module.Finite.of_injective R_in_T.subtype Subtype.val_injective
  haveI : Module.Free K R_in_T := Module.Free.of_divisionRing K R_in_T
  have hR_dim : Module.finrank K R_in_T = U := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hSR_compl
    have hS_in_dim : Module.finrank K S_in_T = F - U := by
      have hmap : S_in_T.map (LinearMap.range T.mulVecLin).subtype = S :=
        Submodule.map_comap_eq_of_le (by rwa [Submodule.range_subtype])
      rw [← Submodule.finrank_map_subtype_eq _ S_in_T, hmap, hS_dim]
    have hUF : U ≤ F := G.edgeRemovalBound_le_minCut t hst
    change Module.finrank K (LinearMap.range T.mulVecLin) = F at hT_rank
    omega
  -- Pick basis of Q (indexed by Fin (N - U)) and preimages of a basis of R_in_T (indexed by Fin U)
  let bQ : Module.Basis (Fin (N - U)) K Q := (Module.finBasis K Q).reindex (finCongr hQ_dim)
  let bR : Module.Basis (Fin U) K R_in_T := (Module.finBasis K R_in_T).reindex (finCongr hR_dim)
  let B : Fin U → ({ e // e ∈ G.outEdges G.source } → K) := fun j => ((bR j).1.2).choose
  have hTB : ∀ j : Fin U, T.mulVec (B j) = (bR j).1.1 := fun j => ((bR j).1.2).choose_spec
  let C : Fin (N - U) → ({ e // e ∈ G.outEdges G.source } → K) := fun j => (bQ j).1
  have hTC_mem : ∀ j : Fin (N - U), T.mulVec (C j) ∈ S := fun j => (bQ j).2
  -- Key linear encoding map: (msg : Fin U → K) (key : Fin (N - U) → K) ↦ ∑ j, msg j • B j + ∑ j, key j • C j
  let encVec : (Fin U → K) → (Fin (N - U) → K) → ({ e // e ∈ G.outEdges G.source } → K) :=
    fun msg key => (∑ j : Fin U, msg j • B j) + (∑ j : Fin (N - U), key j • C j)
  -- Linear decoding map: project onto range T along a complement W_out, then project onto R_in_T along S_in_T and read off bR coordinates!
  let projR : LinearMap.range T.mulVecLin →ₗ[K] R_in_T :=
    (Submodule.linearProjOfIsCompl R_in_T S_in_T hSR_compl.symm)
  obtain ⟨W_out, hW_compl⟩ := Submodule.exists_isCompl (LinearMap.range T.mulVecLin)
  let projT : ({ e // e ∈ G.inEdges t } → K) →ₗ[K] LinearMap.range T.mulVecLin :=
    Submodule.linearProjOfIsCompl (LinearMap.range T.mulVecLin) W_out hW_compl
  let decVecLin : ({ e // e ∈ G.inEdges t } → K) →ₗ[K] (Fin U → K) :=
    (Finsupp.linearEquivFunOnFinite K K (Fin U)).toLinearMap.comp
      (bR.repr.toLinearMap.comp (projR.comp projT))
  let decVec : ({ e // e ∈ G.inEdges t } → K) → (Fin U → K) := fun y => decVecLin y
  have hdec_correct : ∀ msg key, decVec (T.mulVec (encVec msg key)) = msg := by
    intro msg key
    have hy : T.mulVec (encVec msg key) ∈ LinearMap.range T.mulVecLin := ⟨encVec msg key, rfl⟩
    have hprojT : projT (T.mulVec (encVec msg key)) = ⟨T.mulVec (encVec msg key), hy⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hW_compl ⟨T.mulVec (encVec msg key), hy⟩
    change bR.repr (projR (projT (T.mulVec (encVec msg key)))) = msg
    rw [hprojT]
    have hsplit : T.mulVec (encVec msg key) =
        (∑ j : Fin U, msg j • (bR j).1.1) + (∑ j : Fin (N - U), key j • T.mulVec (C j)) := by
      simp only [encVec, Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_smul, hTB]
    let vR : R_in_T := ∑ j : Fin U, msg j • bR j
    let vS : S_in_T := ⟨⟨∑ j : Fin (N - U), key j • T.mulVec (C j),
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hS_le_T (hTC_mem j))⟩,
      Submodule.mem_comap.mpr (by dsimp only [Submodule.coe_subtype]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hTC_mem j))⟩
    have heq_in_T : (⟨T.mulVec (encVec msg key), hy⟩ : LinearMap.range T.mulVecLin) =
        (vR : LinearMap.range T.mulVecLin) + (vS : LinearMap.range T.mulVecLin) := by
      apply Subtype.ext
      change T.mulVec (encVec msg key) = _
      rw [hsplit]
      simp only [vR, vS, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul_of_tower]
    rw [heq_in_T, map_add]
    have hp1 : projR (vR : LinearMap.range T.mulVecLin) = vR :=
      Submodule.linearProjOfIsCompl_apply_left hSR_compl.symm vR
    have hp2 : projR (vS : LinearMap.range T.mulVecLin) = 0 :=
      Submodule.linearProjOfIsCompl_apply_right hSR_compl.symm vS
    rw [hp1, hp2, add_zero]
    funext j
    have hrep : ∀ s : Finset (Fin U), bR.repr (∑ i ∈ s, msg i • bR i) j = if j ∈ s then msg j else 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, LinearEquiv.map_zero, Finsupp.zero_apply, if_neg (Finset.notMem_empty j)]
      | insert a s ha ihs =>
        rw [Finset.sum_insert ha, LinearEquiv.map_add, LinearEquiv.map_smul, bR.repr_self,
          Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, ihs]
        by_cases hja : j = a
        · subst hja; simp [ha]
        · simp [hja, Ne.symm hja]
    have hj := hrep Finset.univ
    simpa only [vR, Finset.mem_univ, ↓reduceIte] using hj
  -- Key surjectivity: for every Z ∈ G.wiretaps, the linear map `key ↦ (∑ j, key j • C j)|_Z` is surjective onto `Z → K`!
  let tapMap (Z : Finset (Fin G.numE)) (hZ : Z ⊆ G.outEdges G.source) :
      (Fin (N - U) → K) →ₗ[K] ({ e // e ∈ Z } → K) :=
    { toFun := fun key e => (∑ j : Fin (N - U), key j • C j) ⟨e.1, hZ e.2⟩
      map_add' := fun k₁ k₂ => by funext e; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c k => by
        funext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.sum_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring }
  have htap_surj : ∀ Z (hZ : Z ∈ G.wiretaps), Function.Surjective (tapMap Z (hZ_sub Z hZ)) := by
    intro Z hZ y
    -- Lift y : Z → K to yExt : O → K (0 outside Z)
    let yExt : { e // e ∈ G.outEdges G.source } → K := fun e =>
      if h : e.1 ∈ Z then y ⟨e.1, h⟩ else 0
    have hTy : T.mulVec yExt ∈ LinearMap.range T.mulVecLin := ⟨yExt, rfl⟩
    rw [← hsup_eq Z hZ] at hTy
    rcases Submodule.mem_sup.mp hTy with ⟨σ, hσ, wv, ⟨w, rfl⟩, hsum⟩
    -- Define x ∈ O → K by x_Z = y, x_{O \ Z} = -w
    let x : { e // e ∈ G.outEdges G.source } → K := fun e =>
      if h : e.1 ∈ Z then y ⟨e.1, h⟩ else -w ⟨e.1, Finset.mem_sdiff.mpr ⟨e.2, h⟩⟩
    have hxQ : x ∈ Q := by
      show T.mulVec x ∈ S
      have hTx : T.mulVec x = σ := by
        have hx_split : x = yExt - (fun e => if h : e.1 ∈ G.outEdges G.source \ Z then w ⟨e.1, h⟩ else 0) := by
          funext e; by_cases h : e.1 ∈ Z
          · have hnot : e.1 ∉ G.outEdges G.source \ Z := fun hm => (Finset.mem_sdiff.mp hm).2 h
            simp only [x, yExt, Pi.sub_apply, h, hnot, ↓reduceDIte, sub_zero]
          · have hmem : e.1 ∈ G.outEdges G.source \ Z := Finset.mem_sdiff.mpr ⟨e.2, h⟩
            simp only [x, yExt, Pi.sub_apply, h, hmem, ↓reduceDIte, zero_sub]
        rw [hx_split, Matrix.mulVec_sub]
        have hw_eq : T.mulVec (fun e => if h : e.1 ∈ G.outEdges G.source \ Z then w ⟨e.1, h⟩ else 0) =
            (T.submatrix id (fun e : { e // e ∈ G.outEdges G.source \ Z } => ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩)).mulVec w := by
          funext e_t
          simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : { e // e ∈ G.outEdges G.source } => e.1 ∈ G.outEdges G.source \ Z)]
          have h0 : ∑ e ∈ Finset.univ.filter (fun e : { e // e ∈ G.outEdges G.source } => e.1 ∉ G.outEdges G.source \ Z),
              T e_t e * (if h : e.1 ∈ G.outEdges G.source \ Z then w ⟨e.1, h⟩ else 0) = 0 :=
            Finset.sum_eq_zero fun e he => by rw [dif_neg (Finset.mem_filter.mp he).2, mul_zero]
          rw [h0, add_zero]
          refine Finset.sum_bij (fun e _ => ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩)
            (fun e _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩)
            (fun _ _ _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
            (fun b hb => ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
            (fun a _ => by simp [a.2]) |>.symm
        have hsum' : σ + (T.submatrix id (fun e : { e // e ∈ G.outEdges G.source \ Z } =>
            ⟨e.1, (Finset.mem_sdiff.mp e.2).1⟩)).mulVec w = T.mulVec yExt := hsum
        rw [hw_eq, ← hsum', add_sub_cancel_right]
      rw [hTx]; exact hσ
    -- Express x in basis bQ
    refine ⟨bQ.repr ⟨x, hxQ⟩, ?_⟩
    funext ⟨e, he⟩
    have hx_rep : ∑ j : Fin (N - U), (bQ.repr ⟨x, hxQ⟩) j • C j = x := by
      have := congrArg Subtype.val (bQ.sum_repr ⟨x, hxQ⟩)
      simpa only [C, Submodule.coe_sum, Submodule.coe_smul_of_tower] using this
    change (∑ j : Fin (N - U), (bQ.repr ⟨x, hxQ⟩) j • C j) ⟨e, hZ_sub Z hZ he⟩ = y ⟨e, he⟩
    rw [hx_rep]; simp [x, he]
  -- Convert to a `WiretapCode G m (2 ^ (m * U))` via equivalences with `Fin m → Bool`!
  let eBits : K ≃ (Fin m → Bool) := galoisFieldEquivBits m hm
  let eMsg : Fin (2 ^ (m * U)) ≃ (Fin U → K) :=
    (Fintype.equivFinOfCardEq (by simp [hcardK, pow_mul])).symm
  let eKey : Fin (2 ^ (m * (N - U))) ≃ (Fin (N - U) → K) :=
    (Fintype.equivFinOfCardEq (by simp [hcardK, pow_mul])).symm
  haveI : Nonempty (Fin (2 ^ (m * (N - U)))) := ⟨⟨0, Nat.pow_pos (by norm_num)⟩⟩
  let code : WiretapCode G m (2 ^ (m * U)) :=
    { K_pos := Nat.pow_pos (by norm_num)
      numRand := 2 ^ (m * (N - U))
      numRand_pos := Nat.pow_pos (by norm_num)
      randDist := ProbDist.uniform
      sourceEnc := fun msg r e hs =>
        eBits (encVec (eMsg msg) (eKey r) ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩)
      relay := fun e hs y =>
        eBits (∑ e' ∈ (G.inEdges (G.tail e)).attach,
          β ⟨(e'.1, e), (Finset.mem_filter.mp e'.2).2, hs⟩ *
            eBits.symm (y e'.1 (Finset.mem_filter.mp e'.2).2))
      dec := fun t' ht' y =>
        if h : t' = t then
          eMsg.symm (decVec fun e_t => eBits.symm (y e_t.1 (h.symm ▸ (Finset.mem_filter.mp e_t.2).2)))
        else eMsg.symm 0 }
  -- Prove by induction on topoOrd that evalEdge computes the linear transfer value!
  have heval_lin : ∀ (msg : Fin (2 ^ (m * U))) (r : Fin (2 ^ (m * (N - U)))) (e : Fin G.numE),
      code.evalEdge msg r e =
        eBits (∑ e_s : { e // e ∈ G.outEdges G.source },
          evalTransfer G β e_s.1 e * encVec (eMsg msg) (eKey r) e_s) := by
    intro msg r e
    induction hord : G.topoOrd (G.tail e) using Nat.strong_induction_on generalizing e with
    | ind d ih =>
      by_cases hs : G.tail e = G.source
      · rw [code.evalEdge_source msg r e hs]
        simp only [code]
        congr 1
        simp_rw [evalTransfer_source G β _ e hs]
        symm
        rw [Finset.sum_eq_single ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩]
        · simp
        · intro e_s _ hne; rw [if_neg (fun heq => hne (Subtype.ext heq.symm)), zero_mul]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [code.evalEdge_relay msg r e hs]
        simp only [code]
        congr 1
        simp_rw [evalTransfer_relay G β _ e hs, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e' _ => ?_
        have hlt : G.topoOrd (G.tail e'.1) < d := by
          rw [← hord]; have hh := (Finset.mem_filter.mp e'.2).2
          exact lt_of_lt_of_eq (G.acyclic e'.1) (congrArg G.topoOrd hh)
        rw [ih (G.topoOrd (G.tail e'.1)) hlt e'.1 rfl, Equiv.symm_apply_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e_s _ => by ring
  refine ⟨code, ?_, ?_, ?_⟩
  · -- Scalar linearity over GaloisField 2 m
    refine ⟨N - U, eBits, eMsg, eKey,
      fun e hs =>
        { toFun := fun p => encVec p.1 p.2 ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
          map_add' := fun p₁ p₂ => by
            simp only [encVec, Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
            ring
          map_smul' := fun a p => by
            simp only [encVec, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring },
      fun e hs =>
        { toFun := fun yK => ∑ e' ∈ (G.inEdges (G.tail e)).attach,
            β ⟨(e'.1, e), (Finset.mem_filter.mp e'.2).2, hs⟩ *
              yK ⟨e'.1, (Finset.mem_filter.mp e'.2).2⟩
          map_add' := fun y₁ y₂ => by
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun a yK => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun e' _ => by ring },
      fun s _ =>
        if h : s = t then
          { toFun := fun yK => decVecLin (fun e_t => yK ⟨e_t.1, h.symm ▸ (Finset.mem_filter.mp e_t.2).2⟩)
            map_add' := fun y₁ y₂ => by
              have : (fun e_t : { e // e ∈ G.inEdges t } =>
                  (y₁ + y₂) ⟨e_t.1, h.symm ▸ (Finset.mem_filter.mp e_t.2).2⟩) =
                  (fun e_t => y₁ ⟨e_t.1, h.symm ▸ (Finset.mem_filter.mp e_t.2).2⟩) +
                  (fun e_t => y₂ ⟨e_t.1, h.symm ▸ (Finset.mem_filter.mp e_t.2).2⟩) := rfl
              rw [this, map_add]
            map_smul' := fun a yK => by
              have : (fun e_t : { e // e ∈ G.inEdges t } =>
                  (a • yK) ⟨e_t.1, h.symm ▸ (Finset.mem_filter.mp e_t.2).2⟩) =
                  a • (fun e_t => yK ⟨e_t.1, h.symm ▸ (Finset.mem_filter.mp e_t.2).2⟩) := rfl
              rw [this, map_smul]; rfl }
        else 0,
      fun _ _ _ _ => rfl,
      fun _ _ _ => rfl,
      fun s _ y => by
        simp only [code]
        split_ifs with h <;> rfl⟩
  · -- Zero decoding error at every sink t' ∈ G.sinks = {t}
    intro t' ht'
    have ht'eq : t' = t := by rw [hsingle] at ht'; exact Finset.mem_singleton.mp ht'
    subst t'
    unfold WiretapCode.sinkErrorProb
    refine Finset.sum_eq_zero fun p _ => ?_
    have hdec_eq : code.decodeAt t ht p.1 p.2 = p.1 := by
      unfold WiretapCode.decodeAt
      simp only [code, ↓reduceDIte]
      have harg : (fun e_t : { e // e ∈ G.inEdges t } => eBits.symm (code.evalEdge p.1 p.2 e_t.1)) =
          T.mulVec (encVec (eMsg p.1) (eKey p.2)) := by
        funext e_t
        rw [heval_lin, Equiv.symm_apply_apply]
        rfl
      rw [harg, hdec_correct, Equiv.symm_apply_apply]
    simp [hdec_eq]
  · -- Exact perfect secrecy at every Z ∈ G.wiretaps (uniform fibers by linear surjectivity!)
    intro Z hZ
    haveI : Nonempty (Fin (2 ^ (m * U))) := ⟨⟨0, Nat.pow_pos (by norm_num)⟩⟩
    -- For every msg and every y : Z → (Fin m → Bool), the number of keys r with evalEdge(msg, r)|_Z = y
    -- is equal to |ker(tapMap Z)|, independent of msg and y!
    have hpmf_const : ∀ (msg : Fin (2 ^ (m * U))) (y : { e // e ∈ Z } → (Fin m → Bool)),
        (code.tapJointDist Z).pmf (msg, y) =
          (1 : ℝ) / ((2 ^ (m * U) : ℕ) : ℝ) * ((1 : ℝ) / (Fintype.card ({ e // e ∈ Z } → K) : ℝ)) := by
      intro msg y
      simp only [WiretapCode.tapJointDist, ProbDist.map, WiretapCode.inputDist, ProbDist.prod,
        ProbDist.uniform]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single msg]
      · have hrand : ∀ r, code.randDist.pmf r = (1 : ℝ) / ((2 ^ (m * (N - U)) : ℕ) : ℝ) := by
          intro r; simp [code, ProbDist.uniform]
        simp_rw [hrand]
        simp only [Fintype.card_fin]
        -- Count r such that (fun e : Z => code.evalEdge msg r e.1) = y
        let yK : { e // e ∈ Z } → K := fun e => eBits.symm (y e)
        let bShift : { e // e ∈ Z } → K := fun e => (∑ j : Fin U, (eMsg msg) j • B j) ⟨e.1, hZ_sub Z hZ e.2⟩
        have hcond_iff : ∀ r : Fin (2 ^ (m * (N - U))),
            ((msg, fun e : { e // e ∈ Z } => code.evalEdge msg r e.1) = (msg, y)) ↔
            tapMap Z (hZ_sub Z hZ) (eKey r) = yK - bShift := by
          intro r
          simp only [Prod.mk.injEq, true_and]
          constructor
          · intro hEq; funext e
            have h1 := congr_fun hEq e
            have hs_e : G.tail e.1 = G.source := (Finset.mem_filter.mp (hZ_sub Z hZ e.2)).2
            rw [code.evalEdge_source msg r e.1 hs_e] at h1
            simp only [code] at h1
            have h2 : encVec (eMsg msg) (eKey r) ⟨e.1, hZ_sub Z hZ e.2⟩ = yK e := by
              dsimp only [yK]; rw [← h1, Equiv.symm_apply_apply]
            simp only [encVec, Pi.add_apply] at h2
            change (∑ j : Fin (N - U), (eKey r) j • C j) ⟨e.1, hZ_sub Z hZ e.2⟩ = yK e - bShift e
            rw [← h2]; simp [bShift]
          · intro hEq; funext e
            have h1 := congr_fun hEq e
            have hs_e : G.tail e.1 = G.source := (Finset.mem_filter.mp (hZ_sub Z hZ e.2)).2
            rw [code.evalEdge_source msg r e.1 hs_e]
            simp only [code]
            have h2 : encVec (eMsg msg) (eKey r) ⟨e.1, hZ_sub Z hZ e.2⟩ = yK e := by
              simp only [encVec, Pi.add_apply]
              change bShift e + tapMap Z (hZ_sub Z hZ) (eKey r) e = yK e
              rw [h1]; simp
            rw [h2]; simp [yK]
        -- Number of keys in any fiber of surjective linear map tapMap Z equals |Fin (N-U) → K| / |Z → K|
        obtain ⟨k₀, hk₀⟩ := htap_surj Z hZ (yK - bShift)
        have hfiber_card : (Finset.univ.filter (fun r : Fin (2 ^ (m * (N - U))) =>
            tapMap Z (hZ_sub Z hZ) (eKey r) = yK - bShift)).card * Fintype.card ({ e // e ∈ Z } → K) =
            2 ^ (m * (N - U)) := by
          -- Every fiber of tapMap Z has the same cardinality as ker(tapMap Z) (via translation by k₀)
          have hfib_eq : ∀ z : { e // e ∈ Z } → K,
              (Finset.univ.filter (fun k : Fin (N - U) → K => tapMap Z (hZ_sub Z hZ) k = z)).card =
              (Finset.univ.filter (fun k : Fin (N - U) → K => tapMap Z (hZ_sub Z hZ) k = yK - bShift)).card := by
            intro z
            obtain ⟨kz, hkz⟩ := htap_surj Z hZ z
            refine Finset.card_bij (fun k _ => k + (k₀ - kz)) ?_ ?_ ?_
            · intro k hk
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
              rw [map_add, map_sub, hk, hk₀, hkz]; abel
            · intro k₁ _ k₂ _ h; exact add_right_cancel h
            · intro k hk
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              refine ⟨k - (k₀ - kz), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by abel⟩
              rw [map_sub, map_sub, hk, hk₀, hkz]; abel
          have hsum_all := Finset.card_eq_sum_card_fiberwise
            (f := tapMap Z (hZ_sub Z hZ)) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
          have hsum_const : ∑ z : { e // e ∈ Z } → K,
              (Finset.univ.filter (fun k : Fin (N - U) → K => tapMap Z (hZ_sub Z hZ) k = z)).card =
              Fintype.card ({ e // e ∈ Z } → K) *
              (Finset.univ.filter (fun k : Fin (N - U) → K => tapMap Z (hZ_sub Z hZ) k = yK - bShift)).card := by
            rw [Finset.sum_congr rfl fun z _ => hfib_eq z, Finset.sum_const, Finset.card_univ, smul_eq_mul]
          rw [hsum_const] at hsum_all
          have hcard_dom : (Finset.univ : Finset (Fin (N - U) → K)).card = 2 ^ (m * (N - U)) := by
            simp [hcardK, pow_mul]
          rw [hcard_dom] at hsum_all
          have hbij_eKey : (Finset.univ.filter (fun r : Fin (2 ^ (m * (N - U))) =>
              tapMap Z (hZ_sub Z hZ) (eKey r) = yK - bShift)).card =
              (Finset.univ.filter (fun k : Fin (N - U) → K => tapMap Z (hZ_sub Z hZ) k = yK - bShift)).card := by
            refine Finset.card_bij (fun r _ => eKey r)
              (fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
              (fun r₁ _ r₂ _ h => eKey.injective h)
              (fun k hk => ⟨eKey.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hk).2⟩, by simp⟩)
          rw [hbij_eKey]; linarith
        trans (∑ r : Fin (2 ^ (m * (N - U))),
            if tapMap Z (hZ_sub Z hZ) (eKey r) = yK - bShift
            then (1 : ℝ) / ((2 ^ (m * U) : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (m * (N - U)) : ℕ) : ℝ)) else 0)
        · refine Finset.sum_congr rfl fun r _ => ?_
          by_cases h : tapMap Z (hZ_sub Z hZ) (eKey r) = yK - bShift
          · rw [if_pos ((hcond_iff r).mpr h), if_pos h]
          · rw [if_neg (mt (hcond_iff r).mp h), if_neg h]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfibR : ((Finset.univ.filter (fun r : Fin (2 ^ (m * (N - U))) =>
            tapMap Z (hZ_sub Z hZ) (eKey r) = yK - bShift)).card : ℝ) *
            (Fintype.card ({ e // e ∈ Z } → K) : ℝ) = ((2 ^ (m * (N - U)) : ℕ) : ℝ) := by
          exact_mod_cast hfiber_card
        have hpos1 : ((2 ^ (m * (N - U)) : ℕ) : ℝ) ≠ 0 := by positivity
        have hpos2 : (Fintype.card ({ e // e ∈ Z } → K) : ℝ) ≠ 0 := by
          have : 0 < Fintype.card ({ e // e ∈ Z } → K) := Fintype.card_pos
          positivity
        have hpos3 : ((Finset.univ.filter (fun r : Fin (2 ^ (m * (N - U))) =>
            tapMap Z (hZ_sub Z hZ) (eKey r) = yK - bShift)).card : ℝ) ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hfibR; exact hpos1 hfibR.symm
        rw [← hfibR]; field_simp [hpos2, hpos3]
      · intro msg' _ hne
        refine Finset.sum_eq_zero fun r _ => ?_
        have : (msg', fun e : { e // e ∈ Z } => code.evalEdge msg' r e.1) ≠ (msg, y) :=
          fun h => hne (congr_arg Prod.fst h)
        rw [if_neg this]
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Since pmf(msg, y) is a product of (1 / K) and (1 / |Z → K|), tapJointDist Z = fst.prod snd, hence MI = 0!
    have hprod : code.tapJointDist Z = (code.tapJointDist Z).fst.prod (code.tapJointDist Z).snd := by
      ext ⟨msg, y⟩
      simp only [ProbDist.prod, ProbDist.fst, ProbDist.snd, hpmf_const]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard_eq : Fintype.card ({ e // e ∈ Z } → (Fin m → Bool)) = Fintype.card ({ e // e ∈ Z } → K) := by
        simp [hcardK]
      rw [hcard_eq]
      have hpos1 : ((2 ^ (m * U) : ℕ) : ℝ) ≠ 0 := by positivity
      have hpos2 : (Fintype.card ({ e // e ∈ Z } → K) : ℝ) ≠ 0 := by
        have : 0 < Fintype.card ({ e // e ∈ Z } → K) := Fintype.card_pos
        positivity
      simp only [Fintype.card_fin]
      field_simp
    exact mutualInfo_eq_zero_of_prod _ hprod

end InfoTheory.PaperProofs.SecureNetworkCodingWiretap
