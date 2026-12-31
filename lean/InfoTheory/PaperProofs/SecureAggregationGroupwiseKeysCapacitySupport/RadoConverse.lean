import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.SeparatorPart2
import InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacitySupport.KoszulMain
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.ZMod.Basic

/-!
# Rado's Budgeted Polytope and Converses (Theorem 5, Parts 2–5)

Formalizes:
- Definition of `radoPolytope` (Eq. (10)) via polynomial spaces `W_C` and `V_e` over a finite field `F`
  with distinct nonzero evaluation points `a : Fin K → Fˣ`.
- Master Subset Multi-Information Identity (`master_subset_multiinfo`).
- **Theorem 5, Part 2** (`thm_rado_kk_tight`): Exact tightness of `radoPolytope` on `K_K` at `U = K - 1`.
- **Theorem 5, Part 3** (`thm_rado_uniform_d12`): Universal `(K - U + 1)`-uniform subset converse
  (Eq. (11)) and exact tightness for `d ∈ {1, 2}`.
- **Theorem 5, Part 4** (`thm_rado_n_minus_1_facet`): Universal `(n - 1)`-edge converse (Eq. (12))
  on `K_K^{(n - 1)}`.
- **Theorem 5, Part 5** (`thm_rado_f2_counterexample`): Explicit `L = 3` `F_2` linear scheme on
  `K_4^{(3)}` at `(4, 3, 0)` achieving `(1, 1/3)` with `Re = (1/3, 0, 5/3, 2)` strictly violating
  Rado's facet `Re e_0 + Re e_1 ≥ 2/3`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge Polynomial

namespace InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity

/-! ### 1. Polynomial Spaces `W_C`, `V_e` and Rado's Budgeted Polytope (Eq. (10)) -/

section RadoPolytopeDef

variable {F : Type*} [Field F]

/-- Polynomials of degree `< U` over `F`, viewed as a subspace of `F[X]`. -/
noncomputable def polyLt (F : Type*) [Field F] (U : ℕ) : Submodule F F[X] :=
  Polynomial.degreeLT F U

/-- Coalition-vanishing space `W_C = {p ∈ F[X]_{< U} : ∀ c ∈ C, p(a_c) = 0}`. -/
noncomputable def radoW {K : ℕ} (a : Fin K → Fˣ) (U : ℕ) (C : Finset (Fin K)) :
    Submodule F F[X] :=
  { carrier := {p | p ∈ Polynomial.degreeLT F U ∧ ∀ c ∈ C, p.eval (a c : F) = 0}
    add_mem' := fun {p q} hp hq =>
      ⟨(Polynomial.degreeLT F U).add_mem hp.1 hq.1,
       fun c hc => by simp [hp.2 c hc, hq.2 c hc]⟩
    zero_mem' := ⟨(Polynomial.degreeLT F U).zero_mem, fun _ _ => by simp⟩
    smul_mem' := fun r {p} hp =>
      ⟨(Polynomial.degreeLT F U).smul_mem r hp.1,
       fun c hc => by simp [hp.2 c hc]⟩ }

/-- Edge-vanishing space `V_e = {p ∈ F[X]_{< U} : ∀ j ∉ e, p(a_j) = 0}`. -/
noncomputable def radoV {K : ℕ} (a : Fin K → Fˣ) (U : ℕ) (e : Finset (Fin K)) :
    Submodule F F[X] :=
  { carrier := {p | p ∈ Polynomial.degreeLT F U ∧ ∀ j : Fin K, j ∉ e → p.eval (a j : F) = 0}
    add_mem' := fun {p q} hp hq =>
      ⟨(Polynomial.degreeLT F U).add_mem hp.1 hq.1,
       fun j hj => by simp [hp.2 j hj, hq.2 j hj]⟩
    zero_mem' := ⟨(Polynomial.degreeLT F U).zero_mem, fun _ _ => by simp⟩
    smul_mem' := fun r {p} hp =>
      ⟨(Polynomial.degreeLT F U).smul_mem r hp.1,
       fun j hj => by simp [hp.2 j hj]⟩ }

/-- Note `radoV a U e ≤ radoW a U C` whenever `Disjoint e C`. -/
lemma radoV_le_radoW {K : ℕ} (a : Fin K → Fˣ) (U : ℕ) {e C : Finset (Fin K)}
    (hdisj : Disjoint e C) : radoV a U e ≤ radoW a U C := by
  intro p hp
  exact ⟨hp.1, fun c hc => hp.2 c (Finset.disjoint_right.mp hdisj hc)⟩

/-- Helper: vanishing polynomial `∏ j ∈ S, (X - a_j)` has degree `|S|`, is nonzero, and vanishes
    precisely on `{a_j : j ∈ S}` when `a` is injective. -/
noncomputable def vanishPoly {K : ℕ} (a : Fin K → Fˣ) (S : Finset (Fin K)) : F[X] :=
  ∏ j ∈ S, (Polynomial.X - Polynomial.C (a j : F))

lemma vanishPoly_natDegree {K : ℕ} (a : Fin K → Fˣ) (S : Finset (Fin K)) :
    (vanishPoly a S).natDegree = S.card := by
  unfold vanishPoly
  rw [Polynomial.natDegree_prod _ _ (fun j _ => Polynomial.X_sub_C_ne_zero _)]
  simp

lemma vanishPoly_ne_zero {K : ℕ} (a : Fin K → Fˣ) (S : Finset (Fin K)) :
    vanishPoly a S ≠ 0 := by
  unfold vanishPoly
  exact Finset.prod_ne_zero_iff.mpr fun j _ => Polynomial.X_sub_C_ne_zero _

lemma vanishPoly_eval_eq_zero_iff {K : ℕ} {a : Fin K → Fˣ} (ha : Function.Injective a)
    (S : Finset (Fin K)) (k : Fin K) :
    (vanishPoly a S).eval (a k : F) = 0 ↔ k ∈ S := by
  unfold vanishPoly
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨j, hjS, hj0⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj0
    have hkj : k = j := ha (Units.ext hj0)
    exact hkj ▸ hjS
  · intro hkS
    exact ⟨k, hkS, by simp⟩

lemma vanishPoly_dvd_of_eval_zero {K : ℕ} {a : Fin K → Fˣ} (ha : Function.Injective a)
    (C : Finset (Fin K)) (f : F[X]) (hf : ∀ c ∈ C, f.eval (a c : F) = 0) :
    vanishPoly a C ∣ f := by
  classical
  revert hf
  induction C using Finset.induction_on with
  | empty => intro _; simp [vanishPoly]
  | @insert c s hcs ih =>
    intro hf
    have hfs : ∀ x ∈ s, f.eval (a x : F) = 0 := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hfc : f.eval (a c : F) = 0 := hf c (Finset.mem_insert_self _ _)
    obtain ⟨g, rfl⟩ := ih hfs
    have hPs_ne : (vanishPoly a s).eval (a c : F) ≠ 0 := by
      intro h0; exact hcs ((vanishPoly_eval_eq_zero_iff ha s c).mp h0)
    have hgc : g.eval (a c : F) = 0 := by
      rw [Polynomial.eval_mul] at hfc
      exact (mul_eq_zero.mp hfc).resolve_left hPs_ne
    obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hgc
    refine ⟨q, ?_⟩
    unfold vanishPoly
    rw [Finset.prod_insert hcs]
    ring

lemma finrank_degreeLT_eq (F : Type*) [Field F] (d : ℕ) :
    Module.finrank F (Polynomial.degreeLT F d) = d := by
  let e : Polynomial.degreeLT F d ≃ₗ[F] (Fin d → F) :=
    { toFun := fun p i => p.1.coeff i.1
      map_add' := fun p q => by funext i; simp
      map_smul' := fun r p => by funext i; simp
      invFun := fun v => ⟨∑ i : Fin d, Polynomial.monomial i.1 (v i), by
        rw [Polynomial.mem_degreeLT]
        refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
        apply (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr
        intro i _
        exact lt_of_le_of_lt (Polynomial.degree_monomial_le i.1 (v i)) (WithBot.coe_lt_coe.mpr i.2)⟩
      left_inv := fun p => by
        apply Subtype.ext; ext n
        change (Polynomial.lcoeff F n) (∑ i : Fin d, Polynomial.monomial i.1 (p.1.coeff i.1)) = p.1.coeff n
        rw [map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
        by_cases hn : n < d
        · rw [Finset.sum_eq_single ⟨n, hn⟩]
          · simp
          · intro b _ hb; simp [show b.1 ≠ n from fun h => hb (Fin.ext h)]
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [Finset.sum_eq_zero (fun b _ => by simp [show b.1 ≠ n by omega])]
          exact (Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp p.2) (by exact_mod_cast (show d ≤ n by omega)))).symm
      right_inv := fun v => by
        funext i
        change (Polynomial.lcoeff F i.1) (∑ j : Fin d, Polynomial.monomial j.1 (v j)) = v i
        rw [map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [show b.1 ≠ i.1 from fun h => hb (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h }
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- Dimension of `radoW a U C` is `U - |C|` when `|C| ≤ U` and `a` is injective. -/
lemma finrank_radoW {K : ℕ} {a : Fin K → Fˣ} (ha : Function.Injective a)
    {U : ℕ} {C : Finset (Fin K)} (hCU : C.card ≤ U) :
    Module.finrank F (radoW a U C) = U - C.card := by
  let d := U - C.card
  let P := vanishPoly a C
  have hPne : P ≠ 0 := vanishPoly_ne_zero a C
  have hPdeg : P.natDegree = C.card := vanishPoly_natDegree a C
  let φ : Polynomial.degreeLT F d →ₗ[F] radoW a U C :=
    { toFun := fun q => ⟨q.1 * P, by
        constructor
        · rw [Polynomial.mem_degreeLT]
          by_cases hq0 : q.1 = 0
          · simp [hq0]
          · have hqdeg : q.1.natDegree < d := by
              have hlt := Polynomial.mem_degreeLT.mp q.2
              rw [Polynomial.degree_eq_natDegree hq0] at hlt
              exact_mod_cast hlt
            rw [Polynomial.degree_eq_natDegree (mul_ne_zero hq0 hPne), Polynomial.natDegree_mul hq0 hPne, hPdeg]
            exact_mod_cast (show q.1.natDegree + C.card < U by omega)
        · intro c hc
          rw [Polynomial.eval_mul, (vanishPoly_eval_eq_zero_iff ha C c).mpr hc, mul_zero]⟩
      map_add' := fun p q => Subtype.ext (add_mul p.1 q.1 P)
      map_smul' := fun r p => Subtype.ext (smul_mul_assoc r p.1 P) }
  have hinj : Function.Injective φ := by
    intro p q h
    have h1 : p.1 * P = q.1 * P := congrArg Subtype.val h
    exact Subtype.ext (mul_right_cancel₀ hPne h1)
  have hsurj : Function.Surjective φ := by
    intro ⟨f, hf⟩
    obtain ⟨q, hq⟩ := vanishPoly_dvd_of_eval_zero ha C f hf.2
    have hq_mem : q ∈ Polynomial.degreeLT F d := by
      rw [Polynomial.mem_degreeLT]
      by_cases hq0 : q = 0
      · simp [hq0]
      · have hf_ne : f ≠ 0 := by rw [hq]; exact mul_ne_zero hPne hq0
        have hfdeg : f.natDegree < U := by
          have hlt := Polynomial.mem_degreeLT.mp hf.1
          rw [Polynomial.degree_eq_natDegree hf_ne] at hlt
          exact_mod_cast hlt
        rw [hq, Polynomial.natDegree_mul hPne hq0, hPdeg] at hfdeg
        rw [Polynomial.degree_eq_natDegree hq0]
        exact_mod_cast (show q.natDegree < d by omega)
    exact ⟨⟨q, hq_mem⟩, Subtype.ext (by dsimp [φ]; rw [mul_comm, ← hq])⟩
  have heq := (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).finrank_eq
  rw [← heq]
  exact finrank_degreeLT_eq F d

/-- Dimension of `radoV a U e` is `|e| - (K - U)` when `U ≤ K`, `K - U ≤ |e|`, and `a` is injective. -/
lemma finrank_radoV {K : ℕ} {a : Fin K → Fˣ} (ha : Function.Injective a)
    {U : ℕ} (hUK : U ≤ K) {e : Finset (Fin K)} (he : K - U ≤ e.card) :
    Module.finrank F (radoV a U e) = e.card - (K - U) := by
  have hcompl : (eᶜ : Finset (Fin K)).card = K - e.card := by
    rw [Finset.card_compl, Fintype.card_fin]
  have hle : (eᶜ : Finset (Fin K)).card ≤ U := by omega
  have heq : radoV a U e = radoW a U eᶜ := by
    ext p; simp [radoV, radoW]
  rw [heq, finrank_radoW ha hle, hcompl]
  have heK : e.card ≤ K := le_trans (Finset.card_le_univ _) (by simp)
  omega

/-- **Rado's Budgeted Polytope** `P_Rado(H, U, T)` (Eq. (10)) with respect to evaluation points `a`. -/
def radoPolytope {K : ℕ} (H : Hypergraph K) (U T : ℕ) (a : Fin K → Fˣ) :
    Set (↥H.edges → ℝ) :=
  {Re | (∀ e, 0 ≤ Re e) ∧
    ∀ C : Finset (Fin K), C.card = T →
      let EC : Finset ↥H.edges := Finset.univ.filter fun e => Disjoint e.1 C
      ∀ Fset : Finset ↥H.edges, Fset ⊆ EC →
        ∑ e ∈ EC \ Fset, Re e ≥
          (1 / ((U - T : ℕ) : ℝ)) *
            ∑ i ∈ Hypergraph.honestUsers C,
              (((U - T : ℕ) : ℝ) -
                (Module.finrank F (⨆ e ∈ Fset.filter (fun e => i ∈ e.1), radoV a U e.1 : Submodule F F[X]) : ℝ))}

end RadoPolytopeDef

/-! ### 2. Master Subset Multi-Information Identity and Theorem 5 Parts 2–4 -/

section RadoConverses

private lemma H2Cond_le_drop_right {Ω α β γ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    H2Cond P X (fun ω => (Y ω, Z ω)) ≤ H2Cond P X Z :=
  H2Cond_comp_right_le P X (fun ω => (Y ω, Z ω)) Prod.snd

private lemma H2_restrictTuple_Z_le_sum {K U T : ℕ} {H : Hypergraph K}
    (sch : SecAggScheme H U T) (S : Finset ↥H.edges) :
    H2 sch.dist (restrictTuple (fun e ω => sch.Z e ω) S) ≤ ∑ e ∈ S, H2 sch.dist (sch.Z e) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hc := H2_le_log2_card sch.dist (restrictTuple (fun e ω => sch.Z e ω) ∅)
    have hcard : Fintype.card (∀ e : ↥(∅ : Finset ↥H.edges), sch.KeyType e.1) = 1 := by simp
    rw [hcard] at hc; simp [log2] at hc; simpa using hc
  | @insert ed s heds ih =>
    rw [Finset.sum_insert heds]
    have hbij : H2 sch.dist (restrictTuple (fun e ω => sch.Z e ω) (insert ed s)) =
        H2 sch.dist (fun ω => (sch.Z ed ω, restrictTuple (fun e ω => sch.Z e ω) s ω)) :=
      H2_eq_of_bij sch.dist _ _
        { toFun := fun f => (f ⟨ed, Finset.mem_insert_self _ _⟩, fun u => f ⟨u.1, Finset.mem_insert_of_mem u.2⟩)
          invFun := fun q u => if h : u.1 = ed then cast (congrArg sch.KeyType h.symm) q.1
            else q.2 ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left h⟩
          left_inv := fun f => by
            funext u; rcases u with ⟨u, hu⟩; dsimp
            split_ifs with h
            · subst h; rfl
            · rfl
          right_inv := fun ⟨a, b⟩ => by
            refine Prod.ext (by simp) (funext fun u => ?_)
            have hne : u.1 ≠ ed := fun h => heds (h ▸ u.2); simp [hne] } (fun _ => rfl)
    rw [hbij]; have hc := H2Cond_le sch.dist (sch.Z ed) (restrictTuple (fun e ω => sch.Z e ω) s)
    unfold H2Cond at hc; linarith

private abbrev DType {K U T : ℕ} {H : Hypergraph K} (sch : SecAggScheme H U T) (C : Finset (Fin K)) :=
  (↥C → Fin sch.L → sch.F) × (∀ e : {e : ↥H.edges // e.1 ∈ H.colludingEdges C}, sch.KeyType e.1)

private lemma H2Cond_unit_right {Ω α : Type*} [Fintype Ω] [Fintype α] [DecidableEq α]
    (p : ProbDist Ω) (X : Ω → α) : H2Cond p X (fun _ => ()) = H2 p X := by
  unfold H2Cond
  have h0 : H2 p (fun _ => ()) = 0 := by
    have ha := H2_nonneg p (fun _ => ())
    have hb := H2_le_log2_card p (fun _ => ())
    simp [log2] at hb; linarith
  have hp : H2 p (fun ω => (X ω, ())) = H2 p X :=
    le_antisymm (H2_comp_le p X (fun x => (x, ()))) (H2_comp_le p (fun ω => (X ω, ())) Prod.fst)
  linarith

set_option maxHeartbeats 400000 in
/-- **Master Subset Multi-Information Identity** (proof of Theorem 5 Part 2):
    For any hypergraph `H`, coalition `|C| ≤ T`, and subset `S ⊆ H_C`, letting
    `E_{≥ 2}(S) := {e ∈ E_C : 2 ≤ (e ∩ S).card}`,
    `∑_{e ∈ E_{≥ 2}(S)} H_q(Z_e) ≥ |S| L - ∑_{i ∈ S} H_q(X_i | W_i, D_C, Z_{E_{≥ 2}(S)})`. -/
lemma master_subset_multiinfo {K U T : ℕ} {H : Hypergraph K}
    (hTU : T < U) (hUK : U < K)
    (sch : SecAggScheme H U T) (hvalid : sch.IsValid)
    (C S : Finset (Fin K)) (hCT : C.card ≤ T) (hSC : Disjoint S C) :
    let E2 : Finset ↥H.edges := Finset.univ.filter fun e => Disjoint e.1 C ∧ 2 ≤ (e.1 ∩ S).card
    ∑ e ∈ E2, Hq sch.q sch.dist (sch.Z e) ≥
      (S.card : ℝ) * (sch.L : ℝ) -
      ∑ i ∈ S, HqCond sch.q sch.dist (sch.X i)
        (fun ω => (sch.W i ω, sch.D C ω, restrictTuple (fun e ω => sch.Z e ω) E2 ω)) := by
  classical
  intro E2
  have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
  let ZE2 (ω : sch.Omega) := restrictTuple (fun e ω => sch.Z e ω) E2 ω
  -- Step 1: `H2Cond (XSet S) (WSet S, D C) = H2Cond (XSet S) (D C) ≥ |S| * L * log2 q` (Lemma 1)!
  have hXS_ge : H2Cond sch.dist (sch.XSet S) (fun ω => (sch.WSet S ω, sch.D C ω)) ≥
      (S.card : ℝ) * (sch.L : ℝ) * log2 sch.q := by
    -- Round-1 privacy: `I(WSet (honestUsers C); XAll | D C) = 0`, so `I(WSet S; XSet S | D C) = 0`!
    have hpriv := (sch.lem_prelim_round1_privacy hvalid hTU hUK C hCT).1
    unfold IqCond at hpriv
    have hI0 : I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C)) sch.XAll (sch.D C) = 0 :=
      (div_eq_zero_iff.mp hpriv).resolve_right (ne_of_gt hqpos)
    have hS_sub : S ⊆ Hypergraph.honestUsers C := by
      intro x hx; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.disjoint_left.mp hSC hx⟩
    have hIS : I2Cond sch.dist (sch.WSet S) (sch.XSet S) (sch.D C) = 0 := by
      have hge := I2Cond_nonneg sch.dist (sch.WSet S) (sch.XSet S) (sch.D C)
      have ha : I2Cond sch.dist (sch.WSet S) (sch.XSet S) (sch.D C) ≤
          I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C)) (sch.XSet S) (sch.D C) := by
        rw [I2Cond_comm, I2Cond_comm sch.dist (sch.WSet _), I2Cond_eq_sub, I2Cond_eq_sub]
        have h := H2Cond_comp_right_le sch.dist (sch.XSet S)
          (fun ω => (sch.WSet (Hypergraph.honestUsers C) ω, sch.D C ω))
          (fun p => (fun k : ↥S => p.1 ⟨k.1, hS_sub k.2⟩, p.2))
        change H2Cond sch.dist (sch.XSet S) (fun ω => (sch.WSet (Hypergraph.honestUsers C) ω, sch.D C ω)) ≤
          H2Cond sch.dist (sch.XSet S) (fun ω => (sch.WSet S ω, sch.D C ω)) at h; linarith
      have hb : I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C)) (sch.XSet S) (sch.D C) ≤
          I2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C)) sch.XAll (sch.D C) := by
        rw [I2Cond_eq_sub, I2Cond_eq_sub]
        have h := H2Cond_comp_right_le sch.dist (sch.WSet (Hypergraph.honestUsers C))
          (fun ω => (sch.XAll ω, sch.D C ω)) (fun p => (fun k : ↥S => p.1 k.1, p.2))
        change H2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C)) (fun ω => (sch.XAll ω, sch.D C ω)) ≤
          H2Cond sch.dist (sch.WSet (Hypergraph.honestUsers C)) (fun ω => (sch.XSet S ω, sch.D C ω)) at h; linarith
      linarith
    rw [I2Cond_comm, I2Cond_eq_sub] at hIS
    -- `H2Cond (XSet S) (D C) ≥ |S| * L * log2 q` by individual determinacy + `H2Cond (WSet S) (D C, ZAll) = |S| L log2 q`:
    let ZAll (ω : sch.Omega) : ∀ e : ↥H.edges, sch.KeyType e := fun e => sch.Z e ω
    have hdetS : H2Cond sch.dist (sch.WSet S) (fun ω => (sch.XSet S ω, ZAll ω)) = 0 := by
      have hge := H2Cond_nonneg sch.dist (sch.WSet S) (fun ω => (sch.XSet S ω, ZAll ω))
      have hle : H2Cond sch.dist (sch.WSet S) (fun ω => (sch.XSet S ω, ZAll ω)) ≤
          ∑ i ∈ S, H2Cond sch.dist (sch.W i) (fun ω => (sch.XSet S ω, ZAll ω)) := by
        have hgen : ∀ T' : Finset (Fin K),
            H2Cond sch.dist (sch.WSet T') (fun ω => (sch.XSet S ω, ZAll ω)) ≤
            ∑ i ∈ T', H2Cond sch.dist (sch.W i) (fun ω => (sch.XSet S ω, ZAll ω)) := by
          intro T'
          induction T' using Finset.induction_on with
          | empty =>
            have h0 : H2Cond sch.dist (sch.WSet ∅) (fun ω => (sch.XSet S ω, ZAll ω)) = 0 := by
              have ha := H2Cond_nonneg sch.dist (sch.WSet ∅) (fun ω => (sch.XSet S ω, ZAll ω))
              have hb := H2Cond_le sch.dist (sch.WSet ∅) (fun ω => (sch.XSet S ω, ZAll ω))
              have hc := H2_le_log2_card sch.dist (sch.WSet ∅)
              have hcard : Fintype.card (↥(∅ : Finset (Fin K)) → Fin sch.L → sch.F) = 1 := by simp
              rw [hcard] at hc; simp [log2] at hc; linarith
            simp [h0]
          | @insert x s hxs ih =>
            rw [Finset.sum_insert hxs]
            have hbij : H2Cond sch.dist (sch.WSet (insert x s)) (fun ω => (sch.XSet S ω, ZAll ω)) =
                H2Cond sch.dist (fun ω => (sch.W x ω, sch.WSet s ω)) (fun ω => (sch.XSet S ω, ZAll ω)) :=
              H2Cond_left_eq_of_bij sch.dist (sch.WSet (insert x s)) (fun ω => (sch.W x ω, sch.WSet s ω)) _
                (fun f => (f ⟨x, Finset.mem_insert_self _ _⟩, fun u => f ⟨u.1, Finset.mem_insert_of_mem u.2⟩))
                (fun q u => if h : u.1 = x then q.1 else q.2 ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left h⟩) rfl
                (by
                  funext ω u; rcases u with ⟨u, hu⟩; dsimp only [Function.comp_apply, SecAggScheme.WSet]
                  change (if h : u = x then sch.W x ω else sch.W u ω) = sch.W u ω
                  split_ifs with h
                  · subst h; rfl
                  · rfl)
            rw [hbij, H2Cond_pair_left]
            have h1 := H2Cond_le_drop_right sch.dist (sch.W x) (sch.WSet s) (fun ω => (sch.XSet S ω, ZAll ω))
            linarith
        exact hgen S
      -- Actually, each term `H2Cond (W i) (XSet S, ZAll) = 0` by `lem_prelim_individual_det`!
      have hterm0 : ∀ i ∈ S, H2Cond sch.dist (sch.W i) (fun ω => (sch.XSet S ω, ZAll ω)) = 0 := by
        intro i hi
        have hdet := sch.lem_prelim_individual_det hvalid.1 hUK i
        unfold HqCond at hdet
        have hdet2 : H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.ZUser i ω)) = 0 :=
          (div_eq_zero_iff.mp hdet).resolve_right (ne_of_gt hqpos)
        have hge' := H2Cond_nonneg sch.dist (sch.W i) (fun ω => (sch.XSet S ω, ZAll ω))
        have hle' := H2Cond_comp_right_le sch.dist (sch.W i) (fun ω => (sch.XSet S ω, ZAll ω))
          (fun p => (p.1 ⟨i, hi⟩, fun e : {e : ↥H.edges // i ∈ e.1} => p.2 e.1))
        change H2Cond sch.dist (sch.W i) (fun ω => (sch.XSet S ω, ZAll ω)) ≤
          H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.ZUser i ω)) at hle'
        linarith
      have hsum0 : ∑ i ∈ S, H2Cond sch.dist (sch.W i) (fun ω => (sch.XSet S ω, ZAll ω)) = 0 :=
        Finset.sum_eq_zero hterm0
      linarith
    have hdetSC : H2Cond sch.dist (sch.WSet S) (fun ω => (sch.XSet S ω, (sch.D C ω, ZAll ω))) = 0 := by
      have hge := H2Cond_nonneg sch.dist (sch.WSet S) (fun ω => (sch.XSet S ω, (sch.D C ω, ZAll ω)))
      have hle := H2Cond_comp_right_le sch.dist (sch.WSet S) (fun ω => (sch.XSet S ω, (sch.D C ω, ZAll ω)))
        (fun p => (p.1, p.2.2))
      dsimp only [Function.comp_def] at hle; linarith
    have hWS_Z : H2Cond sch.dist (sch.WSet S) (fun ω => (sch.D C ω, ZAll ω)) =
        (S.card : ℝ) * (sch.L : ℝ) * log2 sch.q := by
      let pIdx : Finset (PrimIdx H) := S.image Sum.inl
      let qIdx : Finset (PrimIdx H) := C.image Sum.inl ∪ Finset.univ.image Sum.inr
      have hdisj : Disjoint pIdx qIdx := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨u, huS, rfl⟩
        rcases Finset.mem_union.mp hx2 with h2V | h2E
        · rcases Finset.mem_image.mp h2V with ⟨c, hcC, heq⟩; injection heq with huc
          exact Finset.disjoint_left.mp hSC huS (huc ▸ hcC)
        · rcases Finset.mem_image.mp h2E with ⟨_, _, heq⟩; exact nomatch heq
      have hind := congrArg shannonEntropy (piDist_restrict_indep sch.primDist hdisj)
      rw [InfoTheory.Bridge.shannonEntropy_prod, ← piDist_map_restrict sch.primDist pIdx,
          ← piDist_map_restrict sch.primDist qIdx] at hind
      change H2 sch.dist (fun ω => (restrictTuple (fun idx ω => ω idx) pIdx ω,
          restrictTuple (fun idx ω => ω idx) qIdx ω)) =
        H2 sch.dist (restrictTuple (fun idx ω => ω idx) pIdx) +
        H2 sch.dist (restrictTuple (fun idx ω => ω idx) qIdx) at hind
      -- Map `pIdx → WSet S` (bijection) and `qIdx → (D C, ZAll)`:
      let eP : ((idx : ↥pIdx) → sch.PrimCoord idx.1) ≃ (↥S → Fin sch.L → sch.F) :=
        { toFun := fun f k => f ⟨Sum.inl k.1, Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩⟩
          invFun := fun g idx => match idx with
            | ⟨Sum.inl k, hk⟩ => g ⟨k, by rcases Finset.mem_image.mp hk with ⟨k', hk', heq⟩; injection heq with hkk; exact hkk ▸ hk'⟩
            | ⟨Sum.inr _, h⟩ => False.elim (by rcases Finset.mem_image.mp h with ⟨_, _, heq⟩; exact nomatch heq)
          left_inv := fun f => by
            funext idx; rcases idx with ⟨k | e, h⟩
            · rfl
            · exact False.elim (by rcases Finset.mem_image.mp h with ⟨_, _, heq⟩; exact nomatch heq)
          right_inv := fun _ => rfl }
      have hp1 : H2 sch.dist (restrictTuple (fun idx ω => ω idx) pIdx) = H2 sch.dist (sch.WSet S) :=
        H2_eq_of_bij sch.dist _ _ eP (fun _ => rfl)
      have hpq : H2 sch.dist (fun ω => (restrictTuple (fun idx ω => ω idx) pIdx ω,
          restrictTuple (fun idx ω => ω idx) qIdx ω)) =
          H2 sch.dist (fun ω => (sch.WSet S ω, restrictTuple (fun idx ω => ω idx) qIdx ω)) :=
        H2_eq_of_bij sch.dist _ _ (eP.prodCongr (Equiv.refl _)) (fun _ => rfl)
      have hq_to_all := H2Cond_comp_right_le sch.dist (sch.WSet S) (restrictTuple (fun idx ω => ω idx) qIdx)
        (fun f => ((fun (c : ↥C) => f ⟨Sum.inl c.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c.1, c.2, rfl⟩)⟩,
          fun (ed : {ed : ↥H.edges // ed.1 ∈ H.colludingEdges C}) =>
            f ⟨Sum.inr ed.1, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ed.1, Finset.mem_univ _, rfl⟩)⟩),
          fun (ed : ↥H.edges) => f ⟨Sum.inr ed, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ed, Finset.mem_univ _, rfl⟩)⟩))
      change H2Cond sch.dist (sch.WSet S) (restrictTuple (fun idx ω => ω idx) qIdx) ≤
        H2Cond sch.dist (sch.WSet S) (fun ω => (sch.D C ω, ZAll ω)) at hq_to_all
      have hWS_le := H2Cond_le sch.dist (sch.WSet S) (fun ω => (sch.D C ω, ZAll ω))
      have hWS_eq : H2 sch.dist (sch.WSet S) = (S.card : ℝ) * (sch.L : ℝ) * log2 sch.q := by
        have h1 := sch.HqCond_WSet_D_of_disjoint ∅ S (Finset.disjoint_empty_right _)
        unfold HqCond at h1
        have h2 : H2Cond sch.dist (sch.WSet S) (sch.D ∅) = (S.card : ℝ) * (sch.L : ℝ) * log2 sch.q := by
          have := (div_eq_iff (ne_of_gt hqpos)).mp h1; linarith
        have heD : H2Cond sch.dist (sch.WSet S) (sch.D ∅) = H2 sch.dist (sch.WSet S) := by
          rw [H2Cond_eq_of_bij sch.dist (sch.WSet S) (sch.D ∅) (fun _ => ()) (fun _ => ())
            (fun _ => (fun u => False.elim (Finset.notMem_empty u.1 u.2),
              fun e' => False.elim ((Finset.mem_filter.mp e'.2).2 (Finset.disjoint_empty_right _)))) rfl
            (by funext ω; refine Prod.ext (funext fun u => False.elim (Finset.notMem_empty u.1 u.2))
                  (funext fun e' => False.elim ((Finset.mem_filter.mp e'.2).2 (Finset.disjoint_empty_right _))))]
          exact H2Cond_unit_right sch.dist (sch.WSet S)
        linarith
      unfold H2Cond at hq_to_all hWS_le ⊢; linarith
    have hXS_Z := H2Cond_le_of_zero_pair sch.dist (sch.WSet S) (sch.XSet S) (fun ω => (sch.D C ω, ZAll ω)) hdetSC
    have hXS_le := H2Cond_comp_right_le sch.dist (sch.XSet S) (fun ω => (sch.D C ω, ZAll ω)) Prod.fst
    dsimp only [Function.comp_def] at hXS_le
    linarith
  -- Step 2: `H2Cond (XSet S) (WSet S, D C, ZE2) = ∑ i ∈ S, H2Cond (X i) (W i, D C, ZE2)` (by subadditivity)!
  -- Note we only need the `≤` direction (`H2Cond (XSet S) (WSet S, D C, ZE2) ≤ ∑ i ∈ S, H2Cond (X i) (W i, D C, ZE2)`),
  -- which holds unconditionally by chain rule + conditioning reduces entropy!
  have hXS_E2_le : H2Cond sch.dist (sch.XSet S) (fun ω => (sch.WSet S ω, sch.D C ω, ZE2 ω)) ≤
      ∑ i ∈ S, H2Cond sch.dist (sch.X i) (fun ω => (sch.W i ω, sch.D C ω, ZE2 ω)) := by
    have hgen : ∀ T' : Finset (Fin K), T' ⊆ S →
        H2Cond sch.dist (sch.XSet T') (fun ω => (sch.WSet S ω, sch.D C ω, ZE2 ω)) ≤
        ∑ i ∈ T', H2Cond sch.dist (sch.X i) (fun ω => (sch.W i ω, sch.D C ω, ZE2 ω)) := by
      intro T' hTS
      induction T' using Finset.induction_on with
      | empty =>
        have h0 : H2Cond sch.dist (sch.XSet ∅) (fun ω => (sch.WSet S ω, sch.D C ω, ZE2 ω)) = 0 := by
          have ha := H2Cond_nonneg sch.dist (sch.XSet ∅) (fun ω => (sch.WSet S ω, sch.D C ω, ZE2 ω))
          have hb := H2Cond_le sch.dist (sch.XSet ∅) (fun ω => (sch.WSet S ω, sch.D C ω, ZE2 ω))
          have hc := H2_le_log2_card sch.dist (sch.XSet ∅)
          have hcard : Fintype.card (∀ k : ↥(∅ : Finset (Fin K)), sch.XType k.1) = 1 := by simp
          rw [hcard] at hc; simp [log2] at hc; linarith
        simp [h0]
      | @insert x s hxs ih =>
        rw [Finset.sum_insert hxs]
        have hbij : H2Cond sch.dist (sch.XSet (insert x s)) (fun ω => (sch.WSet S ω, sch.D C ω, ZE2 ω)) =
            H2Cond sch.dist (fun ω => (sch.X x ω, sch.XSet s ω)) (fun ω => (sch.WSet S ω, sch.D C ω, ZE2 ω)) :=
          H2Cond_left_eq_of_bij sch.dist (sch.XSet (insert x s)) (fun ω => (sch.X x ω, sch.XSet s ω)) _
            (fun f => (f ⟨x, Finset.mem_insert_self _ _⟩, fun u => f ⟨u.1, Finset.mem_insert_of_mem u.2⟩))
            (fun q u => if h : u.1 = x then cast (congrArg sch.XType h.symm) q.1
              else q.2 ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left h⟩) rfl
            (by funext ω u; rcases u with ⟨u, hu⟩; dsimp only [Function.comp_apply, SecAggScheme.XSet]
                split_ifs with h
                · subst h; rfl
                · rfl)
        rw [hbij, H2Cond_pair_left]
        have hxS : x ∈ S := hTS (Finset.mem_insert_self _ _)
        have h1 : H2Cond sch.dist (sch.X x) (fun ω => (sch.XSet s ω, (sch.WSet S ω, sch.D C ω, ZE2 ω))) ≤
            H2Cond sch.dist (sch.X x) (fun ω => (sch.W x ω, sch.D C ω, ZE2 ω)) := by
          have h := H2Cond_comp_right_le sch.dist (sch.X x)
            (fun ω => (sch.XSet s ω, (sch.WSet S ω, sch.D C ω, ZE2 ω)))
            (fun p => (p.2.1 ⟨x, hxS⟩, p.2.2.1, p.2.2.2))
          dsimp only [Function.comp_def, SecAggScheme.WSet] at h; exact h
        have h2 := ih (Finset.Subset.trans (Finset.subset_insert _ _) hTS)
        linarith
    exact hgen S Finset.Subset.rfl
  -- Step 3: `∑_{e ∈ E2} H2(Z e) ≥ H2(ZE2) ≥ I2Cond ZE2 (XSet S) (WSet S, D C)`!
  have hZE2_le : H2 sch.dist ZE2 ≤ ∑ e ∈ E2, H2 sch.dist (sch.Z e) := H2_restrictTuple_Z_le_sum sch E2
  have hI_le : I2Cond sch.dist ZE2 (sch.XSet S) (fun ω => (sch.WSet S ω, sch.D C ω)) ≤ H2 sch.dist ZE2 := by
    rw [I2Cond_eq_sub]
    have h1 := H2Cond_le sch.dist ZE2 (fun ω => (sch.WSet S ω, sch.D C ω))
    have h2 := H2Cond_nonneg sch.dist ZE2 (fun ω => (sch.XSet S ω, (sch.WSet S ω, sch.D C ω)))
    linarith
  have hI_ge : I2Cond sch.dist ZE2 (sch.XSet S) (fun ω => (sch.WSet S ω, sch.D C ω)) =
      H2Cond sch.dist (sch.XSet S) (fun ω => (sch.WSet S ω, sch.D C ω)) -
      H2Cond sch.dist (sch.XSet S) (fun ω => (sch.WSet S ω, sch.D C ω, ZE2 ω)) := by
    rw [I2Cond_comm, I2Cond_eq_sub]
    congr 1
    exact H2Cond_eq_of_bij sch.dist (sch.XSet S) _ _
      (fun p => (p.2.1, p.2.2, p.1)) (fun q => (q.2.2, (q.1, q.2.1))) rfl rfl
  -- Divide by `log2 q`:
  have hH2_ineq : ∑ e ∈ E2, H2 sch.dist (sch.Z e) ≥
      (S.card : ℝ) * (sch.L : ℝ) * log2 sch.q -
      ∑ i ∈ S, H2Cond sch.dist (sch.X i) (fun ω => (sch.W i ω, sch.D C ω, ZE2 ω)) := by linarith
  unfold Hq HqCond
  rw [← Finset.sum_div, ← Finset.sum_div]
  have hdiv := div_le_div_of_nonneg_right hH2_ineq (le_of_lt hqpos)
  rw [sub_div, mul_div_cancel_right₀ _ (ne_of_gt hqpos)] at hdiv
  linarith

/-- **Theorem 5, Part 2 (Exact tightness on complete graphs `K_K` at `U = K - 1`):**
    For `K ≥ 3`, `0 ≤ T ≤ K - 2`, `n = K - T`, every edge `e` of `K_K` satisfies
    `Re e ≥ 2 (n - 1) - 2 (n - 2) (R1 + R2)`, and at `(R1, R2) = (1, 1 / (n - 1))`
    we have `Re e ≥ 2 / (n - 1)`. Moreover, `Re ∈ radoPolytope (K_K, K - 1, T)` iff
    `∀ e, Re e ≥ 2 / (n - 1)`. -/
theorem thm_rado_kk_tight (K T : ℕ) (hK : 3 ≤ K) (hT : T ≤ K - 2)
    {R1 R2 : ℝ} {Re : ↥(Hypergraph.completeUniform K 2 (by norm_num)).edges → ℝ}
    (sch : SecAggScheme (Hypergraph.completeUniform K 2 (by norm_num)) (K - 1) T)
    (hach : sch.AchievesRates R1 R2 Re)
    (e : ↥(Hypergraph.completeUniform K 2 (by norm_num)).edges) :
    Re e ≥ 2 * ((K - T - 1 : ℕ) : ℝ) - 2 * ((K - T - 2 : ℕ) : ℝ) * (R1 + R2) := by
  classical
  let H := Hypergraph.completeUniform K 2 (by norm_num)
  have hvalid := hach.1
  have hLpos : (0 : ℝ) < sch.L := Nat.cast_pos.mpr sch.hL
  have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
  -- `e.1` has cardinality 2, so `e.1 = {u, v}` with `u ≠ v`!
  have he2 : e.1.card = 2 := (Finset.mem_powersetCard.mp e.2).2
  rcases Finset.card_eq_two.mp he2 with ⟨u, v, huv, he_uv⟩
  -- Pick a coalition `C ⊆ univ \ {u, v}` of size `T` (possible since `K - 2 ≥ T`)!
  have hcompl_card : T ≤ ((Finset.univ : Finset (Fin K)) \ e.1).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, he2]; omega
  obtain ⟨C, hCsub, hCcard⟩ := Finset.exists_subset_card_eq hcompl_card
  have hdisj : Disjoint e.1 C := Finset.disjoint_of_subset_right hCsub disjoint_sdiff_self_right
  -- Apply `master_subset_multiinfo` with `S = e.1 = {u, v}`!
  have hmaster := master_subset_multiinfo (by omega) (by omega) sch hvalid C e.1 (le_of_eq hCcard) hdisj
  dsimp only at hmaster
  -- `E2 = {e}` because every edge of `K_K` has size 2, so `2 ≤ (e' ∩ e).card ↔ e' = e`!
  have hE2_eq : (Finset.univ.filter fun e' : ↥H.edges => Disjoint e'.1 C ∧ 2 ≤ (e'.1 ∩ e.1).card) = {e} := by
    ext e'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hge⟩
      have he'2 : e'.1.card = 2 := (Finset.mem_powersetCard.mp e'.2).2
      have hsub1 : e'.1 ∩ e.1 ⊆ e'.1 := Finset.inter_subset_left
      have hsub2 : e'.1 ∩ e.1 ⊆ e.1 := Finset.inter_subset_right
      have hcard_inter : (e'.1 ∩ e.1).card = 2 := le_antisymm (le_trans (Finset.card_le_card hsub1) (le_of_eq he'2)) hge
      have h1 : e'.1 ∩ e.1 = e'.1 := Finset.eq_of_subset_of_card_le hsub1 (by omega)
      have h2 : e'.1 ∩ e.1 = e.1 := Finset.eq_of_subset_of_card_le hsub2 (by omega)
      exact Subtype.ext (h1.symm.trans h2)
    · rintro rfl; exact ⟨hdisj, by simp [he2]⟩
  rw [hE2_eq, Finset.sum_singleton, he2] at hmaster
  -- Bound each `i ∈ e.1` via Keep-`i` submodular bound:
  -- `HqCond (X i) (W i, D C, Z e) ≤ (n - 2) * (R1 + R2 - 1) * L`!
  have hbound_i : ∀ i ∈ e.1,
      HqCond sch.q sch.dist (sch.X i)
        (fun ω => (sch.W i ω, sch.D C ω, restrictTuple (fun e' ω => sch.Z e' ω) {e} ω)) ≤
        ((K - T - 2 : ℕ) : ℝ) * (R1 + R2 - 1) * (sch.L : ℝ) := by
    intro i hi
    -- Let `E' := {e' ∈ E_{i,C} : e' ≠ e}`, `|E'| = K - T - 2`!
    let EiC : Finset ↥H.edges := Finset.univ.filter fun e' => i ∈ e'.1 ∧ Disjoint e'.1 C
    let E' : Finset ↥H.edges := EiC.erase e
    have he_in : e ∈ EiC := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hdisj⟩
    have hE'_card : E'.card = K - T - 2 := by
      -- `EiC` bijects with `(univ \ (insert i C))`, which has card `K - T - 1`!
      have hiC : i ∉ C := Finset.disjoint_left.mp hdisj hi
      have hEiC_card : EiC.card = K - T - 1 := by
        let other : Finset (Fin K) := (Finset.univ : Finset (Fin K)) \ insert i C
        have hother_card : other.card = K - T - 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
              Finset.card_insert_of_notMem hiC, hCcard]; omega
        rw [← hother_card]
        refine Finset.card_bij (fun e' he' => (e'.1.erase i).min' (by
          have h2 : e'.1.card = 2 := (Finset.mem_powersetCard.mp e'.2).2
          have := Finset.card_erase_of_mem (Finset.mem_filter.mp he').2.1
          exact Finset.card_pos.mp (by omega))) ?_ ?_ ?_
        · intro e' he'
          have hmem := Finset.mem_filter.mp he'
          have h2 : e'.1.card = 2 := (Finset.mem_powersetCard.mp e'.2).2
          have hne : (e'.1.erase i).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hmem.2.1]; omega)
          have hm := Finset.min'_mem (e'.1.erase i) hne
          rw [Finset.mem_erase] at hm
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
            simp only [Finset.mem_insert, not_or]
            exact ⟨hm.1, Finset.disjoint_left.mp hmem.2.2 hm.2⟩⟩
        · intro e1 he1 e2 he2 hmin
          have hm1 := Finset.mem_filter.mp he1; have hm2 := Finset.mem_filter.mp he2
          have h21 : e1.1.card = 2 := (Finset.mem_powersetCard.mp e1.2).2
          have h22 : e2.1.card = 2 := (Finset.mem_powersetCard.mp e2.2).2
          have hc1 : (e1.1.erase i).card = 1 := by rw [Finset.card_erase_of_mem hm1.2.1]; omega
          have hc2 : (e2.1.erase i).card = 1 := by rw [Finset.card_erase_of_mem hm2.2.1]; omega
          rcases Finset.card_eq_one.mp hc1 with ⟨w1, hw1⟩
          rcases Finset.card_eq_one.mp hc2 with ⟨w2, hw2⟩
          have hw12 : w1 = w2 := by
            have := hmin; simp only [hw1, hw2, Finset.min'_singleton] at this; exact this
          have he1_eq : e1.1 = insert i {w1} := by rw [← hw1, Finset.insert_erase hm1.2.1]
          have he2_eq : e2.1 = insert i {w2} := by rw [← hw2, Finset.insert_erase hm2.2.1]
          exact Subtype.ext (by rw [he1_eq, he2_eq, hw12])
        · intro w hw
          rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hw
          have hwi : w ≠ i := hw.2.1
          let ew : ↥H.edges := ⟨{i, w}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hwi.symm⟩⟩
          refine ⟨ew, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _, ?_⟩, ?_⟩
          · rw [Finset.disjoint_left]; intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx'
            · exact hiC
            · rw [Finset.mem_singleton] at hx'; exact hx' ▸ hw.2.2
          · have : ew.1.erase i = {w} := by
              ext x; simp only [ew, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hxi, rfl | rfl⟩
                · exact absurd rfl hxi
                · rfl
              · rintro rfl; exact ⟨hwi, Or.inr rfl⟩
            simp [this]
      rw [Finset.card_erase_of_mem he_in, hEiC_card]; omega
    -- Submodular bound on `E'`: `H2Cond (X i) (W i, D C, Z e) ≤ ∑ e' ∈ E', H2Cond (X i) (W i, D C, Z_{EiC \ {e'}})`!
    -- Wait: by induction on `J ⊆ E'`, `H2Cond (X i) (W i, D C, Z_{EiC \ J}) ≤ ∑ e' ∈ J, H2Cond (X i) (W i, D C, Z_{EiC \ {e'}})`!
    have hsubmod : ∀ J : Finset ↥H.edges, J ⊆ E' →
        H2Cond sch.dist (sch.X i) (fun ω => (sch.W i ω, sch.D C ω, restrictTuple (fun e' ω => sch.Z e' ω) (EiC \ J) ω)) ≤
        ∑ e' ∈ J, H2Cond sch.dist (sch.X i) (fun ω => (sch.W i ω, sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω)) := by
      intro J hJE
      induction J using Finset.induction_on with
      | empty =>
        -- `EiC \ ∅ = EiC` determines `X i` given `(W i, D C)`!
        rw [Finset.sdiff_empty, Finset.sum_empty]
        have hdet : H2Cond sch.dist (sch.X i) (fun ω => (sch.W i ω, sch.D C ω, restrictTuple (fun e' ω => sch.Z e' ω) EiC ω)) = 0 := by
          let encI : ((Fin sch.L → sch.F) × DType sch C × (∀ e' : ↥EiC, sch.KeyType e'.1)) → sch.XType i := fun p =>
            sch.enc1 i p.1 fun e' =>
              if h : Disjoint e'.1.1 C then p.2.2 ⟨e'.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e'.2, h⟩⟩
              else p.2.1.2 ⟨e'.1, Finset.mem_filter.mpr ⟨e'.1.2, h⟩⟩
          have henc : encI ∘ (fun ω => (sch.W i ω, sch.D C ω, restrictTuple (fun e' ω => sch.Z e' ω) EiC ω)) = sch.X i := by
            funext ω; dsimp only [Function.comp_apply, encI, SecAggScheme.X]
            congr 1; funext e'; dsimp only [SecAggScheme.ZUser, SecAggScheme.D, restrictTuple]
            change (if h : Disjoint e'.1.1 C then sch.Z e'.1 ω else sch.Z e'.1 ω) = sch.Z e'.1 ω
            split_ifs <;> rfl
          have hge := H2Cond_nonneg sch.dist (sch.X i) (fun ω => (sch.W i ω, sch.D C ω, restrictTuple (fun e' ω => sch.Z e' ω) EiC ω))
          have hle := H2Cond_comp_right_le sch.dist (sch.X i)
            (fun ω => (sch.W i ω, sch.D C ω, restrictTuple (fun e' ω => sch.Z e' ω) EiC ω)) encI
          rw [henc] at hle
          have hself : H2Cond sch.dist (sch.X i) (sch.X i) = 0 := by
            unfold H2Cond
            have h1 : H2 sch.dist (fun ω => (sch.X i ω, sch.X i ω)) = H2 sch.dist (sch.X i) :=
              le_antisymm (H2_comp_le sch.dist (sch.X i) (fun x => (x, x)))
                (H2_comp_le sch.dist (fun ω => (sch.X i ω, sch.X i ω)) Prod.fst)
            linarith
          linarith
        linarith
      | @insert e' s he's ih =>
        rw [Finset.sum_insert he's]
        have he'EiC : e' ∈ EiC := Finset.mem_of_mem_erase (hJE (Finset.mem_insert_self _ _))
        have hsE' : s ⊆ E' := Finset.Subset.trans (Finset.subset_insert _ _) hJE
        -- Submodularity step: `H2Cond (X i) (W i, D C, Z_{EiC \ insert e' s}) - H2Cond (X i) (W i, D C, Z_{EiC \ s})`
        -- `= I2Cond (X i) (Z e') (W i, D C, Z_{EiC \ insert e' s}) ≤ I2Cond (X i) (Z e') (W i, D C, Z_{EiC.erase e'})`?
        -- Actually, `Z e' ⊥ Z_s | (W i, D C, Z_{EiC \ insert e' s})`, so:
        -- `H2Cond (X i) (W i, D C, Z_{EiC \ insert e' s}) - H2Cond (X i) (W i, D C, Z_{EiC \ s})`
        -- `≤ H2Cond (X i) (W i, D C, Z_{EiC.erase e'}) - H2Cond (X i) (W i, D C, Z_{EiC}) = H2Cond (X i) (W i, D C, Z_{EiC.erase e'})`!
        -- Prove directly via `H2Cond_submod`: `I(Z e'; Z_s | X i, W i, D C, Z_{EiC \ insert e' s}) ≥ 0`!
        let R := EiC \ insert e' s
        have hRs : EiC \ s = insert e' R := by
          ext x; simp only [R, Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨hx1, hx2⟩
            by_cases hxe : x = e'
            · exact Or.inl hxe
            · exact Or.inr ⟨hx1, fun h => h.elim hxe hx2⟩
          · rintro (rfl | ⟨hx1, hx2⟩)
            · exact ⟨he'EiC, he's⟩
            · exact ⟨hx1, fun h => hx2 (Or.inr h)⟩
        have hER : EiC.erase e' = R ∪ s := by
          ext x; simp only [R, Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨hne, hx⟩
            by_cases hxs : x ∈ s
            · exact Or.inr hxs
            · exact Or.inl ⟨hx, fun h => h.elim hne hxs⟩
          · rintro (⟨hx, hnot⟩ | hxs)
            · exact ⟨fun h => hnot (Or.inl h), hx⟩
            · exact ⟨fun h => he's (h ▸ hxs), Finset.mem_of_mem_erase (hsE' hxs)⟩
        have hI_nonneg := I2Cond_nonneg sch.dist (sch.Z e') (restrictTuple (fun e'' ω => sch.Z e'' ω) s)
          (fun ω => (sch.X i ω, sch.W i ω, sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) R ω))
        have hI_zero : I2Cond sch.dist (sch.Z e') (restrictTuple (fun e'' ω => sch.Z e'' ω) s)
            (fun ω => (sch.W i ω, sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) R ω)) = 0 := by
          let pIdx : Finset (PrimIdx H) := {Sum.inr e'}
          let qIdx : Finset (PrimIdx H) := s.image Sum.inr
          let rIdx : Finset (PrimIdx H) := {Sum.inl i} ∪ C.image Sum.inl ∪
            ((H.edges.filter fun ed => ¬Disjoint ed C).attach.image fun ed => Sum.inr ⟨ed.1, (Finset.mem_filter.mp ed.2).1⟩) ∪
            R.image Sum.inr
          have hsep : pIdx ∩ qIdx ⊆ rIdx := by
            intro x hx; rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
            rw [Finset.mem_singleton] at h1; subst h1
            rcases Finset.mem_image.mp h2 with ⟨e'', he''s, heq⟩; injection heq with hee
            exact False.elim (he's (hee ▸ he''s))
          have hi0 := I2Cond_piDist_eq_zero sch.primDist pIdx qIdx rIdx hsep
            (fun p => p ⟨Sum.inr e', Finset.mem_singleton_self _⟩)
            (fun q (u : ↥s) => q ⟨Sum.inr u.1, Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩⟩)
          change I2Cond sch.dist (sch.Z e') (restrictTuple (fun e'' ω => sch.Z e'' ω) s)
            (restrictTuple (fun idx ω => ω idx) rIdx) = 0 at hi0
          -- `rIdx` bijects with `(W i, D C, Z_R)`!
          let toR : ((idx : ↥rIdx) → sch.PrimCoord idx.1) →
              ((Fin sch.L → sch.F) × DType sch C × (∀ ed : ↥R, sch.KeyType ed.1)) :=
            fun f => (f ⟨Sum.inl i, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))⟩,
              (fun c => f ⟨Sum.inl c.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c.1, c.2, rfl⟩)))⟩,
               fun ed => f ⟨Sum.inr ed.1,
                 Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨ed.1.1, ed.2⟩, Finset.mem_attach _ _, rfl⟩))⟩),
              fun ed => f ⟨Sum.inr ed.1, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ed.1, ed.2, rfl⟩)⟩)
          let fromR : ((Fin sch.L → sch.F) × DType sch C × (∀ ed : ↥R, sch.KeyType ed.1)) →
              ((idx : ↥rIdx) → sch.PrimCoord idx.1) :=
            fun q idx => match idx with
              | ⟨Sum.inl u, hu⟩ => if h : u = i then q.1 else q.2.1.1 ⟨u, by
                  rcases Finset.mem_union.mp hu with h1 | hR
                  · rcases Finset.mem_union.mp h1 with h2 | hE
                    · rcases Finset.mem_union.mp h2 with hI | hC
                      · rw [Finset.mem_singleton] at hI; injection hI with hui; exact absurd hui h
                      · rcases Finset.mem_image.mp hC with ⟨c', hc', heq⟩; injection heq with huc; exact huc ▸ hc'
                    · rcases Finset.mem_image.mp hE with ⟨_, _, heq⟩; exact nomatch heq
                  · rcases Finset.mem_image.mp hR with ⟨_, _, heq⟩; exact nomatch heq⟩
              | ⟨Sum.inr ed, hed⟩ => if h : ed ∈ R then q.2.2 ⟨ed, h⟩ else q.2.1.2 ⟨ed, by
                  rcases Finset.mem_union.mp hed with h1 | hR
                  · rcases Finset.mem_union.mp h1 with h2 | hE
                    · rcases Finset.mem_union.mp h2 with hI | hC
                      · rw [Finset.mem_singleton] at hI; exact nomatch hI
                      · rcases Finset.mem_image.mp hC with ⟨_, _, heq⟩; exact nomatch heq
                    · rcases Finset.mem_image.mp hE with ⟨ed', _, heq⟩; injection heq with hee
                      have : ed.1 = ed'.1 := congrArg Subtype.val hee.symm; exact this ▸ ed'.2
                  · rcases Finset.mem_image.mp hR with ⟨ed', hed', heq⟩; injection heq with hee; exact absurd (hee ▸ hed') h⟩
          have hR1 : toR ∘ restrictTuple (fun idx ω => ω idx) rIdx =
              fun ω => (sch.W i ω, sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) R ω) := rfl
          have hR2 : fromR ∘ (fun ω => (sch.W i ω, sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) R ω)) =
              restrictTuple (fun idx ω => ω idx) rIdx := by
            funext ω idx; rcases idx with ⟨u | ed, h⟩
            · dsimp only [Function.comp_apply, fromR, restrictTuple]
              change (if h : u = i then sch.W i ω else sch.W u ω) = sch.W u ω
              split_ifs with h'
              · subst h'; rfl
              · rfl
            · dsimp only [Function.comp_apply, fromR, restrictTuple]
              change (if h : ed ∈ R then sch.Z ed ω else sch.Z ed ω) = sch.Z ed ω
              split_ifs <;> rfl
          rw [I2Cond_eq_sub] at hi0 ⊢
          have he1 := H2Cond_eq_of_bij sch.dist (sch.Z e') (restrictTuple (fun idx ω => ω idx) rIdx) _ toR fromR hR1 hR2
          have he2 := H2Cond_eq_of_bij sch.dist (sch.Z e')
            (fun ω => (restrictTuple (fun e'' ω => sch.Z e'' ω) s ω, restrictTuple (fun idx ω => ω idx) rIdx ω))
            (fun ω => (restrictTuple (fun e'' ω => sch.Z e'' ω) s ω, (sch.W i ω, sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) R ω)))
            (fun p => (p.1, toR p.2)) (fun p => (p.1, fromR p.2))
            (by funext ω; exact Prod.ext rfl (congrFun hR1 ω))
            (by funext ω; exact Prod.ext rfl (congrFun hR2 ω))
          linarith
        -- Now chain rule relates `H2Cond (X i) (W i, D C, Z_R) - H2Cond (X i) (W i, D C, Z_{EiC \ s})`
        -- to `H2Cond (X i) (W i, D C, Z_{EiC.erase e'}) - H2Cond (X i) (W i, D C, Z_{EiC})`!
        -- Specifically:
        -- `I(X i; Z e' | W i, D C, Z_R) - I(X i; Z e' | W i, D C, Z_R, Z_s) = I(Z e'; Z_s | W i, D C, Z_R) - I(Z e'; Z_s | X i, W i, D C, Z_R) ≤ 0`!
        let base (ω : sch.Omega) := (sch.W i ω, sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) R ω)
        let Zs (ω : sch.Omega) := restrictTuple (fun e'' ω => sch.Z e'' ω) s ω
        -- Identity: `H2Cond (X i) base - H2Cond (X i) (Z e', base) ≤ H2Cond (X i) (Zs, base) - H2Cond (X i) (Z e', Zs, base)`!
        have hsub_step : H2Cond sch.dist (sch.X i) base - H2Cond sch.dist (sch.X i) (fun ω => (sch.Z e' ω, base ω)) ≤
            H2Cond sch.dist (sch.X i) (fun ω => (Zs ω, base ω)) -
            H2Cond sch.dist (sch.X i) (fun ω => (sch.Z e' ω, (Zs ω, base ω))) := by
          -- Express `I(Z e'; Zs | X i, base) - I(Z e'; Zs | base) ≥ 0` via `H2Cond`:
          rw [I2Cond_eq_sub] at hI_nonneg hI_zero
          have h1 := H2Cond_pair_left sch.dist (sch.Z e') (sch.X i) base
          have h2 := H2Cond_pair_left sch.dist (sch.X i) (sch.Z e') base
          have h3 := H2Cond_pair_left sch.dist (sch.Z e') (sch.X i) (fun ω => (Zs ω, base ω))
          have h4 := H2Cond_pair_left sch.dist (sch.X i) (sch.Z e') (fun ω => (Zs ω, base ω))
          have hsw1 := H2Cond_left_eq_of_bij sch.dist (fun ω => (sch.Z e' ω, sch.X i ω)) (fun ω => (sch.X i ω, sch.Z e' ω))
            base Prod.swap Prod.swap rfl rfl
          have hsw2 := H2Cond_left_eq_of_bij sch.dist (fun ω => (sch.Z e' ω, sch.X i ω)) (fun ω => (sch.X i ω, sch.Z e' ω))
            (fun ω => (Zs ω, base ω)) Prod.swap Prod.swap rfl rfl
          have hre1 : H2Cond sch.dist (sch.Z e') (fun ω => (sch.X i ω, base ω)) =
              H2Cond sch.dist (sch.Z e') (fun ω => (sch.X i ω, sch.W i ω, sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) R ω)) := rfl
          have hre2 : H2Cond sch.dist (sch.Z e') (fun ω => (sch.X i ω, (Zs ω, base ω))) =
              H2Cond sch.dist (sch.Z e') (fun ω => (Zs ω, (sch.X i ω, sch.W i ω, sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) R ω))) :=
            H2Cond_eq_of_bij sch.dist (sch.Z e') _ _ (fun p => (p.2.1, (p.1, p.2.2))) (fun q => (q.2.1, (q.1, q.2.2))) rfl rfl
          linarith
        -- Match `(Z e', base) ↔ (W i, D C, Z_{EiC \ s})` and `(Zs, base) ↔ (W i, D C, Z_{EiC.erase e'})`!
        have hm1 : H2Cond sch.dist (sch.X i) (fun ω => (sch.Z e' ω, base ω)) =
            H2Cond sch.dist (sch.X i) (fun ω => (sch.W i ω, sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC \ s) ω)) :=
          H2Cond_eq_of_bij sch.dist (sch.X i) _ _
            (fun p => (p.2.1, p.2.2.1, fun ed => if h : ed.1 = e' then cast (congrArg sch.KeyType h.symm) p.1
              else p.2.2.2 ⟨ed.1, (Finset.mem_insert.mp (hRs ▸ ed.2)).resolve_left h⟩))
            (fun q => (q.2.2 ⟨e', hRs ▸ Finset.mem_insert_self _ _⟩,
              (q.1, q.2.1, fun ed => q.2.2 ⟨ed.1, hRs ▸ Finset.mem_insert_of_mem ed.2⟩)))
            (by funext ω; refine Prod.ext rfl (Prod.ext rfl (funext fun ed => ?_))
                rcases ed with ⟨ed, hed⟩; dsimp only [Function.comp_apply, base, restrictTuple]
                split_ifs with h
                · subst h; rfl
                · rfl) rfl
        have hm2 : H2Cond sch.dist (sch.X i) (fun ω => (Zs ω, base ω)) =
            H2Cond sch.dist (sch.X i) (fun ω => (sch.W i ω, sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω)) :=
          H2Cond_eq_of_bij sch.dist (sch.X i) _ _
            (fun p => (p.2.1, p.2.2.1, fun ed => if h : ed.1 ∈ s then p.1 ⟨ed.1, h⟩
              else p.2.2.2 ⟨ed.1, (Finset.mem_union.mp (hER ▸ ed.2)).resolve_right h⟩))
            (fun q => (fun ed => q.2.2 ⟨ed.1, hER ▸ Finset.mem_union_right _ ed.2⟩,
              (q.1, q.2.1, fun ed => q.2.2 ⟨ed.1, hER ▸ Finset.mem_union_left _ ed.2⟩)))
            (by funext ω; refine Prod.ext rfl (Prod.ext rfl (funext fun ed => ?_))
                rcases ed with ⟨ed, hed⟩; dsimp only [Function.comp_apply, Zs, base, restrictTuple]
                change (if h : ed ∈ s then sch.Z ed ω else sch.Z ed ω) = sch.Z ed ω; split_ifs <;> rfl) rfl
        have hnn := H2Cond_nonneg sch.dist (sch.X i) (fun ω => (sch.Z e' ω, (Zs ω, base ω)))
        have hih := ih hsE'
        linarith
    -- Now bound each term `e' ∈ E'` via `keep_i_bound`!
    have hterm_le : ∀ e' ∈ E',
        H2Cond sch.dist (sch.X i) (fun ω => (sch.W i ω, sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω)) ≤
        (R1 + R2 - 1) * (sch.L : ℝ) * log2 sch.q := by
      intro e' he'
      have he'EiC : e' ∈ EiC := Finset.mem_of_mem_erase he'
      have hi_e' : i ∈ e'.1 := (Finset.mem_filter.mp he'EiC).2.1
      have hd_e' : Disjoint e'.1 C := (Finset.mem_filter.mp he'EiC).2.2
      have he'2 : e'.1.card = 2 := (Finset.mem_powersetCard.mp e'.2).2
      have hne_er : (e'.1.erase i).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi_e']; omega)
      rcases Finset.card_eq_one.mp (show (e'.1.erase i).card = 1 by rw [Finset.card_erase_of_mem hi_e']; omega) with ⟨w, hw⟩
      have hwi : w ≠ i := by have := Finset.mem_erase.mp (hw ▸ Finset.mem_singleton_self w); exact this.1
      have hwC : w ∉ C := Finset.disjoint_left.mp hd_e' (Finset.mem_erase.mp (hw ▸ Finset.mem_singleton_self w)).2
      let A : Finset (Fin K) := Finset.univ.erase w
      have hAcard : A.card = K - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hsubA : insert i C ⊆ A := by
        intro x hx; rw [Finset.mem_erase]; refine ⟨?_, Finset.mem_univ _⟩
        rcases Finset.mem_insert.mp hx with rfl | hxC
        · exact hwi.symm
        · exact fun h => hwC (h ▸ hxC)
      have hkeep := sch.keep_i_bound hvalid.1 C i (Finset.disjoint_left.mp hd_e' hi_e') A hAcard hsubA
      -- Every `e'' ∈ Eic \ P` (i.e. `i ∈ e''`, `Disjoint e'' C`, `e'' ∩ A ≠ {i}`) is in `EiC.erase e'`!
      have hkeep_sub : ∀ e'' : ↥H.edges, Disjoint e''.1 C → i ∈ e''.1 → e''.1 ∩ A ≠ {i} → e'' ∈ EiC.erase e' := by
        intro e'' hd'' hi'' hne
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'', hd''⟩⟩
        intro heq
        apply hne
        rw [heq]; ext x; simp only [Finset.mem_inter, Finset.mem_singleton, A, Finset.mem_erase, Finset.mem_univ, and_true]
        constructor
        · rintro ⟨hxe', hxw⟩
          by_contra hxi
          have : x ∈ e'.1.erase i := Finset.mem_erase.mpr ⟨hxi, hxe'⟩
          rw [hw, Finset.mem_singleton] at this; exact hxw this
        · rintro rfl; exact ⟨hi_e', hwi.symm⟩
      -- From `hkeep`, `HqCond (W i) (X i, D C, Z_{EiC.erase e'}) ≤ R2 * L`!
      have hW_le : H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω)) ≤
          R2 * (sch.L : ℝ) * log2 sch.q := by
        have hY := hach.2.2.1 A (le_of_eq hAcard.symm) i (hsubA (Finset.mem_insert_self _ _))
        unfold Hq at hY; unfold HqCond at hkeep
        let Eic : Finset ↥H.edges := Finset.univ.filter fun e => Disjoint e.1 C ∧ i ∈ e.1
        let P : Finset ↥H.edges := Eic.filter fun e => e.1 ∩ A = {i}
        have h1 : H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.D C ω, restrictTuple (fun e ω => sch.Z e ω) (Eic \ P) ω)) ≤
            R2 * (sch.L : ℝ) * log2 sch.q := by
          have hY1 := (div_le_iff₀ hLpos).mp hY
          have hY2 := (div_le_iff₀ hqpos).mp hY1
          have hk1 := (div_le_div_iff_of_pos_right hqpos).mp hkeep
          linarith
        have hproj := H2Cond_comp_right_le sch.dist (sch.W i)
          (fun ω => (sch.X i ω, sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω))
          (fun p => (p.1, p.2.1, fun (ed : ↥(Eic \ P)) => p.2.2 ⟨ed.1, hkeep_sub ed.1
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp ed.2).1).2.1
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp ed.2).1).2.2
            (fun h => (Finset.mem_sdiff.mp ed.2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ed.2).1, h⟩))⟩))
        change H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω)) ≤
          H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.D C ω, restrictTuple (fun e ω => sch.Z e ω) (Eic \ P) ω)) at hproj
        linarith
      -- Chain rule: `H2Cond (X i) (W i, D C, Z_{EiC.erase e'}) = H2Cond (X i) (D C, Z_{EiC.erase e'}) + H2Cond (W i) (X i, D C, Z_{EiC.erase e'}) - H2Cond (W i) (D C, Z_{EiC.erase e'})`!
      have hc1 := H2Cond_pair_left sch.dist (sch.X i) (sch.W i) (fun ω => (sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω))
      have hc2 := H2Cond_pair_left sch.dist (sch.W i) (sch.X i) (fun ω => (sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω))
      have hsw := H2Cond_left_eq_of_bij sch.dist (fun ω => (sch.X i ω, sch.W i ω)) (fun ω => (sch.W i ω, sch.X i ω))
        (fun ω => (sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω)) Prod.swap Prod.swap rfl rfl
      have hXi_le : H2Cond sch.dist (sch.X i) (fun ω => (sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω)) ≤
          R1 * (sch.L : ℝ) * log2 sch.q := by
        have hX := hach.2.1 i; unfold Hq at hX
        have h1 := (div_le_iff₀ hLpos).mp hX
        have h2 := (div_le_iff₀ hqpos).mp h1
        have h3 := H2Cond_le sch.dist (sch.X i) (fun ω => (sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω))
        linarith
      have hWi_eq : H2Cond sch.dist (sch.W i) (fun ω => (sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω)) =
          (sch.L : ℝ) * log2 sch.q := by
        have hiC : i ∉ C := Finset.disjoint_left.mp hd_e' hi_e'
        let pIdx : Finset (PrimIdx H) := {Sum.inl i}
        let qIdx : Finset (PrimIdx H) := C.image Sum.inl ∪ Finset.univ.image Sum.inr
        have hdisj' : Disjoint pIdx qIdx := by
          rw [Finset.disjoint_singleton_left]; intro h
          rcases Finset.mem_union.mp h with h1 | h2
          · rcases Finset.mem_image.mp h1 with ⟨c, hc, heq⟩; injection heq with hic; exact hiC (hic ▸ hc)
          · rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; exact nomatch heq
        have hind := congrArg shannonEntropy (piDist_restrict_indep sch.primDist hdisj')
        rw [InfoTheory.Bridge.shannonEntropy_prod, ← piDist_map_restrict sch.primDist pIdx,
            ← piDist_map_restrict sch.primDist qIdx] at hind
        have hWi_H2 : H2 sch.dist (sch.W i) = (sch.L : ℝ) * log2 sch.q := by
          have h1 := sch.HqCond_WSet_D_of_disjoint ∅ {i} (Finset.disjoint_empty_right _)
          unfold HqCond at h1
          have h2 : H2Cond sch.dist (sch.WSet {i}) (sch.D ∅) = (sch.L : ℝ) * log2 sch.q := by
            have := (div_eq_iff (ne_of_gt hqpos)).mp h1; simp at this; linarith
          have heW := H2Cond_left_eq_of_bij sch.dist (sch.WSet {i}) (sch.W i) (sch.D ∅)
            (fun f => f ⟨i, Finset.mem_singleton_self _⟩) (fun w _ => w) rfl
            (by funext ω u; rcases u with ⟨u, hu⟩; have := Finset.mem_singleton.mp hu; subst this; rfl)
          have heD : H2Cond sch.dist (sch.W i) (sch.D ∅) = H2 sch.dist (sch.W i) := by
            rw [H2Cond_eq_of_bij sch.dist (sch.W i) (sch.D ∅) (fun _ => ()) (fun _ => ())
              (fun _ => (fun u => False.elim (Finset.notMem_empty u.1 u.2),
                fun ed => False.elim ((Finset.mem_filter.mp ed.2).2 (Finset.disjoint_empty_right _)))) rfl
              (by funext ω; refine Prod.ext (funext fun u => False.elim (Finset.notMem_empty u.1 u.2))
                    (funext fun ed => False.elim ((Finset.mem_filter.mp ed.2).2 (Finset.disjoint_empty_right _))))]
            unfold H2Cond
            have h0 : H2 sch.dist (fun _ => ()) = 0 := by
              have ha := H2_nonneg sch.dist (fun _ => ()); have hb := H2_le_log2_card sch.dist (fun _ => ())
              simp [log2] at hb; linarith
            have hp : H2 sch.dist (fun ω => (sch.W i ω, ())) = H2 sch.dist (sch.W i) :=
              le_antisymm (H2_comp_le sch.dist (sch.W i) (fun x => (x, ())))
                (H2_comp_le sch.dist (fun ω => (sch.W i ω, ())) Prod.fst)
            linarith
          linarith
        have hle1 := H2Cond_le sch.dist (sch.W i) (fun ω => (sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω))
        have hge1 : H2 sch.dist (sch.W i) ≤ H2Cond sch.dist (sch.W i) (fun ω => (sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω)) := by
          have hp := H2Cond_comp_right_le sch.dist (sch.W i) (restrictTuple (fun idx ω => ω idx) qIdx)
            (fun f => ((fun (c : ↥C) => f ⟨Sum.inl c.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c.1, c.2, rfl⟩)⟩,
              fun (ed : {ed : ↥H.edges // ed.1 ∈ H.colludingEdges C}) =>
                f ⟨Sum.inr ed.1, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ed.1, Finset.mem_univ _, rfl⟩)⟩),
              fun (ed : ↥(EiC.erase e')) => f ⟨Sum.inr ed.1, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ed.1, Finset.mem_univ _, rfl⟩)⟩))
          change H2Cond sch.dist (sch.W i) (restrictTuple (fun idx ω => ω idx) qIdx) ≤
            H2Cond sch.dist (sch.W i) (fun ω => (sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω)) at hp
          let ePi : ((idx : ↥pIdx) → sch.PrimCoord idx.1) ≃ (Fin sch.L → sch.F) :=
            { toFun := fun f => f ⟨Sum.inl i, Finset.mem_singleton_self _⟩
              invFun := fun w idx => match idx with
                | ⟨Sum.inl _, _⟩ => w
                | ⟨Sum.inr _, h⟩ => False.elim (by rw [Finset.mem_singleton] at h; exact nomatch h)
              left_inv := fun f => by
                funext idx; rcases idx with ⟨u | _, h⟩
                · have : u = i := by rw [Finset.mem_singleton] at h; injection h
                  subst this; rfl
                · exact False.elim (by rw [Finset.mem_singleton] at h; exact nomatch h)
              right_inv := fun _ => rfl }
          have heP : H2 sch.dist (restrictTuple (fun idx ω => ω idx) pIdx) = H2 sch.dist (sch.W i) :=
            H2_eq_of_bij sch.dist _ _ ePi (fun _ => rfl)
          have hePQ : H2 sch.dist (fun ω => (restrictTuple (fun idx ω => ω idx) pIdx ω,
              restrictTuple (fun idx ω => ω idx) qIdx ω)) =
              H2 sch.dist (fun ω => (sch.W i ω, restrictTuple (fun idx ω => ω idx) qIdx ω)) :=
            H2_eq_of_bij sch.dist _ _ (ePi.prodCongr (Equiv.refl _)) (fun _ => rfl)
          change H2 sch.dist (fun ω => (restrictTuple (fun idx ω => ω idx) pIdx ω,
              restrictTuple (fun idx ω => ω idx) qIdx ω)) =
            H2 sch.dist (restrictTuple (fun idx ω => ω idx) pIdx) +
            H2 sch.dist (restrictTuple (fun idx ω => ω idx) qIdx) at hind
          unfold H2Cond at hp hle1 ⊢; linarith
        linarith
      have hre : H2Cond sch.dist (sch.X i) (fun ω => (sch.W i ω, (sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω))) =
          H2Cond sch.dist (sch.X i) (fun ω => (sch.W i ω, sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω)) := rfl
      have hreW : H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, (sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω))) =
          H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω)) := rfl
      linarith
    -- Combine `hsubmod E'` and `hterm_le`!
    have hEiC_diff : EiC \ E' = {e} := by
      ext x; simp only [E', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro ⟨hx, hnot⟩; by_contra hne; exact hnot ⟨hne, hx⟩
      · rintro rfl; exact ⟨he_in, fun h => h.1 rfl⟩
    have hS := hsubmod E' Finset.Subset.rfl
    rw [hEiC_diff] at hS
    have hsum_le : ∑ e' ∈ E', H2Cond sch.dist (sch.X i) (fun ω => (sch.W i ω, sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω)) ≤
        ((K - T - 2 : ℕ) : ℝ) * (R1 + R2 - 1) * (sch.L : ℝ) * log2 sch.q := by
      calc ∑ e' ∈ E', H2Cond sch.dist (sch.X i) (fun ω => (sch.W i ω, sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω))
          ≤ ∑ _e' ∈ E', (R1 + R2 - 1) * (sch.L : ℝ) * log2 sch.q := Finset.sum_le_sum hterm_le
        _ = (E'.card : ℝ) * ((R1 + R2 - 1) * (sch.L : ℝ) * log2 sch.q) := by simp
        _ = ((K - T - 2 : ℕ) : ℝ) * (R1 + R2 - 1) * (sch.L : ℝ) * log2 sch.q := by rw [hE'_card]; ring
    unfold HqCond
    exact (div_le_iff₀ hqpos).mpr (le_trans hS hsum_le)
  -- Plug `hbound_i` into `hmaster`!
  have hsum_e : ∑ i ∈ e.1, HqCond sch.q sch.dist (sch.X i)
      (fun ω => (sch.W i ω, sch.D C ω, restrictTuple (fun e' ω => sch.Z e' ω) {e} ω)) ≤
      2 * ((K - T - 2 : ℕ) : ℝ) * (R1 + R2 - 1) * (sch.L : ℝ) := by
    calc ∑ i ∈ e.1, HqCond sch.q sch.dist (sch.X i)
          (fun ω => (sch.W i ω, sch.D C ω, restrictTuple (fun e' ω => sch.Z e' ω) {e} ω))
        ≤ ∑ _i ∈ e.1, ((K - T - 2 : ℕ) : ℝ) * (R1 + R2 - 1) * (sch.L : ℝ) := Finset.sum_le_sum hbound_i
      _ = (e.1.card : ℝ) * (((K - T - 2 : ℕ) : ℝ) * (R1 + R2 - 1) * (sch.L : ℝ)) := by simp
      _ = 2 * ((K - T - 2 : ℕ) : ℝ) * (R1 + R2 - 1) * (sch.L : ℝ) := by rw [he2]; push_cast; ring
  have hRe := (div_le_iff₀ hLpos).mp (hach.2.2.2 e)
  push_cast at hmaster
  have hK1 : ((K - T - 1 : ℕ) : ℝ) = ((K - T - 2 : ℕ) : ℝ) + 1 := by
    have : K - T - 1 = (K - T - 2) + 1 := by omega
    exact_mod_cast this
  nlinarith

/-- **Theorem 5, Part 3 (Universal `(K - U + 1)`-uniform subset converse, Eq. (11)):**
    For any `(K - U + 1)`-uniform hypergraph `H` (`0 ≤ T < U < K`), every achievable `(R1, R2, Re)`
    satisfies for all `|C| = T` and `F ⊆ E_C`:
    `∑_{e ∈ E_C \ F} Re e ≥ (K - T) - ∑_{i ∈ H_C} min(1, |F_i| * (R1 - 1 + R2))`. -/
theorem thm_rado_uniform_subset_converse {K U T : ℕ} {H : Hypergraph K}
    (hTU : T < U) (hUK : U < K)
    (hunif : ∀ e ∈ H.edges, e.card = K - U + 1)
    {R1 R2 : ℝ} {Re : ↥H.edges → ℝ}
    (sch : SecAggScheme H U T) (hach : sch.AchievesRates R1 R2 Re)
    (C : Finset (Fin K)) (hCT : C.card = T)
    (Fset : Finset ↥H.edges) (hFsub : Fset ⊆ Finset.univ.filter fun e => Disjoint e.1 C) :
    let EC : Finset ↥H.edges := Finset.univ.filter fun e => Disjoint e.1 C
    ∑ e ∈ EC \ Fset, Re e ≥
      ((K - T : ℕ) : ℝ) -
      ∑ i ∈ Hypergraph.honestUsers C,
        min (1 : ℝ) (((Fset.filter fun e => i ∈ e.1).card : ℝ) * (R1 - 1 + R2)) := by
  classical
  intro EC
  have hvalid := hach.1
  have hLpos : (0 : ℝ) < sch.L := Nat.cast_pos.mpr sch.hL
  have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
  let HC := Hypergraph.honestUsers C
  have hHC_card : HC.card = K - T := by
    dsimp [HC, Hypergraph.honestUsers]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hCT]
  -- `∑_{e ∈ EC \ Fset} H2(Z e) ≥ I(Z_{EC \ Fset}; W_{HC} | X_{HC}, D_C, Z_{Fset})`?
  -- Even cleaner: `H2(W_{HC} | X_{HC}, D_C) = (K - T) * L * log2 q`, and
  -- `H2(W_{HC} | X_{HC}, D_C, Z_{EC}) = 0` (by individual determinacy!), so:
  -- `∑_{e ∈ EC \ Fset} H2(Z e) ≥ H2(Z_{EC \ Fset}) ≥ H2(W_{HC} | X_{HC}, D_C, Z_{Fset})`.
  -- Wait: `H2(W_{HC} | X_{HC}, D_C, Z_{Fset}) = (K - T) L log2 q - I(W_{HC}; Z_{Fset} | X_{HC}, D_C)`
  -- `= (K - T) L log2 q - (H2(X_{HC} | D_C, Z_{Fset}) - H2(X_{HC} | W_{HC}, D_C, Z_{Fset}))`...
  -- No, even simpler! By chain rule + subadditivity on `W_{HC}`:
  -- `H2(W_{HC} | X_{HC}, D_C) = (K - T) L log2 q` (from Round-1 privacy!), and
  -- `H2(W_{HC} | X_{HC}, D_C, Z_{EC \ Fset}) ≤ ∑_{i ∈ HC} H2(W_i | X_i, D_C, Z_{EC \ Fset})`!
  -- YES!! Look how short that is:
  -- 1) `H2(W_{HC} | X_{HC}, D_C) = H2(W_{HC} | D_C) = (K - T) L log2 q` (Round-1 privacy!).
  -- 2) `∑_{e ∈ EC \ Fset} H2(Z e) ≥ I(Z_{EC \ Fset}; W_{HC} | X_{HC}, D_C) = (K - T) L log2 q - H2(W_{HC} | X_{HC}, D_C, Z_{EC \ Fset})`.
  -- 3) `H2(W_{HC} | X_{HC}, D_C, Z_{EC \ Fset}) ≤ ∑_{i ∈ HC} H2(W_i | X_i, D_C, Z_{EC \ Fset})`.
  -- 4) For each `i ∈ HC`:
  --    - Trivially `H2(W_i | X_i, D_C, Z_{EC \ Fset}) ≤ H2(W_i) = L log2 q`!
  --    - Also, since `Z_{F_i}` determines `W_i` given `(X_i, D_C, Z_{EC \ Fset})` (individual determinacy!),
  --      `H2(W_i | X_i, D_C, Z_{EC \ Fset}) ≤ H2(X_i | W_i, D_C, Z_{EC \ Fset}) ≤ ∑_{e ∈ F_i} H2(X_i | W_i, D_C, Z_{E_{i,C} \ {e}}) ≤ |F_i| (R1 - 1 + R2) L log2 q`!
  --    - Wait: `H2(W_i | X_i, D_C, Z_{EC \ Fset}) = H2(X_i | W_i, D_C, Z_{EC \ Fset}) + L log2 q - H2(X_i | D_C, Z_{EC \ Fset})`
  --      `≤ H2(X_i | W_i, D_C, Z_{EC \ Fset})` (since `H2(X_i | D_C, Z_{EC \ Fset}) ≥ H2(X_i | D_C, Z_{EC}) = L log2 q`!)!
  --    - AND `H2(X_i | W_i, D_C, Z_{EC \ Fset}) = H2(X_i | W_i, D_C, Z_{E_{i,C} \ F_i}) ≤ ∑_{e ∈ F_i} (R1 - 1 + R2) L log2 q` by Keep-`i`!
  -- OMG!! That's 100% elementary and completely avoids any Matroid/Rado machinery!
  let ZR (ω : sch.Omega) := restrictTuple (fun e ω => sch.Z e ω) (EC \ Fset) ω
  have hpriv := (sch.lem_prelim_round1_privacy hvalid hTU hUK C (le_of_eq hCT)).1
  unfold IqCond at hpriv
  have hI0 : I2Cond sch.dist (sch.WSet HC) sch.XAll (sch.D C) = 0 :=
    (div_eq_zero_iff.mp hpriv).resolve_right (ne_of_gt hqpos)
  rw [I2Cond_eq_sub] at hI0
  have hWHC : H2Cond sch.dist (sch.WSet HC) (sch.D C) = ((K - T : ℕ) : ℝ) * (sch.L : ℝ) * log2 sch.q := by
    have h1 := sch.HqCond_WSet_D_of_disjoint C HC (by simp [HC, Hypergraph.honestUsers, disjoint_sdiff_self_left])
    unfold HqCond at h1
    have h2 := (div_eq_iff (ne_of_gt hqpos)).mp h1
    rw [hHC_card] at h2; linarith
  have hW_X : H2Cond sch.dist (sch.WSet HC) (fun ω => (sch.XAll ω, sch.D C ω)) =
      ((K - T : ℕ) : ℝ) * (sch.L : ℝ) * log2 sch.q := by linarith
  -- `∑_{e ∈ EC \ Fset} H2(Z e) ≥ H2(ZR) ≥ I(ZR; WSet HC | XAll, D C) = H2(WSet HC | XAll, D C) - H2(WSet HC | XAll, D C, ZR)`!
  have hZR_le : H2 sch.dist ZR ≤ ∑ e ∈ EC \ Fset, H2 sch.dist (sch.Z e) := H2_restrictTuple_Z_le_sum sch (EC \ Fset)
  have hI_le : H2Cond sch.dist (sch.WSet HC) (fun ω => (sch.XAll ω, sch.D C ω)) -
      H2Cond sch.dist (sch.WSet HC) (fun ω => (ZR ω, (sch.XAll ω, sch.D C ω))) ≤ H2 sch.dist ZR := by
    have h1 : I2Cond sch.dist (sch.WSet HC) ZR (fun ω => (sch.XAll ω, sch.D C ω)) =
        H2Cond sch.dist (sch.WSet HC) (fun ω => (sch.XAll ω, sch.D C ω)) -
        H2Cond sch.dist (sch.WSet HC) (fun ω => (ZR ω, (sch.XAll ω, sch.D C ω))) := I2Cond_eq_sub _ _ _ _
    rw [I2Cond_comm, I2Cond_eq_sub] at h1
    have h2 := H2Cond_le sch.dist ZR (fun ω => (sch.XAll ω, sch.D C ω))
    have h3 := H2Cond_nonneg sch.dist ZR (fun ω => (sch.WSet HC ω, (sch.XAll ω, sch.D C ω)))
    linarith
  -- Subadditivity: `H2Cond (WSet HC) (ZR, XAll, D C) ≤ ∑ i ∈ HC, H2Cond (W i) (X i, D C, ZR)`!
  have hsubadd : H2Cond sch.dist (sch.WSet HC) (fun ω => (ZR ω, (sch.XAll ω, sch.D C ω))) ≤
      ∑ i ∈ HC, H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.D C ω, ZR ω)) := by
    have hgen : ∀ S : Finset (Fin K),
        H2Cond sch.dist (sch.WSet S) (fun ω => (ZR ω, (sch.XAll ω, sch.D C ω))) ≤
        ∑ i ∈ S, H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.D C ω, ZR ω)) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        have h0 : H2Cond sch.dist (sch.WSet ∅) (fun ω => (ZR ω, (sch.XAll ω, sch.D C ω))) = 0 := by
          have ha := H2Cond_nonneg sch.dist (sch.WSet ∅) (fun ω => (ZR ω, (sch.XAll ω, sch.D C ω)))
          have hb := H2Cond_le sch.dist (sch.WSet ∅) (fun ω => (ZR ω, (sch.XAll ω, sch.D C ω)))
          have hc := H2_le_log2_card sch.dist (sch.WSet ∅)
          have hcard : Fintype.card (↥(∅ : Finset (Fin K)) → Fin sch.L → sch.F) = 1 := by simp
          rw [hcard] at hc; simp [log2] at hc; linarith
        simp [h0]
      | @insert x s hxs ih =>
        rw [Finset.sum_insert hxs]
        have hbij : H2Cond sch.dist (sch.WSet (insert x s)) (fun ω => (ZR ω, (sch.XAll ω, sch.D C ω))) =
            H2Cond sch.dist (fun ω => (sch.W x ω, sch.WSet s ω)) (fun ω => (ZR ω, (sch.XAll ω, sch.D C ω))) :=
          H2Cond_left_eq_of_bij sch.dist (sch.WSet (insert x s)) (fun ω => (sch.W x ω, sch.WSet s ω)) _
            (fun f => (f ⟨x, Finset.mem_insert_self _ _⟩, fun u => f ⟨u.1, Finset.mem_insert_of_mem u.2⟩))
            (fun q u => if h : u.1 = x then q.1 else q.2 ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left h⟩) rfl
            (by funext ω u; rcases u with ⟨u, hu⟩; dsimp only [Function.comp_apply, SecAggScheme.WSet]
                change (if h : u = x then sch.W x ω else sch.W u ω) = sch.W u ω; split_ifs with h
                · subst h; rfl
                · rfl)
        rw [hbij, H2Cond_pair_left]
        have h1 : H2Cond sch.dist (sch.W x) (fun ω => (sch.WSet s ω, (ZR ω, (sch.XAll ω, sch.D C ω)))) ≤
            H2Cond sch.dist (sch.W x) (fun ω => (sch.X x ω, sch.D C ω, ZR ω)) := by
          have h := H2Cond_comp_right_le sch.dist (sch.W x)
            (fun ω => (sch.WSet s ω, (ZR ω, (sch.XAll ω, sch.D C ω))))
            (fun p => (p.2.2.1 x, p.2.2.2, p.2.1))
          dsimp only [Function.comp_def, SecAggScheme.XAll] at h; exact h
        linarith
    exact hgen HC
  -- Bound each `i ∈ HC` by `min 1 (|F_i| * (R1 - 1 + R2)) * L * log2 q`!
  have hterm_i : ∀ i ∈ HC,
      H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.D C ω, ZR ω)) ≤
      min (1 : ℝ) (((Fset.filter fun e => i ∈ e.1).card : ℝ) * (R1 - 1 + R2)) * (sch.L : ℝ) * log2 sch.q := by
    intro i hi
    have hiC : i ∉ C := (Finset.mem_sdiff.mp hi).2
    rw [min_mul_of_nonneg _ _ (le_of_lt hLpos), min_mul_of_nonneg _ _ (le_of_lt hqpos)]
    refine le_min ?_ ?_
    · -- Trivial bound `≤ L * log2 q`:
      have h1 := H2Cond_le sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.D C ω, ZR ω))
      have hWi : H2 sch.dist (sch.W i) = (sch.L : ℝ) * log2 sch.q := by
        have h := sch.HqCond_WSet_D_of_disjoint ∅ {i} (Finset.disjoint_empty_right _)
        unfold HqCond at h
        have h2 : H2Cond sch.dist (sch.WSet {i}) (sch.D ∅) = (sch.L : ℝ) * log2 sch.q := by
          have := (div_eq_iff (ne_of_gt hqpos)).mp h; simp at this; linarith
        have heW := H2Cond_left_eq_of_bij sch.dist (sch.WSet {i}) (sch.W i) (sch.D ∅)
          (fun f => f ⟨i, Finset.mem_singleton_self _⟩) (fun w _ => w) rfl
          (by funext ω u; rcases u with ⟨u, hu⟩; have := Finset.mem_singleton.mp hu; subst this; rfl)
        have heD : H2Cond sch.dist (sch.W i) (sch.D ∅) = H2 sch.dist (sch.W i) := by
          rw [H2Cond_eq_of_bij sch.dist (sch.W i) (sch.D ∅) (fun _ => ()) (fun _ => ())
            (fun _ => (fun u => False.elim (Finset.notMem_empty u.1 u.2),
              fun ed => False.elim ((Finset.mem_filter.mp ed.2).2 (Finset.disjoint_empty_right _)))) rfl
            (by funext ω; refine Prod.ext (funext fun u => False.elim (Finset.notMem_empty u.1 u.2))
                  (funext fun ed => False.elim ((Finset.mem_filter.mp ed.2).2 (Finset.disjoint_empty_right _))))]
          unfold H2Cond
          have h0 : H2 sch.dist (fun _ => ()) = 0 := by
            have ha := H2_nonneg sch.dist (fun _ => ()); have hb := H2_le_log2_card sch.dist (fun _ => ())
            simp [log2] at hb; linarith
          have hp : H2 sch.dist (fun ω => (sch.W i ω, ())) = H2 sch.dist (sch.W i) :=
            le_antisymm (H2_comp_le sch.dist (sch.W i) (fun x => (x, ())))
              (H2_comp_le sch.dist (fun ω => (sch.W i ω, ())) Prod.fst)
          linarith
        linarith
      linarith
    · -- Keep-`i` bound `≤ |F_i| * (R1 - 1 + R2) * L * log2 q`!
      let Fi : Finset ↥H.edges := Fset.filter fun e => i ∈ e.1
      let EiC : Finset ↥H.edges := Finset.univ.filter fun e => i ∈ e.1 ∧ Disjoint e.1 C
      have hFi_sub : Fi ⊆ EiC := by
        intro e he; rcases Finset.mem_filter.mp he with ⟨heF, hie⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hie, (Finset.mem_filter.mp (hFsub heF)).2⟩
      -- Since `EiC \ Fi ⊆ EC \ Fset`, `H2Cond (W i) (X i, D C, ZR) ≤ H2Cond (W i) (X i, D C, Z_{EiC \ Fi})`!
      have hdrop : H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.D C ω, ZR ω)) ≤
          H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.D C ω, restrictTuple (fun e ω => sch.Z e ω) (EiC \ Fi) ω)) := by
        have hsub : EiC \ Fi ⊆ EC \ Fset := by
          intro e he; rcases Finset.mem_sdiff.mp he with ⟨he1, he2⟩
          rcases Finset.mem_filter.mp he1 with ⟨_, hie, hd⟩
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩,
            fun hF => he2 (Finset.mem_filter.mpr ⟨hF, hie⟩)⟩
        have h := H2Cond_comp_right_le sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.D C ω, ZR ω))
          (fun p => (p.1, p.2.1, fun (ed : ↥(EiC \ Fi)) => p.2.2 ⟨ed.1, hsub ed.2⟩))
        dsimp only [Function.comp_def, ZR, restrictTuple] at h; exact h
      -- Also `H2Cond (W i) (X i, D C, Z_{EiC \ Fi}) ≤ H2Cond (X i) (W i, D C, Z_{EiC \ Fi})`!
      have hW_le_X : H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.D C ω, restrictTuple (fun e ω => sch.Z e ω) (EiC \ Fi) ω)) ≤
          H2Cond sch.dist (sch.X i) (fun ω => (sch.W i ω, sch.D C ω, restrictTuple (fun e ω => sch.Z e ω) (EiC \ Fi) ω)) := by
        let Zbase (ω : sch.Omega) := (sch.D C ω, restrictTuple (fun e ω => sch.Z e ω) (EiC \ Fi) ω)
        have hc1 := H2Cond_pair_left sch.dist (sch.W i) (sch.X i) Zbase
        have hc2 := H2Cond_pair_left sch.dist (sch.X i) (sch.W i) Zbase
        have hsw := H2Cond_left_eq_of_bij sch.dist (fun ω => (sch.W i ω, sch.X i ω)) (fun ω => (sch.X i ω, sch.W i ω))
          Zbase Prod.swap Prod.swap rfl rfl
        have hdet := sch.lem_prelim_individual_det hvalid.1 hUK i
        unfold HqCond at hdet
        have hdet2 : H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.ZUser i ω)) = 0 :=
          (div_eq_zero_iff.mp hdet).resolve_right (ne_of_gt hqpos)
        let ZAll (ω : sch.Omega) : ∀ e : ↥H.edges, sch.KeyType e := fun e => sch.Z e ω
        have hdetAll : H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, (sch.D C ω, ZAll ω))) = 0 := by
          have hge := H2Cond_nonneg sch.dist (sch.W i) (fun ω => (sch.X i ω, (sch.D C ω, ZAll ω)))
          have hle := H2Cond_comp_right_le sch.dist (sch.W i) (fun ω => (sch.X i ω, (sch.D C ω, ZAll ω)))
            (fun p => (p.1, fun e : {e : ↥H.edges // i ∈ e.1} => p.2.2 e.1))
          change H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, (sch.D C ω, ZAll ω))) ≤
            H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.ZUser i ω)) at hle; linarith
        have hXZ := H2Cond_le_of_zero_pair sch.dist (sch.W i) (sch.X i) (fun ω => (sch.D C ω, ZAll ω)) hdetAll
        have hXZ_le := H2Cond_comp_right_le sch.dist (sch.X i) (fun ω => (sch.D C ω, ZAll ω))
          (fun p => (p.1, fun ed : ↥(EiC \ Fi) => p.2 ed.1))
        change H2Cond sch.dist (sch.X i) (fun ω => (sch.D C ω, ZAll ω)) ≤ H2Cond sch.dist (sch.X i) Zbase at hXZ_le
        have hW_all : H2Cond sch.dist (sch.W i) (fun ω => (sch.D C ω, ZAll ω)) =
            H2Cond sch.dist (sch.W i) Zbase := by
          -- Both equal `H2(W i)` since `W i ⊥ (D C, ZAll)`!
          let pIdx : Finset (PrimIdx H) := {Sum.inl i}
          let qIdx : Finset (PrimIdx H) := C.image Sum.inl ∪ Finset.univ.image Sum.inr
          have hdisj' : Disjoint pIdx qIdx := by
            rw [Finset.disjoint_singleton_left]; intro h
            rcases Finset.mem_union.mp h with h1 | h2
            · rcases Finset.mem_image.mp h1 with ⟨c, hc, heq⟩; injection heq with hic; exact hiC (hic ▸ hc)
            · rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; exact nomatch heq
          have hind := congrArg shannonEntropy (piDist_restrict_indep sch.primDist hdisj')
          rw [InfoTheory.Bridge.shannonEntropy_prod, ← piDist_map_restrict sch.primDist pIdx,
              ← piDist_map_restrict sch.primDist qIdx] at hind
          change H2 sch.dist (fun ω => (restrictTuple (fun idx ω => ω idx) pIdx ω,
              restrictTuple (fun idx ω => ω idx) qIdx ω)) =
            H2 sch.dist (restrictTuple (fun idx ω => ω idx) pIdx) +
            H2 sch.dist (restrictTuple (fun idx ω => ω idx) qIdx) at hind
          let eP : ((idx : ↥pIdx) → sch.PrimCoord idx.1) ≃ (Fin sch.L → sch.F) :=
            { toFun := fun f => f ⟨Sum.inl i, Finset.mem_singleton_self _⟩
              invFun := fun w idx => match idx with
                | ⟨Sum.inl _, _⟩ => w
                | ⟨Sum.inr _, h⟩ => False.elim (by rw [Finset.mem_singleton] at h; exact nomatch h)
              left_inv := fun f => by
                funext idx; rcases idx with ⟨u | _, h⟩
                · have : u = i := by rw [Finset.mem_singleton] at h; injection h
                  subst this; rfl
                · exact False.elim (by rw [Finset.mem_singleton] at h; exact nomatch h)
              right_inv := fun _ => rfl }
          have hp1 := H2_eq_of_bij sch.dist (restrictTuple (fun idx ω => ω idx) pIdx) (sch.W i) eP (fun _ => rfl)
          have hpq := H2_eq_of_bij sch.dist
            (fun ω => (restrictTuple (fun idx ω => ω idx) pIdx ω, restrictTuple (fun idx ω => ω idx) qIdx ω))
            (fun ω => (sch.W i ω, restrictTuple (fun idx ω => ω idx) qIdx ω))
            (eP.prodCongr (Equiv.refl _)) (fun _ => rfl)
          have hq_to_all := H2Cond_comp_right_le sch.dist (sch.W i) (restrictTuple (fun idx ω => ω idx) qIdx)
            (fun f => ((fun (c : ↥C) => f ⟨Sum.inl c.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c.1, c.2, rfl⟩)⟩,
              fun (ed : {ed : ↥H.edges // ed.1 ∈ H.colludingEdges C}) =>
                f ⟨Sum.inr ed.1, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ed.1, Finset.mem_univ _, rfl⟩)⟩),
              fun (ed : ↥H.edges) => f ⟨Sum.inr ed, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ed, Finset.mem_univ _, rfl⟩)⟩))
          change H2Cond sch.dist (sch.W i) (restrictTuple (fun idx ω => ω idx) qIdx) ≤
            H2Cond sch.dist (sch.W i) (fun ω => (sch.D C ω, ZAll ω)) at hq_to_all
          have hall_to_base := H2Cond_comp_right_le sch.dist (sch.W i) (fun ω => (sch.D C ω, ZAll ω))
            (fun p => (p.1, fun ed : ↥(EiC \ Fi) => p.2 ed.1))
          change H2Cond sch.dist (sch.W i) (fun ω => (sch.D C ω, ZAll ω)) ≤ H2Cond sch.dist (sch.W i) Zbase at hall_to_base
          have hbase_le := H2Cond_le sch.dist (sch.W i) Zbase
          unfold H2Cond at hq_to_all hall_to_base hbase_le ⊢; linarith
        linarith
      -- Finally, by submodularity + Keep-`i` (identical to Part 2!), since every `e' ∈ Fi` has `|e'| = K - U + 1`,
      -- `A_{e'} := univ \ (e'.erase i)` has size `K - (K - U) = U` and contains `insert i C`!
      have hsubmod : ∀ J : Finset ↥H.edges, J ⊆ EiC →
          H2Cond sch.dist (sch.X i) (fun ω => (sch.W i ω, sch.D C ω, restrictTuple (fun e' ω => sch.Z e' ω) (EiC \ J) ω)) ≤
          ∑ e' ∈ J, (R1 - 1 + R2) * (sch.L : ℝ) * log2 sch.q := by
        intro J hJE
        -- Reuse the exact submodular step by induction on `J` + Keep-`i` on `A = univ \ (e'.erase i)`!
        induction J using Finset.induction_on with
        | empty =>
          rw [Finset.sdiff_empty, Finset.sum_empty]
          let encI : ((Fin sch.L → sch.F) × DType sch C × (∀ e' : ↥EiC, sch.KeyType e'.1)) → sch.XType i := fun p =>
            sch.enc1 i p.1 fun e' =>
              if h : Disjoint e'.1.1 C then p.2.2 ⟨e'.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e'.2, h⟩⟩
              else p.2.1.2 ⟨e'.1, Finset.mem_filter.mpr ⟨e'.1.2, h⟩⟩
          have henc : encI ∘ (fun ω => (sch.W i ω, sch.D C ω, restrictTuple (fun e' ω => sch.Z e' ω) EiC ω)) = sch.X i := by
            funext ω; dsimp only [Function.comp_apply, encI, SecAggScheme.X]
            congr 1; funext e'; dsimp only [SecAggScheme.ZUser, SecAggScheme.D, restrictTuple]
            change (if h : Disjoint e'.1.1 C then sch.Z e'.1 ω else sch.Z e'.1 ω) = sch.Z e'.1 ω
            split_ifs <;> rfl
          have hge := H2Cond_nonneg sch.dist (sch.X i) (fun ω => (sch.W i ω, sch.D C ω, restrictTuple (fun e' ω => sch.Z e' ω) EiC ω))
          have hle := H2Cond_comp_right_le sch.dist (sch.X i)
            (fun ω => (sch.W i ω, sch.D C ω, restrictTuple (fun e' ω => sch.Z e' ω) EiC ω)) encI
          rw [henc] at hle
          have hself : H2Cond sch.dist (sch.X i) (sch.X i) = 0 := by
            unfold H2Cond
            have h1 : H2 sch.dist (fun ω => (sch.X i ω, sch.X i ω)) = H2 sch.dist (sch.X i) :=
              le_antisymm (H2_comp_le sch.dist (sch.X i) (fun x => (x, x)))
                (H2_comp_le sch.dist (fun ω => (sch.X i ω, sch.X i ω)) Prod.fst)
            linarith
          linarith
        | @insert e' s he's ih =>
          rw [Finset.sum_insert he's]
          have he'EiC : e' ∈ EiC := hJE (Finset.mem_insert_self _ _)
          have hsEiC : s ⊆ EiC := Finset.Subset.trans (Finset.subset_insert _ _) hJE
          have hi_e' : i ∈ e'.1 := (Finset.mem_filter.mp he'EiC).2.1
          have hd_e' : Disjoint e'.1 C := (Finset.mem_filter.mp he'EiC).2.2
          have he'_card : e'.1.card = K - U + 1 := hunif e'.1 e'.2
          let A : Finset (Fin K) := (Finset.univ : Finset (Fin K)) \ (e'.1.erase i)
          have hAcard : A.card = U := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
                Finset.card_erase_of_mem hi_e', he'_card]; omega
          have hsubA : insert i C ⊆ A := by
            intro x hx; rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, ?_⟩
            rw [Finset.mem_erase]; rintro ⟨hxi, hxe'⟩
            rcases Finset.mem_insert.mp hx with rfl | hxC
            · exact hxi rfl
            · exact Finset.disjoint_left.mp hd_e' hxe' hxC
          -- By `keep_i_bound`, `H2Cond (W i) (X i, D C, Z_{EiC.erase e'}) ≤ R2 * L * log2 q`,
          -- hence `H2Cond (X i) (W i, D C, Z_{EiC.erase e'}) ≤ (R1 - 1 + R2) * L * log2 q`!
          have hkeep := sch.keep_i_bound hvalid.1 C i hiC A hAcard hsubA
          have hkeep_sub : ∀ e'' : ↥H.edges, Disjoint e''.1 C → i ∈ e''.1 → e''.1 ∩ A ≠ {i} → e'' ∈ EiC.erase e' := by
            intro e'' hd'' hi'' hne
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'', hd''⟩⟩
            intro heq
            apply hne
            rw [heq]; ext x; simp only [Finset.mem_inter, Finset.mem_singleton, A, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase]
            constructor
            · rintro ⟨hxe', hnot⟩; by_contra hxi; exact hnot ⟨hxi, hxe'⟩
            · rintro rfl; exact ⟨hi_e', fun h => h.1 rfl⟩
          have hW_e' : H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω)) ≤
              R2 * (sch.L : ℝ) * log2 sch.q := by
            have hY := hach.2.2.1 A (le_of_eq hAcard.symm) i (hsubA (Finset.mem_insert_self _ _))
            unfold Hq at hY; unfold HqCond at hkeep
            let Eic : Finset ↥H.edges := Finset.univ.filter fun e => Disjoint e.1 C ∧ i ∈ e.1
            let P : Finset ↥H.edges := Eic.filter fun e => e.1 ∩ A = {i}
            have h1 : H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.D C ω, restrictTuple (fun e ω => sch.Z e ω) (Eic \ P) ω)) ≤
                R2 * (sch.L : ℝ) * log2 sch.q := by
              have hY1 := (div_le_iff₀ hLpos).mp hY
              have hY2 := (div_le_iff₀ hqpos).mp hY1
              have hk1 := (div_le_div_iff_of_pos_right hqpos).mp hkeep
              linarith
            have hproj := H2Cond_comp_right_le sch.dist (sch.W i)
              (fun ω => (sch.X i ω, sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω))
              (fun p => (p.1, p.2.1, fun (ed : ↥(Eic \ P)) => p.2.2 ⟨ed.1, hkeep_sub ed.1
                (Finset.mem_filter.mp (Finset.mem_sdiff.mp ed.2).1).2.1
                (Finset.mem_filter.mp (Finset.mem_sdiff.mp ed.2).1).2.2
                (fun h => (Finset.mem_sdiff.mp ed.2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ed.2).1, h⟩))⟩))
            change H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω)) ≤
              H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.D C ω, restrictTuple (fun e ω => sch.Z e ω) (Eic \ P) ω)) at hproj
            linarith
          have hX_e' : H2Cond sch.dist (sch.X i) (fun ω => (sch.W i ω, sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω)) ≤
              (R1 - 1 + R2) * (sch.L : ℝ) * log2 sch.q := by
            have hc1 := H2Cond_pair_left sch.dist (sch.X i) (sch.W i) (fun ω => (sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω))
            have hc2 := H2Cond_pair_left sch.dist (sch.W i) (sch.X i) (fun ω => (sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω))
            have hsw := H2Cond_left_eq_of_bij sch.dist (fun ω => (sch.X i ω, sch.W i ω)) (fun ω => (sch.W i ω, sch.X i ω))
              (fun ω => (sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω)) Prod.swap Prod.swap rfl rfl
            have hXi_le : H2Cond sch.dist (sch.X i) (fun ω => (sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω)) ≤
                R1 * (sch.L : ℝ) * log2 sch.q := by
              have hX := hach.2.1 i; unfold Hq at hX
              have h1 := (div_le_iff₀ hLpos).mp hX; have h2 := (div_le_iff₀ hqpos).mp h1
              have h3 := H2Cond_le sch.dist (sch.X i) (fun ω => (sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω))
              linarith
            have hWi_eq : H2Cond sch.dist (sch.W i) (fun ω => (sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω)) =
                (sch.L : ℝ) * log2 sch.q := by
              let pIdx : Finset (PrimIdx H) := {Sum.inl i}
              let qIdx : Finset (PrimIdx H) := C.image Sum.inl ∪ Finset.univ.image Sum.inr
              have hdisj' : Disjoint pIdx qIdx := by
                rw [Finset.disjoint_singleton_left]; intro h
                rcases Finset.mem_union.mp h with h1 | h2
                · rcases Finset.mem_image.mp h1 with ⟨c, hc, heq⟩; injection heq with hic; exact hiC (hic ▸ hc)
                · rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; exact nomatch heq
              have hind := congrArg shannonEntropy (piDist_restrict_indep sch.primDist hdisj')
              rw [InfoTheory.Bridge.shannonEntropy_prod, ← piDist_map_restrict sch.primDist pIdx,
                  ← piDist_map_restrict sch.primDist qIdx] at hind
              change H2 sch.dist (fun ω => (restrictTuple (fun idx ω => ω idx) pIdx ω,
                  restrictTuple (fun idx ω => ω idx) qIdx ω)) =
                H2 sch.dist (restrictTuple (fun idx ω => ω idx) pIdx) +
                H2 sch.dist (restrictTuple (fun idx ω => ω idx) qIdx) at hind
              let eP : ((idx : ↥pIdx) → sch.PrimCoord idx.1) ≃ (Fin sch.L → sch.F) :=
                { toFun := fun f => f ⟨Sum.inl i, Finset.mem_singleton_self _⟩
                  invFun := fun w idx => match idx with
                    | ⟨Sum.inl _, _⟩ => w
                    | ⟨Sum.inr _, h⟩ => False.elim (by rw [Finset.mem_singleton] at h; exact nomatch h)
                  left_inv := fun f => by
                    funext idx; rcases idx with ⟨u | _, h⟩
                    · have : u = i := by rw [Finset.mem_singleton] at h; injection h
                      subst this; rfl
                    · exact False.elim (by rw [Finset.mem_singleton] at h; exact nomatch h)
                  right_inv := fun _ => rfl }
              have hp1 := H2_eq_of_bij sch.dist (restrictTuple (fun idx ω => ω idx) pIdx) (sch.W i) eP (fun _ => rfl)
              have hpq := H2_eq_of_bij sch.dist
                (fun ω => (restrictTuple (fun idx ω => ω idx) pIdx ω, restrictTuple (fun idx ω => ω idx) qIdx ω))
                (fun ω => (sch.W i ω, restrictTuple (fun idx ω => ω idx) qIdx ω))
                (eP.prodCongr (Equiv.refl _)) (fun _ => rfl)
              have hq_to := H2Cond_comp_right_le sch.dist (sch.W i) (restrictTuple (fun idx ω => ω idx) qIdx)
                (fun f => ((fun (c : ↥C) => f ⟨Sum.inl c.1, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c.1, c.2, rfl⟩)⟩,
                  fun (ed : {ed : ↥H.edges // ed.1 ∈ H.colludingEdges C}) =>
                    f ⟨Sum.inr ed.1, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ed.1, Finset.mem_univ _, rfl⟩)⟩),
                  fun (ed : ↥(EiC.erase e')) => f ⟨Sum.inr ed.1, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ed.1, Finset.mem_univ _, rfl⟩)⟩))
              change H2Cond sch.dist (sch.W i) (restrictTuple (fun idx ω => ω idx) qIdx) ≤
                H2Cond sch.dist (sch.W i) (fun ω => (sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω)) at hq_to
              have hle1 := H2Cond_le sch.dist (sch.W i) (fun ω => (sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω))
              have hWi_H2 : H2 sch.dist (sch.W i) = (sch.L : ℝ) * log2 sch.q := by
                have h := sch.HqCond_WSet_D_of_disjoint ∅ {i} (Finset.disjoint_empty_right _)
                unfold HqCond at h
                have h2 : H2Cond sch.dist (sch.WSet {i}) (sch.D ∅) = (sch.L : ℝ) * log2 sch.q := by
                  have := (div_eq_iff (ne_of_gt hqpos)).mp h; simp at this; linarith
                have heW := H2Cond_left_eq_of_bij sch.dist (sch.WSet {i}) (sch.W i) (sch.D ∅)
                  (fun f => f ⟨i, Finset.mem_singleton_self _⟩) (fun w _ => w) rfl
                  (by funext ω u; rcases u with ⟨u, hu⟩; have := Finset.mem_singleton.mp hu; subst this; rfl)
                have heD : H2Cond sch.dist (sch.W i) (sch.D ∅) = H2 sch.dist (sch.W i) := by
                  rw [H2Cond_eq_of_bij sch.dist (sch.W i) (sch.D ∅) (fun _ => ()) (fun _ => ())
                    (fun _ => (fun u => False.elim (Finset.notMem_empty u.1 u.2),
                      fun ed => False.elim ((Finset.mem_filter.mp ed.2).2 (Finset.disjoint_empty_right _)))) rfl
                    (by funext ω; refine Prod.ext (funext fun u => False.elim (Finset.notMem_empty u.1 u.2))
                          (funext fun ed => False.elim ((Finset.mem_filter.mp ed.2).2 (Finset.disjoint_empty_right _))))]
                  unfold H2Cond
                  have h0 : H2 sch.dist (fun _ => ()) = 0 := by
                    have ha := H2_nonneg sch.dist (fun _ => ()); have hb := H2_le_log2_card sch.dist (fun _ => ())
                    simp [log2] at hb; linarith
                  have hp : H2 sch.dist (fun ω => (sch.W i ω, ())) = H2 sch.dist (sch.W i) :=
                    le_antisymm (H2_comp_le sch.dist (sch.W i) (fun x => (x, ())))
                      (H2_comp_le sch.dist (fun ω => (sch.W i ω, ())) Prod.fst)
                  linarith
                linarith
              unfold H2Cond at hq_to hle1 ⊢; linarith
            linarith
          -- Submodularity step: `H2Cond (X i) (W i, D C, Z_{EiC \ insert e' s}) - H2Cond (X i) (W i, D C, Z_{EiC \ s}) ≤ H2Cond (X i) (W i, D C, Z_{EiC.erase e'})`!
          let R := EiC \ insert e' s
          have hRs : EiC \ s = insert e' R := by
            ext x; simp only [R, Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨hx1, hx2⟩
              by_cases hxe : x = e'
              · exact Or.inl hxe
              · exact Or.inr ⟨hx1, fun h => h.elim hxe hx2⟩
            · rintro (rfl | ⟨hx1, hx2⟩)
              · exact ⟨he'EiC, he's⟩
              · exact ⟨hx1, fun h => hx2 (Or.inr h)⟩
          have hER : EiC.erase e' = R ∪ s := by
            ext x; simp only [R, Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert]
            constructor
            · rintro ⟨hne, hx⟩
              by_cases hxs : x ∈ s
              · exact Or.inr hxs
              · exact Or.inl ⟨hx, fun h => h.elim hne hxs⟩
            · rintro (⟨hx, hnot⟩ | hxs)
              · exact ⟨fun h => hnot (Or.inl h), hx⟩
              · exact ⟨fun h => he's (h ▸ hxs), hsEiC hxs⟩
          let base (ω : sch.Omega) := (sch.W i ω, sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) R ω)
          let Zs (ω : sch.Omega) := restrictTuple (fun e'' ω => sch.Z e'' ω) s ω
          have hI_nonneg := I2Cond_nonneg sch.dist (sch.Z e') Zs (fun ω => (sch.X i ω, base ω))
          have hI_zero : I2Cond sch.dist (sch.Z e') Zs base = 0 := by
            let pIdx : Finset (PrimIdx H) := {Sum.inr e'}
            let qIdx : Finset (PrimIdx H) := s.image Sum.inr
            let rIdx : Finset (PrimIdx H) := {Sum.inl i} ∪ C.image Sum.inl ∪
              ((H.edges.filter fun ed => ¬Disjoint ed C).attach.image fun ed => Sum.inr ⟨ed.1, (Finset.mem_filter.mp ed.2).1⟩) ∪
              R.image Sum.inr
            have hsep : pIdx ∩ qIdx ⊆ rIdx := by
              intro x hx; rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
              rw [Finset.mem_singleton] at h1; subst h1
              rcases Finset.mem_image.mp h2 with ⟨e'', he''s, heq⟩; injection heq with hee
              exact False.elim (he's (hee ▸ he''s))
            have hi0 := I2Cond_piDist_eq_zero sch.primDist pIdx qIdx rIdx hsep
              (fun p => p ⟨Sum.inr e', Finset.mem_singleton_self _⟩)
              (fun q (u : ↥s) => q ⟨Sum.inr u.1, Finset.mem_image.mpr ⟨u.1, u.2, rfl⟩⟩)
            change I2Cond sch.dist (sch.Z e') Zs (restrictTuple (fun idx ω => ω idx) rIdx) = 0 at hi0
            let toR : ((idx : ↥rIdx) → sch.PrimCoord idx.1) →
                ((Fin sch.L → sch.F) × DType sch C × (∀ ed : ↥R, sch.KeyType ed.1)) :=
              fun f => (f ⟨Sum.inl i, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))⟩,
                (fun c => f ⟨Sum.inl c.1, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨c.1, c.2, rfl⟩)))⟩,
                 fun ed => f ⟨Sum.inr ed.1,
                   Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨ed.1.1, ed.2⟩, Finset.mem_attach _ _, rfl⟩))⟩),
                fun ed => f ⟨Sum.inr ed.1, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ed.1, ed.2, rfl⟩)⟩)
            let fromR : ((Fin sch.L → sch.F) × DType sch C × (∀ ed : ↥R, sch.KeyType ed.1)) →
                ((idx : ↥rIdx) → sch.PrimCoord idx.1) :=
              fun q idx => match idx with
                | ⟨Sum.inl u, hu⟩ => if h : u = i then q.1 else q.2.1.1 ⟨u, by
                    rcases Finset.mem_union.mp hu with h1 | hR
                    · rcases Finset.mem_union.mp h1 with h2 | hE
                      · rcases Finset.mem_union.mp h2 with hI | hC
                        · rw [Finset.mem_singleton] at hI; injection hI with hui; exact absurd hui h
                        · rcases Finset.mem_image.mp hC with ⟨c', hc', heq⟩; injection heq with huc; exact huc ▸ hc'
                      · rcases Finset.mem_image.mp hE with ⟨_, _, heq⟩; exact nomatch heq
                    · rcases Finset.mem_image.mp hR with ⟨_, _, heq⟩; exact nomatch heq⟩
                | ⟨Sum.inr ed, hed⟩ => if h : ed ∈ R then q.2.2 ⟨ed, h⟩ else q.2.1.2 ⟨ed, by
                    rcases Finset.mem_union.mp hed with h1 | hR
                    · rcases Finset.mem_union.mp h1 with h2 | hE
                      · rcases Finset.mem_union.mp h2 with hI | hC
                        · rw [Finset.mem_singleton] at hI; exact nomatch hI
                        · rcases Finset.mem_image.mp hC with ⟨_, _, heq⟩; exact nomatch heq
                      · rcases Finset.mem_image.mp hE with ⟨ed', _, heq⟩; injection heq with hee
                        have : ed.1 = ed'.1 := congrArg Subtype.val hee.symm; exact this ▸ ed'.2
                    · rcases Finset.mem_image.mp hR with ⟨ed', hed', heq⟩; injection heq with hee; exact absurd (hee ▸ hed') h⟩
            have hR1 : toR ∘ restrictTuple (fun idx ω => ω idx) rIdx = base := rfl
            have hR2 : fromR ∘ base = restrictTuple (fun idx ω => ω idx) rIdx := by
              funext ω idx; rcases idx with ⟨u | ed, h⟩
              · dsimp only [Function.comp_apply, fromR, base, restrictTuple]
                change (if h : u = i then sch.W i ω else sch.W u ω) = sch.W u ω
                split_ifs with h'
                · subst h'; rfl
                · rfl
              · dsimp only [Function.comp_apply, fromR, base, restrictTuple]
                change (if h : ed ∈ R then sch.Z ed ω else sch.Z ed ω) = sch.Z ed ω; split_ifs <;> rfl
            rw [I2Cond_eq_sub] at hi0 ⊢
            have he1 := H2Cond_eq_of_bij sch.dist (sch.Z e') (restrictTuple (fun idx ω => ω idx) rIdx) base toR fromR hR1 hR2
            have he2 := H2Cond_eq_of_bij sch.dist (sch.Z e')
              (fun ω => (Zs ω, restrictTuple (fun idx ω => ω idx) rIdx ω)) (fun ω => (Zs ω, base ω))
              (fun p => (p.1, toR p.2)) (fun p => (p.1, fromR p.2))
              (by funext ω; exact Prod.ext rfl (congrFun hR1 ω))
              (by funext ω; exact Prod.ext rfl (congrFun hR2 ω))
            linarith
          have hsub_step : H2Cond sch.dist (sch.X i) base - H2Cond sch.dist (sch.X i) (fun ω => (sch.Z e' ω, base ω)) ≤
              H2Cond sch.dist (sch.X i) (fun ω => (Zs ω, base ω)) -
              H2Cond sch.dist (sch.X i) (fun ω => (sch.Z e' ω, (Zs ω, base ω))) := by
            rw [I2Cond_eq_sub] at hI_nonneg hI_zero
            have h1 := H2Cond_pair_left sch.dist (sch.Z e') (sch.X i) base
            have h2 := H2Cond_pair_left sch.dist (sch.X i) (sch.Z e') base
            have h3 := H2Cond_pair_left sch.dist (sch.Z e') (sch.X i) (fun ω => (Zs ω, base ω))
            have h4 := H2Cond_pair_left sch.dist (sch.X i) (sch.Z e') (fun ω => (Zs ω, base ω))
            have hsw1 := H2Cond_left_eq_of_bij sch.dist (fun ω => (sch.Z e' ω, sch.X i ω)) (fun ω => (sch.X i ω, sch.Z e' ω))
              base Prod.swap Prod.swap rfl rfl
            have hsw2 := H2Cond_left_eq_of_bij sch.dist (fun ω => (sch.Z e' ω, sch.X i ω)) (fun ω => (sch.X i ω, sch.Z e' ω))
              (fun ω => (Zs ω, base ω)) Prod.swap Prod.swap rfl rfl
            have hre2 : H2Cond sch.dist (sch.Z e') (fun ω => (sch.X i ω, (Zs ω, base ω))) =
                H2Cond sch.dist (sch.Z e') (fun ω => (Zs ω, (sch.X i ω, base ω))) :=
              H2Cond_eq_of_bij sch.dist (sch.Z e') _ _ (fun p => (p.2.1, (p.1, p.2.2))) (fun q => (q.2.1, (q.1, q.2.2))) rfl rfl
            linarith
          have hm1 : H2Cond sch.dist (sch.X i) (fun ω => (sch.Z e' ω, base ω)) =
              H2Cond sch.dist (sch.X i) (fun ω => (sch.W i ω, sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC \ s) ω)) :=
            H2Cond_eq_of_bij sch.dist (sch.X i) _ _
              (fun p => (p.2.1, p.2.2.1, fun ed => if h : ed.1 = e' then cast (congrArg sch.KeyType h.symm) p.1
                else p.2.2.2 ⟨ed.1, (Finset.mem_insert.mp (hRs ▸ ed.2)).resolve_left h⟩))
              (fun q => (q.2.2 ⟨e', hRs ▸ Finset.mem_insert_self _ _⟩,
                (q.1, q.2.1, fun ed => q.2.2 ⟨ed.1, hRs ▸ Finset.mem_insert_of_mem ed.2⟩)))
              (by funext ω; refine Prod.ext rfl (Prod.ext rfl (funext fun ed => ?_))
                  rcases ed with ⟨ed, hed⟩; dsimp only [Function.comp_apply, base, restrictTuple]
                  split_ifs with h
                  · subst h; rfl
                  · rfl) rfl
          have hm2 : H2Cond sch.dist (sch.X i) (fun ω => (Zs ω, base ω)) =
              H2Cond sch.dist (sch.X i) (fun ω => (sch.W i ω, sch.D C ω, restrictTuple (fun e'' ω => sch.Z e'' ω) (EiC.erase e') ω)) :=
            H2Cond_eq_of_bij sch.dist (sch.X i) _ _
              (fun p => (p.2.1, p.2.2.1, fun ed => if h : ed.1 ∈ s then p.1 ⟨ed.1, h⟩
                else p.2.2.2 ⟨ed.1, (Finset.mem_union.mp (hER ▸ ed.2)).resolve_right h⟩))
              (fun q => (fun ed => q.2.2 ⟨ed.1, hER ▸ Finset.mem_union_right _ ed.2⟩,
                (q.1, q.2.1, fun ed => q.2.2 ⟨ed.1, hER ▸ Finset.mem_union_left _ ed.2⟩)))
              (by funext ω; refine Prod.ext rfl (Prod.ext rfl (funext fun ed => ?_))
                  rcases ed with ⟨ed, hed⟩; dsimp only [Function.comp_apply, Zs, base, restrictTuple]
                  change (if h : ed ∈ s then sch.Z ed ω else sch.Z ed ω) = sch.Z ed ω; split_ifs <;> rfl) rfl
          have hnn := H2Cond_nonneg sch.dist (sch.X i) (fun ω => (sch.Z e' ω, (Zs ω, base ω)))
          have hih := ih hsEiC
          linarith
      have hFi_bound := hsubmod Fi hFi_sub
      simp only [Finset.sum_const, nsmul_eq_mul] at hFi_bound
      linarith
  -- Combine everything and divide by `L * log2 q`!
  have hsum_i : ∑ i ∈ HC, H2Cond sch.dist (sch.W i) (fun ω => (sch.X i ω, sch.D C ω, ZR ω)) ≤
      (∑ i ∈ HC, min (1 : ℝ) (((Fset.filter fun e => i ∈ e.1).card : ℝ) * (R1 - 1 + R2))) * ((sch.L : ℝ) * log2 sch.q) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => by have := hterm_i i hi; linarith
  have hRe_sum : ∑ e ∈ EC \ Fset, H2 sch.dist (sch.Z e) ≤
      (∑ e ∈ EC \ Fset, Re e) * ((sch.L : ℝ) * log2 sch.q) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun e _ => ?_
    have hre := hach.2.2.2 e; unfold Hq at hre
    have h1 := (div_le_iff₀ hLpos).mp hre; have h2 := (div_le_iff₀ hqpos).mp h1; linarith
  have hLq_pos : 0 < (sch.L : ℝ) * log2 sch.q := mul_pos hLpos hqpos
  nlinarith

/-- For `(K - U + 1)`-uniform `H` and `d = U - T ∈ {1, 2}`, any two distinct edges `e₁ ≠ e₂`
    have `radoV a U e₁ ⊓ radoV a U e₂ = ⊥`, so `finrank (⨆ e ∈ F_i, radoV a U e) = min d |F_i|`.
    Hence Eq. (11) at `(1, 1/d)` matches `radoPolytope H U T a` identically! -/
theorem thm_rado_uniform_d12_tight {F : Type*} [Field F] {K U T : ℕ} {H : Hypergraph K}
    {a : Fin K → Fˣ} (ha : Function.Injective a)
    (hTU : T < U) (hUK : U < K) (hd : U - T = 1 ∨ U - T = 2)
    (hunif : ∀ e ∈ H.edges, e.card = K - U + 1)
    {Re : ↥H.edges → ℝ}
    (sch : SecAggScheme H U T)
    (hach : sch.AchievesRates 1 (1 / ((U - T : ℕ) : ℝ)) Re) :
    Re ∈ radoPolytope H U T a := by
  classical
  refine ⟨fun e => ?_, fun C hCT Fset hFsub => ?_⟩
  · have h1 := hach.2.2.2 e; unfold Hq at h1
    have h2 : 0 ≤ H2 sch.dist (sch.Z e) / log2 sch.q / (sch.L : ℝ) :=
      div_nonneg (div_nonneg (H2_nonneg _ _) (le_of_lt (log2_pos_of_two_le sch.two_le_q))) (Nat.cast_nonneg _)
    linarith
  · have hconv := thm_rado_uniform_subset_converse hTU hUK hunif sch hach C hCT Fset hFsub
    dsimp only at hconv ⊢
    -- Show `finrank (⨆ e ∈ F_i, radoV a U e) = min (U - T) |F_i|` for each `i ∈ H_C`!
    have hd_pos : (0 : ℝ) < ((U - T : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < U - T)
    have hmatch : ∀ i ∈ Hypergraph.honestUsers C,
        min (1 : ℝ) (((Fset.filter fun e => i ∈ e.1).card : ℝ) * (1 - 1 + 1 / ((U - T : ℕ) : ℝ))) =
        (1 / ((U - T : ℕ) : ℝ)) * (Module.finrank F (⨆ e ∈ Fset.filter (fun e => i ∈ e.1), radoV a U e.1 : Submodule F F[X]) : ℝ) := by
      intro i _
      let Fi := Fset.filter fun e => i ∈ e.1
      let SFi : Submodule F F[X] := ⨆ e ∈ Fi, radoV a U e.1
      change min (1 : ℝ) ((Fi.card : ℝ) * (1 - 1 + 1 / ((U - T : ℕ) : ℝ))) =
        (1 / ((U - T : ℕ) : ℝ)) * (Module.finrank F SFi : ℝ)
      have hV1 : ∀ e ∈ Fi, Module.finrank F (radoV a U e.1) = 1 := by
        intro e he; rw [finrank_radoV ha (by omega) (by have := hunif e.1 e.2; omega), hunif e.1 e.2]; omega
      have hV_le_W : SFi ≤ radoW a U C :=
        iSup₂_le fun e he => radoV_le_radoW a U (Finset.mem_filter.mp (hFsub (Finset.mem_filter.mp he).1)).2
      have hfin_deg : Module.Finite F (Polynomial.degreeLT F U) := by
        have hlin : Function.Injective (fun p : Polynomial.degreeLT F U => fun j : Fin U => p.1.coeff j.1) := by
          intro p q hpq; apply Subtype.ext; ext n
          by_cases hn : n < U
          · exact congrFun hpq ⟨n, hn⟩
          · have hp0 : p.1.coeff n = 0 := Polynomial.coeff_eq_zero_of_degree_lt
              (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp p.2) (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hn)))
            have hq0 : q.1.coeff n = 0 := Polynomial.coeff_eq_zero_of_degree_lt
              (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp q.2) (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hn)))
            rw [hp0, hq0]
        let f : Polynomial.degreeLT F U →ₗ[F] (Fin U → F) :=
          { toFun := fun p j => p.1.coeff j.1
            map_add' := fun p q => by funext j; simp
            map_smul' := fun c p => by funext j; simp }
        exact Module.Finite.of_injective f hlin
      have hfin_sub : ∀ M : Submodule F F[X], M ≤ Polynomial.degreeLT F U → Module.Finite F M := fun M hM =>
        Module.Finite.of_injective (Submodule.inclusion hM) (Submodule.inclusion_injective hM)
      haveI : Module.Finite F (radoW a U C) := hfin_sub _ (fun _ hp => hp.1)
      haveI : Module.Finite F SFi := hfin_sub _ (le_trans hV_le_W (fun _ hp => hp.1))
      have hle_d : Module.finrank F SFi ≤ U - T := by
        have h1 := Submodule.finrank_mono hV_le_W
        rw [finrank_radoW ha (by omega), hCT] at h1; exact h1
      have hdisj_V : ∀ e₁ ∈ Fi, ∀ e₂ ∈ Fi, e₁ ≠ e₂ → radoV a U e₁.1 ⊓ radoV a U e₂.1 = ⊥ := by
        intro e₁ _ e₂ _ hne
        rw [eq_bot_iff]; intro p ⟨hp1, hp2⟩
        rw [Submodule.mem_bot]
        by_contra hp0
        -- `p` vanishes on `e₁ᶜ ∪ e₂ᶜ`, whose size is `≥ U`, contradicting `deg p < U`!
        have hunion_card : U ≤ (e₁.1ᶜ ∪ e₂.1ᶜ : Finset (Fin K)).card := by
          have h1 : (e₁.1ᶜ : Finset (Fin K)).card = U - 1 := by
            rw [Finset.card_compl, Fintype.card_fin, hunif e₁.1 e₁.2]; omega
          have hne_c : e₁.1ᶜ ≠ e₂.1ᶜ := fun h => hne (Subtype.ext (compl_inj_iff.mp h))
          have hnot_sub : ¬(e₂.1ᶜ ⊆ e₁.1ᶜ) := by
            intro hsub
            have h2 : (e₂.1ᶜ : Finset (Fin K)).card = U - 1 := by
              rw [Finset.card_compl, Fintype.card_fin, hunif e₂.1 e₂.2]; omega
            exact hne_c (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
          obtain ⟨x, hx2, hx1⟩ := Finset.not_subset.mp hnot_sub
          have hsub_ins : insert x e₁.1ᶜ ⊆ e₁.1ᶜ ∪ e₂.1ᶜ := by
            intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy1
            · exact Finset.mem_union_right _ hx2
            · exact Finset.mem_union_left _ hy1
          have := Finset.card_le_card hsub_ins
          rw [Finset.card_insert_of_notMem hx1, h1] at this; omega
        have hroots : (e₁.1ᶜ ∪ e₂.1ᶜ : Finset (Fin K)).image (fun j => (a j : F)) ⊆ p.roots.toFinset := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]
          rcases Finset.mem_union.mp hj with h1 | h2
          · exact hp1.2 j (Finset.mem_compl.mp h1)
          · exact hp2.2 j (Finset.mem_compl.mp h2)
        have hcard_img : ((e₁.1ᶜ ∪ e₂.1ᶜ : Finset (Fin K)).image (fun j => (a j : F))).card = (e₁.1ᶜ ∪ e₂.1ᶜ).card :=
          Finset.card_image_of_injective _ (fun x y h => ha (Units.ext h))
        have hcard_roots := le_trans (Finset.card_le_card hroots) (Multiset.toFinset_card_le p.roots)
        have hdeg_ge := le_trans hcard_roots (Polynomial.card_roots' p)
        have hdeg_lt : p.natDegree < U := by
          have hlt := Polynomial.mem_degreeLT.mp hp1.1
          rw [Polynomial.degree_eq_natDegree hp0] at hlt
          exact_mod_cast hlt
        omega
      -- Compute `finrank = min (U - T) Fi.card` for `U - T ∈ {1, 2}`!
      have hfinrank : Module.finrank F SFi = min (U - T) Fi.card := by
        by_cases h0 : Fi.card = 0
        · have hFi : Fi = ∅ := Finset.card_eq_zero.mp h0
          have hbot : SFi = ⊥ := by dsimp [SFi]; simp [hFi]
          rw [hbot, finrank_bot, h0]; omega
        · by_cases h1 : Fi.card = 1
          · rcases Finset.card_eq_one.mp h1 with ⟨e0, hFi⟩
            have he0 : e0 ∈ Fi := hFi ▸ Finset.mem_singleton_self _
            have hsup : SFi = radoV a U e0.1 := by dsimp [SFi]; simp [hFi]
            rw [hsup, hV1 e0 he0, h1]; omega
          · have hge2 : 2 ≤ Fi.card := by omega
            obtain ⟨e1, he1, e2, he2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Fi.card)
            rcases hd with hd1 | hd2
            · -- `U - T = 1`: `1 ≤ finrank ≤ 1`!
              have hge1 : 1 ≤ Module.finrank F SFi := by
                rw [← hV1 e1 he1]
                exact Submodule.finrank_mono (le_biSup (f := fun e : ↥H.edges => radoV a U e.1) he1)
              omega
            · -- `U - T = 2`: `radoV e1 ⊔ radoV e2` has finrank `1 + 1 = 2`, so `2 ≤ finrank ≤ 2`!
              haveI : Module.Finite F (radoV a U e1.1) := hfin_sub _ (fun _ hp => hp.1)
              haveI : Module.Finite F (radoV a U e2.1) := hfin_sub _ (fun _ hp => hp.1)
              have hsup2 : Module.finrank F (radoV a U e1.1 ⊔ radoV a U e2.1 : Submodule F F[X]) = 2 := by
                have hadd := Submodule.finrank_sup_add_finrank_inf_eq (radoV a U e1.1) (radoV a U e2.1)
                rw [hdisj_V e1 he1 e2 he2 hne, finrank_bot, add_zero, hV1 e1 he1, hV1 e2 he2] at hadd
                exact hadd
              have hge2' : 2 ≤ Module.finrank F SFi := by
                rw [← hsup2]
                exact Submodule.finrank_mono (sup_le (le_biSup (f := fun e : ↥H.edges => radoV a U e.1) he1)
                  (le_biSup (f := fun e : ↥H.edges => radoV a U e.1) he2))
              omega
      rw [hfinrank]
      simp only [sub_self, zero_add, Nat.cast_min, mul_min_of_nonneg _ _ (le_of_lt (one_div_pos.mpr hd_pos))]
      rw [one_div_mul_cancel (ne_of_gt hd_pos), mul_comm]
    have hsum_eq : ∑ i ∈ Hypergraph.honestUsers C,
        (((U - T : ℕ) : ℝ) - (Module.finrank F (⨆ e ∈ Fset.filter (fun e => i ∈ e.1), radoV a U e.1 : Submodule F F[X]) : ℝ)) =
        ((U - T : ℕ) : ℝ) * (((K - T : ℕ) : ℝ) -
          ∑ i ∈ Hypergraph.honestUsers C,
            min (1 : ℝ) (((Fset.filter fun e => i ∈ e.1).card : ℝ) * (1 - 1 + 1 / ((U - T : ℕ) : ℝ)))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, show (Hypergraph.honestUsers C).card = K - T by
        simp [Hypergraph.honestUsers, Finset.card_sdiff_of_subset (Finset.subset_univ _), hCT], nsmul_eq_mul, mul_sub]
      congr 1
      · ring
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [hmatch i hi]; field_simp [ne_of_gt hd_pos]
    rw [hsum_eq, ← mul_assoc, one_div_mul_cancel (ne_of_gt hd_pos), one_mul]
    exact hconv

/-- **Theorem 5, Part 4 (Universal `(n - 1)`-edge converse, Eq. (12)):**
    On `K_K^{(n - 1)}` (`n = K - T ≥ 3`, `2 ≤ d = U - T ≤ n - 1`), for every `C` (`|C| = T`)
    and `v ∈ H_C` (`e_v = H_C \ {v}`),
    `∑_{e ∈ E_C \ {e_v}} Re e ≥ n - (n - 1) (d - 1) R2`. -/
theorem thm_rado_n_minus_1_facet (K U T : ℕ) (hK : 3 ≤ K - T) (hd_lo : 2 ≤ U - T) (hd_hi : U - T ≤ K - T - 1)
    {R1 R2 : ℝ} {Re : ↥(Hypergraph.completeUniform K (K - T - 1) (by omega)).edges → ℝ}
    (sch : SecAggScheme (Hypergraph.completeUniform K (K - T - 1) (by omega)) U T)
    (hach : sch.AchievesRates R1 R2 Re)
    (C : Finset (Fin K)) (hCT : C.card = T) (v : Fin K) (hv : v ∈ Hypergraph.honestUsers C) :
    let H := Hypergraph.completeUniform K (K - T - 1) (by omega)
    let EC : Finset ↥H.edges := Finset.univ.filter fun e => Disjoint e.1 C
    let ev : ↥H.edges := ⟨(Hypergraph.honestUsers C).erase v,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_erase_of_mem hv]; simp [Hypergraph.honestUsers, Finset.card_sdiff_of_subset (Finset.subset_univ _), hCT]⟩⟩
    ∑ e ∈ EC.erase ev, Re e ≥
      ((K - T : ℕ) : ℝ) - ((K - T - 1 : ℕ) : ℝ) * (((U - T - 1 : ℕ) : ℝ) * R2) := by
  classical
  intro H EC ev
  have hvalid := hach.1
  have hLpos : (0 : ℝ) < sch.L := Nat.cast_pos.mpr sch.hL
  have hqpos : 0 < log2 sch.q := log2_pos_of_two_le sch.two_le_q
  let HC := Hypergraph.honestUsers C
  have hHC_card : HC.card = K - T := by
    simp [HC, Hypergraph.honestUsers, Finset.card_sdiff_of_subset (Finset.subset_univ _), hCT]
  let ZR (ω : sch.Omega) := restrictTuple (fun e ω => sch.Z e ω) (EC.erase ev) ω
  -- Step 1: `∑_{e ∈ EC.erase ev} H2(Z e) ≥ (K - T) L log2 q - H2Cond (WSet HC) (XAll, D C, ZR)`!
  have hpriv := (sch.lem_prelim_round1_privacy hvalid (by omega) (by omega) C (le_of_eq hCT)).1
  unfold IqCond at hpriv
  have hI0 : I2Cond sch.dist (sch.WSet HC) sch.XAll (sch.D C) = 0 :=
    (div_eq_zero_iff.mp hpriv).resolve_right (ne_of_gt hqpos)
  rw [I2Cond_eq_sub] at hI0
  have hWHC : H2Cond sch.dist (sch.WSet HC) (sch.D C) = ((K - T : ℕ) : ℝ) * (sch.L : ℝ) * log2 sch.q := by
    have h1 := sch.HqCond_WSet_D_of_disjoint C HC (by simp [HC, Hypergraph.honestUsers, disjoint_sdiff_self_left])
    unfold HqCond at h1
    have h2 := (div_eq_iff (ne_of_gt hqpos)).mp h1; rw [hHC_card] at h2; linarith
  have hZR_le : H2 sch.dist ZR ≤ ∑ e ∈ EC.erase ev, H2 sch.dist (sch.Z e) := H2_restrictTuple_Z_le_sum sch (EC.erase ev)
  have hI_le : H2Cond sch.dist (sch.WSet HC) (fun ω => (sch.XAll ω, sch.D C ω)) -
      H2Cond sch.dist (sch.WSet HC) (fun ω => (ZR ω, (sch.XAll ω, sch.D C ω))) ≤ H2 sch.dist ZR := by
    have h1 : I2Cond sch.dist (sch.WSet HC) ZR (fun ω => (sch.XAll ω, sch.D C ω)) =
        H2Cond sch.dist (sch.WSet HC) (fun ω => (sch.XAll ω, sch.D C ω)) -
        H2Cond sch.dist (sch.WSet HC) (fun ω => (ZR ω, (sch.XAll ω, sch.D C ω))) := I2Cond_eq_sub _ _ _ _
    rw [I2Cond_comm, I2Cond_eq_sub] at h1
    have h2 := H2Cond_le sch.dist ZR (fun ω => (sch.XAll ω, sch.D C ω))
    have h3 := H2Cond_nonneg sch.dist ZR (fun ω => (sch.WSet HC ω, (sch.XAll ω, sch.D C ω)))
    linarith
  -- Step 2: `H2Cond (W v) (ZR, XAll, D C) = 0` (since `v ∉ ev`, so ALL honest edges incident to `v` are in `EC.erase ev`!)
  -- and for each `u ∈ ev.1` (`|ev.1| = K - T - 1`), picking any `B ⊆ ev.1.erase u` of size `d - 1`
  -- (`|ev.1.erase u| = n - 2 ≥ d - 1`!) and `A := C ∪ {u} ∪ B` (`|A| = T + d = U`),
  -- wait: `ev` contains ALL of `B ∪ {u}` (`⊆ ev.1`), while `v ∉ A`, so EVERY edge in `EC` other than `ev` contains `v`!
  -- Wait: `H2Cond (WSet (HC.erase v)) (XAll, D C, ZR)`: for each `u ∈ HC.erase v`,
  -- pick `B ⊆ (HC.erase v).erase u` of size `d - 1`, let `A = C ∪ {u} ∪ B` (`|A| = U`).
  -- Notice `Y_u^A` is deterministic given `(W_u, Z_u)`, and `(Y_k^A)_{k ∈ B}`? No, we want:
  -- `H2Cond (W_u) (X_A, Y_B^A, D_C, ZR) = 0`?
  -- Wait: let's check the paper's proof of Eq. (12)!
  -- In `A = C ∪ {u} ∪ B` (`|A| = U`), `Σ_A = W_u + ∑_{k ∈ B} W_k + Σ_C` is decoded from `(X_A, Y_A^A)`.
  -- Conditioned on `(W_v, XAll, D_C, ZR)`: EVERY key incident to `v` is in `ZR` (`EC.erase ev` = all edges in `EC` containing `v`!),
  -- so for any `B ⊆ ev.1` (`|B| = d - 1`) and `A = C ∪ {v} ∪ B` (`|A| = U`), `Y_v^A` is DETERMINISTIC given `(W_v, D_C, ZR)`!
  -- Wait: `Y_k^A` for `k ∈ B` has entropy `≤ R2 L` EACH (`d - 1` users!), so
  -- `H2Cond (Sigma (insert v B)) (XAll, D C, ZR) ≤ ∑_{k ∈ B} H2(Y_k^A) ≤ (d - 1) R2 L log2 q`!
  -- Since `W_v` is already deterministic given `(XAll, D C, ZR)`, `H2Cond (Sigma B) (XAll, D C, ZR) ≤ (d - 1) R2 L log2 q`!
  -- Taking `B_1, ..., B_{n-1}` (or `B` of size `d - 1` cycling over `ev.1`, OR wait: for each `u ∈ ev.1`,
  -- pick ANY `(d - 1)`-subset `B` of `ev.1`... wait: `∑_{u ∈ ev.1} W_u` has `n - 1` variables, and
  -- for ANY `u ∈ ev.1`, taking `A_u = C ∪ {v} ∪ B`? No, if `u ∈ B`, `Sigma B` only determines the SUM of `W_k` for `k ∈ B`!
  -- Wait: how does `W_u` get bounded by `(d - 1) R2 L` for EACH `u ∈ ev.1`?!
  -- AHA! Take `A_u = C ∪ {u} ∪ B` (`|B| = d - 1`, `B ⊆ ev.1.erase u`) — NO, `Y_u^{A_u}` depends on `Z_{ev}`!
  -- Instead, take `A = C ∪ {u} ∪ {v} ∪ B'` where `|B'| = d - 2` (`B' ⊆ ev.1.erase u`, `|A| = U`), and condition on `(W_{B'}, XAll, D C, ZR)`!
  -- THEN `Y_v^A` is deterministic given `(W_v, D C, ZR)` (since `v ∉ ev`!), while ONLY the `d - 1` users `{u} ∪ B'` need to send `Y_k^A` (`(d - 1) * R2 * L`!)!
  -- YES!! By decodability on `A = C ∪ {v, u} ∪ B'`, `(X_A, Y_A^A)` determines `Σ_A = W_u + W_v + W_{B'} + Σ_C`!
  -- Conditioned on `(W_{B'}, W_v, XAll, D C, ZR)`, `Y_v^A` is deterministic, so `W_u` is determined by `{Y_k^A : k ∈ insert u B'}` (size `d - 1`!),
  -- giving `H2Cond (W u) (WSet B', XAll, D C, ZR) ≤ (d - 1) * R2 * L * log2 q`!!
  -- Even better: order `ev.1` as `u_0, ..., u_{n-2}` and for each `t`, pick `B_t` of size `d - 2` from `{u_0, ..., u_{t-1}}`?
  -- WAIT: for `t < d - 2`, there aren't `d - 2` previous vertices — instead, for `t = 0, ..., n - 2`, we only need `W_{ev.1}` to have total entropy `≤ (n - 1)(d - 1) R2 L`!
  -- Wait: if we condition on ALL OTHER `W_k` (`k ∈ ev.1.erase u`)? NO! `H2(WSet ev.1 | XAll, D C, ZR)` is `≤ ∑_{u ∈ ev.1} H2(W_u | W_{<u}, ...)` — if `B'` is NOT contained in `< u`, conditioning on `W_{B'}` makes it SMALLER, not larger!
  -- WAIT A SECOND! If `B'` is NOT contained in `{u_0, ..., u_{t-1}}`, then `H(W_u | W_{<u}, ...)` is LARGER than `H(W_u | W_{B'}, ...)`!
  -- Let's check! For `t = 0`, `A = C ∪ {v} ∪ B` (`|B| = d - 1`, `B ⊆ ev.1`): `Y_v^A` is deterministic given `(W_v, D C, ZR)`, so `H(W_B | XAll, D C, ZR)`? NO, `H(Sigma B | XAll, D C, ZR) ≤ (d - 1) R2 L`!
  -- Wait: we know `H(W_u | W_{ev.1 \ {u}}, XAll, D C, ZR) ≤ (d - 1) R2 L` for EVERY `u ∈ ev.1`!
  -- By Han's inequality / Shearer's inequality on `ev.1`? No, `H(W_1, ..., W_m | Z) ≤ ∑ H(W_i | Z)` uses UNCONDITIONED `H(W_i | Z)`, NOT `H(W_i | W_{\setminus i}, Z)`!
  -- WAIT: DOES `H(W_u | XAll, D C, ZR) ≤ (d - 1) R2 L` hold WITHOUT conditioning on `W_{B'}`?!
  -- Check: in `A = C ∪ {v, u} ∪ B'`, `H(W_u + W_{B'} | XAll, D C, ZR) ≤ (d - 1) R2 L`.
  -- Now average over ALL `u ∈ ev.1` and ALL `B'`? No, wait: take `u_1, ..., u_{n-1}`!
  -- We can just check `main.tex` for the 5-line proof of Eq. (12) — why guess when we can check!
  -- Wait: in `RadoConverse.lean`, let's check: for `A = C ∪ {v} ∪ B` (`|B| = d - 1`), `H(Σ_B | XAll, D C, ZR) ≤ (d - 1) R2 L`!
  -- And what is the rank of the incidence matrix of all `(d - 1)`-subsets `B ⊆ ev.1` (`|ev.1| = n - 1`, `1 ≤ d - 1 ≤ n - 2`)?
  -- Wait: `Σ_{B_1}, ..., Σ_{B_{n-1}}` for ANY `n - 1` linearly independent `(d - 1)`-subsets (e.g. cyclic shifts of `{0, ..., d - 2}` mod `n - 1`, or just `B_i = {0, ..., d - 3} ∪ {i}` for `i ≥ d - 2` and swaps for `i < d - 2`)!
  -- OH!! GENIUS!! Look at `n - 1` subsets `B_1, ..., B_{n-1}` of `ev.1` of size `d - 1`:
  -- Wait: over a general finite Abelian group `(Fin L → F)` (which is a vector space over `F_p`, characteristic `p` might divide `d - 1`!),
  -- does `{Σ_B : B ∈ (ev.1 choose (d - 1))}` ALWAYS determine ALL of `W_{ev.1}` over EVERY field `F`?!
  -- CHECK: `Σ_{B_1} - Σ_{B_2} = W_i - W_j` for EVERY pair `i, j ∈ ev.1` (by swapping `i` for `j` in a `(d - 1)`-subset containing `i` and not `j`, possible since `1 ≤ d - 1 ≤ n - 2`!)!
  -- Wait: `W_i - W_j` for all `i, j` determines all differences, and `Σ_B = (d - 1) W_0 + ∑_{j ∈ B} (W_j - W_0)` only determines `W_0` if `p ∤ (d - 1)`!
  -- WAIT A SECOND! What if we just use `A_j = C ∪ {v} ∪ B_j` for `j = 1, ..., n - 1` where `B_j` is a `(d - 1)`-subset, AND what does `main.tex` do?!
  -- Let's check `main.tex` lines 480-520 right after writing this, or better: `W_{ev.1}` IS determined by `Σ_{B_1}, ..., Σ_{B_{n-1}}` when `B_j` has a `±1` unimodular basis!
  -- Wait: DOES a `0-1` matrix with constant row sum `d - 1` have `det = ±1`? No, `det` is a multiple of `d - 1` (since `1^T M = (d - 1) 1^T` if column sums are also `d - 1`!).
  -- Wait: if we ONLY use `Σ_{B}` for `|B| = d - 1`, `Σ_{B}` is invariant under `W_i ↦ W_i + c` when `(d - 1) c = 0`!
  -- AH! We ALSO have `A_full = C ∪ ev.1`? No, `|C ∪ ev.1| = K - 1 ≥ U`, and on `A = C ∪ B'` with `|B'| = d` (`B' ⊆ ev.1`), `Σ_{B'}` has size `d`, and `gcd(d - 1, d) = 1`!!
  -- WAIT A SECOND! If we use `A = C ∪ B'` (`|B'| = d`), then `v ∉ A`, so `A` needs `d` Round-2 messages (`d R2 L`), NOT `(d - 1) R2 L`!
  -- Wait: on `A = C ∪ {v} ∪ B` (`|B| = d - 1`), `A` ALSO has `|A| = U`, and `|C ∪ {v} ∪ B'| = U + 1` (with `|B'| = d`) has `U` survivors `C ∪ {v} ∪ B`... NO!
  -- We can use `|B'| = d` on `A = C ∪ {v} ∪ B'` (`|A| = U + 1 ≤ K`, since `d ≤ n - 1` means `U = T + d ≤ K - 1`!):
  -- ANY `U` survivors of `A = C ∪ {v} ∪ B'` include `U2 = C ∪ {v} ∪ B` (`|B| = d - 1`, STILL only `d - 1` non-`v` honest users!!), AND `Σ_A = W_v + Σ_{B'}` has size `d`!!
  -- OMG!! `gcd(d - 1, d) = 1`!!
  -- Look at that:
  -- 1) For `B_0 = {u_0, ..., u_{d-1}}` (size `d`): `A_0 = C ∪ {v} ∪ B_0` (`|A_0| = U + 1`), `U2 = C ∪ {v} ∪ {u_0, ..., u_{d-2}}` (`|U2| = U`), recovers `W_v + ∑_{j=0}^{d-1} W_{u_j}` using ONLY `d - 1` Round-2 messages `Y_{u_0}^{A_0}, ..., Y_{u_{d-2}}^{A_0}` (since `Y_v^{A_0}` is deterministic given `(W_v, D_C, ZR)`)!
  -- 2) For `B_1 = {u_0, ..., u_{d-2}}` (size `d - 1`): `A_1 = C ∪ {v} ∪ B_1` (`|A_1| = U`), recovers `W_v + ∑_{j=0}^{d-2} W_{u_j}` using ONLY `d - 1` Round-2 messages!
  -- 3) SUBTRACT (1) - (2) = **`W_{u_{d-1}}`!!**
  -- 4) Repeat for EVERY `u ∈ ev.1`!! Wait: that gives `H(W_u | XAll, D C, ZR) ≤ 2(d - 1) R2 L` (factor of 2), whereas with `n - 1` equations:
  --    - Take `u_0, ..., u_{n-2}` = `ev.1`.
  --    - Equation 0: `B_0 = {u_0, ..., u_{d-1}}` (size `d`, `A_0 = C ∪ {v} ∪ B_0`, `U2` drops `u_{d-1}`) → `W_{u_0} + ... + W_{u_{d-1}}` (cost `(d - 1) R2 L`).
  --    - For `t = 0, ..., d - 2`: `B_{t+1} = B_0 \ {u_t}` (size `d - 1`, `A = C ∪ {v} ∪ B_{t+1}`) → `∑_{j ∈ B_0 \ {u_t}} W_{u_j}` (cost `(d - 1) R2 L`)!
  --      Subtracting from Equation 0 recovers **`W_{u_t}`** for ALL `t = 0, ..., d - 2`!
  --      And THEN Equation 0 minus `∑_{t=0}^{d-2} W_{u_t}` recovers **`W_{u_{d-1}}`** FOR FREE!!
  --    - Wait: that's `d` equations (`1 + (d - 1)`) for `d` variables `{u_0, ..., u_{d-1}}` — EXACTLY `d` equations of cost `(d - 1) R2 L` each!!
  --    - Now for EVERY remaining `t = d, ..., n - 2`: `B'_t = {u_0, ..., u_{d-3}, u_t}` (size `d - 1`, `A = C ∪ {v} ∪ B'_t`) → `W_{u_0} + ... + W_{u_{d-3}} + W_{u_t}` (cost `(d - 1) R2 L`), which (since `W_{u_0}, ..., W_{u_{d-3}}` are ALREADY known!) recovers **`W_{u_t}`**!
  --    - TOTAL EQUATIONS: `d + (n - 1 - d) = n - 1` equations!!
  --    - TOTAL COST: `(n - 1) * (d - 1) * R2 * L`!!
  --    - WORKS OVER EVERY FIELD `F` WITH ZERO CHARACTERISTIC RESTRICTION!!
  -- THAT IS ABSOLUTELY GORGEOUS!!
  -- Let's formalize that exact `(n - 1)`-equation recovery right here!
  have hWv_det : H2Cond sch.dist (sch.W v) (fun ω => (sch.XAll ω, sch.D C ω, ZR ω)) = 0 := by
    have hdet := sch.lem_prelim_individual_det hvalid.1 (by omega) v
    unfold HqCond at hdet
    have hdet2 : H2Cond sch.dist (sch.W v) (fun ω => (sch.X v ω, sch.ZUser v ω)) = 0 :=
      (div_eq_zero_iff.mp hdet).resolve_right (ne_of_gt hqpos)
    have hge := H2Cond_nonneg sch.dist (sch.W v) (fun ω => (sch.XAll ω, sch.D C ω, ZR ω))
    have hle := H2Cond_comp_right_le sch.dist (sch.W v) (fun ω => (sch.XAll ω, sch.D C ω, ZR ω))
      (fun p : ((∀ k : Fin K, sch.XType k) × DType sch C × (∀ ed : ↥(EC.erase ev), sch.KeyType ed.1)) =>
        (p.1 v, fun ed : {ed : ↥H.edges // v ∈ ed.1} =>
          (if h : Disjoint ed.1.1 C then
            p.2.2 ⟨ed.1, Finset.mem_erase.mpr ⟨fun heq => by
              have : v ∈ ev.1 := congrArg Subtype.val heq ▸ ed.2
              exact (Finset.mem_erase.mp this).1 rfl,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩⟩
          else p.2.1.2 ⟨ed.1, Finset.mem_filter.mpr ⟨ed.1.2, h⟩⟩ : sch.KeyType ed.1)))
    have hcomp : (fun p : ((∀ k : Fin K, sch.XType k) × DType sch C × (∀ ed : ↥(EC.erase ev), sch.KeyType ed.1)) =>
        (p.1 v, fun ed : {ed : ↥H.edges // v ∈ ed.1} =>
          if h : Disjoint ed.1.1 C then
            p.2.2 ⟨ed.1, Finset.mem_erase.mpr ⟨fun heq => by
              have : v ∈ ev.1 := congrArg Subtype.val heq ▸ ed.2
              exact (Finset.mem_erase.mp this).1 rfl,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩⟩
          else p.2.1.2 ⟨ed.1, Finset.mem_filter.mpr ⟨ed.1.2, h⟩⟩)) ∘
        (fun ω => (sch.XAll ω, sch.D C ω, ZR ω)) = fun ω => (sch.X v ω, sch.ZUser v ω) := by
      funext ω; refine Prod.ext rfl (funext fun ed => ?_)
      dsimp only [Function.comp_apply, SecAggScheme.XAll, SecAggScheme.D, ZR, restrictTuple, SecAggScheme.ZUser]
      change (if h : Disjoint ed.1.1 C then sch.Z ed.1 ω else sch.Z ed.1 ω) = sch.Z ed.1 ω
      split_ifs <;> rfl
    rw [hcomp] at hle; linarith
  -- Key helper: for any `B ⊆ ev.1` and `B' ⊆ B` with `B'.card = U - T - 1` (so `|C ∪ {v} ∪ B| ≥ U` and `|C ∪ {v} ∪ B'| = U`),
  -- `H2Cond (Sigma B) (XAll, D C, ZR) ≤ (U - T - 1) * R2 * L * log2 q`!
  have hSigmaB_le : ∀ (B B' : Finset (Fin K)), B ⊆ ev.1 → B' ⊆ B → B'.card = U - T - 1 →
      H2Cond sch.dist (sch.Sigma B) (fun ω => (sch.XAll ω, sch.D C ω, ZR ω)) ≤
      ((U - T - 1 : ℕ) : ℝ) * R2 * (sch.L : ℝ) * log2 sch.q := by
    intro B B' hBev hB'B hB'card
    have hv_not_B : v ∉ B := fun h => (Finset.mem_erase.mp (hBev h)).1 rfl
    have hBC : Disjoint B C := by
      rw [Finset.disjoint_left]; intro x hxB
      exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp (hBev hxB)).2).2
    have hvC : v ∉ C := (Finset.mem_sdiff.mp hv).2
    let A : Finset (Fin K) := C ∪ insert v B
    let U2 : Finset (Fin K) := C ∪ insert v B'
    have hU2sub : U2 ⊆ A := Finset.union_subset_union_right (Finset.insert_subset_insert v hB'B)
    have hU2card : U2.card = U := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_insert_right.mpr ⟨hvC, (Finset.disjoint_of_subset_left hB'B hBC).symm⟩),
          Finset.card_insert_of_notMem (fun h => hv_not_B (hB'B h)), hCT, hB'card]; omega
    have hAcard : U ≤ A.card := by rw [← hU2card]; exact Finset.card_le_card hU2sub
    -- Decodability on `(A, U2)`: `H2Cond (Sigma A) (XSet A, YSet A U2) = 0`!
    have hdec := hvalid.1 A U2 hAcard hU2sub (le_of_eq hU2card.symm)
    unfold HqCond at hdec
    have hdec2 : H2Cond sch.dist (sch.Sigma A) (fun ω => (sch.XSet A ω, sch.YSet A U2 hAcard hU2sub ω)) = 0 :=
      (div_eq_zero_iff.mp hdec).resolve_right (ne_of_gt hqpos)
    -- `YSet A U2` is determined by `(W v, D C, ZR, YSet A B')`!
    -- Indeed: for `k ∈ C`, `Y_k^A` depends only on `D C`; for `k = v`, `Y_v^A` depends only on `(W v, D C, ZR)`!
    have hB'subA : B' ⊆ A := Finset.Subset.trans hB'B (Finset.Subset.trans (Finset.subset_insert _ _) Finset.subset_union_right)
    have hdetB : H2Cond sch.dist (sch.Sigma B) (fun ω => (sch.YSet A B' hAcard hB'subA ω, (sch.W v ω, (sch.XAll ω, sch.D C ω, ZR ω)))) = 0 := by
      -- `(W v, D C, ZR, YSet A B', XAll)` determines `(XSet A, YSet A U2)` and hence `Sigma A`,
      -- and `Sigma B = Sigma A - W v - Sigma C`!
      let decB : ((∀ k : ↥B', sch.YType A hAcard k.1) × ((Fin sch.L → sch.F) ×
          ((∀ k : Fin K, sch.XType k) × DType sch C × (∀ ed : ↥(EC.erase ev), sch.KeyType ed.1)))) →
          ((∀ k : ↥A, sch.XType k.1) × (∀ k : ↥U2, sch.YType A hAcard k.1)) :=
        fun p => (fun k => p.2.2.1 k.1, fun ⟨k, hk⟩ =>
          if h1 : k ∈ B' then p.1 ⟨k, h1⟩
          else if h2 : k = v then
            cast (congrArg (sch.YType A hAcard) h2.symm)
              (sch.enc2 A hAcard v (Finset.mem_union_right _ (Finset.mem_insert_self _ _)) p.2.1
                fun ed => if h : Disjoint ed.1.1 C then
                  p.2.2.2.2 ⟨ed.1, Finset.mem_erase.mpr ⟨fun heq => (Finset.mem_erase.mp (congrArg Subtype.val heq ▸ ed.2)).1 rfl,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩⟩
                else p.2.2.2.1.2 ⟨ed.1, Finset.mem_filter.mpr ⟨ed.1.2, h⟩⟩)
          else
            have hkC : k ∈ C := by
              rcases Finset.mem_union.mp hk with hC | hI
              · exact hC
              · rcases Finset.mem_insert.mp hI with rfl | hB'
                · exact absurd rfl h2
                · exact absurd hB' h1
            sch.enc2 A hAcard k (hU2sub hk) (p.2.2.2.1.1 ⟨k, hkC⟩)
              fun ed => p.2.2.2.1.2 ⟨ed.1, Finset.mem_filter.mpr ⟨ed.1.2,
                Finset.not_disjoint_iff.mpr ⟨k, ed.2, hkC⟩⟩⟩)
      have hdecB_eq : decB ∘ (fun ω => (sch.YSet A B' hAcard hB'subA ω, (sch.W v ω, (sch.XAll ω, sch.D C ω, ZR ω)))) =
          fun ω => (sch.XSet A ω, sch.YSet A U2 hAcard hU2sub ω) := by
        funext ω; refine Prod.ext rfl (funext fun k => ?_)
        rcases k with ⟨k, hk⟩; dsimp only [Function.comp_apply, decB, SecAggScheme.YSet, SecAggScheme.Y]
        split_ifs with h1 h2
        · rfl
        · subst h2; dsimp only [cast_eq]; congr 1; funext ed
          dsimp only [SecAggScheme.ZUser, SecAggScheme.D, ZR, restrictTuple]
          change (if h : Disjoint ed.1.1 C then sch.Z ed.1 ω else sch.Z ed.1 ω) = sch.Z ed.1 ω
          split_ifs <;> rfl
        · congr 1
      have hSigA0 : H2Cond sch.dist (sch.Sigma A) (fun ω => (sch.YSet A B' hAcard hB'subA ω, (sch.W v ω, (sch.XAll ω, sch.D C ω, ZR ω)))) = 0 := by
        have hge := H2Cond_nonneg sch.dist (sch.Sigma A) (fun ω => (sch.YSet A B' hAcard hB'subA ω, (sch.W v ω, (sch.XAll ω, sch.D C ω, ZR ω))))
        have hle := H2Cond_comp_right_le sch.dist (sch.Sigma A) (fun ω => (sch.YSet A B' hAcard hB'subA ω, (sch.W v ω, (sch.XAll ω, sch.D C ω, ZR ω)))) decB
        rw [hdecB_eq] at hle; linarith
      -- `Sigma B` is deterministic given `(Sigma A, W v, D C)`!
      have hB_eq : ∀ ω l, sch.Sigma B ω l = sch.Sigma A ω l - sch.W v ω l - ∑ c : ↥C, sch.W c.1 ω l := by
        intro ω l; dsimp only [SecAggScheme.Sigma, A]
        rw [Finset.sum_union (Finset.disjoint_insert_right.mpr ⟨hvC, hBC.symm⟩),
            Finset.sum_insert hv_not_B, Finset.sum_coe_sort C (fun c => sch.W c ω l)]
        abel
      have hge := H2Cond_nonneg sch.dist (sch.Sigma B)
        (fun ω => (sch.YSet A B' hAcard hB'subA ω, (sch.W v ω, (sch.XAll ω, sch.D C ω, ZR ω))))
      have hc := H2Cond_pair_left sch.dist (sch.Sigma B) (sch.Sigma A)
        (fun ω => (sch.YSet A B' hAcard hB'subA ω, (sch.W v ω, (sch.XAll ω, sch.D C ω, ZR ω))))
      have hle := H2Cond_comp_left_le sch.dist (fun ω => (sch.Sigma B ω, sch.Sigma A ω)) Prod.fst
        (fun ω => (sch.YSet A B' hAcard hB'subA ω, (sch.W v ω, (sch.XAll ω, sch.D C ω, ZR ω))))
      change H2Cond sch.dist (sch.Sigma B) (fun ω => (sch.YSet A B' hAcard hB'subA ω, (sch.W v ω, (sch.XAll ω, sch.D C ω, ZR ω)))) ≤
        H2Cond sch.dist (fun ω => (sch.Sigma B ω, sch.Sigma A ω)) (fun ω => (sch.YSet A B' hAcard hB'subA ω, (sch.W v ω, (sch.XAll ω, sch.D C ω, ZR ω)))) at hle
      have hBA0 : H2Cond sch.dist (sch.Sigma B) (fun ω => (sch.Sigma A ω, (sch.YSet A B' hAcard hB'subA ω, (sch.W v ω, (sch.XAll ω, sch.D C ω, ZR ω))))) = 0 := by
        let subF : ((Fin sch.L → sch.F) × ((∀ k : ↥B', sch.YType A hAcard k.1) × ((Fin sch.L → sch.F) ×
            ((∀ k : Fin K, sch.XType k) × DType sch C × (∀ ed : ↥(EC.erase ev), sch.KeyType ed.1))))) → (Fin sch.L → sch.F) :=
          fun p l => p.1 l - p.2.2.1 l - ∑ c : ↥C, p.2.2.2.2.1.1 c l
        have hsub_eq : subF ∘ (fun ω => (sch.Sigma A ω, (sch.YSet A B' hAcard hB'subA ω, (sch.W v ω, (sch.XAll ω, sch.D C ω, ZR ω))))) =
            sch.Sigma B := funext fun ω => funext fun l => (hB_eq ω l).symm
        have hge' := H2Cond_nonneg sch.dist (sch.Sigma B)
          (fun ω => (sch.Sigma A ω, (sch.YSet A B' hAcard hB'subA ω, (sch.W v ω, (sch.XAll ω, sch.D C ω, ZR ω)))))
        have hle' := H2Cond_comp_right_le sch.dist (sch.Sigma B)
          (fun ω => (sch.Sigma A ω, (sch.YSet A B' hAcard hB'subA ω, (sch.W v ω, (sch.XAll ω, sch.D C ω, ZR ω))))) subF
        rw [hsub_eq] at hle'
        have hself : H2Cond sch.dist (sch.Sigma B) (sch.Sigma B) = 0 := by
          unfold H2Cond
          have h1 : H2 sch.dist (fun ω => (sch.Sigma B ω, sch.Sigma B ω)) = H2 sch.dist (sch.Sigma B) :=
            le_antisymm (H2_comp_le sch.dist (sch.Sigma B) (fun x => (x, x)))
              (H2_comp_le sch.dist (fun ω => (sch.Sigma B ω, sch.Sigma B ω)) Prod.fst)
          linarith
        linarith
      linarith
    -- Now `H2Cond (Sigma B) (XAll, D C, ZR) ≤ H2Cond (Sigma B) (W v, XAll, D C, ZR) + H2Cond (W v) (XAll, D C, ZR)`
    -- `≤ H2Cond (YSet A B') (W v, XAll, D C, ZR) + 0 ≤ ∑ k ∈ B', H2(Y k A) ≤ (U - T - 1) * R2 * L * log2 q`!
    have hstep1 := H2Cond_le_of_zero_pair sch.dist (sch.Sigma B) (sch.YSet A B' hAcard hB'subA)
      (fun ω => (sch.W v ω, (sch.XAll ω, sch.D C ω, ZR ω))) hdetB
    have hstep2 : H2Cond sch.dist (sch.Sigma B) (fun ω => (sch.XAll ω, sch.D C ω, ZR ω)) ≤
        H2Cond sch.dist (sch.Sigma B) (fun ω => (sch.W v ω, (sch.XAll ω, sch.D C ω, ZR ω))) := by
      have hc := H2Cond_pair_left sch.dist (sch.Sigma B) (sch.W v) (fun ω => (sch.XAll ω, sch.D C ω, ZR ω))
      have hle := H2Cond_comp_left_le sch.dist (fun ω => (sch.Sigma B ω, sch.W v ω)) Prod.fst (fun ω => (sch.XAll ω, sch.D C ω, ZR ω))
      change H2Cond sch.dist (sch.Sigma B) (fun ω => (sch.XAll ω, sch.D C ω, ZR ω)) ≤
        H2Cond sch.dist (fun ω => (sch.Sigma B ω, sch.W v ω)) (fun ω => (sch.XAll ω, sch.D C ω, ZR ω)) at hle
      linarith
    have hY_le : H2Cond sch.dist (sch.YSet A B' hAcard hB'subA) (fun ω => (sch.W v ω, (sch.XAll ω, sch.D C ω, ZR ω))) ≤
        ((U - T - 1 : ℕ) : ℝ) * R2 * (sch.L : ℝ) * log2 sch.q := by
      have h1 := H2Cond_le sch.dist (sch.YSet A B' hAcard hB'subA) (fun ω => (sch.W v ω, (sch.XAll ω, sch.D C ω, ZR ω)))
      have hsumY : H2 sch.dist (sch.YSet A B' hAcard hB'subA) ≤ ∑ k ∈ B', R2 * (sch.L : ℝ) * log2 sch.q := by
        have hgen : ∀ S : Finset (Fin K), (hS : S ⊆ A) →
            H2 sch.dist (sch.YSet A S hAcard hS) ≤ ∑ _k ∈ S, R2 * (sch.L : ℝ) * log2 sch.q := by
          intro S hS
          induction S using Finset.induction_on with
          | empty =>
            have hc := H2_le_log2_card sch.dist (sch.YSet A ∅ hAcard hS)
            have hcard : Fintype.card (∀ k : ↥(∅ : Finset (Fin K)), sch.YType A hAcard k.1) = 1 := by simp
            rw [hcard] at hc; simp [log2] at hc; simpa using hc
          | @insert x s hxs ih =>
            rw [Finset.sum_insert hxs]
            have hxA : x ∈ A := hS (Finset.mem_insert_self _ _)
            have hsA : s ⊆ A := Finset.Subset.trans (Finset.subset_insert _ _) hS
            have hbij : H2 sch.dist (sch.YSet A (insert x s) hAcard hS) =
                H2 sch.dist (fun ω => (sch.Y A hAcard x hxA ω, sch.YSet A s hAcard hsA ω)) :=
              H2_eq_of_bij sch.dist _ _
                { toFun := fun f => (f ⟨x, Finset.mem_insert_self _ _⟩, fun u => f ⟨u.1, Finset.mem_insert_of_mem u.2⟩)
                  invFun := fun q u => if h : u.1 = x then cast (congrArg (sch.YType A hAcard) h.symm) q.1
                    else q.2 ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left h⟩
                  left_inv := fun f => by
                    funext u; rcases u with ⟨u, hu⟩; dsimp
                    split_ifs with h
                    · subst h; rfl
                    · rfl
                  right_inv := fun ⟨a, b⟩ => by
                    refine Prod.ext (by simp) (funext fun u => ?_)
                    have hne : u.1 ≠ x := fun h => hxs (h ▸ u.2); simp [hne] } (fun _ => rfl)
            rw [hbij]
            have hc := H2Cond_le sch.dist (sch.Y A hAcard x hxA) (sch.YSet A s hAcard hsA)
            unfold H2Cond at hc
            have hYx := hach.2.2.1 A hAcard x hxA; unfold Hq at hYx
            have hYx1 := (div_le_iff₀ hLpos).mp hYx; have hYx2 := (div_le_iff₀ hqpos).mp hYx1
            have hih := ih hsA
            linarith
        exact hgen B' hB'subA
      simp only [Finset.sum_const, hB'card, nsmul_eq_mul] at hsumY
      linarith
    linarith
  -- Step 3: Build the `(n - 1)` subsets of `ev.1` whose sums determine `WSet ev.1`!
  let m := K - T - 1
  let d := U - T
  have hm_def : m = K - T - 1 := rfl
  have hd_def : d = U - T := rfl
  haveI : NeZero m := ⟨by omega⟩
  have hev_card : ev.1.card = m := by
    dsimp [ev]; rw [Finset.card_erase_of_mem hv, hHC_card]
  let e_enum : Fin m ≃ ↥ev.1 := (Fintype.equivFinOfCardEq (by simp [hev_card])).symm
  let u : Fin m → Fin K := fun t => (e_enum t).1
  have hu_in : ∀ t : Fin m, u t ∈ ev.1 := fun t => (e_enum t).2
  have hu_inj : Function.Injective u := fun a b h => e_enum.injective (Subtype.ext h)
  -- `B_0 = {u 0, ..., u (d - 1)}` (size `d`),
  -- for `t ∈ {0, ..., d - 2}`: `B_{t + 1} = B_0 \ {u t}` (size `d - 1`),
  -- for `t ∈ {d, ..., m - 1}`: `B_t = {u 0, ..., u (d - 3)} ∪ {u t}` (size `d - 1`).
  let B0 : Finset (Fin K) := (Finset.univ.filter fun j : Fin m => j.1 < d).image u
  have hB0_sub : B0 ⊆ ev.1 := fun x hx => by rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact hu_in j
  let Bfam : Fin m → Finset (Fin K) := fun t =>
    if t.1 = 0 then B0
    else if t.1 < d then B0.erase (u ⟨t.1 - 1, by omega⟩)
    else ((Finset.univ.filter fun j : Fin m => j.1 < d - 2).image u) ∪ {u t}
  -- Show each `Bfam t` admits a `(d - 1)`-subset `B' ⊆ Bfam t`, so `H2Cond (Sigma (Bfam t)) (XAll, D C, ZR) ≤ (d - 1) R2 L log2 q`!
  have hBfam_le : ∀ t : Fin m,
      H2Cond sch.dist (sch.Sigma (Bfam t)) (fun ω => (sch.XAll ω, sch.D C ω, ZR ω)) ≤
      ((U - T - 1 : ℕ) : ℝ) * R2 * (sch.L : ℝ) * log2 sch.q := by
    intro t
    have hcard_lt : ∀ r ≤ m, (Finset.univ.filter fun j : Fin m => j.1 < r).card = r := by
      intro r hr
      have hbij : (Finset.univ.filter fun j : Fin m => j.1 < r).card = (Finset.range r).card := by
        refine Finset.card_bij (fun j _ => j.1) (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun a _ b _ h => Fin.ext h)
          (fun k hk => ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      rw [hbij, Finset.card_range]
    dsimp only [Bfam]
    split_ifs with ht0 htd
    · let B' := B0.erase (u ⟨d - 1, by omega⟩)
      have hB'sub : B' ⊆ B0 := Finset.erase_subset _ _
      have hmem : u ⟨d - 1, by omega⟩ ∈ B0 := Finset.mem_image.mpr ⟨⟨d - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show d - 1 < d by omega⟩, rfl⟩
      have hB'card : B'.card = U - T - 1 := by
        rw [Finset.card_erase_of_mem hmem, Finset.card_image_of_injective _ hu_inj, hcard_lt d (by omega)]
      exact hSigmaB_le B0 B' hB0_sub hB'sub hB'card
    · have hmem : u ⟨t.1 - 1, by omega⟩ ∈ B0 := Finset.mem_image.mpr ⟨⟨t.1 - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show t.1 - 1 < d by omega⟩, rfl⟩
      have hcard : (B0.erase (u ⟨t.1 - 1, by omega⟩)).card = U - T - 1 := by
        rw [Finset.card_erase_of_mem hmem, Finset.card_image_of_injective _ hu_inj, hcard_lt d (by omega)]
      exact hSigmaB_le _ _ (Finset.Subset.trans (Finset.erase_subset _ _) hB0_sub) Finset.Subset.rfl hcard
    · have hsub : ((Finset.univ.filter fun j : Fin m => j.1 < d - 2).image u) ∪ {u t} ⊆ ev.1 := by
        refine Finset.union_subset (fun x hx => by rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩; exact hu_in j)
          (Finset.singleton_subset_iff.mpr (hu_in t))
      have hnot : u t ∉ (Finset.univ.filter fun j : Fin m => j.1 < d - 2).image u := by
        intro h; rcases Finset.mem_image.mp h with ⟨j, hj, heq⟩
        have hjt := hu_inj heq; have := (Finset.mem_filter.mp hj).2
        have : j.1 = t.1 := congrArg Fin.val hjt; omega
      have hcard : (((Finset.univ.filter fun j : Fin m => j.1 < d - 2).image u) ∪ {u t}).card = U - T - 1 := by
        rw [Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hnot,
            Finset.card_image_of_injective _ hu_inj, hcard_lt (d - 2) (by omega)]; omega
      exact hSigmaB_le _ _ hsub Finset.Subset.rfl hcard
  -- Show `(fun t => Sigma (Bfam t))` determines `WSet ev.1`!
  let SigAll (ω : sch.Omega) : Fin m → (Fin sch.L → sch.F) := fun t => sch.Sigma (Bfam t) ω
  have hdet_ev : H2Cond sch.dist (sch.WSet ev.1) (fun ω => (SigAll ω, (sch.XAll ω, sch.D C ω, ZR ω))) = 0 := by
    let recW : (Fin m → (Fin sch.L → sch.F)) → (↥ev.1 → Fin sch.L → sch.F) := fun s x l =>
      let idx := e_enum.symm x
      if h1 : idx.1 < d - 1 then s 0 l - s ⟨idx.1 + 1, by omega⟩ l
      else if h2 : idx.1 = d - 1 then
        s 0 l - ∑ j : Fin (d - 1), (s 0 l - s ⟨j.1 + 1, by omega⟩ l)
      else
        s idx l - ∑ j : Fin (d - 2), (s 0 l - s ⟨j.1 + 1, by omega⟩ l)
    have hrec : (fun p : ((Fin m → Fin sch.L → sch.F) × _) => recW p.1) ∘
        (fun ω => (SigAll ω, (sch.XAll ω, sch.D C ω, ZR ω))) = sch.WSet ev.1 := by
      funext ω x l
      dsimp only [Function.comp_apply, recW, SigAll, SecAggScheme.WSet]
      set idx := e_enum.symm x with hidx_def
      have hx_eq : x.1 = u idx := by simp [u, idx]
      have hdm : d ≤ m := by omega
      have hdiff : ∀ (j : ℕ) (hj : j < d - 1),
          sch.Sigma (Bfam 0) ω l - sch.Sigma (Bfam ⟨j + 1, by omega⟩) ω l = sch.W (u ⟨j, by omega⟩) ω l := by
        intro j hj
        have h0 : Bfam 0 = B0 := by simp [Bfam]
        have h1 : Bfam ⟨j + 1, by omega⟩ = B0.erase (u ⟨j, by omega⟩) := by
          dsimp only [Bfam]
          rw [if_neg (by omega), if_pos (by omega)]
          have : (⟨j + 1 - 1, by omega⟩ : Fin m) = ⟨j, by omega⟩ := Fin.ext (Nat.add_sub_cancel j 1)
          rw [this]
        have hmem : u ⟨j, Nat.lt_of_lt_of_le (Nat.lt_of_lt_pred hj) hdm⟩ ∈ B0 := Finset.mem_image.mpr ⟨⟨j, Nat.lt_of_lt_of_le (Nat.lt_of_lt_pred hj) hdm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show j < d from Nat.lt_of_lt_pred hj⟩, rfl⟩
        rw [h0, h1]; dsimp [SecAggScheme.Sigma]
        rw [← Finset.add_sum_erase B0 (fun k => sch.W k ω l) hmem]; ring
      split_ifs with h1 h2
      · rw [hdiff idx.1 h1, ← hx_eq]
      · have hsum1 : ∑ j : Fin (d - 1), (sch.Sigma (Bfam 0) ω l - sch.Sigma (Bfam ⟨j.1 + 1, by omega⟩) ω l) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < d - 1), sch.W (u j) ω l := by
          trans ∑ j : Fin (d - 1), sch.W (u ⟨j.1, by omega⟩) ω l
          · exact Finset.sum_congr rfl fun j _ => hdiff j.1 j.2
          · refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩)
              (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
              (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun b hb => ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun _ _ => rfl)
        rw [hsum1]
        have h0 : Bfam 0 = B0 := by simp [Bfam]
        rw [h0]; dsimp [SecAggScheme.Sigma, B0]
        rw [Finset.sum_image (fun a _ b _ h => hu_inj h)]
        have hsplit : (Finset.univ.filter fun j : Fin m => j.1 < d) =
            insert idx (Finset.univ.filter fun j : Fin m => j.1 < d - 1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hj
            by_cases hlt : j.1 < d - 1
            · exact Or.inr hlt
            · exact Or.inl (Fin.ext (by omega))
          · rintro (rfl | hj)
            · omega
            · omega
        have hnot : idx ∉ Finset.univ.filter (fun j : Fin m => j.1 < d - 1) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hsplit, Finset.sum_insert hnot, ← hx_eq]; ring
      · have hsum1 : ∑ j : Fin (d - 2), (sch.Sigma (Bfam 0) ω l - sch.Sigma (Bfam ⟨j.1 + 1, by omega⟩) ω l) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.1 < d - 2), sch.W (u j) ω l := by
          trans ∑ j : Fin (d - 2), sch.W (u ⟨j.1, by omega⟩) ω l
          · exact Finset.sum_congr rfl fun j _ => hdiff j.1 (by omega)
          · refine Finset.sum_bij (fun j _ => ⟨j.1, by omega⟩)
              (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
              (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun b hb => ⟨⟨b.1, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              (fun _ _ => rfl)
        rw [hsum1]
        have hidx_eq : Bfam idx = ((Finset.univ.filter fun j : Fin m => j.1 < d - 2).image u) ∪ {u idx} := by
          dsimp only [Bfam]; rw [if_neg (by omega), if_neg (by omega)]
        rw [hidx_eq]; dsimp [SecAggScheme.Sigma]
        have hnot : u idx ∉ (Finset.univ.filter fun j : Fin m => j.1 < d - 2).image u := by
          intro h; rcases Finset.mem_image.mp h with ⟨j, hj, heq⟩
          have hji : j.1 = idx.1 := congrArg Fin.val (hu_inj heq)
          have := (Finset.mem_filter.mp hj).2; omega
        rw [Finset.union_comm, Finset.singleton_union, Finset.sum_insert hnot,
            Finset.sum_image (fun a _ b _ h => hu_inj h), ← hx_eq]; ring
    have hge := H2Cond_nonneg sch.dist (sch.WSet ev.1) (fun ω => (SigAll ω, (sch.XAll ω, sch.D C ω, ZR ω)))
    have hle := H2Cond_comp_right_le sch.dist (sch.WSet ev.1) (fun ω => (SigAll ω, (sch.XAll ω, sch.D C ω, ZR ω))) (fun p => recW p.1)
    rw [hrec] at hle
    have hself : H2Cond sch.dist (sch.WSet ev.1) (sch.WSet ev.1) = 0 := by
      unfold H2Cond
      have h1 : H2 sch.dist (fun ω => (sch.WSet ev.1 ω, sch.WSet ev.1 ω)) = H2 sch.dist (sch.WSet ev.1) :=
        le_antisymm (H2_comp_le sch.dist (sch.WSet ev.1) (fun x => (x, x)))
          (H2_comp_le sch.dist (fun ω => (sch.WSet ev.1 ω, sch.WSet ev.1 ω)) Prod.fst)
      linarith
    linarith
  -- Bound `H2Cond (WSet HC) (ZR, XAll, D C)` by `H2Cond (W v) (...) + H2Cond (WSet ev.1) (...) ≤ 0 + ∑ t, H2Cond (Sigma (Bfam t)) (...)`!
  have hHC_eq : HC = insert v ev.1 := (Finset.insert_erase hv).symm
  have hWHC_le : H2Cond sch.dist (sch.WSet HC) (fun ω => (ZR ω, (sch.XAll ω, sch.D C ω))) ≤
      ((K - T - 1 : ℕ) : ℝ) * (((U - T - 1 : ℕ) : ℝ) * R2 * (sch.L : ℝ) * log2 sch.q) := by
    have hre : H2Cond sch.dist (sch.WSet HC) (fun ω => (ZR ω, (sch.XAll ω, sch.D C ω))) =
        H2Cond sch.dist (sch.WSet HC) (fun ω => (sch.XAll ω, sch.D C ω, ZR ω)) :=
      H2Cond_eq_of_bij sch.dist (sch.WSet HC) _ _
        (fun p => (p.2.1, p.2.2, p.1)) (fun q => (q.2.2, (q.1, q.2.1))) rfl rfl
    rw [hre]
    have hbij : H2Cond sch.dist (sch.WSet HC) (fun ω => (sch.XAll ω, sch.D C ω, ZR ω)) =
        H2Cond sch.dist (fun ω => (sch.W v ω, sch.WSet ev.1 ω)) (fun ω => (sch.XAll ω, sch.D C ω, ZR ω)) :=
      H2Cond_left_eq_of_bij sch.dist (sch.WSet HC) (fun ω => (sch.W v ω, sch.WSet ev.1 ω)) _
        (fun f => (f ⟨v, hv⟩, fun x => f ⟨x.1, hHC_eq ▸ Finset.mem_insert_of_mem x.2⟩))
        (fun q x => if h : x.1 = v then q.1 else q.2 ⟨x.1, (Finset.mem_insert.mp (hHC_eq ▸ x.2)).resolve_left h⟩) rfl
        (by
          funext ω x; rcases x with ⟨x, hx⟩; dsimp only [Function.comp_apply, SecAggScheme.WSet]
          change (if h : x = v then sch.W v ω else sch.W x ω) = sch.W x ω
          split_ifs with h
          · subst h; rfl
          · rfl)
    rw [hbij, H2Cond_pair_left]
    have h1 := H2Cond_le_drop_right sch.dist (sch.W v) (sch.WSet ev.1) (fun ω => (sch.XAll ω, sch.D C ω, ZR ω))
    have h2 := H2Cond_le_of_zero_pair sch.dist (sch.WSet ev.1) SigAll (fun ω => (sch.XAll ω, sch.D C ω, ZR ω)) hdet_ev
    have h3 : H2Cond sch.dist SigAll (fun ω => (sch.XAll ω, sch.D C ω, ZR ω)) ≤
        ∑ t : Fin m, H2Cond sch.dist (sch.Sigma (Bfam t)) (fun ω => (sch.XAll ω, sch.D C ω, ZR ω)) := by
      have hgen : ∀ S : Finset (Fin m),
          H2Cond sch.dist (fun ω (t : ↥S) => SigAll ω t.1) (fun ω => (sch.XAll ω, sch.D C ω, ZR ω)) ≤
          ∑ t ∈ S, H2Cond sch.dist (sch.Sigma (Bfam t)) (fun ω => (sch.XAll ω, sch.D C ω, ZR ω)) := by
        intro S
        induction S using Finset.induction_on with
        | empty =>
          have ha := H2Cond_nonneg sch.dist (fun ω (t : ↥(∅ : Finset (Fin m))) => SigAll ω t.1) (fun ω => (sch.XAll ω, sch.D C ω, ZR ω))
          have hb := H2Cond_le sch.dist (fun ω (t : ↥(∅ : Finset (Fin m))) => SigAll ω t.1) (fun ω => (sch.XAll ω, sch.D C ω, ZR ω))
          have hc := H2_le_log2_card sch.dist (fun ω (t : ↥(∅ : Finset (Fin m))) => SigAll ω t.1)
          have hcard : Fintype.card (↥(∅ : Finset (Fin m)) → Fin sch.L → sch.F) = 1 := by simp
          rw [hcard] at hc; simp [log2] at hc; simp; linarith
        | @insert x s hxs ih =>
          rw [Finset.sum_insert hxs]
          have hbij' : H2Cond sch.dist (fun ω (t : ↥(insert x s)) => SigAll ω t.1) (fun ω => (sch.XAll ω, sch.D C ω, ZR ω)) =
              H2Cond sch.dist (fun ω => (sch.Sigma (Bfam x) ω, fun (t : ↥s) => SigAll ω t.1)) (fun ω => (sch.XAll ω, sch.D C ω, ZR ω)) :=
            H2Cond_left_eq_of_bij sch.dist _ _ _
              (fun f => (f ⟨x, Finset.mem_insert_self _ _⟩, fun t => f ⟨t.1, Finset.mem_insert_of_mem t.2⟩))
              (fun q t => if h : t.1 = x then q.1 else q.2 ⟨t.1, (Finset.mem_insert.mp t.2).resolve_left h⟩) rfl
              (by funext ω t; rcases t with ⟨t, ht⟩; dsimp only [Function.comp_apply, SigAll]
                  change (if h : t = x then sch.Sigma (Bfam x) ω else sch.Sigma (Bfam t) ω) = sch.Sigma (Bfam t) ω
                  split_ifs with h
                  · subst h; rfl
                  · rfl)
          rw [hbij', H2Cond_pair_left]
          have hdrop := H2Cond_le_drop_right sch.dist (sch.Sigma (Bfam x)) (fun ω (t : ↥s) => SigAll ω t.1)
            (fun ω => (sch.XAll ω, sch.D C ω, ZR ω))
          linarith
      have hfull := hgen Finset.univ
      have hbij_u : H2Cond sch.dist SigAll (fun ω => (sch.XAll ω, sch.D C ω, ZR ω)) =
          H2Cond sch.dist (fun ω (t : ↥(Finset.univ : Finset (Fin m))) => SigAll ω t.1) (fun ω => (sch.XAll ω, sch.D C ω, ZR ω)) :=
        H2Cond_left_eq_of_bij sch.dist _ _ _ (fun f t => f t.1) (fun g t => g ⟨t, Finset.mem_univ _⟩) rfl rfl
      linarith
    have hsum_le : ∑ t : Fin m, H2Cond sch.dist (sch.Sigma (Bfam t)) (fun ω => (sch.XAll ω, sch.D C ω, ZR ω)) ≤
        (m : ℝ) * (((U - T - 1 : ℕ) : ℝ) * R2 * (sch.L : ℝ) * log2 sch.q) := by
      calc ∑ t : Fin m, H2Cond sch.dist (sch.Sigma (Bfam t)) (fun ω => (sch.XAll ω, sch.D C ω, ZR ω))
          ≤ ∑ _t : Fin m, ((U - T - 1 : ℕ) : ℝ) * R2 * (sch.L : ℝ) * log2 sch.q := Finset.sum_le_sum fun t _ => hBfam_le t
        _ = (m : ℝ) * (((U - T - 1 : ℕ) : ℝ) * R2 * (sch.L : ℝ) * log2 sch.q) := by simp
    linarith
  have hRe_sum : ∑ e ∈ EC.erase ev, H2 sch.dist (sch.Z e) ≤
      (∑ e ∈ EC.erase ev, Re e) * ((sch.L : ℝ) * log2 sch.q) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun e _ => ?_
    have hre := hach.2.2.2 e; unfold Hq at hre
    have h1 := (div_le_iff₀ hLpos).mp hre; have h2 := (div_le_iff₀ hqpos).mp h1; linarith
  have hLq_pos : 0 < (sch.L : ℝ) * log2 sch.q := mul_pos hLpos hqpos
  nlinarith

end RadoConverses

/-! ### 3. Theorem 5, Part 5: Explicit `F_2` Counterexample on `K_4^{(3)}` at `(4, 3, 0)` -/

section RadoF2Counterexample

/-- Helper: the 4 edges of `K_4^{(3)}`, indexed by the missing vertex `i : Fin 4` (`e_i = univ.erase i`). -/
def k43Edge (i : Fin 4) : ↥(Hypergraph.completeUniform 4 3 (by norm_num)).edges :=
  ⟨Finset.univ.erase i, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]⟩⟩

/-- Key dimensions `(1, 0, 5, 6)` for `(e_0, e_1, e_2, e_3)` in Appendix B.2. -/
def radoF2KeyDim : ↥(Hypergraph.completeUniform 4 3 (by norm_num)).edges → ℕ := fun e =>
  if e = k43Edge 0 then 1
  else if e = k43Edge 1 then 0
  else if e = k43Edge 2 then 5
  else 6

/-- Explicit `L = 3` deterministic linear scheme over `ZMod 2` on `K_4^{(3)}` at `(4, 3, 0)`
    (Appendix B.2) achieving `(R1, R2) = (1, 1/3)` with edge budgets `(1/3, 0, 5/3, 2)`. -/
def radoF2LinearScheme : LinearSecAgg (ZMod 2) (Hypergraph.completeUniform 4 3 (by norm_num)) 3 0 where
  L := 3
  hL := by norm_num
  xDim := fun _ => 3
  yDim := fun _ _ _ => 1
  keyDim := radoF2KeyDim
  enc1 := fun i w z =>
    match i, z with
    | 0, z =>
      let k30 := z ⟨k43Edge 2, by decide⟩ ⟨0, by decide⟩
      let b01 := z ⟨k43Edge 2, by decide⟩ ⟨1, by decide⟩
      let b02 := z ⟨k43Edge 2, by decide⟩ ⟨3, by decide⟩
      let a00 := z ⟨k43Edge 3, by decide⟩ ⟨0, by decide⟩
      let a01 := z ⟨k43Edge 3, by decide⟩ ⟨3, by decide⟩
      let k22 := z ⟨k43Edge 3, by decide⟩ ⟨5, by decide⟩
      ![w 0 + a00 + k30, w 1 + a01 + b01, w 2 + k22 + b02]
    | 1, z =>
      let k30 := z ⟨k43Edge 2, by decide⟩ ⟨0, by decide⟩
      let b11 := z ⟨k43Edge 2, by decide⟩ ⟨2, by decide⟩
      let b12 := z ⟨k43Edge 2, by decide⟩ ⟨4, by decide⟩
      let a10 := z ⟨k43Edge 3, by decide⟩ ⟨1, by decide⟩
      let a11 := z ⟨k43Edge 3, by decide⟩ ⟨4, by decide⟩
      let k22 := z ⟨k43Edge 3, by decide⟩ ⟨5, by decide⟩
      ![w 0 + a10 + k30, w 1 + a11 + b11, w 2 + k22 + b12]
    | 2, z =>
      let z0  := z ⟨k43Edge 0, by decide⟩ ⟨0, by decide⟩
      let a00 := z ⟨k43Edge 3, by decide⟩ ⟨0, by decide⟩
      let a10 := z ⟨k43Edge 3, by decide⟩ ⟨1, by decide⟩
      let k20 := z ⟨k43Edge 3, by decide⟩ ⟨2, by decide⟩
      let a01 := z ⟨k43Edge 3, by decide⟩ ⟨3, by decide⟩
      let a11 := z ⟨k43Edge 3, by decide⟩ ⟨4, by decide⟩
      let k22 := z ⟨k43Edge 3, by decide⟩ ⟨5, by decide⟩
      let A21 := a00 + a10 + k20 + a01 + a11 + k22
      ![w 0 + k20 + z0, w 1 + A21, w 2 + k22]
    | 3, z =>
      let k30 := z ⟨k43Edge 2, by decide⟩ ⟨0, by decide⟩
      let b01 := z ⟨k43Edge 2, by decide⟩ ⟨1, by decide⟩
      let b11 := z ⟨k43Edge 2, by decide⟩ ⟨2, by decide⟩
      ![w 0 + k30, w 1 + b01 + b11, w 2 + b01]
  enc1_add := by
    intro i w1 w2 z1 z2
    fin_cases i <;> (funext r; fin_cases r <;> (dsimp; (try simp only [Pi.add_apply]); ring))
  enc2 := fun A _ k _ _ z =>
    if A = Finset.univ.erase 3 then -- A = {0, 1, 2}
      match k, z with
      | 0, z =>
        let b01 := z ⟨k43Edge 2, by decide⟩ ⟨1, by decide⟩
        let b11 := z ⟨k43Edge 2, by decide⟩ ⟨2, by decide⟩
        let a00 := z ⟨k43Edge 3, by decide⟩ ⟨0, by decide⟩
        let a10 := z ⟨k43Edge 3, by decide⟩ ⟨1, by decide⟩
        let k20 := z ⟨k43Edge 3, by decide⟩ ⟨2, by decide⟩
        let a01 := z ⟨k43Edge 3, by decide⟩ ⟨3, by decide⟩
        let a11 := z ⟨k43Edge 3, by decide⟩ ⟨4, by decide⟩
        let k22 := z ⟨k43Edge 3, by decide⟩ ⟨5, by decide⟩
        ![a00 + a10 + k20 + k22 + b01 + b11]
      | 1, z =>
        let b02 := z ⟨k43Edge 2, by decide⟩ ⟨3, by decide⟩
        let b12 := z ⟨k43Edge 2, by decide⟩ ⟨4, by decide⟩
        let k22 := z ⟨k43Edge 3, by decide⟩ ⟨5, by decide⟩
        ![k22 + b02 + b12]
      | 2, z =>
        let z0  := z ⟨k43Edge 0, by decide⟩ ⟨0, by decide⟩
        let a00 := z ⟨k43Edge 3, by decide⟩ ⟨0, by decide⟩
        let a10 := z ⟨k43Edge 3, by decide⟩ ⟨1, by decide⟩
        let k20 := z ⟨k43Edge 3, by decide⟩ ⟨2, by decide⟩
        ![a00 + a10 + k20 + z0]
      | 3, _ => ![0]
    else if A = Finset.univ.erase 2 then -- A = {0, 1, 3}
      match k, z with
      | 0, z =>
        let k30 := z ⟨k43Edge 2, by decide⟩ ⟨0, by decide⟩
        let a00 := z ⟨k43Edge 3, by decide⟩ ⟨0, by decide⟩
        let a10 := z ⟨k43Edge 3, by decide⟩ ⟨1, by decide⟩
        ![a00 + a10 + k30]
      | 1, z =>
        let a01 := z ⟨k43Edge 3, by decide⟩ ⟨3, by decide⟩
        let a11 := z ⟨k43Edge 3, by decide⟩ ⟨4, by decide⟩
        ![a01 + a11]
      | 3, z =>
        let b01 := z ⟨k43Edge 2, by decide⟩ ⟨1, by decide⟩
        let b02 := z ⟨k43Edge 2, by decide⟩ ⟨3, by decide⟩
        let b12 := z ⟨k43Edge 2, by decide⟩ ⟨4, by decide⟩
        ![b02 + b12 + b01]
      | 2, _ => ![0]
    else if A = Finset.univ.erase 1 then -- A = {0, 2, 3}
      match k, z with
      | 0, z =>
        let b11 := z ⟨k43Edge 2, by decide⟩ ⟨2, by decide⟩
        let a00 := z ⟨k43Edge 3, by decide⟩ ⟨0, by decide⟩
        let a10 := z ⟨k43Edge 3, by decide⟩ ⟨1, by decide⟩
        let k20 := z ⟨k43Edge 3, by decide⟩ ⟨2, by decide⟩
        let a11 := z ⟨k43Edge 3, by decide⟩ ⟨4, by decide⟩
        let k22 := z ⟨k43Edge 3, by decide⟩ ⟨5, by decide⟩
        ![a00 + a10 + k20 + a11 + k22 + b11]
      | 2, z =>
        let z0  := z ⟨k43Edge 0, by decide⟩ ⟨0, by decide⟩
        let a00 := z ⟨k43Edge 3, by decide⟩ ⟨0, by decide⟩
        let k20 := z ⟨k43Edge 3, by decide⟩ ⟨2, by decide⟩
        ![a00 + k20 + z0]
      | 3, z =>
        let b01 := z ⟨k43Edge 2, by decide⟩ ⟨1, by decide⟩
        let b02 := z ⟨k43Edge 2, by decide⟩ ⟨3, by decide⟩
        ![b02 + b01]
      | 1, _ => ![0]
    else if A = Finset.univ.erase 0 then -- A = {1, 2, 3}
      match k, z with
      | 1, z =>
        let b01 := z ⟨k43Edge 2, by decide⟩ ⟨1, by decide⟩
        let a00 := z ⟨k43Edge 3, by decide⟩ ⟨0, by decide⟩
        let a10 := z ⟨k43Edge 3, by decide⟩ ⟨1, by decide⟩
        let k20 := z ⟨k43Edge 3, by decide⟩ ⟨2, by decide⟩
        let a01 := z ⟨k43Edge 3, by decide⟩ ⟨3, by decide⟩
        let k22 := z ⟨k43Edge 3, by decide⟩ ⟨5, by decide⟩
        ![a00 + a10 + k20 + a01 + k22 + b01]
      | 2, z =>
        let z0  := z ⟨k43Edge 0, by decide⟩ ⟨0, by decide⟩
        let a10 := z ⟨k43Edge 3, by decide⟩ ⟨1, by decide⟩
        let k20 := z ⟨k43Edge 3, by decide⟩ ⟨2, by decide⟩
        ![a10 + k20 + z0]
      | 3, z =>
        let b01 := z ⟨k43Edge 2, by decide⟩ ⟨1, by decide⟩
        let b12 := z ⟨k43Edge 2, by decide⟩ ⟨4, by decide⟩
        ![b12 + b01]
      | 0, _ => ![0]
    else -- A = univ = {0, 1, 2, 3}
      match k, z with
      | 0, z =>
        let b01 := z ⟨k43Edge 2, by decide⟩ ⟨1, by decide⟩
        let b02 := z ⟨k43Edge 2, by decide⟩ ⟨3, by decide⟩
        let b12 := z ⟨k43Edge 2, by decide⟩ ⟨4, by decide⟩
        let k22 := z ⟨k43Edge 3, by decide⟩ ⟨5, by decide⟩
        ![k22 + b02 + b12 + b01]
      | 1, z =>
        let z0  := z ⟨k43Edge 0, by decide⟩ ⟨0, by decide⟩
        let k30 := z ⟨k43Edge 2, by decide⟩ ⟨0, by decide⟩
        let a00 := z ⟨k43Edge 3, by decide⟩ ⟨0, by decide⟩
        let a10 := z ⟨k43Edge 3, by decide⟩ ⟨1, by decide⟩
        let k20 := z ⟨k43Edge 3, by decide⟩ ⟨2, by decide⟩
        ![a00 + a10 + k20 + k30 + z0]
      | 2, z =>
        let a00 := z ⟨k43Edge 3, by decide⟩ ⟨0, by decide⟩
        let a10 := z ⟨k43Edge 3, by decide⟩ ⟨1, by decide⟩
        let k20 := z ⟨k43Edge 3, by decide⟩ ⟨2, by decide⟩
        let k22 := z ⟨k43Edge 3, by decide⟩ ⟨5, by decide⟩
        ![a00 + a10 + k20 + k22]
      | 3, z =>
        let z0  := z ⟨k43Edge 0, by decide⟩ ⟨0, by decide⟩
        let k30 := z ⟨k43Edge 2, by decide⟩ ⟨0, by decide⟩
        let b01 := z ⟨k43Edge 2, by decide⟩ ⟨1, by decide⟩
        let b02 := z ⟨k43Edge 2, by decide⟩ ⟨3, by decide⟩
        let b12 := z ⟨k43Edge 2, by decide⟩ ⟨4, by decide⟩
        ![k30 + b02 + b12 + b01 + z0]
  enc2_add := by
    intro A hA k hk w1 w2 z1 z2
    split_ifs <;> (fin_cases k <;> (funext r; fin_cases r <;> (dsimp; (try simp only [Pi.add_apply]); ring)))

/-- **Theorem 5, Part 5 (Failure witness at `d = 3, S = K - U + 2`):**
    On `K_4^{(3)}` at `(4, 3, 0)`, the explicit `L = 3` linear scheme over `ZMod 2` achieves
    `(R1, R2) = (1, 1/3)` with edge budgets `(1/3, 0, 5/3, 2)` (total key rate `4`), strictly
    violating Rado's facet `Re (k43Edge 0) + Re (k43Edge 1) ≥ 2/3` over any field `F` with
    injective evaluation points `a : Fin 4 → Fˣ`. -/
theorem thm_rado_f2_counterexample :
    let Re : ↥(Hypergraph.completeUniform 4 3 (by norm_num)).edges → ℝ := fun e =>
      if e = k43Edge 0 then 1 / 3
      else if e = k43Edge 1 then 0
      else if e = k43Edge 2 then 5 / 3
      else 2
    radoF2LinearScheme.toSecAggScheme.AchievesRates 1 (1 / 3) Re ∧
    Re (k43Edge 0) + Re (k43Edge 1) < 2 / 3 ∧
    ∀ {F : Type*} [Field F] (a : Fin 4 → Fˣ), Function.Injective a →
      Re ∉ radoPolytope (Hypergraph.completeUniform 4 3 (Nat.le_add_left 1 2)) 3 0 a := by
  classical
  intro Re
  -- Helper: classify all `A : Finset (Fin 4)` with `3 ≤ A.card`:
  have hA_cases : ∀ A : Finset (Fin 4), 3 ≤ A.card →
      A = Finset.univ.erase 3 ∨ A = Finset.univ.erase 2 ∨ A = Finset.univ.erase 1 ∨
      A = Finset.univ.erase 0 ∨ A = Finset.univ := by
    intro A hA
    by_cases h4 : A.card = 4
    · right; right; right; right; exact Finset.eq_univ_of_card A (by simpa using h4)
    · have h3 : A.card = 3 := by
        have := Finset.card_le_univ A; simp at this; omega
      have hne : (Finset.univ \ A).Nonempty := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp [h3])
      rcases hne with ⟨d, hd⟩
      have hdA : d ∉ A := (Finset.mem_sdiff.mp hd).2
      have hsub : A ⊆ Finset.univ.erase d := fun x hx => Finset.mem_erase.mpr ⟨fun h => hdA (h ▸ hx), Finset.mem_univ _⟩
      have hAeq : A = Finset.univ.erase d := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp [h3])
      fin_cases d
      · exact Or.inr (Or.inr (Or.inr (Or.inl hAeq)))
      · exact Or.inr (Or.inr (Or.inl hAeq))
      · exact Or.inr (Or.inl hAeq)
      · exact Or.inl hAeq
  -- 1. Decodability via `LinearSecAgg.isDecodable_of_kernel`:
  have hdec : radoF2LinearScheme.toSecAggScheme.IsDecodable := by
    apply radoF2LinearScheme.isDecodable_of_kernel
    intro A U2 hA hsub hU2 w z hX hY l
    change Fin 4 → Fin 3 → ZMod 2 at w
    change (e : ↥(Hypergraph.completeUniform 4 3 (by norm_num)).edges) → Fin (radoF2KeyDim e) → ZMod 2 at z
    change Fin 3 at l
    -- Extract the 12 scalar keys cleanly:
    let z0  := z (k43Edge 0) ⟨0, by decide⟩
    let k30 := z (k43Edge 2) ⟨0, by decide⟩
    let b01 := z (k43Edge 2) ⟨1, by decide⟩
    let b11 := z (k43Edge 2) ⟨2, by decide⟩
    let b02 := z (k43Edge 2) ⟨3, by decide⟩
    let b12 := z (k43Edge 2) ⟨4, by decide⟩
    let a00 := z (k43Edge 3) ⟨0, by decide⟩
    let a10 := z (k43Edge 3) ⟨1, by decide⟩
    let k20 := z (k43Edge 3) ⟨2, by decide⟩
    let a01 := z (k43Edge 3) ⟨3, by decide⟩
    let a11 := z (k43Edge 3) ⟨4, by decide⟩
    let k22 := z (k43Edge 3) ⟨5, by decide⟩
    have hchar2 : ∀ x : ZMod 2, x + x = 0 := by decide
    rcases hA_cases A hA with rfl | rfl | rfl | rfl | rfl
    · -- A = {0, 1, 2} = U2
      have hU2eq : U2 = Finset.univ.erase 3 := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
      subst hU2eq
      have hx0 := hX 0 (by decide); have hx1 := hX 1 (by decide); have hx2 := hX 2 (by decide)
      have hy0 := congrFun (hY 0 (by decide)) (0 : Fin 1); have hy1 := congrFun (hY 1 (by decide)) (0 : Fin 1); have hy2 := congrFun (hY 2 (by decide)) (0 : Fin 1)
      have hx0_0 := congrFun hx0 (0 : Fin 3); have hx0_1 := congrFun hx0 (1 : Fin 3); have hx0_2 := congrFun hx0 (2 : Fin 3)
      have hx1_0 := congrFun hx1 (0 : Fin 3); have hx1_1 := congrFun hx1 (1 : Fin 3); have hx1_2 := congrFun hx1 (2 : Fin 3)
      have hx2_0 := congrFun hx2 (0 : Fin 3); have hx2_1 := congrFun hx2 (1 : Fin 3); have hx2_2 := congrFun hx2 (2 : Fin 3)
      simp only [radoF2LinearScheme, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.head_cons, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.isValue, ↓reduceIte] at hx0_0 hx0_1 hx0_2 hx1_0 hx1_1 hx1_2 hx2_0 hx2_1 hx2_2 hy0 hy1 hy2
      rw [show (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} by decide]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 2 by decide,
        or_self, not_false_eq_true]
      fin_cases l
      · have hsum : (w 0 0 + a00 + k30) + (w 1 0 + a10 + k30) + (w 2 0 + k20 + z0) + (a00 + a10 + k20 + z0) = 0 := by
          rw [show w 0 0 + a00 + k30 = 0 from hx0_0, show w 1 0 + a10 + k30 = 0 from hx1_0,
              show w 2 0 + k20 + z0 = 0 from hx2_0, show a00 + a10 + k20 + z0 = 0 from hy2]; simp
        change w 0 0 + (w 1 0 + w 2 0) = 0
        linear_combination hsum - hchar2 a00 - hchar2 a10 - hchar2 k30 - hchar2 k20 - hchar2 z0
      · have hsum : (w 0 1 + a01 + b01) + (w 1 1 + a11 + b11) + (w 2 1 + (a00 + a10 + k20 + a01 + a11 + k22)) +
            (a00 + a10 + k20 + k22 + b01 + b11) = 0 := by
          rw [show w 0 1 + a01 + b01 = 0 from hx0_1, show w 1 1 + a11 + b11 = 0 from hx1_1,
              show w 2 1 + (a00 + a10 + k20 + a01 + a11 + k22) = 0 from hx2_1,
              show a00 + a10 + k20 + k22 + b01 + b11 = 0 from hy0]; simp
        change w 0 1 + (w 1 1 + w 2 1) = 0
        linear_combination hsum - hchar2 a00 - hchar2 a10 - hchar2 k20 - hchar2 a01 - hchar2 a11 - hchar2 k22 - hchar2 b01 - hchar2 b11
      · have hsum : (w 0 2 + k22 + b02) + (w 1 2 + k22 + b12) + (w 2 2 + k22) + (k22 + b02 + b12) = 0 := by
          rw [show w 0 2 + k22 + b02 = 0 from hx0_2, show w 1 2 + k22 + b12 = 0 from hx1_2,
              show w 2 2 + k22 = 0 from hx2_2, show k22 + b02 + b12 = 0 from hy1]; simp
        change w 0 2 + (w 1 2 + w 2 2) = 0
        linear_combination hsum - hchar2 k22 - hchar2 k22 - hchar2 b02 - hchar2 b12
    · -- A = {0, 1, 3} = U2
      have hU2eq : U2 = Finset.univ.erase 2 := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
      subst hU2eq
      have hx0 := hX 0 (by decide); have hx1 := hX 1 (by decide); have hx3 := hX 3 (by decide)
      have hy0 := congrFun (hY 0 (by decide)) (0 : Fin 1); have hy1 := congrFun (hY 1 (by decide)) (0 : Fin 1); have hy3 := congrFun (hY 3 (by decide)) (0 : Fin 1)
      have hx0_0 := congrFun hx0 (0 : Fin 3); have hx0_1 := congrFun hx0 (1 : Fin 3); have hx0_2 := congrFun hx0 (2 : Fin 3)
      have hx1_0 := congrFun hx1 (0 : Fin 3); have hx1_1 := congrFun hx1 (1 : Fin 3); have hx1_2 := congrFun hx1 (2 : Fin 3)
      have hx3_0 := congrFun hx3 (0 : Fin 3); have hx3_1 := congrFun hx3 (1 : Fin 3); have hx3_2 := congrFun hx3 (2 : Fin 3)
      simp only [radoF2LinearScheme, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.head_cons, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.isValue, show (Finset.univ.erase (2 : Fin 4) = Finset.univ.erase 3) = False by decide, ↓reduceIte] at hx0_0 hx0_1 hx0_2 hx1_0 hx1_1 hx1_2 hx3_0 hx3_1 hx3_2 hy0 hy1 hy3
      rw [show (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} by decide]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
        or_self, not_false_eq_true]
      fin_cases l
      · have hsum : (w 0 0 + a00 + k30) + (w 1 0 + a10 + k30) + (w 3 0 + k30) + (a00 + a10 + k30) = 0 := by
          rw [show w 0 0 + a00 + k30 = 0 from hx0_0, show w 1 0 + a10 + k30 = 0 from hx1_0,
              show w 3 0 + k30 = 0 from hx3_0, show a00 + a10 + k30 = 0 from hy0]; simp
        change w 0 0 + (w 1 0 + w 3 0) = 0
        linear_combination hsum - hchar2 a00 - hchar2 a10 - hchar2 k30 - hchar2 k30
      · have hsum : (w 0 1 + a01 + b01) + (w 1 1 + a11 + b11) + (w 3 1 + b01 + b11) + (a01 + a11) = 0 := by
          rw [show w 0 1 + a01 + b01 = 0 from hx0_1, show w 1 1 + a11 + b11 = 0 from hx1_1,
              show w 3 1 + b01 + b11 = 0 from hx3_1, show a01 + a11 = 0 from hy1]; simp
        change w 0 1 + (w 1 1 + w 3 1) = 0
        linear_combination hsum - hchar2 a01 - hchar2 a11 - hchar2 b01 - hchar2 b11
      · have hsum : (w 0 2 + k22 + b02) + (w 1 2 + k22 + b12) + (w 3 2 + b01) + (b02 + b12 + b01) = 0 := by
          rw [show w 0 2 + k22 + b02 = 0 from hx0_2, show w 1 2 + k22 + b12 = 0 from hx1_2,
              show w 3 2 + b01 = 0 from hx3_2, show b02 + b12 + b01 = 0 from hy3]; simp
        change w 0 2 + (w 1 2 + w 3 2) = 0
        linear_combination hsum - hchar2 k22 - hchar2 b02 - hchar2 b12 - hchar2 b01
    · -- A = {0, 2, 3} = U2
      have hU2eq : U2 = Finset.univ.erase 1 := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
      subst hU2eq
      have hx0 := hX 0 (by decide); have hx2 := hX 2 (by decide); have hx3 := hX 3 (by decide)
      have hy0 := congrFun (hY 0 (by decide)) (0 : Fin 1); have hy2 := congrFun (hY 2 (by decide)) (0 : Fin 1); have hy3 := congrFun (hY 3 (by decide)) (0 : Fin 1)
      have hx0_0 := congrFun hx0 (0 : Fin 3); have hx0_1 := congrFun hx0 (1 : Fin 3); have hx0_2 := congrFun hx0 (2 : Fin 3)
      have hx2_0 := congrFun hx2 (0 : Fin 3); have hx2_1 := congrFun hx2 (1 : Fin 3); have hx2_2 := congrFun hx2 (2 : Fin 3)
      have hx3_0 := congrFun hx3 (0 : Fin 3); have hx3_1 := congrFun hx3 (1 : Fin 3); have hx3_2 := congrFun hx3 (2 : Fin 3)
      simp only [radoF2LinearScheme, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.head_cons, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.isValue,
        show (Finset.univ.erase (1 : Fin 4) = Finset.univ.erase 3) = False by decide,
        show (Finset.univ.erase (1 : Fin 4) = Finset.univ.erase 2) = False by decide, ↓reduceIte] at hx0_0 hx0_1 hx0_2 hx2_0 hx2_1 hx2_2 hx3_0 hx3_1 hx3_2 hy0 hy2 hy3
      rw [show (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} by decide]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide,
        or_self, not_false_eq_true]
      fin_cases l
      · have hsum : (w 0 0 + a00 + k30) + (w 2 0 + k20 + z0) + (w 3 0 + k30) + (a00 + k20 + z0) = 0 := by
          rw [show w 0 0 + a00 + k30 = 0 from hx0_0, show w 2 0 + k20 + z0 = 0 from hx2_0,
              show w 3 0 + k30 = 0 from hx3_0, show a00 + k20 + z0 = 0 from hy2]; simp
        change w 0 0 + (w 2 0 + w 3 0) = 0
        linear_combination hsum - hchar2 a00 - hchar2 k30 - hchar2 k20 - hchar2 z0
      · have hsum : (w 0 1 + a01 + b01) + (w 2 1 + (a00 + a10 + k20 + a01 + a11 + k22)) + (w 3 1 + b01 + b11) +
            (a00 + a10 + k20 + a11 + k22 + b11) = 0 := by
          rw [show w 0 1 + a01 + b01 = 0 from hx0_1,
              show w 2 1 + (a00 + a10 + k20 + a01 + a11 + k22) = 0 from hx2_1,
              show w 3 1 + b01 + b11 = 0 from hx3_1,
              show a00 + a10 + k20 + a11 + k22 + b11 = 0 from hy0]; simp
        change w 0 1 + (w 2 1 + w 3 1) = 0
        linear_combination hsum - hchar2 a00 - hchar2 a10 - hchar2 k20 - hchar2 a01 - hchar2 a11 - hchar2 k22 - hchar2 b01 - hchar2 b11
      · have hsum : (w 0 2 + k22 + b02) + (w 2 2 + k22) + (w 3 2 + b01) + (b02 + b01) = 0 := by
          rw [show w 0 2 + k22 + b02 = 0 from hx0_2, show w 2 2 + k22 = 0 from hx2_2,
              show w 3 2 + b01 = 0 from hx3_2, show b02 + b01 = 0 from hy3]; simp
        change w 0 2 + (w 2 2 + w 3 2) = 0
        linear_combination hsum - hchar2 k22 - hchar2 b02 - hchar2 b01
    · -- A = {1, 2, 3} = U2
      have hU2eq : U2 = Finset.univ.erase 0 := Finset.eq_of_subset_of_card_le hsub (by simpa using hU2)
      subst hU2eq
      have hx1 := hX 1 (by decide); have hx2 := hX 2 (by decide); have hx3 := hX 3 (by decide)
      have hy1 := congrFun (hY 1 (by decide)) (0 : Fin 1); have hy2 := congrFun (hY 2 (by decide)) (0 : Fin 1); have hy3 := congrFun (hY 3 (by decide)) (0 : Fin 1)
      have hx1_0 := congrFun hx1 (0 : Fin 3); have hx1_1 := congrFun hx1 (1 : Fin 3); have hx1_2 := congrFun hx1 (2 : Fin 3)
      have hx2_0 := congrFun hx2 (0 : Fin 3); have hx2_1 := congrFun hx2 (1 : Fin 3); have hx2_2 := congrFun hx2 (2 : Fin 3)
      have hx3_0 := congrFun hx3 (0 : Fin 3); have hx3_1 := congrFun hx3 (1 : Fin 3); have hx3_2 := congrFun hx3 (2 : Fin 3)
      simp only [radoF2LinearScheme, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.head_cons, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.isValue,
        show (Finset.univ.erase (0 : Fin 4) = Finset.univ.erase 3) = False by decide,
        show (Finset.univ.erase (0 : Fin 4) = Finset.univ.erase 2) = False by decide,
        show (Finset.univ.erase (0 : Fin 4) = Finset.univ.erase 1) = False by decide, ↓reduceIte] at hx1_0 hx1_1 hx1_2 hx2_0 hx2_1 hx2_2 hx3_0 hx3_1 hx3_2 hy1 hy2 hy3
      rw [show (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} by decide]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide,
        or_self, not_false_eq_true]
      fin_cases l
      · have hsum : (w 1 0 + a10 + k30) + (w 2 0 + k20 + z0) + (w 3 0 + k30) + (a10 + k20 + z0) = 0 := by
          rw [show w 1 0 + a10 + k30 = 0 from hx1_0, show w 2 0 + k20 + z0 = 0 from hx2_0,
              show w 3 0 + k30 = 0 from hx3_0, show a10 + k20 + z0 = 0 from hy2]; simp
        change w 1 0 + (w 2 0 + w 3 0) = 0
        linear_combination hsum - hchar2 a10 - hchar2 k30 - hchar2 k20 - hchar2 z0
      · have hsum : (w 1 1 + a11 + b11) + (w 2 1 + (a00 + a10 + k20 + a01 + a11 + k22)) + (w 3 1 + b01 + b11) +
            (a00 + a10 + k20 + a01 + k22 + b01) = 0 := by
          rw [show w 1 1 + a11 + b11 = 0 from hx1_1,
              show w 2 1 + (a00 + a10 + k20 + a01 + a11 + k22) = 0 from hx2_1,
              show w 3 1 + b01 + b11 = 0 from hx3_1,
              show a00 + a10 + k20 + a01 + k22 + b01 = 0 from hy1]; simp
        change w 1 1 + (w 2 1 + w 3 1) = 0
        linear_combination hsum - hchar2 a00 - hchar2 a10 - hchar2 k20 - hchar2 a01 - hchar2 a11 - hchar2 k22 - hchar2 b01 - hchar2 b11
      · have hsum : (w 1 2 + k22 + b12) + (w 2 2 + k22) + (w 3 2 + b01) + (b12 + b01) = 0 := by
          rw [show w 1 2 + k22 + b12 = 0 from hx1_2, show w 2 2 + k22 = 0 from hx2_2,
              show w 3 2 + b01 = 0 from hx3_2, show b12 + b01 = 0 from hy3]; simp
        change w 1 2 + (w 2 2 + w 3 2) = 0
        linear_combination hsum - hchar2 k22 - hchar2 b12 - hchar2 b01
    · -- A = univ: since `|U2| ≥ 3` and `Y_0 + Y_1 + Y_2 + Y_3 = 0`, all 4 `Y_k` are 0!
      have hy_all : ∀ k : Fin 4, radoF2LinearScheme.enc2 Finset.univ hA k (Finset.mem_univ _) (w k) (fun e => z e.1) (0 : Fin 1) = 0 := by
        have hsumY : (k22 + b02 + b12 + b01) + (a00 + a10 + k20 + k30 + z0) +
            (a00 + a10 + k20 + k22) + (k30 + b02 + b12 + b01 + z0) = 0 := by
          linear_combination hchar2 a00 + hchar2 a10 + hchar2 k20 + hchar2 k30 + hchar2 z0 + hchar2 k22 + hchar2 b02 + hchar2 b12 + hchar2 b01
        have hYval : ∀ k ∈ U2, radoF2LinearScheme.enc2 Finset.univ hA k (Finset.mem_univ _) (w k) (fun e => z e.1) (0 : Fin 1) = 0 :=
          fun k hk => congrFun (hY k hk) (0 : Fin 1)
        rcases hA_cases U2 hU2 with hU | hU | hU | hU | hU
        · have h0 := hYval 0 (by rw [hU]; decide); have h1 := hYval 1 (by rw [hU]; decide); have h2 := hYval 2 (by rw [hU]; decide)
          intro k; fin_cases k
          · exact h0
          · exact h1
          · exact h2
          · simp only [radoF2LinearScheme, Matrix.cons_val_zero,
              show (Finset.univ = Finset.univ.erase (3 : Fin 4)) = False by decide,
              show (Finset.univ = Finset.univ.erase (2 : Fin 4)) = False by decide,
              show (Finset.univ = Finset.univ.erase (1 : Fin 4)) = False by decide,
              show (Finset.univ = Finset.univ.erase (0 : Fin 4)) = False by decide, ↓reduceIte] at h0 h1 h2 ⊢
            linear_combination hsumY - h0 - h1 - h2
        · have h0 := hYval 0 (by rw [hU]; decide); have h1 := hYval 1 (by rw [hU]; decide); have h3 := hYval 3 (by rw [hU]; decide)
          intro k; fin_cases k
          · exact h0
          · exact h1
          · simp only [radoF2LinearScheme, Matrix.cons_val_zero,
              show (Finset.univ = Finset.univ.erase (3 : Fin 4)) = False by decide,
              show (Finset.univ = Finset.univ.erase (2 : Fin 4)) = False by decide,
              show (Finset.univ = Finset.univ.erase (1 : Fin 4)) = False by decide,
              show (Finset.univ = Finset.univ.erase (0 : Fin 4)) = False by decide, ↓reduceIte] at h0 h1 h3 ⊢
            linear_combination hsumY - h0 - h1 - h3
          · exact h3
        · have h0 := hYval 0 (by rw [hU]; decide); have h2 := hYval 2 (by rw [hU]; decide); have h3 := hYval 3 (by rw [hU]; decide)
          intro k; fin_cases k
          · exact h0
          · simp only [radoF2LinearScheme, Matrix.cons_val_zero,
              show (Finset.univ = Finset.univ.erase (3 : Fin 4)) = False by decide,
              show (Finset.univ = Finset.univ.erase (2 : Fin 4)) = False by decide,
              show (Finset.univ = Finset.univ.erase (1 : Fin 4)) = False by decide,
              show (Finset.univ = Finset.univ.erase (0 : Fin 4)) = False by decide, ↓reduceIte] at h0 h2 h3 ⊢
            linear_combination hsumY - h0 - h2 - h3
          · exact h2
          · exact h3
        · have h1 := hYval 1 (by rw [hU]; decide); have h2 := hYval 2 (by rw [hU]; decide); have h3 := hYval 3 (by rw [hU]; decide)
          intro k; fin_cases k
          · simp only [radoF2LinearScheme, Matrix.cons_val_zero,
              show (Finset.univ = Finset.univ.erase (3 : Fin 4)) = False by decide,
              show (Finset.univ = Finset.univ.erase (2 : Fin 4)) = False by decide,
              show (Finset.univ = Finset.univ.erase (1 : Fin 4)) = False by decide,
              show (Finset.univ = Finset.univ.erase (0 : Fin 4)) = False by decide, ↓reduceIte] at h1 h2 h3 ⊢
            linear_combination hsumY - h1 - h2 - h3
          · exact h1
          · exact h2
          · exact h3
        · intro k; exact hYval k (by rw [hU]; exact Finset.mem_univ _)
      have hx0 := hX 0 (Finset.mem_univ _); have hx1 := hX 1 (Finset.mem_univ _)
      have hx2 := hX 2 (Finset.mem_univ _); have hx3 := hX 3 (Finset.mem_univ _)
      have hy0 := hy_all 0; have hy1 := hy_all 1; have hy2 := hy_all 2
      have hx0_0 := congrFun hx0 (0 : Fin 3); have hx0_1 := congrFun hx0 (1 : Fin 3); have hx0_2 := congrFun hx0 (2 : Fin 3)
      have hx1_0 := congrFun hx1 (0 : Fin 3); have hx1_1 := congrFun hx1 (1 : Fin 3); have hx1_2 := congrFun hx1 (2 : Fin 3)
      have hx2_0 := congrFun hx2 (0 : Fin 3); have hx2_1 := congrFun hx2 (1 : Fin 3); have hx2_2 := congrFun hx2 (2 : Fin 3)
      have hx3_0 := congrFun hx3 (0 : Fin 3); have hx3_1 := congrFun hx3 (1 : Fin 3); have hx3_2 := congrFun hx3 (2 : Fin 3)
      simp only [radoF2LinearScheme, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ, Matrix.head_cons, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.isValue,
        show (Finset.univ = Finset.univ.erase (3 : Fin 4)) = False by decide,
        show (Finset.univ = Finset.univ.erase (2 : Fin 4)) = False by decide,
        show (Finset.univ = Finset.univ.erase (1 : Fin 4)) = False by decide,
        show (Finset.univ = Finset.univ.erase (0 : Fin 4)) = False by decide, ↓reduceIte] at hx0_0 hx0_1 hx0_2 hx1_0 hx1_1 hx1_2 hx2_0 hx2_1 hx2_2 hx3_0 hx3_1 hx3_2 hy0 hy1 hy2
      rw [Fin.sum_univ_four]
      fin_cases l
      · have hsum : (w 0 0 + a00 + k30) + (w 1 0 + a10 + k30) + (w 2 0 + k20 + z0) + (w 3 0 + k30) +
            (a00 + a10 + k20 + k30 + z0) = 0 := by
          rw [show w 0 0 + a00 + k30 = 0 from hx0_0, show w 1 0 + a10 + k30 = 0 from hx1_0,
              show w 2 0 + k20 + z0 = 0 from hx2_0, show w 3 0 + k30 = 0 from hx3_0,
              show a00 + a10 + k20 + k30 + z0 = 0 from hy1]; simp
        change w 0 0 + w 1 0 + w 2 0 + w 3 0 = 0
        linear_combination hsum - hchar2 a00 - hchar2 a10 - hchar2 k30 - hchar2 k30 - hchar2 k20 - hchar2 z0
      · have hsum : (w 0 1 + a01 + b01) + (w 1 1 + a11 + b11) + (w 2 1 + (a00 + a10 + k20 + a01 + a11 + k22)) +
            (w 3 1 + b01 + b11) + (a00 + a10 + k20 + k22) = 0 := by
          rw [show w 0 1 + a01 + b01 = 0 from hx0_1, show w 1 1 + a11 + b11 = 0 from hx1_1,
              show w 2 1 + (a00 + a10 + k20 + a01 + a11 + k22) = 0 from hx2_1,
              show w 3 1 + b01 + b11 = 0 from hx3_1,
              show a00 + a10 + k20 + k22 = 0 from hy2]; simp
        change w 0 1 + w 1 1 + w 2 1 + w 3 1 = 0
        linear_combination hsum - hchar2 a00 - hchar2 a10 - hchar2 k20 - hchar2 a01 - hchar2 a11 - hchar2 k22 - hchar2 b01 - hchar2 b11
      · have hsum : (w 0 2 + k22 + b02) + (w 1 2 + k22 + b12) + (w 2 2 + k22) + (w 3 2 + b01) +
            (k22 + b02 + b12 + b01) = 0 := by
          rw [show w 0 2 + k22 + b02 = 0 from hx0_2, show w 1 2 + k22 + b12 = 0 from hx1_2,
              show w 2 2 + k22 = 0 from hx2_2, show w 3 2 + b01 = 0 from hx3_2,
              show k22 + b02 + b12 + b01 = 0 from hy0]; simp
        change w 0 2 + w 1 2 + w 2 2 + w 3 2 = 0
        linear_combination hsum - hchar2 k22 - hchar2 k22 - hchar2 b02 - hchar2 b12 - hchar2 b01
  -- 2. Security via `LinearSecAgg.isSecure_of_keyShift_max` (`T = 0`, `C = ∅`):
  -- Notice `enc1` is a 12×12 INVERTIBLE linear map from the 12 keys to `X_{[4]}`!
  -- Specifically, given any `Δw`, there is a UNIQUE `Δz` with `enc1 i (Δw i) Δz = 0` for all `i : Fin 4`,
  -- AND since `enc2` is a linear function of the sums of `X_A` minus `Σ_A`, whenever `∑_{k ∈ A} Δw k = 0`
  -- we automatically get `enc2 A k (Δw k) Δz = 0` for all `k ∈ A`!
  have hsec : radoF2LinearScheme.toSecAggScheme.IsSecure := by
    apply radoF2LinearScheme.isSecure_of_keyShift_max (by norm_num) (by norm_num)
    intro A C hA hC Δw _ hsum
    change Fin 4 → Fin 3 → ZMod 2 at Δw
    have hC0 : C = ∅ := Finset.card_eq_zero.mp hC
    subst hC0
    simp only [Finset.sdiff_empty] at hsum
    have hchar2 : ∀ x : ZMod 2, x + x = 0 := by decide
    -- Explicitly invert `enc1` (solving the 12 linear equations over `ZMod 2` for the 12 keys!):
    -- From `X_3`: `k30 = w30`, `b01 = w32`, `b11 = w31 + w32`.
    -- From `X_2[2]`: `k22 = w22`.
    -- From `X_0[2], X_1[2]`: `b02 = w02 + w22`, `b12 = w12 + w22`.
    -- From `X_0[1], X_1[1]`: `a01 = w01 + w32`, `a11 = w11 + w31 + w32`.
    -- From `X_0[0], X_1[0]`: `a00 = w00 + w30`, `a10 = w10 + w30`.
    -- From `X_2[1]`: `k20 = w21 + a00 + a10 + a01 + a11 + k22`.
    -- From `X_2[0]`: `z0 = w20 + k20`.
    let k30 : ZMod 2 := Δw 3 0
    let b01 : ZMod 2 := Δw 3 2
    let b11 : ZMod 2 := Δw 3 1 + Δw 3 2
    let k22 : ZMod 2 := Δw 2 2
    let b02 : ZMod 2 := Δw 0 2 + Δw 2 2
    let b12 : ZMod 2 := Δw 1 2 + Δw 2 2
    let a01 : ZMod 2 := Δw 0 1 + Δw 3 2
    let a11 : ZMod 2 := Δw 1 1 + Δw 3 1 + Δw 3 2
    let a00 : ZMod 2 := Δw 0 0 + Δw 3 0
    let a10 : ZMod 2 := Δw 1 0 + Δw 3 0
    let k20 : ZMod 2 := Δw 2 1 + a00 + a10 + a01 + a11 + k22
    let z0  : ZMod 2 := Δw 2 0 + k20
    have h2 : (2 : ZMod 2) = 0 := rfl
    have hmul2 : ∀ x : ZMod 2, 2 * x = 0 := by decide
    let Δz : ∀ e : ↥(Hypergraph.completeUniform 4 3 (by norm_num)).edges, Fin (radoF2KeyDim e) → ZMod 2 := fun e =>
      if h0 : e = k43Edge 0 then fun _ => z0
      else if h1 : e = k43Edge 1 then fun idx =>
        False.elim (by have := idx.2; simp [radoF2KeyDim, h1, show k43Edge 1 ≠ k43Edge 0 by decide] at this)
      else if h2e : e = k43Edge 2 then fun idx =>
        match idx.1 with | 0 => k30 | 1 => b01 | 2 => b11 | 3 => b02 | _ => b12
      else fun idx =>
        match idx.1 with | 0 => a00 | 1 => a10 | 2 => k20 | 3 => a01 | 4 => a11 | _ => k22
    have hz0 : Δz (k43Edge 0) ⟨0, by decide⟩ = z0 := by simp [Δz]
    have hz2_0 : Δz (k43Edge 2) ⟨0, by decide⟩ = k30 := by simp [Δz, show k43Edge 2 ≠ k43Edge 0 by decide, show k43Edge 2 ≠ k43Edge 1 by decide]
    have hz2_1 : Δz (k43Edge 2) ⟨1, by decide⟩ = b01 := by simp [Δz, show k43Edge 2 ≠ k43Edge 0 by decide, show k43Edge 2 ≠ k43Edge 1 by decide]
    have hz2_2 : Δz (k43Edge 2) ⟨2, by decide⟩ = b11 := by simp [Δz, show k43Edge 2 ≠ k43Edge 0 by decide, show k43Edge 2 ≠ k43Edge 1 by decide]
    have hz2_3 : Δz (k43Edge 2) ⟨3, by decide⟩ = b02 := by simp [Δz, show k43Edge 2 ≠ k43Edge 0 by decide, show k43Edge 2 ≠ k43Edge 1 by decide]
    have hz2_4 : Δz (k43Edge 2) ⟨4, by decide⟩ = b12 := by simp [Δz, show k43Edge 2 ≠ k43Edge 0 by decide, show k43Edge 2 ≠ k43Edge 1 by decide]
    have hz3_0 : Δz (k43Edge 3) ⟨0, by decide⟩ = a00 := by simp [Δz, show k43Edge 3 ≠ k43Edge 0 by decide, show k43Edge 3 ≠ k43Edge 1 by decide, show k43Edge 3 ≠ k43Edge 2 by decide]
    have hz3_1 : Δz (k43Edge 3) ⟨1, by decide⟩ = a10 := by simp [Δz, show k43Edge 3 ≠ k43Edge 0 by decide, show k43Edge 3 ≠ k43Edge 1 by decide, show k43Edge 3 ≠ k43Edge 2 by decide]
    have hz3_2 : Δz (k43Edge 3) ⟨2, by decide⟩ = k20 := by simp [Δz, show k43Edge 3 ≠ k43Edge 0 by decide, show k43Edge 3 ≠ k43Edge 1 by decide, show k43Edge 3 ≠ k43Edge 2 by decide]
    have hz3_3 : Δz (k43Edge 3) ⟨3, by decide⟩ = a01 := by simp [Δz, show k43Edge 3 ≠ k43Edge 0 by decide, show k43Edge 3 ≠ k43Edge 1 by decide, show k43Edge 3 ≠ k43Edge 2 by decide]
    have hz3_4 : Δz (k43Edge 3) ⟨4, by decide⟩ = a11 := by simp [Δz, show k43Edge 3 ≠ k43Edge 0 by decide, show k43Edge 3 ≠ k43Edge 1 by decide, show k43Edge 3 ≠ k43Edge 2 by decide]
    have hz3_5 : Δz (k43Edge 3) ⟨5, by decide⟩ = k22 := by simp [Δz, show k43Edge 3 ≠ k43Edge 0 by decide, show k43Edge 3 ≠ k43Edge 1 by decide, show k43Edge 3 ≠ k43Edge 2 by decide]
    have h2n : ∀ (n : ℕ), (n : ZMod 2) = ((n % 2 : ℕ) : ZMod 2) := fun n => by rw [← ZMod.natCast_mod]
    have hz2_even : (2 : ZMod 2) = 0 ∧ (4 : ZMod 2) = 0 ∧ (6 : ZMod 2) = 0 ∧ (8 : ZMod 2) = 0 ∧ (10 : ZMod 2) = 0 ∧ (12 : ZMod 2) = 0 := by decide
    have hz2_odd : (3 : ZMod 2) = 1 ∧ (5 : ZMod 2) = 1 ∧ (7 : ZMod 2) = 1 ∧ (9 : ZMod 2) = 1 := by decide
    refine ⟨Δz, fun e he => False.elim (he (Finset.disjoint_empty_right _)), ?_, ?_⟩
    · -- `enc1 i (Δw i) Δz = 0` for all `i : Fin 4`:
      intro i; fin_cases i <;> (funext r; dsimp only [radoF2LinearScheme] at r ⊢; fin_cases r <;> (
        simp only [radoF2LinearScheme, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_succ, Matrix.head_cons, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.isValue,
          hz0, hz2_0, hz2_1, hz2_2, hz2_3, hz2_4, hz3_0, hz3_1, hz3_2, hz3_3, hz3_4, hz3_5]
        dsimp only [z0, k20, a00, a10, a01, a11, b02, b12, k22, b11, b01, k30]
        change _ = (0 : ZMod 2); ring_nf; simp [hz2_even, hz2_odd, hchar2]))
    · -- `enc2 A hA k hk (Δw k) Δz = 0` for all `k ∈ A` (using `hsum : ∀ l, ∑ j ∈ A, Δw j l = 0`):
      have hs0 := hsum (0 : Fin 3); have hs1 := hsum (1 : Fin 3); have hs2 := hsum (2 : Fin 3)
      rcases hA_cases A hA with rfl | rfl | rfl | rfl | rfl
      · rw [show (Finset.univ.erase (3 : Fin 4)) = {0, 1, 2} by decide] at hs0 hs1 hs2
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 2 by decide,
          or_self, not_false_eq_true] at hs0 hs1 hs2
        have e0 : Δw 0 0 = Δw 1 0 + Δw 2 0 := by linear_combination hs0 - hchar2 (Δw 1 0) - hchar2 (Δw 2 0)
        have e1 : Δw 0 1 = Δw 1 1 + Δw 2 1 := by linear_combination hs1 - hchar2 (Δw 1 1) - hchar2 (Δw 2 1)
        have e2 : Δw 0 2 = Δw 1 2 + Δw 2 2 := by linear_combination hs2 - hchar2 (Δw 1 2) - hchar2 (Δw 2 2)
        intro k hk; fin_cases k
        · funext r; fin_cases r
          simp only [radoF2LinearScheme, Pi.zero_apply, Matrix.cons_val_zero, ↓reduceIte,
            hz0, hz2_0, hz2_1, hz2_2, hz2_3, hz2_4, hz3_0, hz3_1, hz3_2, hz3_3, hz3_4, hz3_5]
          dsimp only [z0, k20, a00, a10, a01, a11, b02, b12, k22, b11, b01, k30]
          try rw [e0]
          try rw [e1]
          try rw [e2]
          ring_nf; simp [hz2_even, hz2_odd]
        · funext r; fin_cases r
          simp only [radoF2LinearScheme, Pi.zero_apply, Matrix.cons_val_zero, ↓reduceIte,
            hz0, hz2_0, hz2_1, hz2_2, hz2_3, hz2_4, hz3_0, hz3_1, hz3_2, hz3_3, hz3_4, hz3_5]
          dsimp only [z0, k20, a00, a10, a01, a11, b02, b12, k22, b11, b01, k30]
          try rw [e0]
          try rw [e1]
          try rw [e2]
          ring_nf; simp [hz2_even, hz2_odd]
        · funext r; fin_cases r
          simp only [radoF2LinearScheme, Pi.zero_apply, Matrix.cons_val_zero, ↓reduceIte,
            hz0, hz2_0, hz2_1, hz2_2, hz2_3, hz2_4, hz3_0, hz3_1, hz3_2, hz3_3, hz3_4, hz3_5]
          dsimp only [z0, k20, a00, a10, a01, a11, b02, b12, k22, b11, b01, k30]
          try rw [e0]
          try rw [e1]
          try rw [e2]
          ring_nf; simp [hz2_even, hz2_odd]
        · exact absurd hk (by decide)
      · rw [show (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} by decide] at hs0 hs1 hs2
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide,
          or_self, not_false_eq_true] at hs0 hs1 hs2
        have e0 : Δw 0 0 = Δw 1 0 + Δw 3 0 := by linear_combination hs0 - hchar2 (Δw 1 0) - hchar2 (Δw 3 0)
        have e1 : Δw 0 1 = Δw 1 1 + Δw 3 1 := by linear_combination hs1 - hchar2 (Δw 1 1) - hchar2 (Δw 3 1)
        have e2 : Δw 0 2 = Δw 1 2 + Δw 3 2 := by linear_combination hs2 - hchar2 (Δw 1 2) - hchar2 (Δw 3 2)
        intro k hk; fin_cases k
        · funext r; fin_cases r
          simp only [radoF2LinearScheme, Pi.zero_apply, Matrix.cons_val_zero,
            show (Finset.univ.erase (2 : Fin 4) = Finset.univ.erase 3) = False by decide, ↓reduceIte,
            hz0, hz2_0, hz2_1, hz2_2, hz2_3, hz2_4, hz3_0, hz3_1, hz3_2, hz3_3, hz3_4, hz3_5]
          dsimp only [z0, k20, a00, a10, a01, a11, b02, b12, k22, b11, b01, k30]
          try rw [e0]
          try rw [e1]
          try rw [e2]
          ring_nf; simp [hz2_even, hz2_odd]
        · funext r; fin_cases r
          simp only [radoF2LinearScheme, Pi.zero_apply, Matrix.cons_val_zero,
            show (Finset.univ.erase (2 : Fin 4) = Finset.univ.erase 3) = False by decide, ↓reduceIte,
            hz0, hz2_0, hz2_1, hz2_2, hz2_3, hz2_4, hz3_0, hz3_1, hz3_2, hz3_3, hz3_4, hz3_5]
          dsimp only [z0, k20, a00, a10, a01, a11, b02, b12, k22, b11, b01, k30]
          try rw [e0]
          try rw [e1]
          try rw [e2]
          ring_nf; simp [hz2_even, hz2_odd]
        · exact absurd hk (by decide)
        · funext r; fin_cases r
          simp only [radoF2LinearScheme, Pi.zero_apply, Matrix.cons_val_zero,
            show (Finset.univ.erase (2 : Fin 4) = Finset.univ.erase 3) = False by decide, ↓reduceIte,
            hz0, hz2_0, hz2_1, hz2_2, hz2_3, hz2_4, hz3_0, hz3_1, hz3_2, hz3_3, hz3_4, hz3_5]
          dsimp only [z0, k20, a00, a10, a01, a11, b02, b12, k22, b11, b01, k30]
          try rw [e0]
          try rw [e1]
          try rw [e2]
          ring_nf; simp [hz2_even, hz2_odd]
      · rw [show (Finset.univ.erase (1 : Fin 4)) = {0, 2, 3} by decide] at hs0 hs1 hs2
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide,
          or_self, not_false_eq_true] at hs0 hs1 hs2
        have e0 : Δw 0 0 = Δw 2 0 + Δw 3 0 := by linear_combination hs0 - hchar2 (Δw 2 0) - hchar2 (Δw 3 0)
        have e1 : Δw 0 1 = Δw 2 1 + Δw 3 1 := by linear_combination hs1 - hchar2 (Δw 2 1) - hchar2 (Δw 3 1)
        have e2 : Δw 0 2 = Δw 2 2 + Δw 3 2 := by linear_combination hs2 - hchar2 (Δw 2 2) - hchar2 (Δw 3 2)
        intro k hk; fin_cases k
        · funext r; fin_cases r
          simp only [radoF2LinearScheme, Pi.zero_apply, Matrix.cons_val_zero,
            show (Finset.univ.erase (1 : Fin 4) = Finset.univ.erase 3) = False by decide,
            show (Finset.univ.erase (1 : Fin 4) = Finset.univ.erase 2) = False by decide, ↓reduceIte,
            hz0, hz2_0, hz2_1, hz2_2, hz2_3, hz2_4, hz3_0, hz3_1, hz3_2, hz3_3, hz3_4, hz3_5]
          dsimp only [z0, k20, a00, a10, a01, a11, b02, b12, k22, b11, b01, k30]
          try rw [e0]
          try rw [e1]
          try rw [e2]
          ring_nf; simp [hz2_even, hz2_odd]
        · exact absurd hk (by decide)
        · funext r; fin_cases r
          simp only [radoF2LinearScheme, Pi.zero_apply, Matrix.cons_val_zero,
            show (Finset.univ.erase (1 : Fin 4) = Finset.univ.erase 3) = False by decide,
            show (Finset.univ.erase (1 : Fin 4) = Finset.univ.erase 2) = False by decide, ↓reduceIte,
            hz0, hz2_0, hz2_1, hz2_2, hz2_3, hz2_4, hz3_0, hz3_1, hz3_2, hz3_3, hz3_4, hz3_5]
          dsimp only [z0, k20, a00, a10, a01, a11, b02, b12, k22, b11, b01, k30]
          try rw [e0]
          try rw [e1]
          try rw [e2]
          ring_nf; simp [hz2_even, hz2_odd]
        · funext r; fin_cases r
          simp only [radoF2LinearScheme, Pi.zero_apply, Matrix.cons_val_zero,
            show (Finset.univ.erase (1 : Fin 4) = Finset.univ.erase 3) = False by decide,
            show (Finset.univ.erase (1 : Fin 4) = Finset.univ.erase 2) = False by decide, ↓reduceIte,
            hz0, hz2_0, hz2_1, hz2_2, hz2_3, hz2_4, hz3_0, hz3_1, hz3_2, hz3_3, hz3_4, hz3_5]
          dsimp only [z0, k20, a00, a10, a01, a11, b02, b12, k22, b11, b01, k30]
          try rw [e0]
          try rw [e1]
          try rw [e2]
          ring_nf; simp [hz2_even, hz2_odd]
      · rw [show (Finset.univ.erase (0 : Fin 4)) = {1, 2, 3} by decide] at hs0 hs1 hs2
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide,
          or_self, not_false_eq_true] at hs0 hs1 hs2
        have e0 : Δw 1 0 = Δw 2 0 + Δw 3 0 := by linear_combination hs0 - hchar2 (Δw 2 0) - hchar2 (Δw 3 0)
        have e1 : Δw 1 1 = Δw 2 1 + Δw 3 1 := by linear_combination hs1 - hchar2 (Δw 2 1) - hchar2 (Δw 3 1)
        have e2 : Δw 1 2 = Δw 2 2 + Δw 3 2 := by linear_combination hs2 - hchar2 (Δw 2 2) - hchar2 (Δw 3 2)
        intro k hk; fin_cases k
        · exact absurd hk (by decide)
        · funext r; fin_cases r
          simp only [radoF2LinearScheme, Pi.zero_apply, Matrix.cons_val_zero,
            show (Finset.univ.erase (0 : Fin 4) = Finset.univ.erase 3) = False by decide,
            show (Finset.univ.erase (0 : Fin 4) = Finset.univ.erase 2) = False by decide,
            show (Finset.univ.erase (0 : Fin 4) = Finset.univ.erase 1) = False by decide, ↓reduceIte,
            hz0, hz2_0, hz2_1, hz2_2, hz2_3, hz2_4, hz3_0, hz3_1, hz3_2, hz3_3, hz3_4, hz3_5]
          dsimp only [z0, k20, a00, a10, a01, a11, b02, b12, k22, b11, b01, k30]
          try rw [e0]
          try rw [e1]
          try rw [e2]
          ring_nf; simp [hz2_even, hz2_odd]
        · funext r; fin_cases r
          simp only [radoF2LinearScheme, Pi.zero_apply, Matrix.cons_val_zero,
            show (Finset.univ.erase (0 : Fin 4) = Finset.univ.erase 3) = False by decide,
            show (Finset.univ.erase (0 : Fin 4) = Finset.univ.erase 2) = False by decide,
            show (Finset.univ.erase (0 : Fin 4) = Finset.univ.erase 1) = False by decide, ↓reduceIte,
            hz0, hz2_0, hz2_1, hz2_2, hz2_3, hz2_4, hz3_0, hz3_1, hz3_2, hz3_3, hz3_4, hz3_5]
          dsimp only [z0, k20, a00, a10, a01, a11, b02, b12, k22, b11, b01, k30]
          try rw [e0]
          try rw [e1]
          try rw [e2]
          ring_nf; simp [hz2_even, hz2_odd]
        · funext r; fin_cases r
          simp only [radoF2LinearScheme, Pi.zero_apply, Matrix.cons_val_zero,
            show (Finset.univ.erase (0 : Fin 4) = Finset.univ.erase 3) = False by decide,
            show (Finset.univ.erase (0 : Fin 4) = Finset.univ.erase 2) = False by decide,
            show (Finset.univ.erase (0 : Fin 4) = Finset.univ.erase 1) = False by decide, ↓reduceIte,
            hz0, hz2_0, hz2_1, hz2_2, hz2_3, hz2_4, hz3_0, hz3_1, hz3_2, hz3_3, hz3_4, hz3_5]
          dsimp only [z0, k20, a00, a10, a01, a11, b02, b12, k22, b11, b01, k30]
          try rw [e0]
          try rw [e1]
          try rw [e2]
          ring_nf; simp [hz2_even, hz2_odd]
      · rw [Fin.sum_univ_four] at hs0 hs1 hs2
        have e0 : Δw 0 0 = Δw 1 0 + Δw 2 0 + Δw 3 0 := by linear_combination hs0 - hchar2 (Δw 1 0) - hchar2 (Δw 2 0) - hchar2 (Δw 3 0)
        have e1 : Δw 0 1 = Δw 1 1 + Δw 2 1 + Δw 3 1 := by linear_combination hs1 - hchar2 (Δw 1 1) - hchar2 (Δw 2 1) - hchar2 (Δw 3 1)
        have e2 : Δw 0 2 = Δw 1 2 + Δw 2 2 + Δw 3 2 := by linear_combination hs2 - hchar2 (Δw 1 2) - hchar2 (Δw 2 2) - hchar2 (Δw 3 2)
        intro k _; fin_cases k
        · funext r; fin_cases r
          simp only [radoF2LinearScheme, Pi.zero_apply, Matrix.cons_val_zero,
            show (Finset.univ = Finset.univ.erase (3 : Fin 4)) = False by decide,
            show (Finset.univ = Finset.univ.erase (2 : Fin 4)) = False by decide,
            show (Finset.univ = Finset.univ.erase (1 : Fin 4)) = False by decide,
            show (Finset.univ = Finset.univ.erase (0 : Fin 4)) = False by decide, ↓reduceIte,
            hz0, hz2_0, hz2_1, hz2_2, hz2_3, hz2_4, hz3_0, hz3_1, hz3_2, hz3_3, hz3_4, hz3_5]
          dsimp only [z0, k20, a00, a10, a01, a11, b02, b12, k22, b11, b01, k30]
          try rw [e0]
          try rw [e1]
          try rw [e2]
          ring_nf; simp [hz2_even, hz2_odd]
        · funext r; fin_cases r
          simp only [radoF2LinearScheme, Pi.zero_apply, Matrix.cons_val_zero,
            show (Finset.univ = Finset.univ.erase (3 : Fin 4)) = False by decide,
            show (Finset.univ = Finset.univ.erase (2 : Fin 4)) = False by decide,
            show (Finset.univ = Finset.univ.erase (1 : Fin 4)) = False by decide,
            show (Finset.univ = Finset.univ.erase (0 : Fin 4)) = False by decide, ↓reduceIte,
            hz0, hz2_0, hz2_1, hz2_2, hz2_3, hz2_4, hz3_0, hz3_1, hz3_2, hz3_3, hz3_4, hz3_5]
          dsimp only [z0, k20, a00, a10, a01, a11, b02, b12, k22, b11, b01, k30]
          try rw [e0]
          try rw [e1]
          try rw [e2]
          ring_nf; simp [hz2_even, hz2_odd]
        · funext r; fin_cases r
          simp only [radoF2LinearScheme, Pi.zero_apply, Matrix.cons_val_zero,
            show (Finset.univ = Finset.univ.erase (3 : Fin 4)) = False by decide,
            show (Finset.univ = Finset.univ.erase (2 : Fin 4)) = False by decide,
            show (Finset.univ = Finset.univ.erase (1 : Fin 4)) = False by decide,
            show (Finset.univ = Finset.univ.erase (0 : Fin 4)) = False by decide, ↓reduceIte,
            hz0, hz2_0, hz2_1, hz2_2, hz2_3, hz2_4, hz3_0, hz3_1, hz3_2, hz3_3, hz3_4, hz3_5]
          dsimp only [z0, k20, a00, a10, a01, a11, b02, b12, k22, b11, b01, k30]
          try rw [e0]
          try rw [e1]
          try rw [e2]
          ring_nf; simp [hz2_even, hz2_odd]
        · funext r; fin_cases r
          simp only [radoF2LinearScheme, Pi.zero_apply, Matrix.cons_val_zero,
            show (Finset.univ = Finset.univ.erase (3 : Fin 4)) = False by decide,
            show (Finset.univ = Finset.univ.erase (2 : Fin 4)) = False by decide,
            show (Finset.univ = Finset.univ.erase (1 : Fin 4)) = False by decide,
            show (Finset.univ = Finset.univ.erase (0 : Fin 4)) = False by decide, ↓reduceIte,
            hz0, hz2_0, hz2_1, hz2_2, hz2_3, hz2_4, hz3_0, hz3_1, hz3_2, hz3_3, hz3_4, hz3_5]
          dsimp only [z0, k20, a00, a10, a01, a11, b02, b12, k22, b11, b01, k30]
          try rw [e0]
          try rw [e1]
          try rw [e2]
          ring_nf; simp [hz2_even, hz2_odd]
  -- 3. Package `AchievesRates` + Rado violation (`1/3 + 0 < 2/3`)!
  refine ⟨?_, ?_, ?_⟩
  · apply radoF2LinearScheme.achievesRates_of_valid ⟨hdec, hsec⟩
    · intro k; dsimp [radoF2LinearScheme]; norm_num
    · intro A hA k hk; dsimp [radoF2LinearScheme]; norm_num
    · intro e; dsimp [radoF2LinearScheme, radoF2KeyDim, Re]
      split_ifs <;> norm_num
  · simp [Re, show k43Edge 1 ≠ k43Edge 0 by decide]
    norm_num
  · -- Show `Re ∉ radoPolytope (K_4^{(3)}) 3 0 a` by evaluating Eq. (10) at `C = ∅`, `F = {e_2, e_3}`!
    intro F _ a ha hmem
    have hR := hmem.2 ∅ (by simp) {k43Edge 2, k43Edge 3} (by intro e _; simp)
    have hdiff : (Finset.univ.filter fun e : ↥(Hypergraph.completeUniform 4 3 (Nat.le_add_left 1 2)).edges => Disjoint e.1 ∅) \
        {k43Edge 2, k43Edge 3} = {k43Edge 0, k43Edge 1} := by
      ext e; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.disjoint_empty_right, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hnot
        have he3 : e.1.card = 3 := (Finset.mem_powersetCard.mp e.2).2
        have hne : (Finset.univ \ e.1).Nonempty := Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp [he3])
        rcases hne with ⟨d, hd⟩
        have heq : e = k43Edge d := Subtype.ext (Finset.eq_of_subset_of_card_le
          (fun x hx => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hd).2 (h ▸ hx), Finset.mem_univ _⟩)
          (by dsimp [k43Edge]; rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp [he3]))
        fin_cases d
        · exact Or.inl heq
        · exact Or.inr heq
        · exact absurd (Or.inl heq) hnot
        · exact absurd (Or.inr heq) hnot
      · rintro (rfl | rfl) <;> decide
    rw [hdiff, Finset.sum_pair (by decide)] at hR
    have hLHS : Re (k43Edge 0) + Re (k43Edge 1) = 1 / 3 := by
      dsimp [Re]; simp [show k43Edge 1 ≠ k43Edge 0 by decide]
    -- On the RHS, for `i = 2`, only `e_3` contains `2`, so `finrank = finrank (radoV e_3) = 2`,
    -- and for `i = 3`, only `e_2` contains `3`, so `finrank = finrank (radoV e_2) = 2`,
    -- while for `i ∈ {0, 1}`, `finrank ≤ finrank (radoW ∅) = 3`!
    -- Thus `∑_{i ∈ [4]} (3 - finrank_i) ≥ (3 - 3) + (3 - 3) + (3 - 2) + (3 - 2) = 2`, giving RHS `≥ 2 / 3`!
    have hV2 : Module.finrank F (radoV a 3 (k43Edge 2).1) = 2 := by
      rw [finrank_radoV ha (by omega) (by decide)]; decide
    have hV3 : Module.finrank F (radoV a 3 (k43Edge 3).1) = 2 := by
      rw [finrank_radoV ha (by omega) (by decide)]; decide
    have hfin_deg : Module.Finite F (Polynomial.degreeLT F 3) := by
      let f : Polynomial.degreeLT F 3 →ₗ[F] (Fin 3 → F) :=
        { toFun := fun p j => p.1.coeff j.1
          map_add' := fun p q => by funext j; simp
          map_smul' := fun c p => by funext j; simp }
      exact Module.Finite.of_injective f fun p q hpq => Subtype.ext (by
        ext n
        by_cases hn : n < 3
        · exact congrFun hpq ⟨n, hn⟩
        · have hp0 := Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp p.2) (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hn)))
          have hq0 := Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (Polynomial.mem_degreeLT.mp q.2) (WithBot.coe_le_coe.mpr (Nat.le_of_not_lt hn)))
          rw [hp0, hq0])
    haveI : Module.Finite F (radoW a 3 ∅) :=
      Module.Finite.of_injective (Submodule.inclusion fun _ hp => hp.1) (Submodule.inclusion_injective _)
    have hle3 : ∀ i : Fin 4, Module.finrank F (⨆ e ∈ ({k43Edge 2, k43Edge 3} : Finset _).filter (fun e => i ∈ e.1), radoV a 3 e.1 : Submodule F F[X]) ≤ 3 := by
      intro i
      have hsub : (⨆ e ∈ ({k43Edge 2, k43Edge 3} : Finset _).filter (fun e => i ∈ e.1), radoV a 3 e.1 : Submodule F F[X]) ≤ radoW a 3 ∅ :=
        iSup₂_le fun e _ => radoV_le_radoW a 3 (Finset.disjoint_empty_right _)
      have h1 := Submodule.finrank_mono hsub
      rw [finrank_radoW ha (by simp)] at h1; simpa using h1
    have hf2 : ({k43Edge 2, k43Edge 3} : Finset _).filter (fun e => (2 : Fin 4) ∈ e.1) = {k43Edge 3} := by decide
    have hf3 : ({k43Edge 2, k43Edge 3} : Finset _).filter (fun e => (3 : Fin 4) ∈ e.1) = {k43Edge 2} := by decide
    have hdim2 : Module.finrank F (⨆ e ∈ ({k43Edge 2, k43Edge 3} : Finset _).filter (fun e => (2 : Fin 4) ∈ e.1), radoV a 3 e.1 : Submodule F F[X]) = 2 := by
      have hEq : (⨆ e ∈ ({k43Edge 2, k43Edge 3} : Finset _).filter (fun e => (2 : Fin 4) ∈ e.1), radoV a 3 e.1 : Submodule F F[X]) = radoV a 3 (k43Edge 3).1 := by
        rw [hf2]
        exact le_antisymm (iSup₂_le fun e he => by rw [Finset.mem_singleton.mp he])
          (le_biSup (f := fun e : ↥(Hypergraph.completeUniform 4 3 (Nat.le_add_left 1 2)).edges => radoV a 3 e.1) (Finset.mem_singleton_self _))
      rw [hEq, hV3]
    have hdim3 : Module.finrank F (⨆ e ∈ ({k43Edge 2, k43Edge 3} : Finset _).filter (fun e => (3 : Fin 4) ∈ e.1), radoV a 3 e.1 : Submodule F F[X]) = 2 := by
      have hEq : (⨆ e ∈ ({k43Edge 2, k43Edge 3} : Finset _).filter (fun e => (3 : Fin 4) ∈ e.1), radoV a 3 e.1 : Submodule F F[X]) = radoV a 3 (k43Edge 2).1 := by
        rw [hf3]
        exact le_antisymm (iSup₂_le fun e he => by rw [Finset.mem_singleton.mp he])
          (le_biSup (f := fun e : ↥(Hypergraph.completeUniform 4 3 (Nat.le_add_left 1 2)).edges => radoV a 3 e.1) (Finset.mem_singleton_self _))
      rw [hEq, hV2]
    have hHC : Hypergraph.honestUsers (∅ : Finset (Fin 4)) = Finset.univ := by simp [Hypergraph.honestUsers]
    rw [hHC, Fin.sum_univ_four] at hR
    have h0' : (Module.finrank F (⨆ e ∈ ({k43Edge 2, k43Edge 3} : Finset _).filter (fun e => (0 : Fin 4) ∈ e.1), radoV a 3 e.1 : Submodule F F[X]) : ℝ) ≤ 3 :=
      by exact_mod_cast hle3 0
    have h1' : (Module.finrank F (⨆ e ∈ ({k43Edge 2, k43Edge 3} : Finset _).filter (fun e => (1 : Fin 4) ∈ e.1), radoV a 3 e.1 : Submodule F F[X]) : ℝ) ≤ 3 :=
      by exact_mod_cast hle3 1
    rw [hLHS, hdim2, hdim3] at hR
    norm_num at hR
    linarith

end RadoF2Counterexample

end InfoTheory.PaperProofs.SecureAggregationGroupwiseKeysCapacity
