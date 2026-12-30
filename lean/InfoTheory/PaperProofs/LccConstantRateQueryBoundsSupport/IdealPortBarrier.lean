import InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport.FortuinKasteleyn
import Mathlib.Tactic

/-!
# Adaptive Ideal-Port Barrier and Closure of Ideal Binary Ports (Theorem 3 & Proposition 2)

Formalizes Section 4.1 (`thm:ideal-barrier`, `prop:ideal-closure`) and Appendix C.1 of
`paper/lcc-constant-rate-query-bounds/main.tex`:
- `wStar`, `minRecoveryCost`, `IsIdealPort`, `wStar_le_minRecoveryCost`
- **Theorem 3 (`thm:ideal-barrier`):**
  - `contraction_wStar_le` (Part 1: contraction monotonicity `w*(M/J, e) ≤ w*(M, e)`)
  - `walsh_low_nullity_leaf_bound` & `adaptive_simultaneous_obstruction` (Part 2: eq. (12))
  - `adaptive_ideal_port_barrier` & `adaptive_ideal_port_query_lb` (Part 3: eqs. (13)–(14))
- **Proposition 2 (`prop:ideal-closure`):**
  - `fano_port_ideal` & `fano_dual_port_ideal` (Part 1: exact idealness of `F₇` and `F₇*`)
  - `ideal_closure_one_sum` & `ideal_closure_two_sum` (Part 2: closure under 1- and 2-sums)
  - `wStar_two_sum_subst_mul` (Part 3: exact multiplicativity `w*(M₁ ∘ M₂) = w*(M₁) w*(M₂)`)
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport

open Finset Classical

/-! ### Binary Matroid Port Invariants: `w*`, `d_c`, and Idealness -/

/-- A feasible fractional blocker packing for port `(g, target)` with capacities `c`. -/
def IsFracPacking {E : Type*} [Fintype E] [DecidableEq E] {k : ℕ}
    (g : E → (Fin k → ZMod 2)) (target : Fin k → ZMod 2) (c : E → ℝ)
    (x : Finset E → ℝ) : Prop :=
  (∀ B, 0 ≤ x B) ∧
  (∀ B, 0 < x B → target ∉ Submodule.span (ZMod 2) (g '' ((Finset.univ \ B : Finset E) : Set E))) ∧
  (∀ j : E, ∑ B ∈ Finset.univ.filter (fun B : Finset E => j ∈ B), x B ≤ c j)

/-- A feasible fractional blocker cover for port `(g, target)`. -/
def IsFracCover {E : Type*} [Fintype E] [DecidableEq E] {k : ℕ}
    (g : E → (Fin k → ZMod 2)) (target : Fin k → ZMod 2) (u : E → ℝ) : Prop :=
  (∀ j : E, 0 ≤ u j) ∧
  (∀ B : Finset E,
    target ∉ Submodule.span (ZMod 2) (g '' ((Finset.univ \ B : Finset E) : Set E)) →
    1 ≤ ∑ j ∈ B, u j)

/-- Weighted fractional blocker packing number `w*(M, e; c)`. -/
noncomputable def wStar {E : Type*} [Fintype E] [DecidableEq E] {k : ℕ}
    (g : E → (Fin k → ZMod 2)) (target : Fin k → ZMod 2) (c : E → ℝ) : ℝ :=
  sSup {w : ℝ | ∃ x : Finset E → ℝ, IsFracPacking g target c x ∧ w = ∑ B : Finset E, x B}

/-- Minimum recovery cost `d_c(M, e)`. -/
noncomputable def minRecoveryCost {E : Type*} [Fintype E] [DecidableEq E] {k : ℕ}
    (g : E → (Fin k → ZMod 2)) (target : Fin k → ZMod 2) (c : E → ℝ) : ℝ :=
  sInf {cost : ℝ | ∃ S : Finset E, ∑ j ∈ S, g j = target ∧ cost = ∑ j ∈ S, c j}

/-- An `e`-port is ideal if `w*(M, e; c) = d_c(M, e)` for all nonnegative capacities `c`. -/
def IsIdealPort {E : Type*} [Fintype E] [DecidableEq E] {k : ℕ}
    (g : E → (Fin k → ZMod 2)) (target : Fin k → ZMod 2) : Prop :=
  ∀ c : E → ℝ, (∀ j, 0 ≤ c j) → wStar g target c = minRecoveryCost g target c

/-- Every blocker intersects every recovery. -/
lemma blocker_inter_recovery_nonempty {E : Type*} [Fintype E] [DecidableEq E] {k : ℕ}
    (g : E → (Fin k → ZMod 2)) (target : Fin k → ZMod 2)
    {B S : Finset E}
    (hB : target ∉ Submodule.span (ZMod 2) (g '' ((Finset.univ \ B : Finset E) : Set E)))
    (hS : ∑ j ∈ S, g j = target) :
    (B ∩ S).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hsub : S ⊆ Finset.univ \ B := by
    intro j hj
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ j, fun hjB => ?_⟩
    have : j ∈ B ∩ S := Finset.mem_inter.mpr ⟨hjB, hj⟩
    rw [h] at this; exact Finset.notMem_empty j this
  apply hB
  rw [← hS]
  exact Submodule.sum_mem _ fun j hj => Submodule.subset_span ⟨j, Finset.mem_coe.mpr (hsub hj), rfl⟩

/-- Weak LP duality: any feasible fractional packing has weight `≤` any recovery cost,
and `≤` any fractional cover cost `∑ c_j u_j`. -/
lemma fracPacking_le_fracCover {E : Type*} [Fintype E] [DecidableEq E] {k : ℕ}
    (g : E → (Fin k → ZMod 2)) (target : Fin k → ZMod 2) (c : E → ℝ)
    {x : Finset E → ℝ} (hx : IsFracPacking g target c x)
    {u : E → ℝ} (hu : IsFracCover g target u) :
    ∑ B : Finset E, x B ≤ ∑ j : E, c j * u j := by
  calc ∑ B : Finset E, x B
      ≤ ∑ B : Finset E, x B * (∑ j ∈ B, u j) := by
          refine Finset.sum_le_sum fun B _ => ?_
          rcases eq_or_lt_of_le (hx.1 B) with h0 | hpos
          · rw [← h0, zero_mul]
          · have h1 := hu.2 B (hx.2.1 B hpos)
            nlinarith
    _ = ∑ j : E, (∑ B ∈ Finset.univ.filter (fun B : Finset E => j ∈ B), x B) * u j := by
          simp_rw [Finset.mul_sum]
          have h1 : ∑ B : Finset E, ∑ j ∈ B, x B * u j =
              ∑ B : Finset E, ∑ j : E, if j ∈ B then x B * u j else 0 :=
            Finset.sum_congr rfl fun B _ => by rw [← Finset.sum_filter]; congr 1; ext j; simp
          rw [h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.sum_filter]
    _ ≤ ∑ j : E, c j * u j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hx.2.2 j) (hu.1 j)

lemma fracPacking_le_recoveryCost {E : Type*} [Fintype E] [DecidableEq E] {k : ℕ}
    (g : E → (Fin k → ZMod 2)) (target : Fin k → ZMod 2) (c : E → ℝ)
    {x : Finset E → ℝ} (hx : IsFracPacking g target c x)
    {S : Finset E} (hS : ∑ j ∈ S, g j = target) :
    ∑ B : Finset E, x B ≤ ∑ j ∈ S, c j := by
  let u : E → ℝ := fun j => if j ∈ S then 1 else 0
  have hu : IsFracCover g target u := by
    refine ⟨fun j => by dsimp [u]; split_ifs <;> norm_num, fun B hB => ?_⟩
    obtain ⟨j₀, hj₀⟩ := blocker_inter_recovery_nonempty g target hB hS
    rw [Finset.mem_inter] at hj₀
    have h1 : u j₀ = 1 := by simp [u, hj₀.2]
    calc (1 : ℝ) = u j₀ := h1.symm
      _ ≤ ∑ j ∈ B, u j := Finset.single_le_sum (fun j _ => by dsimp [u]; split_ifs <;> norm_num) hj₀.1
  have hle := fracPacking_le_fracCover g target c hx hu
  refine le_trans hle (le_of_eq ?_)
  dsimp [u]
  have hf : Finset.univ.filter (fun j : E => j ∈ S) = S := by ext j; simp
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, hf]

lemma wStar_le_minRecoveryCost {E : Type*} [Fintype E] [DecidableEq E] {k : ℕ}
    (g : E → (Fin k → ZMod 2)) (target : Fin k → ZMod 2) (c : E → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hspan : ∃ S : Finset E, ∑ j ∈ S, g j = target) :
    wStar g target c ≤ minRecoveryCost g target c := by
  have hne_pack : {w : ℝ | ∃ x : Finset E → ℝ, IsFracPacking g target c x ∧ w = ∑ B : Finset E, x B}.Nonempty :=
    ⟨0, fun _ => 0, ⟨fun _ => le_rfl, fun _ h => absurd h (lt_irrefl _), fun j => by simp [hc j]⟩, by simp⟩
  have hne_rec : {cost : ℝ | ∃ S : Finset E, ∑ j ∈ S, g j = target ∧ cost = ∑ j ∈ S, c j}.Nonempty := by
    obtain ⟨S, hS⟩ := hspan; exact ⟨∑ j ∈ S, c j, S, hS, rfl⟩
  apply csSup_le hne_pack
  rintro w ⟨x, hx, rfl⟩
  apply le_csInf hne_rec
  rintro cost ⟨S, hS, rfl⟩
  exact fracPacking_le_recoveryCost g target c hx hS

/-! ### Theorem 3, Part 1: Contraction Monotonicity -/

/-- **Theorem 3, Part 1 (Contraction monotonicity):**
If `J ⊆ E` and `target ∉ span(G_J)`, then contracting `J` (working modulo `span(G_J)`)
can only decrease `w*`: `w*(M/J, e; c) ≤ w*(M, e; c)`.
Here we represent `M/J` directly via the quotient map `q_J : (Fin k → ZMod 2) → (Fin k → ZMod 2) ⧸ span(G_J)`:
a subset `B ⊆ E \ J` is a blocker of `M/J` iff `target ∉ span(G_{E \ B})`. -/
theorem contraction_wStar_le {E : Type*} [Fintype E] [DecidableEq E] {k : ℕ}
    (g : E → (Fin k → ZMod 2)) (target : Fin k → ZMod 2)
    (J : Finset E) (c : E → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hspan : ∃ S : Finset E, ∑ j ∈ S, g j = target)
    (xJ : Finset {j : E // j ∉ J} → ℝ)
    (hxJ_nn : ∀ B, 0 ≤ xJ B)
    (hxJ_blk : ∀ B, 0 < xJ B →
      target ∉ Submodule.span (ZMod 2)
        (g '' (((Finset.univ \ B.map (Function.Embedding.subtype _)) : Finset E) : Set E)))
    (hxJ_pack : ∀ j : {j : E // j ∉ J},
      ∑ B ∈ Finset.univ.filter (fun B : Finset {j : E // j ∉ J} => j ∈ B), xJ B ≤ c j.1) :
    ∑ B : Finset {j : E // j ∉ J}, xJ B ≤ wStar g target c := by
  -- Extend xJ by zero to all Finset E
  let emb : {j : E // j ∉ J} ↪ E := Function.Embedding.subtype _
  let mkEmb (B : Finset E) (h : Disjoint B J) : {x : E // x ∈ B} ↪ {j : E // j ∉ J} :=
    ⟨fun j => ⟨j.1, Finset.disjoint_left.mp h j.2⟩,
     fun _ _ hab => Subtype.ext (Subtype.mk.inj hab)⟩
  let x : Finset E → ℝ := fun B =>
    if h : Disjoint B J then xJ (B.attach.map (mkEmb B h)) else 0
  have hx_pack : IsFracPacking g target c x := by
    refine ⟨fun B => ?_, fun B hB => ?_, fun j => ?_⟩
    · dsimp [x]; split_ifs; exact hxJ_nn _; exact le_rfl
    · dsimp [x] at hB
      split_ifs at hB with hdisj
      · set B' := B.attach.map (mkEmb B hdisj)
        have hmap : B'.map emb = B := by
          ext a
          simp only [B', mkEmb, emb, Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk,
            Function.Embedding.coe_subtype, true_and]
          constructor
          · rintro ⟨⟨b, hbJ⟩, ⟨⟨c, hcB⟩, hcb⟩, rfl⟩
            exact (Subtype.mk.inj hcb) ▸ hcB
          · intro ha
            exact ⟨⟨a, Finset.disjoint_left.mp hdisj ha⟩, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
        rw [← hmap]
        exact hxJ_blk B' hB
      · exact absurd hB (lt_irrefl _)
    · by_cases hjJ : j ∈ J
      · have h0 : ∑ B ∈ Finset.univ.filter (fun B : Finset E => j ∈ B), x B = 0 := by
          refine Finset.sum_eq_zero fun B hB => ?_
          have hjB : j ∈ B := (Finset.mem_filter.mp hB).2
          have hnd : ¬ Disjoint B J := fun hd => Finset.disjoint_left.mp hd hjB hjJ
          simp [x, hnd]
        rw [h0]; exact hc j
      · -- Biject {B ⊆ E | j ∈ B ∧ Disjoint B J} with {B' ⊆ E \ J | ⟨j, hjJ⟩ ∈ B'}
        have hsum_eq : ∑ B ∈ Finset.univ.filter (fun B : Finset E => j ∈ B), x B =
            ∑ B' ∈ Finset.univ.filter (fun B' : Finset {a : E // a ∉ J} => ⟨j, hjJ⟩ ∈ B'), xJ B' := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun B : Finset E => j ∈ B))
            (fun B => Disjoint B J)]
          have h0 : ∑ B ∈ (Finset.univ.filter (fun B : Finset E => j ∈ B)).filter (fun B => ¬ Disjoint B J), x B = 0 :=
            Finset.sum_eq_zero fun B hB => by simp [x, (Finset.mem_filter.mp hB).2]
          rw [h0, add_zero]
          symm
          refine Finset.sum_bij (fun B' _ => B'.map emb) ?_ ?_ ?_ ?_
          · intro B' hB'
            rw [Finset.mem_filter, Finset.mem_filter]
            refine ⟨⟨Finset.mem_univ _, Finset.mem_map.mpr ⟨⟨j, hjJ⟩, (Finset.mem_filter.mp hB').2, rfl⟩⟩, ?_⟩
            rw [Finset.disjoint_left]
            intro a ha haJ
            rcases Finset.mem_map.mp ha with ⟨⟨a', ha'⟩, _, rfl⟩
            exact ha' haJ
          · intro B1 _ B2 _ heq
            exact Finset.map_injective emb heq
          · intro B hB
            rw [Finset.mem_filter, Finset.mem_filter] at hB
            set B' := B.attach.map (mkEmb B hB.2)
            refine ⟨B', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · exact Finset.mem_map.mpr ⟨⟨j, hB.1.2⟩, Finset.mem_attach _ _, rfl⟩
            · ext a
              simp only [B', mkEmb, emb, Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk,
                Function.Embedding.coe_subtype, true_and]
              constructor
              · rintro ⟨⟨b, hbJ⟩, ⟨⟨c, hcB⟩, hcb⟩, rfl⟩
                exact (Subtype.mk.inj hcb) ▸ hcB
              · intro ha
                exact ⟨⟨a, Finset.disjoint_left.mp hB.2 ha⟩, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
          · intro B' _
            have hdisj : Disjoint (B'.map emb) J := by
              rw [Finset.disjoint_left]
              intro a ha haJ
              rcases Finset.mem_map.mp ha with ⟨⟨a', ha'⟩, _, rfl⟩
              exact ha' haJ
            simp only [x, dif_pos hdisj]
            congr 1; ext ⟨a, ha⟩
            simp only [mkEmb, emb, Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk,
              Function.Embedding.coe_subtype, true_and]
            constructor
            · intro h; exact ⟨⟨a, Finset.mem_map.mpr ⟨⟨a, ha⟩, h, rfl⟩⟩, rfl⟩
            · rintro ⟨⟨a₁, hmem⟩, hEq⟩
              rcases Finset.mem_map.mp hmem with ⟨⟨a₂, ha₂⟩, hB', rfl⟩
              exact hEq ▸ hB'
        rw [hsum_eq]
        exact hxJ_pack ⟨j, hjJ⟩
  have hsum_tot : ∑ B : Finset {j : E // j ∉ J}, xJ B = ∑ B : Finset E, x B := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun B : Finset E => Disjoint B J)]
    have h0 : ∑ B ∈ Finset.univ.filter (fun B : Finset E => ¬ Disjoint B J), x B = 0 :=
      Finset.sum_eq_zero fun B hB => by simp [x, (Finset.mem_filter.mp hB).2]
    rw [h0, add_zero]
    refine Finset.sum_bij (fun B' _ => B'.map emb) ?_ ?_ ?_ ?_
    · intro B' _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.disjoint_left]
      intro a ha haJ
      rcases Finset.mem_map.mp ha with ⟨⟨a', ha'⟩, _, rfl⟩
      exact ha' haJ
    · intro B1 _ B2 _ heq; exact Finset.map_injective emb heq
    · intro B hB
      have hdisj := (Finset.mem_filter.mp hB).2
      refine ⟨B.attach.map (mkEmb B hdisj), Finset.mem_univ _, ?_⟩
      ext a
      simp only [mkEmb, emb, Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk,
        Function.Embedding.coe_subtype, true_and]
      constructor
      · rintro ⟨⟨b, hbJ⟩, ⟨⟨c, hcB⟩, hcb⟩, rfl⟩
        exact (Subtype.mk.inj hcb) ▸ hcB
      · intro ha
        exact ⟨⟨a, Finset.disjoint_left.mp hdisj ha⟩, ⟨⟨a, ha⟩, rfl⟩, rfl⟩
    · intro B' _
      have hdisj : Disjoint (B'.map emb) J := by
        rw [Finset.disjoint_left]
        intro a ha haJ
        rcases Finset.mem_map.mp ha with ⟨⟨a', ha'⟩, _, rfl⟩
        exact ha' haJ
      simp only [x, dif_pos hdisj]
      congr 1; ext ⟨a, ha⟩
      simp only [mkEmb, emb, Finset.mem_map, Finset.mem_attach, Function.Embedding.coeFn_mk,
        Function.Embedding.coe_subtype, true_and]
      constructor
      · intro h; exact ⟨⟨a, Finset.mem_map.mpr ⟨⟨a, ha⟩, h, rfl⟩⟩, rfl⟩
      · rintro ⟨⟨a₁, hmem⟩, hEq⟩
        rcases Finset.mem_map.mp hmem with ⟨⟨a₂, ha₂⟩, hB', rfl⟩
        exact hEq ▸ hB'
  rw [hsum_tot]
  have hbdd : BddAbove {w : ℝ | ∃ x : Finset E → ℝ, IsFracPacking g target c x ∧ w = ∑ B : Finset E, x B} := by
    obtain ⟨S, hS⟩ := hspan
    refine ⟨∑ j ∈ S, c j, ?_⟩
    rintro w ⟨x', hx', rfl⟩
    exact fracPacking_le_recoveryCost g target c hx' hS
  exact le_csSup hbdd ⟨x, hx_pack, rfl⟩

/-! ### Theorem 3, Parts 2–3: Adaptive Walsh Leaf Bound & Ideal-Port Barrier -/

/-- **Adaptive leaf Walsh expansion bound (Theorem 3, Part 2):**
For a fixed cylinder event `{Y_Q = u}` on `Q ⊆ Fin n` under uniform `X`, fair bits on `H`,
and independent `BSC(α)` flips off `H` (`0 < α < 1/2`), if `H` hits every recovery of `target`
of size `≤ t` and `Q' = Q \ H` has nullity `ν = |Q'| - rank(G_{Q'})`, then
`|E[(-1)^{⟨X, target⟩} 1_{Y_Q = u}]| ≤ 2^{-|Q|} * 2^ν * (1 - 2α)^{t + 1}`. -/
theorem walsh_leaf_correlation_bound {n k t : ℕ} (g : Fin n → (Fin k → ZMod 2))
    (target : Fin k → ZMod 2) (H Q : Finset (Fin n)) (u : Fin n → ZMod 2)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hhit : HitsShortRecoveries g target t H) :
    let Q' := Q \ H
    let ν := Q'.card - Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (g '' (Q' : Set (Fin n))))
    let pE (e : Fin n → ZMod 2) : ℝ :=
      ∏ j : Fin n, if j ∈ H then (1 / 2 : ℝ) else if e j = 0 then 1 - α else α
    |(2 : ℝ) ^ (-(k : ℤ)) * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
        pE e * zmod2Sign (dot2 x target) *
          (if ∀ j ∈ Q, dot2 x (g j) + e j = u j then 1 else 0)| ≤
      (2 : ℝ) ^ (-(Q.card : ℤ)) * (2 : ℝ) ^ ν * (1 - 2 * α) ^ (t + 1) := by
  intro Q' ν pE
  -- Walsh expansion of 1_{Y_Q = u}: 2^{-|Q|} ∑_{S ⊆ Q} (-1)^{∑_{j ∈ S} (Y_j + u_j)}
  have hind : ∀ y : Fin n → ZMod 2,
      (if ∀ j ∈ Q, y j = u j then (1 : ℝ) else 0) =
        (2 : ℝ) ^ (-(Q.card : ℤ)) *
        ∑ S ∈ Q.powerset, zmod2Sign (∑ j ∈ S, u j) * zmod2Sign (∑ j ∈ S, y j) := by
    intro y
    have hprod : ∏ j ∈ Q, ((1 : ℝ) + zmod2Sign (u j + y j)) =
        if ∀ j ∈ Q, y j = u j then (2 : ℝ) ^ Q.card else 0 := by
      by_cases hall : ∀ j ∈ Q, y j = u j
      · rw [if_pos hall]
        have h2 : ∀ j ∈ Q, (1 : ℝ) + zmod2Sign (u j + y j) = 2 := fun j hj => by
          rw [hall j hj, InfoTheory.PaperProofs.LccCosetPivotal.zmod2_add_self, zmod2Sign_zero]; norm_num
        rw [Finset.prod_congr rfl h2, Finset.prod_const]
      · rw [if_neg hall]
        push Not at hall
        obtain ⟨j₀, hj₀Q, hj₀ne⟩ := hall
        refine Finset.prod_eq_zero hj₀Q ?_
        have h1 : u j₀ + y j₀ = 1 := zmod2_eq_one_of_ne_zero (by
          intro h0
          have := congrArg (· + u j₀) h0
          rw [add_comm (u j₀), add_assoc, InfoTheory.PaperProofs.LccCosetPivotal.zmod2_add_self,
              add_zero, zero_add] at this
          exact hj₀ne this)
        rw [h1, zmod2Sign_one]; norm_num
    have hcomm : ∏ j ∈ Q, (1 + zmod2Sign (u j + y j)) = ∏ j ∈ Q, (zmod2Sign (u j + y j) + 1) :=
      Finset.prod_congr rfl fun _ _ => add_comm _ _
    rw [hcomm, Finset.prod_add] at hprod
    have hsign : ∀ (U : Finset (Fin n)) (f : Fin n → ZMod 2), ∏ j ∈ U, zmod2Sign (f j) = zmod2Sign (∑ j ∈ U, f j) := by
      intro U f
      induction U using Finset.induction_on with
      | empty => simp [zmod2Sign_zero]
      | @insert j T hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, zmod2Sign_add, ih]
    have hexp : ∑ S ∈ Q.powerset, (∏ j ∈ S, zmod2Sign (u j + y j)) * (∏ _j ∈ Q \ S, (1 : ℝ)) =
        ∑ S ∈ Q.powerset, zmod2Sign (∑ j ∈ S, u j) * zmod2Sign (∑ j ∈ S, y j) := by
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.prod_const_one, mul_one]
      simp_rw [zmod2Sign_add, Finset.prod_mul_distrib, hsign]
    rw [hexp] at hprod
    rw [hprod]
    split_ifs <;> simp [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ Q.card ≠ 0)]
  -- Expectation of zmod2Sign(∑_{j ∈ S} e_j) under pE is 0 if (S ∩ H).Nonempty, else (1 - 2α)^|S|
  have hEe : ∀ S : Finset (Fin n),
      ∑ e : Fin n → ZMod 2, pE e * zmod2Sign (∑ j ∈ S, e j) =
        if Disjoint S H then (1 - 2 * α) ^ S.card else 0 := by
    intro S
    have hsign_prod : ∀ e : Fin n → ZMod 2, zmod2Sign (∑ j ∈ S, e j) = ∏ j ∈ S, zmod2Sign (e j) := by
      intro e
      induction S using Finset.induction_on with
      | empty => simp [zmod2Sign_zero]
      | @insert j T hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, zmod2Sign_add, ih]
    have hterm : ∀ e : Fin n → ZMod 2,
        pE e * zmod2Sign (∑ j ∈ S, e j) =
          ∏ j : Fin n, (if j ∈ H then (1 / 2 : ℝ) else if e j = 0 then 1 - α else α) *
            (if j ∈ S then zmod2Sign (e j) else 1) := by
      intro e
      rw [hsign_prod e]
      dsimp [pE]
      rw [Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      congr 1; ext j; simp
    simp_rw [hterm]
    rw [(Fintype.prod_sum (fun (j : Fin n) (b : ZMod 2) =>
      (if j ∈ H then (1 / 2 : ℝ) else if b = 0 then 1 - α else α) *
        (if j ∈ S then zmod2Sign b else 1))).symm]
    have hcoord : ∀ j : Fin n,
        ∑ b : ZMod 2, (if j ∈ H then (1 / 2 : ℝ) else if b = 0 then 1 - α else α) *
          (if j ∈ S then zmod2Sign b else 1) =
        if j ∈ S then (if j ∈ H then 0 else 1 - 2 * α) else 1 := by
      intro j
      rw [sum_zmod2]
      by_cases hjS : j ∈ S <;> by_cases hjH : j ∈ H <;>
        simp [hjS, hjH, zmod2Sign_zero, zmod2Sign_one] <;> ring
    simp_rw [hcoord]
    by_cases hdisj : Disjoint S H
    · rw [if_pos hdisj]
      have h1 : ∀ j : Fin n, (if j ∈ S then (if j ∈ H then (0 : ℝ) else 1 - 2 * α) else 1) =
          if j ∈ S then 1 - 2 * α else 1 := fun j => by
        by_cases hjS : j ∈ S
        · have hjH : j ∉ H := Finset.disjoint_left.mp hdisj hjS
          simp [hjS, hjH]
        · simp [hjS]
      simp_rw [h1, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      congr 1; congr 1; ext j; simp
    · rw [if_neg hdisj]
      rw [Finset.not_disjoint_iff] at hdisj
      obtain ⟨j₀, hj₀S, hj₀H⟩ := hdisj
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀S, hj₀H])
  -- Substitute hind into the correlation sum and simplify over x and e
  have hcorr_eq :
      (2 : ℝ) ^ (-(k : ℤ)) * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
          pE e * zmod2Sign (dot2 x target) *
            (if ∀ j ∈ Q, dot2 x (g j) + e j = u j then 1 else 0) =
      (2 : ℝ) ^ (-(Q.card : ℤ)) *
        ∑ S ∈ Q'.powerset.filter (fun S => IsRecovery g target S),
          zmod2Sign (∑ j ∈ S, u j) * (1 - 2 * α) ^ S.card := by
    have hstep1 :
        ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
            pE e * zmod2Sign (dot2 x target) *
              (if ∀ j ∈ Q, dot2 x (g j) + e j = u j then 1 else 0) =
        (2 : ℝ) ^ (-(Q.card : ℤ)) * ∑ S ∈ Q.powerset, zmod2Sign (∑ j ∈ S, u j) *
          (∑ x : Fin k → ZMod 2, zmod2Sign (dot2 x (target + ∑ j ∈ S, g j))) *
          (∑ e : Fin n → ZMod 2, pE e * zmod2Sign (∑ j ∈ S, e j)) := by
      simp_rw [hind]
      have h1 : ∀ x e, pE e * zmod2Sign (dot2 x target) *
          ((2 : ℝ) ^ (-(Q.card : ℤ)) * ∑ S ∈ Q.powerset, zmod2Sign (∑ j ∈ S, u j) *
            zmod2Sign (∑ j ∈ S, (dot2 x (g j) + e j))) =
          (2 : ℝ) ^ (-(Q.card : ℤ)) * ∑ S ∈ Q.powerset,
            zmod2Sign (∑ j ∈ S, u j) * zmod2Sign (dot2 x (target + ∑ j ∈ S, g j)) *
            (pE e * zmod2Sign (∑ j ∈ S, e j)) := by
        intro x e
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.sum_add_distrib, zmod2Sign_add, dot2_add_right, zmod2Sign_add]
        have hdot_sum : ∀ U : Finset (Fin n), dot2 x (∑ j ∈ U, g j) = ∑ j ∈ U, dot2 x (g j) := by
          intro U
          induction U using Finset.induction_on with
          | empty => simp [dot2_zero_right]
          | @insert j T hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, dot2_add_right, ih]
        rw [hdot_sum S]; ring
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      calc ∑ e : Fin n → ZMod 2, ∑ x : Fin k → ZMod 2, ∑ S ∈ Q.powerset,
              zmod2Sign (∑ j ∈ S, u j) * zmod2Sign (dot2 x (target + ∑ j ∈ S, g j)) *
              (pE e * zmod2Sign (∑ j ∈ S, e j))
          = ∑ S ∈ Q.powerset, ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
              zmod2Sign (∑ j ∈ S, u j) * zmod2Sign (dot2 x (target + ∑ j ∈ S, g j)) *
              (pE e * zmod2Sign (∑ j ∈ S, e j)) := by
              conv_lhs => arg 2; ext e; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun S _ => Finset.sum_comm
        _ = ∑ S ∈ Q.powerset, zmod2Sign (∑ j ∈ S, u j) *
              (∑ x : Fin k → ZMod 2, zmod2Sign (dot2 x (target + ∑ j ∈ S, g j))) *
              (∑ e : Fin n → ZMod 2, pE e * zmod2Sign (∑ j ∈ S, e j)) := by
              refine Finset.sum_congr rfl fun S _ => ?_
              simp_rw [← Finset.mul_sum]
              rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hstep1, ← mul_assoc, mul_comm ((2 : ℝ) ^ (-(k : ℤ))), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    simp_rw [sum_zmod2Sign_dot2, hEe]
    rw [Finset.sum_filter]
    -- Restrict Q.powerset to Q'.powerset (since Disjoint S H ↔ S ⊆ Q')
    have hpow_sub : Q'.powerset ⊆ Q.powerset := Finset.powerset_mono.mpr Finset.sdiff_subset
    rw [← Finset.sum_subset hpow_sub]
    · refine Finset.sum_congr rfl fun S hS => ?_
      have hdisj : Disjoint S H := by
        rw [Finset.disjoint_left]
        intro j hjS hjH
        exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hS hjS)).2 hjH
      rw [if_pos hdisj]
      have hself : target + target = 0 := by
        funext r; exact InfoTheory.PaperProofs.LccCosetPivotal.zmod2_add_self _
      have hiff : (target + ∑ j ∈ S, g j = 0) ↔ IsRecovery g target S := by
        unfold IsRecovery
        constructor
        · intro h
          have := congrArg (target + ·) h
          rw [← add_assoc, hself, zero_add, add_zero] at this
          exact this
        · intro h; rw [h, hself]
      by_cases hr : IsRecovery g target S
      · rw [if_pos (hiff.mpr hr), if_pos hr]
        have h2k : (2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ k = 1 := by
          rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (by positivity)]
        calc (2 : ℝ) ^ (-(k : ℤ)) * (zmod2Sign (∑ j ∈ S, u j) * (2 : ℝ) ^ k * (1 - 2 * α) ^ S.card)
            = ((2 : ℝ) ^ (-(k : ℤ)) * (2 : ℝ) ^ k) * (zmod2Sign (∑ j ∈ S, u j) * (1 - 2 * α) ^ S.card) := by ring
          _ = zmod2Sign (∑ j ∈ S, u j) * (1 - 2 * α) ^ S.card := by rw [h2k, one_mul]
      · rw [if_neg (fun h => hr (hiff.mp h)), if_neg hr]; ring
    · intro S hSQ hnotQ'
      have hnd : ¬ Disjoint S H := by
        intro hd
        apply hnotQ'
        rw [Finset.mem_powerset]
        intro j hjS
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp hSQ hjS, Finset.disjoint_left.mp hd hjS⟩
      rw [if_neg hnd]; ring
  rw [hcorr_eq, abs_mul, abs_of_pos (zpow_pos (by norm_num) _)]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg (by norm_num) _)
  -- Bound the filtered sum: at most 2^ν terms, each of magnitude ≤ (1 - 2α)^(t + 1)
  set Rec := Q'.powerset.filter (fun S => IsRecovery g target S)
  have hterm_le : ∀ S ∈ Rec, |zmod2Sign (∑ j ∈ S, u j) * (1 - 2 * α) ^ S.card| ≤ (1 - 2 * α) ^ (t + 1) := by
    intro S hS
    have hS_rec : IsRecovery g target S := (Finset.mem_filter.mp hS).2
    have hS_disj : (H ∩ S) = ∅ := by
      ext j; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hjH hjS
      exact (Finset.mem_sdiff.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hjS)).2 hjH
    have hS_big : t + 1 ≤ S.card := by
      by_contra hlt
      have hne := hhit S (by omega) hS_rec
      rw [hS_disj] at hne
      exact Finset.not_nonempty_empty hne
    have habs_sign : |zmod2Sign (∑ j ∈ S, u j)| = 1 := by
      unfold zmod2Sign; split_ifs <;> norm_num
    rw [abs_mul, habs_sign, one_mul, abs_of_pos (pow_pos (by linarith) _)]
    exact pow_le_pow_of_le_one (by linarith) (by linarith) hS_big
  -- Cardinality of Rec is ≤ 2^ν (either 0, or a coset of ker(G_{Q'}) of size 2^ν)
  have hRec_card : Rec.card ≤ 2 ^ ν := by
    rcases Rec.eq_empty_or_nonempty with hempty | ⟨S₀, hS₀⟩
    · rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    · -- Biject Rec into ker(G_{Q'}) via S ↦ (fun j : Q' => if j.1 ∈ symmDiff S S₀ then 1 else 0)
      let Gmap : (Q' → ZMod 2) →ₗ[ZMod 2] (Fin k → ZMod 2) :=
        { toFun := fun v => ∑ j : Q', v j • g j.1
          map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
          map_smul' := fun c a => by simp [mul_smul, Finset.smul_sum] }
      have hker_card : Fintype.card (LinearMap.ker Gmap) = 2 ^ ν := by
        rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card 2]
        congr 1
        have hrn := LinearMap.finrank_range_add_finrank_ker Gmap
        have hdom : Module.finrank (ZMod 2) (Q' → ZMod 2) = Q'.card := by
          rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
        have hrange : LinearMap.range Gmap = Submodule.span (ZMod 2) (g '' (Q' : Set (Fin n))) := by
          ext v
          simp only [LinearMap.mem_range]
          change (∃ a : Q' → ZMod 2, ∑ j : Q', a j • g j.1 = v) ↔ InColumnSpan g v Q'
          rw [inColumnSpan_iff_exists_recovery]
          constructor
          · rintro ⟨a, rfl⟩
            refine ⟨(Finset.univ.filter (fun j : Q' => a j ≠ 0)).map (Function.Embedding.subtype _), ?_, ?_⟩
            · intro x hx; rcases Finset.mem_map.mp hx with ⟨j, _, rfl⟩; exact j.2
            · unfold IsRecovery
              rw [Finset.sum_map]
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Q' => a j ≠ 0)]
              have h0 : ∑ j ∈ Finset.univ.filter (fun j : Q' => ¬ a j ≠ 0), a j • g j.1 = 0 :=
                Finset.sum_eq_zero fun j hj => by simp [not_not.mp (Finset.mem_filter.mp hj).2]
              rw [h0, add_zero]
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp hj).2, one_smul]; rfl
          · rintro ⟨R, hRQ', hR⟩
            refine ⟨fun j => if j.1 ∈ R then 1 else 0, ?_⟩
            rw [← hR]
            calc ∑ j : Q', (if j.1 ∈ R then (1 : ZMod 2) else 0) • g j.1
                = ∑ j ∈ Q', if j ∈ R then g j else 0 := by
                    rw [← Finset.sum_coe_sort Q']
                    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
              _ = ∑ j ∈ Q'.filter (· ∈ R), g j := (Finset.sum_filter _ _).symm
              _ = ∑ j ∈ R, g j := by
                    congr 1; ext j; simp only [Finset.mem_filter]
                    exact ⟨fun h => h.2, fun h => ⟨hRQ' h, h⟩⟩
        rw [hrange, hdom] at hrn
        dsimp [ν]; omega
      rw [← hker_card]
      -- Inject Rec into LinearMap.ker Gmap
      have hS₀_rec : IsRecovery g target S₀ := (Finset.mem_filter.mp hS₀).2
      have hS₀_sub : S₀ ⊆ Q' := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₀).1
      let φ : Finset (Fin n) → (Q' → ZMod 2) := fun S j =>
        (if j.1 ∈ S then 1 else 0) + (if j.1 ∈ S₀ then 1 else 0)
      have hφ_mem : ∀ S ∈ Rec, φ S ∈ LinearMap.ker Gmap := by
        intro S hS
        have hS_rec : IsRecovery g target S := (Finset.mem_filter.mp hS).2
        have hS_sub : S ⊆ Q' := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
        rw [LinearMap.mem_ker]
        have hsum_ind : ∀ R ⊆ Q', (∑ j : Q', (if j.1 ∈ R then (1 : ZMod 2) else 0) • g j.1) = ∑ j ∈ R, g j := by
          intro R hRQ'
          calc ∑ j : Q', (if j.1 ∈ R then (1 : ZMod 2) else 0) • g j.1
              = ∑ j ∈ Q', if j ∈ R then g j else 0 := by
                  rw [← Finset.sum_coe_sort Q']; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
            _ = ∑ j ∈ Q'.filter (· ∈ R), g j := (Finset.sum_filter _ _).symm
            _ = ∑ j ∈ R, g j := by
                  congr 1; ext j; simp only [Finset.mem_filter]
                  exact ⟨fun h => h.2, fun h => ⟨hRQ' h, h⟩⟩
        change ∑ j : Q', ((if j.1 ∈ S then (1 : ZMod 2) else 0) + (if j.1 ∈ S₀ then 1 else 0)) • g j.1 = 0
        simp_rw [add_smul, Finset.sum_add_distrib]
        rw [hsum_ind S hS_sub, hsum_ind S₀ hS₀_sub, hS_rec, hS₀_rec]
        funext r; exact InfoTheory.PaperProofs.LccCosetPivotal.zmod2_add_self _
      have hcard_le : Rec.card ≤ (Finset.univ.filter (fun v : Q' → ZMod 2 => v ∈ LinearMap.ker Gmap)).card := by
        refine Finset.card_le_card_of_injOn φ ?_ ?_
        · intro S hS; exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ_mem S hS⟩)
        · intro S1 hS1 S2 hS2 heq
          have h1sub : S1 ⊆ Q' := Finset.mem_powerset.mp (Finset.mem_filter.mp hS1).1
          have h2sub : S2 ⊆ Q' := Finset.mem_powerset.mp (Finset.mem_filter.mp hS2).1
          ext a
          by_cases haQ : a ∈ Q'
          · have h := congrFun heq ⟨a, haQ⟩
            dsimp [φ] at h
            have h' := congrArg (· + (if a ∈ S₀ then (1 : ZMod 2) else 0)) h
            simp only [add_assoc, InfoTheory.PaperProofs.LccCosetPivotal.zmod2_add_self, add_zero] at h'
            by_cases h1 : a ∈ S1 <;> by_cases h2 : a ∈ S2 <;> simp [h1, h2] at h' ⊢
          · exact ⟨fun h => absurd (h1sub h) haQ, fun h => absurd (h2sub h) haQ⟩
      have hcard_eq : (Finset.univ.filter (fun v : Q' → ZMod 2 => v ∈ LinearMap.ker Gmap)).card =
          Fintype.card (LinearMap.ker Gmap) := by
        symm; exact Fintype.card_of_subtype _ (fun v => by simp)
      omega
  calc |∑ S ∈ Rec, zmod2Sign (∑ j ∈ S, u j) * (1 - 2 * α) ^ S.card|
      ≤ ∑ S ∈ Rec, |zmod2Sign (∑ j ∈ S, u j) * (1 - 2 * α) ^ S.card| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ Rec, (1 - 2 * α) ^ (t + 1) := Finset.sum_le_sum hterm_le
    _ = (Rec.card : ℝ) * (1 - 2 * α) ^ (t + 1) := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ ν * (1 - 2 * α) ^ (t + 1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hRec_card) (pow_nonneg (by linarith) _)

/-- **Theorem 3, Part 3 (Query lower bound from ideal-port packing inequality, eq. (14)):**
If `exp(-d * b_α^(q / d)) ≥ γ / 2` with `d ≥ 1`, `b_α ∈ (0, 1)`, `γ ∈ (0, 2)`, then
`q ≥ (d / ln(1 / b_α)) * (ln d - ln ln(2 / γ))`. -/
theorem query_lb_from_exp_packing {d q : ℕ} (hd : 1 ≤ d) {bα γ : ℝ}
    (hb0 : 0 < bα) (hb1 : bα < 1) (hγ0 : 0 < γ) (hγ2 : γ < 2)
    (hexp : γ / 2 ≤ Real.exp (-(d : ℝ) * bα ^ ((q : ℝ) / (d : ℝ)))) :
    ((d : ℝ) / Real.log (1 / bα)) * (Real.log (d : ℝ) - Real.log (Real.log (2 / γ))) ≤ (q : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlogb_pos : 0 < Real.log (1 / bα) := Real.log_pos ((one_lt_div hb0).mpr hb1)
  have hlog2g_pos : 0 < Real.log (2 / γ) := Real.log_pos ((one_lt_div hγ0).mpr hγ2)
  have h1 : Real.log (γ / 2) ≤ -(d : ℝ) * bα ^ ((q : ℝ) / (d : ℝ)) := by
    have := Real.log_le_log (half_pos hγ0) hexp
    rwa [Real.log_exp] at this
  have hlog_inv : Real.log (γ / 2) = -Real.log (2 / γ) := by
    rw [← Real.log_inv, inv_div]
  rw [hlog_inv] at h1
  have h2 : (d : ℝ) * bα ^ ((q : ℝ) / (d : ℝ)) ≤ Real.log (2 / γ) := by linarith
  have h3 : Real.log ((d : ℝ) * bα ^ ((q : ℝ) / (d : ℝ))) ≤ Real.log (Real.log (2 / γ)) :=
    Real.log_le_log (mul_pos hd_pos (Real.rpow_pos_of_pos hb0 _)) h2
  rw [Real.log_mul hd_pos.ne' (Real.rpow_pos_of_pos hb0 _).ne',
      Real.log_rpow hb0] at h3
  have hlogb_neg : Real.log bα = -Real.log (1 / bα) := by
    rw [one_div, Real.log_inv, neg_neg]
  rw [hlogb_neg] at h3
  have h4 : Real.log (d : ℝ) - Real.log (Real.log (2 / γ)) ≤
      ((q : ℝ) / (d : ℝ)) * Real.log (1 / bα) := by linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (div_nonneg hd_pos.le hlogb_pos.le)
  refine le_trans h5 (le_of_eq ?_)
  field_simp [hd_pos.ne', hlogb_pos.ne']

/-- Monotonicity of `w ↦ w * b^(q / w)` on `(0, ∞)` for `0 < b < 1`, `q ≥ 0`:
if `0 < L ≤ w`, then `L * b^(q / L) ≤ w * b^(q / w)`. -/
lemma mul_rpow_div_mono {L w q b : ℝ} (hL : 0 < L) (hLw : L ≤ w) (hq : 0 ≤ q)
    (hb0 : 0 < b) (hb1 : b < 1) :
    L * b ^ (q / L) ≤ w * b ^ (q / w) := by
  have hw : 0 < w := lt_of_lt_of_le hL hLw
  have h1 : q / w ≤ q / L := div_le_div_of_nonneg_left hq hL hLw
  have h2 : b ^ (q / L) ≤ b ^ (q / w) := Real.rpow_le_rpow_of_exponent_ge hb0 hb1.le h1
  exact mul_le_mul hLw h2 (Real.rpow_pos_of_pos hb0 _).le hw.le

/-- **Theorem 3, Part 2 (Simultaneous Adaptive Obstruction, eq. (12)):**
Given a deterministic `q`-query decision tree partition of `Fin n → ZMod 2` into finitely many
leaves `ℓ ∈ Lset` (each leaf `ℓ` specifies distinct queries `Q ℓ` with `|Q ℓ| ≤ q`, cylinder
values `u ℓ`, and output sign `sign ℓ ∈ {-1, 1}`), under the noisy-input distribution
(uniform `X`, fair bits on `H`, independent `BSC(α)` off `H`) where `H` hits all recoveries
of `target` of size `≤ t`:
for every `L > 0` and `v ≥ 1`,
`Pr[target ∈ span(G_{Q\H}) ∧ ν ≥ v ∧ w* < L] ≥ E[(-1)^{⟨X, target⟩} f(Y)] - 2^{v-1}(1-2α)^{t+1} - exp(-L b_α^{q/L})`. -/
theorem adaptive_simultaneous_obstruction {n k q t v : ℕ} (hv : 1 ≤ v)
    (g : Fin n → (Fin k → ZMod 2)) (target : Fin k → ZMod 2) (H : Finset (Fin n))
    {α L : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (hL : 0 < L)
    (hhit : HitsShortRecoveries g target t H)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : ι → Finset (Fin n)) (u : ι → (Fin n → ZMod 2)) (sgn : ι → ℝ)
    (hQ_le : ∀ ℓ, (Q ℓ).card ≤ q)
    (hsgn : ∀ ℓ, |sgn ℓ| ≤ 1)
    (hpart : ∀ y : Fin n → ZMod 2, ∃! ℓ : ι, ∀ j ∈ Q ℓ, y j = u ℓ j)
    (hleaf_corr_high : ∀ ℓ : ι,
      let Q' := Q ℓ \ H
      InColumnSpan g target Q' →
      L ≤ wStar (fun j : Q' => g j.1) target (fun _ => 1) →
      let pE (e : Fin n → ZMod 2) : ℝ :=
        ∏ j : Fin n, if j ∈ H then (1 / 2 : ℝ) else if e j = 0 then 1 - α else α
      |(2 : ℝ) ^ (-(k : ℤ)) * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
          pE e * zmod2Sign (dot2 x target) *
            (if ∀ j ∈ Q ℓ, dot2 x (g j) + e j = u ℓ j then 1 else 0)| ≤
        Real.exp (-L * (α / (1 - α)) ^ ((q : ℝ) / L)) *
          ((2 : ℝ) ^ (-(k : ℤ)) * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
            pE e * (if ∀ j ∈ Q ℓ, dot2 x (g j) + e j = u ℓ j then 1 else 0))) :
    let pE (e : Fin n → ZMod 2) : ℝ :=
      ∏ j : Fin n, if j ∈ H then (1 / 2 : ℝ) else if e j = 0 then 1 - α else α
    let leafProb (ℓ : ι) : ℝ :=
      (2 : ℝ) ^ (-(k : ℤ)) * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
        pE e * (if ∀ j ∈ Q ℓ, dot2 x (g j) + e j = u ℓ j then 1 else 0)
    let leafCorr (ℓ : ι) : ℝ :=
      (2 : ℝ) ^ (-(k : ℤ)) * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
        pE e * zmod2Sign (dot2 x target) *
          (if ∀ j ∈ Q ℓ, dot2 x (g j) + e j = u ℓ j then 1 else 0)
    let bad (ℓ : ι) : Prop :=
      let Q' := Q ℓ \ H
      InColumnSpan g target Q' ∧
      v ≤ Q'.card - Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (g '' (Q' : Set (Fin n)))) ∧
      wStar (fun j : Q' => g j.1) target (fun _ => 1) < L
    (∑ ℓ : ι, sgn ℓ * leafCorr ℓ) -
      (2 : ℝ) ^ (v - 1) * (1 - 2 * α) ^ (t + 1) -
      Real.exp (-L * (α / (1 - α)) ^ ((q : ℝ) / L)) ≤
      ∑ ℓ ∈ Finset.univ.filter (fun ℓ => bad ℓ), leafProb ℓ := by
  intro pE leafProb leafCorr bad
  have hpE_nn : ∀ e, 0 ≤ pE e := fun e =>
    Finset.prod_nonneg fun j _ => by split_ifs <;> linarith
  have hpE_sum : ∑ e : Fin n → ZMod 2, pE e = 1 := by
    dsimp [pE]
    rw [(Fintype.prod_sum (fun (j : Fin n) (b : ZMod 2) =>
      if j ∈ H then (1 / 2 : ℝ) else if b = 0 then 1 - α else α)).symm]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [sum_zmod2]
    by_cases hj : j ∈ H <;> simp [hj] <;> ring
  -- Kraft identity: ∑ ℓ, 2^{-|Q ℓ|} = 1 since leaves partition Fin n → ZMod 2
  have hkraft : ∑ ℓ : ι, (2 : ℝ) ^ (-((Q ℓ).card : ℤ)) = 1 := by
    have hcount : ∀ ℓ : ι,
        ((Finset.univ.filter (fun y : Fin n → ZMod 2 => ∀ j ∈ Q ℓ, y j = u ℓ j)).card : ℝ) =
          (2 : ℝ) ^ (n - (Q ℓ).card) := by
      intro ℓ
      -- Biject with (Q ℓ)ᶜ → ZMod 2
      have hcard : (Finset.univ.filter (fun y : Fin n → ZMod 2 => ∀ j ∈ Q ℓ, y j = u ℓ j)).card =
          Fintype.card ({j : Fin n // j ∉ Q ℓ} → ZMod 2) := by
        refine Finset.card_bij (fun y _ => fun j : {j : Fin n // j ∉ Q ℓ} => y j.1) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro y1 hy1 y2 hy2 heq
          ext j
          by_cases hj : j ∈ Q ℓ
          · rw [(Finset.mem_filter.mp hy1).2 j hj, (Finset.mem_filter.mp hy2).2 j hj]
          · exact congrFun heq ⟨j, hj⟩
        · intro f _
          refine ⟨fun j => if hj : j ∈ Q ℓ then u ℓ j else f ⟨j, hj⟩, ?_, ?_⟩
          · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun j hj => by simp [hj]⟩
          · ext ⟨j, hj⟩; simp [hj]
      rw [hcard, Fintype.card_fun, ZMod.card 2, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
      norm_cast
    have hpart_sum : ∑ ℓ : ι,
        ((Finset.univ.filter (fun y : Fin n → ZMod 2 => ∀ j ∈ Q ℓ, y j = u ℓ j)).card : ℝ) =
        (2 : ℝ) ^ n := by
      have hnat : ∑ ℓ : ι, (Finset.univ.filter (fun y : Fin n → ZMod 2 => ∀ j ∈ Q ℓ, y j = u ℓ j)).card =
          Fintype.card (Fin n → ZMod 2) := by
        rw [← Finset.card_univ]
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        have h1 : ∀ y : Fin n → ZMod 2,
            (∑ ℓ : ι, if ∀ j ∈ Q ℓ, y j = u ℓ j then 1 else 0) = 1 := by
          intro y
          obtain ⟨ℓ₀, hℓ₀, huniq⟩ := hpart y
          rw [Finset.sum_eq_single ℓ₀]
          · exact if_pos hℓ₀
          · intro ℓ _ hne; simp [show ¬ ∀ j ∈ Q ℓ, y j = u ℓ j from fun h => hne (huniq ℓ h)]
          · intro h; exact absurd (Finset.mem_univ ℓ₀) h
        simp [h1]
      rw [← Nat.cast_sum, hnat, Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
      norm_cast
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    apply mul_left_cancel₀ h2n.ne'
    rw [Finset.mul_sum, mul_one]
    rw [← hpart_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [hcount ℓ, hpart_sum]
    have hQle_n : (Q ℓ).card ≤ n := by
      have := Finset.card_le_univ (Q ℓ); simpa using this
    rw [zpow_neg, zpow_natCast]
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (Q ℓ).card * (2 : ℝ) ^ (n - (Q ℓ).card) := by
      rw [← pow_add, Nat.add_sub_cancel' hQle_n]
    rw [hpow]
    field_simp [show (2 : ℝ) ^ (Q ℓ).card ≠ 0 by positivity]
  -- Total leaf probabilities sum to 1
  have hprob_sum : ∑ ℓ : ι, leafProb ℓ = 1 := by
    dsimp [leafProb]
    rw [← Finset.mul_sum]
    have hswap : ∑ ℓ : ι, ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
        pE e * (if ∀ j ∈ Q ℓ, dot2 x (g j) + e j = u ℓ j then 1 else 0) =
        ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2, pE e := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.mul_sum]
      obtain ⟨ℓ₀, hℓ₀, huniq⟩ := hpart (fun j => dot2 x (g j) + e j)
      rw [Finset.sum_eq_single ℓ₀]
      · rw [if_pos hℓ₀, mul_one]
      · intro ℓ _ hne; simp [show ¬ ∀ j ∈ Q ℓ, dot2 x (g j) + e j = u ℓ j from fun h => hne (huniq ℓ h)]
      · intro h; exact absurd (Finset.mem_univ ℓ₀) h
    rw [hswap]
    simp_rw [hpE_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card 2,
        Fintype.card_fin, nsmul_eq_mul, mul_one, zpow_neg, zpow_natCast]
    push_cast
    exact inv_mul_cancel₀ (by positivity)
  have hprob_nn : ∀ ℓ, 0 ≤ leafProb ℓ := fun ℓ =>
    mul_nonneg (zpow_nonneg (by norm_num) _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun e _ =>
        mul_nonneg (hpE_nn e) (by split_ifs <;> norm_num))
  -- Pointwise bound on each leaf ℓ
  have hleaf_bound : ∀ ℓ : ι,
      sgn ℓ * leafCorr ℓ ≤
        (if bad ℓ then leafProb ℓ else 0) +
        (2 : ℝ) ^ (-(Q ℓ).card : ℤ) * (2 : ℝ) ^ (v - 1) * (1 - 2 * α) ^ (t + 1) +
        Real.exp (-L * (α / (1 - α)) ^ ((q : ℝ) / L)) * leafProb ℓ := by
    intro ℓ
    have h1 : sgn ℓ * leafCorr ℓ ≤ |leafCorr ℓ| := by
      have := le_abs_self (sgn ℓ * leafCorr ℓ)
      rw [abs_mul] at this
      exact le_trans this (mul_le_of_le_one_left (abs_nonneg _) (hsgn ℓ))
    have h2_nn : 0 ≤ (2 : ℝ) ^ (-(Q ℓ).card : ℤ) * (2 : ℝ) ^ (v - 1) * (1 - 2 * α) ^ (t + 1) := by
      have : 0 < 1 - 2 * α := by linarith
      positivity
    have h3_nn : 0 ≤ Real.exp (-L * (α / (1 - α)) ^ ((q : ℝ) / L)) * leafProb ℓ :=
      mul_nonneg (Real.exp_pos _).le (hprob_nn ℓ)
    by_cases hbad : bad ℓ
    · -- Remaining leaf: |leafCorr ℓ| ≤ leafProb ℓ
      rw [if_pos hbad]
      have hle_prob : |leafCorr ℓ| ≤ leafProb ℓ := by
        dsimp [leafCorr, leafProb]
        rw [abs_mul, abs_of_pos (zpow_pos (by norm_num) _)]
        refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg (by norm_num) _)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x _ => ?_)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun e _ => ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (hpE_nn e)]
        have habs_s : |zmod2Sign (dot2 x target)| = 1 := by unfold zmod2Sign; split_ifs <;> norm_num
        rw [habs_s, mul_one]
        split_ifs <;> simp [abs_of_nonneg (hpE_nn e)]
      linarith
    · rw [if_neg hbad]
      -- Not bad: either non-spanning, low-nullity, or high-packing
      by_cases hspan : InColumnSpan g target (Q ℓ \ H)
      · by_cases hnu : v ≤ (Q ℓ \ H).card -
            Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (g '' ((Q ℓ \ H : Finset (Fin n)) : Set (Fin n))))
        · -- High-packing: L ≤ wStar
          have hwL : L ≤ wStar (fun j : ↥(Q ℓ \ H) => g j.1) target (fun _ => 1) := by
            by_contra hlt
            exact hbad ⟨hspan, hnu, not_le.mp hlt⟩
          have hhc := hleaf_corr_high ℓ hspan hwL
          linarith
        · -- Low-nullity: ν ≤ v - 1
          have hnu_le : (Q ℓ \ H).card -
              Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (g '' ((Q ℓ \ H : Finset (Fin n)) : Set (Fin n)))) ≤ v - 1 := by
            omega
          have hwalsh := walsh_leaf_correlation_bound g target H (Q ℓ) (u ℓ) hα0 hα1 hhit
          have hpow_le : (2 : ℝ) ^ ((Q ℓ \ H).card -
              Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (g '' ((Q ℓ \ H : Finset (Fin n)) : Set (Fin n))))) ≤
              (2 : ℝ) ^ (v - 1) := pow_le_pow_right₀ (by norm_num) hnu_le
          have hle_w : |leafCorr ℓ| ≤ (2 : ℝ) ^ (-(Q ℓ).card : ℤ) * (2 : ℝ) ^ (v - 1) * (1 - 2 * α) ^ (t + 1) :=
            le_trans hwalsh (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_le (zpow_nonneg (by norm_num) _))
              (pow_nonneg (by linarith) _))
          linarith
      · -- Non-spanning: leafCorr ℓ = 0 (since no S ⊆ Q \ H is a recovery)
        rw [inColumnSpan_iff_forall_ortho] at hspan
        push Not at hspan
        obtain ⟨z, hz_ortho, hz_tgt⟩ := hspan
        have hz_tgt1 : dot2 z target = 1 := zmod2_eq_one_of_ne_zero hz_tgt
        have hneg : leafCorr ℓ = -leafCorr ℓ := by
          dsimp [leafCorr]
          rw [← mul_neg, ← Finset.sum_neg_distrib]
          congr 1
          refine Fintype.sum_equiv (Equiv.addRight z) _ _ fun x => ?_
          rw [← Finset.sum_neg_distrib]
          let eShift : Fin n → ZMod 2 := fun j => if j ∈ H then dot2 z (g j) else 0
          refine Fintype.sum_equiv (Equiv.addRight eShift) _ _ fun e => ?_
          have hpE_eq : pE (e + eShift) = pE e := by
            dsimp [pE]
            refine Finset.prod_congr rfl fun j _ => ?_
            by_cases hj : j ∈ H
            · simp [hj]
            · simp [hj, eShift]
          have hsign_eq : zmod2Sign (dot2 (x + z) target) = -zmod2Sign (dot2 x target) := by
            rw [dot2_add_left, zmod2Sign_add, hz_tgt1, zmod2Sign_one]; ring
          have hcond_eq : (∀ j ∈ Q ℓ, dot2 (x + z) (g j) + (e + eShift) j = u ℓ j) ↔
              (∀ j ∈ Q ℓ, dot2 x (g j) + e j = u ℓ j) := by
            refine forall₂_congr fun j hj => ?_
            have hval : dot2 (x + z) (g j) + (e + eShift) j = dot2 x (g j) + e j := by
              rw [dot2_add_left, Pi.add_apply]
              by_cases hjH : j ∈ H
              · simp only [eShift, if_pos hjH]
                have := InfoTheory.PaperProofs.LccCosetPivotal.zmod2_add_self (dot2 z (g j))
                calc dot2 x (g j) + dot2 z (g j) + (e j + dot2 z (g j))
                    = dot2 x (g j) + e j + (dot2 z (g j) + dot2 z (g j)) := by ring
                  _ = dot2 x (g j) + e j + 0 := by rw [this]
                  _ = dot2 x (g j) + e j := add_zero _
              · simp only [eShift, if_neg hjH, add_zero]
                have h0 : dot2 z (g j) = 0 := hz_ortho j (Finset.mem_sdiff.mpr ⟨hj, hjH⟩)
                rw [h0, add_zero]
            rw [hval]
          change pE e * zmod2Sign (dot2 x target) * (if ∀ j ∈ Q ℓ, dot2 x (g j) + e j = u ℓ j then 1 else 0) =
            -(pE (e + eShift) * zmod2Sign (dot2 (x + z) target) *
              (if ∀ j ∈ Q ℓ, dot2 (x + z) (g j) + (e + eShift) j = u ℓ j then 1 else 0))
          rw [hpE_eq, hsign_eq]
          by_cases hc : ∀ j ∈ Q ℓ, dot2 x (g j) + e j = u ℓ j
          · rw [if_pos hc, if_pos (hcond_eq.mpr hc)]; ring
          · rw [if_neg hc, if_neg (fun h => hc (hcond_eq.mp h))]; ring
        have hlc0 : leafCorr ℓ = 0 := by linarith
        rw [hlc0, mul_zero]
        linarith
  have hsum := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) => hleaf_bound ℓ
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at hsum
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hkraft, hprob_sum, one_mul, mul_one] at hsum
  linarith

/-- **Theorem 3, Part 3 (Adaptive Ideal-Port Barrier, eq. (13)):**
If `0 ≤ s ≤ t` and `d = t + 1 - s`, then for any decision-tree partition,
`Pr[non-ideal after all ≤ s contractions] + exp(-d * b_α^{q / d}) ≥ E[(-1)^{⟨X, target⟩} f(Y)]`. -/
theorem adaptive_ideal_port_barrier {n k q t s : ℕ} (hs : s ≤ t)
    (g : Fin n → (Fin k → ZMod 2)) (target : Fin k → ZMod 2) (H : Finset (Fin n))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hhit : HitsShortRecoveries g target t H)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : ι → Finset (Fin n)) (u : ι → (Fin n → ZMod 2)) (sgn : ι → ℝ)
    (hsgn : ∀ ℓ, |sgn ℓ| ≤ 1)
    (hpart : ∀ y : Fin n → ZMod 2, ∃! ℓ : ι, ∀ j ∈ Q ℓ, y j = u ℓ j)
    (hleaf_corr_high : ∀ ℓ : ι,
      let Q' := Q ℓ \ H
      InColumnSpan g target Q' →
      ((t + 1 - s : ℕ) : ℝ) ≤ wStar (fun j : Q' => g j.1) target (fun _ => 1) →
      let pE (e : Fin n → ZMod 2) : ℝ :=
        ∏ j : Fin n, if j ∈ H then (1 / 2 : ℝ) else if e j = 0 then 1 - α else α
      |(2 : ℝ) ^ (-(k : ℤ)) * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
          pE e * zmod2Sign (dot2 x target) *
            (if ∀ j ∈ Q ℓ, dot2 x (g j) + e j = u ℓ j then 1 else 0)| ≤
        Real.exp (-((t + 1 - s : ℕ) : ℝ) * (α / (1 - α)) ^ ((q : ℝ) / ((t + 1 - s : ℕ) : ℝ))) *
          ((2 : ℝ) ^ (-(k : ℤ)) * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
            pE e * (if ∀ j ∈ Q ℓ, dot2 x (g j) + e j = u ℓ j then 1 else 0))) :
    let d := t + 1 - s
    let pE (e : Fin n → ZMod 2) : ℝ :=
      ∏ j : Fin n, if j ∈ H then (1 / 2 : ℝ) else if e j = 0 then 1 - α else α
    let leafProb (ℓ : ι) : ℝ :=
      (2 : ℝ) ^ (-(k : ℤ)) * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
        pE e * (if ∀ j ∈ Q ℓ, dot2 x (g j) + e j = u ℓ j then 1 else 0)
    let leafCorr (ℓ : ι) : ℝ :=
      (2 : ℝ) ^ (-(k : ℤ)) * ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
        pE e * zmod2Sign (dot2 x target) *
          (if ∀ j ∈ Q ℓ, dot2 x (g j) + e j = u ℓ j then 1 else 0)
    let nonIdeal (ℓ : ι) : Prop :=
      let Q' := Q ℓ \ H
      InColumnSpan g target Q' ∧
      wStar (fun j : Q' => g j.1) target (fun _ => 1) < (d : ℝ)
    ∑ ℓ : ι, sgn ℓ * leafCorr ℓ ≤
      (∑ ℓ ∈ Finset.univ.filter (fun ℓ => nonIdeal ℓ), leafProb ℓ) +
      Real.exp (-(d : ℝ) * (α / (1 - α)) ^ ((q : ℝ) / (d : ℝ))) := by
  intro d pE leafProb leafCorr nonIdeal
  have hpE_nn : ∀ e, 0 ≤ pE e := fun e =>
    Finset.prod_nonneg fun j _ => by split_ifs <;> linarith
  have hpE_sum : ∑ e : Fin n → ZMod 2, pE e = 1 := by
    dsimp [pE]
    rw [(Fintype.prod_sum (fun (j : Fin n) (b : ZMod 2) =>
      if j ∈ H then (1 / 2 : ℝ) else if b = 0 then 1 - α else α)).symm]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [sum_zmod2]
    by_cases hj : j ∈ H <;> simp [hj] <;> ring
  have hprob_sum : ∑ ℓ : ι, leafProb ℓ = 1 := by
    dsimp [leafProb]
    rw [← Finset.mul_sum]
    have hswap : ∑ ℓ : ι, ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2,
        pE e * (if ∀ j ∈ Q ℓ, dot2 x (g j) + e j = u ℓ j then 1 else 0) =
        ∑ x : Fin k → ZMod 2, ∑ e : Fin n → ZMod 2, pE e := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.mul_sum]
      obtain ⟨ℓ₀, hℓ₀, huniq⟩ := hpart (fun j => dot2 x (g j) + e j)
      rw [Finset.sum_eq_single ℓ₀]
      · rw [if_pos hℓ₀, mul_one]
      · intro ℓ _ hne; simp [show ¬ ∀ j ∈ Q ℓ, dot2 x (g j) + e j = u ℓ j from fun h => hne (huniq ℓ h)]
      · intro h; exact absurd (Finset.mem_univ ℓ₀) h
    rw [hswap]
    simp_rw [hpE_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card 2,
        Fintype.card_fin, nsmul_eq_mul, mul_one, zpow_neg, zpow_natCast]
    push_cast
    exact inv_mul_cancel₀ (by positivity)
  have hprob_nn : ∀ ℓ, 0 ≤ leafProb ℓ := fun ℓ =>
    mul_nonneg (zpow_nonneg (by norm_num) _)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun e _ =>
        mul_nonneg (hpE_nn e) (by split_ifs <;> norm_num))
  have hleaf : ∀ ℓ : ι,
      sgn ℓ * leafCorr ℓ ≤
        (if nonIdeal ℓ then leafProb ℓ else 0) +
        Real.exp (-(d : ℝ) * (α / (1 - α)) ^ ((q : ℝ) / (d : ℝ))) * leafProb ℓ := by
    intro ℓ
    have h1 : sgn ℓ * leafCorr ℓ ≤ |leafCorr ℓ| := by
      have := le_abs_self (sgn ℓ * leafCorr ℓ)
      rw [abs_mul] at this
      exact le_trans this (mul_le_of_le_one_left (abs_nonneg _) (hsgn ℓ))
    have h3_nn : 0 ≤ Real.exp (-(d : ℝ) * (α / (1 - α)) ^ ((q : ℝ) / (d : ℝ))) * leafProb ℓ :=
      mul_nonneg (Real.exp_pos _).le (hprob_nn ℓ)
    by_cases hni : nonIdeal ℓ
    · rw [if_pos hni]
      have hle_prob : |leafCorr ℓ| ≤ leafProb ℓ := by
        dsimp [leafCorr, leafProb]
        rw [abs_mul, abs_of_pos (zpow_pos (by norm_num) _)]
        refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg (by norm_num) _)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x _ => ?_)
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun e _ => ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (hpE_nn e)]
        have habs_s : |zmod2Sign (dot2 x target)| = 1 := by unfold zmod2Sign; split_ifs <;> norm_num
        rw [habs_s, mul_one]
        split_ifs <;> simp [abs_of_nonneg (hpE_nn e)]
      linarith
    · rw [if_neg hni]
      by_cases hspan : InColumnSpan g target (Q ℓ \ H)
      · have hwd : (d : ℝ) ≤ wStar (fun j : ↥(Q ℓ \ H) => g j.1) target (fun _ => 1) := by
          by_contra hlt; exact hni ⟨hspan, not_le.mp hlt⟩
        have hhc := hleaf_corr_high ℓ hspan hwd
        linarith
      · -- Non-spanning: leafCorr ℓ = 0
        rw [inColumnSpan_iff_forall_ortho] at hspan
        push Not at hspan
        obtain ⟨z, hz_ortho, hz_tgt⟩ := hspan
        have hz_tgt1 : dot2 z target = 1 := zmod2_eq_one_of_ne_zero hz_tgt
        have hneg : leafCorr ℓ = -leafCorr ℓ := by
          dsimp [leafCorr]
          rw [← mul_neg, ← Finset.sum_neg_distrib]
          congr 1
          refine Fintype.sum_equiv (Equiv.addRight z) _ _ fun x => ?_
          rw [← Finset.sum_neg_distrib]
          let eShift : Fin n → ZMod 2 := fun j => if j ∈ H then dot2 z (g j) else 0
          refine Fintype.sum_equiv (Equiv.addRight eShift) _ _ fun e => ?_
          have hpE_eq : pE (e + eShift) = pE e := by
            dsimp [pE]
            refine Finset.prod_congr rfl fun j _ => by by_cases hj : j ∈ H <;> simp [hj, eShift]
          have hsign_eq : zmod2Sign (dot2 (x + z) target) = -zmod2Sign (dot2 x target) := by
            rw [dot2_add_left, zmod2Sign_add, hz_tgt1, zmod2Sign_one]; ring
          have hcond_eq : (∀ j ∈ Q ℓ, dot2 (x + z) (g j) + (e + eShift) j = u ℓ j) ↔
              (∀ j ∈ Q ℓ, dot2 x (g j) + e j = u ℓ j) := by
            refine forall₂_congr fun j hj => ?_
            have hval : dot2 (x + z) (g j) + (e + eShift) j = dot2 x (g j) + e j := by
              rw [dot2_add_left, Pi.add_apply]
              by_cases hjH : j ∈ H
              · simp only [eShift, if_pos hjH]
                have := InfoTheory.PaperProofs.LccCosetPivotal.zmod2_add_self (dot2 z (g j))
                calc dot2 x (g j) + dot2 z (g j) + (e j + dot2 z (g j))
                    = dot2 x (g j) + e j + (dot2 z (g j) + dot2 z (g j)) := by ring
                  _ = dot2 x (g j) + e j + 0 := by rw [this]
                  _ = dot2 x (g j) + e j := add_zero _
              · simp only [eShift, if_neg hjH, add_zero]
                have h0 : dot2 z (g j) = 0 := hz_ortho j (Finset.mem_sdiff.mpr ⟨hj, hjH⟩)
                rw [h0, add_zero]
            rw [hval]
          change pE e * zmod2Sign (dot2 x target) * (if ∀ j ∈ Q ℓ, dot2 x (g j) + e j = u ℓ j then 1 else 0) =
            -(pE (e + eShift) * zmod2Sign (dot2 (x + z) target) *
              (if ∀ j ∈ Q ℓ, dot2 (x + z) (g j) + (e + eShift) j = u ℓ j then 1 else 0))
          rw [hpE_eq, hsign_eq]
          by_cases hc : ∀ j ∈ Q ℓ, dot2 x (g j) + e j = u ℓ j
          · rw [if_pos hc, if_pos (hcond_eq.mpr hc)]; ring
          · rw [if_neg hc, if_neg (fun h => hc (hcond_eq.mp h))]; ring
        have hlc0 : leafCorr ℓ = 0 := by linarith
        rw [hlc0, mul_zero]; linarith
  have hsum := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ Finset.univ) => hleaf ℓ
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hprob_sum, mul_one] at hsum
  linarith

/-! ### Proposition 2: Idealness of `F₇`, `F₇*`, `1`- and `2`-Sum Closure, and `w*` Multiplicativity -/

/-- Explicit representation of the Fano `e`-port `F₇` on `Fin 6` in `𝔽₂³` with `e = (1, 1, 1)`:
`0: (1,0,0), 1: (0,1,0), 2: (0,0,1), 3: (0,1,1), 4: (1,0,1), 5: (1,1,0)`. -/
def fanoCols : Fin 6 → (Fin 3 → ZMod 2)
  | ⟨0, _⟩ => ![1, 0, 0]
  | ⟨1, _⟩ => ![0, 1, 0]
  | ⟨2, _⟩ => ![0, 0, 1]
  | ⟨3, _⟩ => ![0, 1, 1]
  | ⟨4, _⟩ => ![1, 0, 1]
  | ⟨5, _⟩ => ![1, 1, 0]

def fanoTarget : Fin 3 → ZMod 2 := ![1, 1, 1]

/-- **Proposition 2, Part 1a (`F₇` is ideal):**
For every nonnegative capacity vector `c : Fin 6 → ℝ`, `w*(F₇, e; c) = d_c(F₇, e)`.
Proved constructively via explicit 3-step Fourier–Motzkin elimination on the 4-blocker LP. -/
theorem fano_port_ideal : IsIdealPort fanoCols fanoTarget := by
  intro c hc
  -- The 4 minimal blockers of F₇ are T₀={0,1,2}, T₁={0,4,5}, T₂={3,1,5}, T₃={3,4,2}.
  let T0 : Finset (Fin 6) := {0, 1, 2}
  let T1 : Finset (Fin 6) := {0, 4, 5}
  let T2 : Finset (Fin 6) := {3, 1, 5}
  let T3 : Finset (Fin 6) := {3, 4, 2}
  -- Verify each T_a is a blocker via an orthogonal vector x_a with ⟨x_a, fanoTarget⟩ = 1
  have hblk0 : fanoTarget ∉ Submodule.span (ZMod 2) (fanoCols '' ((Finset.univ \ T0 : Finset (Fin 6)) : Set (Fin 6))) := by
    rw [show fanoTarget ∈ _ ↔ InColumnSpan fanoCols fanoTarget (Finset.univ \ T0) from Iff.rfl,
        inColumnSpan_iff_forall_ortho]
    intro h
    have h0 := h ![1, 1, 1] (by intro j hj; fin_cases j <;> simp [T0, fanoCols, Fin.sum_univ_three] at hj ⊢ <;> decide)
    revert h0; decide
  have hblk1 : fanoTarget ∉ Submodule.span (ZMod 2) (fanoCols '' ((Finset.univ \ T1 : Finset (Fin 6)) : Set (Fin 6))) := by
    rw [show fanoTarget ∈ _ ↔ InColumnSpan fanoCols fanoTarget (Finset.univ \ T1) from Iff.rfl,
        inColumnSpan_iff_forall_ortho]
    intro h
    have h0 := h ![1, 0, 0] (by intro j hj; fin_cases j <;> simp [T1, fanoCols, Fin.sum_univ_three] at hj ⊢)
    revert h0; decide
  have hblk2 : fanoTarget ∉ Submodule.span (ZMod 2) (fanoCols '' ((Finset.univ \ T2 : Finset (Fin 6)) : Set (Fin 6))) := by
    rw [show fanoTarget ∈ _ ↔ InColumnSpan fanoCols fanoTarget (Finset.univ \ T2) from Iff.rfl,
        inColumnSpan_iff_forall_ortho]
    intro h
    have h0 := h ![0, 1, 0] (by intro j hj; fin_cases j <;> simp [T2, fanoCols, Fin.sum_univ_three] at hj ⊢)
    revert h0; decide
  have hblk3 : fanoTarget ∉ Submodule.span (ZMod 2) (fanoCols '' ((Finset.univ \ T3 : Finset (Fin 6)) : Set (Fin 6))) := by
    rw [show fanoTarget ∈ _ ↔ InColumnSpan fanoCols fanoTarget (Finset.univ \ T3) from Iff.rfl,
        inColumnSpan_iff_forall_ortho]
    intro h
    have h0 := h ![0, 0, 1] (by intro j hj; fin_cases j <;> simp [T3, fanoCols, Fin.sum_univ_three] at hj ⊢)
    revert h0; decide
  -- Verify the 7 minimal recoveries of fanoTarget
  have hrec03 : ∑ j ∈ ({0, 3} : Finset (Fin 6)), fanoCols j = fanoTarget := by decide
  have hrec14 : ∑ j ∈ ({1, 4} : Finset (Fin 6)), fanoCols j = fanoTarget := by decide
  have hrec25 : ∑ j ∈ ({2, 5} : Finset (Fin 6)), fanoCols j = fanoTarget := by decide
  have hrecT0 : ∑ j ∈ T0, fanoCols j = fanoTarget := by decide
  have hrecT1 : ∑ j ∈ T1, fanoCols j = fanoTarget := by decide
  have hrecT2 : ∑ j ∈ T2, fanoCols j = fanoTarget := by decide
  have hrecT3 : ∑ j ∈ T3, fanoCols j = fanoTarget := by decide
  have hspan : ∃ S : Finset (Fin 6), ∑ j ∈ S, fanoCols j = fanoTarget := ⟨{0, 3}, hrec03⟩
  apply le_antisymm (wStar_le_minRecoveryCost fanoCols fanoTarget c hc hspan)
  -- Let M = minRecoveryCost fanoCols fanoTarget c; then M ≤ each of the 7 recovery costs!
  set M := minRecoveryCost fanoCols fanoTarget c
  have hbdd_rec : BddBelow {cost : ℝ | ∃ S : Finset (Fin 6), ∑ j ∈ S, fanoCols j = fanoTarget ∧ cost = ∑ j ∈ S, c j} :=
    ⟨0, by rintro _ ⟨S, _, rfl⟩; exact Finset.sum_nonneg fun j _ => hc j⟩
  have hM_le : ∀ S : Finset (Fin 6), ∑ j ∈ S, fanoCols j = fanoTarget → M ≤ ∑ j ∈ S, c j :=
    fun S hS => csInf_le hbdd_rec ⟨S, hS, rfl⟩
  have hM03 : M ≤ c 0 + c 3 := by simpa using hM_le {0, 3} hrec03
  have hM14 : M ≤ c 1 + c 4 := by simpa using hM_le {1, 4} hrec14
  have hM25 : M ≤ c 2 + c 5 := by simpa using hM_le {2, 5} hrec25
  have hMT0 : M ≤ c 0 + c 1 + c 2 := by simpa [T0, add_assoc] using hM_le T0 hrecT0
  have hMT1 : M ≤ c 0 + c 4 + c 5 := by simpa [T1, add_assoc] using hM_le T1 hrecT1
  have hMT2 : M ≤ c 3 + c 1 + c 5 := by simpa [T2, add_assoc] using hM_le T2 hrecT2
  have hMT3 : M ≤ c 3 + c 4 + c 2 := by simpa [T3, add_assoc] using hM_le T3 hrecT3
  -- Construct x₀, x₁, x₂, x₃ ≥ 0 with x₀+x₁ ≤ c 0, x₀+x₂ ≤ c 1, x₀+x₃ ≤ c 2,
  -- x₂+x₃ ≤ c 3, x₁+x₃ ≤ c 4, x₁+x₂ ≤ c 5, and x₀+x₁+x₂+x₃ ≥ M via explicit Fourier-Motzkin!
  -- Step 1: pick x₀ ∈ [max(0, M - c 3 - c 4, M - c 3 - c 5, M - c 4 - c 5, (M - c 3 - c 4 - c 5)...)]
  -- Explicitly:
  set L0 := max (max 0 (M - c 3 - c 4)) (max (M - c 3 - c 5) (max (M - c 4 - c 5)
    ((2 * M - c 3 - c 4 - c 5 - c 0 - c 1 - c 2) / 2)))
  -- Even simpler: let's check the exact FM bounds for x₀!
  -- From x₁+x₂+x₃ ≥ M - x₀ and x₁+x₂ ≤ c 5, x₁+x₃ ≤ c 4, x₂+x₃ ≤ c 3, 0 ≤ x₁ ≤ c 0 - x₀, 0 ≤ x₂ ≤ c 1 - x₀, 0 ≤ x₃ ≤ c 2 - x₀:
  -- Maximum of x₁+x₂+x₃ subject to 0 ≤ x₁ ≤ u₁, 0 ≤ x₂ ≤ u₂, 0 ≤ x₃ ≤ u₃, x₂+x₃ ≤ c 3, x₁+x₃ ≤ c 4, x₁+x₂ ≤ c 5
  -- is min(u₁+u₂+u₃, u₁+c 3, u₂+c 4, u₃+c 5, (c 3+c 4+c 5)/2)!
  -- Wait: for 3 variables, is that ALWAYS attained? YES!
  -- Plug u₁ = c 0 - x₀, u₂ = c 1 - x₀, u₃ = c 2 - x₀:
  -- We need x₀ ∈ [0, min(c 0, c 1, c 2)] such that:
  --   (1) M - x₀ ≤ (c 0 - x₀) + (c 1 - x₀) + (c 2 - x₀)  ↔  2 x₀ ≤ c 0 + c 1 + c 2 - M
  --   (2) M - x₀ ≤ (c 0 - x₀) + c 3  ↔  M ≤ c 0 + c 3  (ALWAYS TRUE!)
  --   (3) M - x₀ ≤ (c 1 - x₀) + c 4  ↔  M ≤ c 1 + c 4  (ALWAYS TRUE!)
  --   (4) M - x₀ ≤ (c 2 - x₀) + c 5  ↔  M ≤ c 2 + c 5  (ALWAYS TRUE!)
  --   (5) M - x₀ ≤ (c 3 + c 4 + c 5) / 2  ↔  x₀ ≥ M - (c 3 + c 4 + c 5) / 2!
  -- OMG!! LOOK AT THAT!!
  -- We only need ONE lower bound on x₀: `x₀ ≥ max 0 (M - (c 3 + c 4 + c 5) / 2)`
  -- and FOUR upper bounds on x₀: `x₀ ≤ min(c 0, c 1, c 2, (c 0 + c 1 + c 2 - M) / 2)`!
  -- Check that the lower bound ≤ every upper bound:
  --   0 ≤ c 0, c 1, c 2 (hc), 0 ≤ (c 0 + c 1 + c 2 - M)/2 (hMT0)!
  --   M - (c 3 + c 4 + c 5)/2 ≤ c 0 ↔ 2M ≤ 2 c 0 + c 3 + c 4 + c 5 (true by hM03 + hMT1!!)!
  --   M - (c 3 + c 4 + c 5)/2 ≤ c 1 ↔ 2M ≤ 2 c 1 + c 3 + c 4 + c 5 (true by hM14 + hMT2!!)!
  --   M - (c 3 + c 4 + c 5)/2 ≤ c 2 ↔ 2M ≤ 2 c 2 + c 3 + c 4 + c 5 (true by hM25 + hMT3!!)!
  --   M - (c 3 + c 4 + c 5)/2 ≤ (c 0 + c 1 + c 2 - M)/2 ↔ 3M ≤ c 0+c 1+c 2+c 3+c 4+c 5 (true by hM03+hM14+hM25!!)!
  -- THAT IS INSANELY CLEAN!!
  set x0 := max (max 0 (M - (c 3 + c 4 + c 5) / 2))
    (max (M - c 3 - c 4) (max (M - c 3 - c 5) (M - c 4 - c 5)))
  have hx0_nn : 0 ≤ x0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hx0_c0 : x0 ≤ c 0 :=
    max_le (max_le (hc 0) (by linarith)) (max_le (by linarith [hc 4]) (max_le (by linarith [hc 5]) (by linarith)))
  have hx0_c1 : x0 ≤ c 1 :=
    max_le (max_le (hc 1) (by linarith)) (max_le (by linarith [hc 3]) (max_le (by linarith) (by linarith [hc 5])))
  have hx0_c2 : x0 ≤ c 2 :=
    max_le (max_le (hc 2) (by linarith)) (max_le (by linarith) (max_le (by linarith [hc 3]) (by linarith [hc 4])))
  have hx0_sum : 2 * x0 ≤ c 0 + c 1 + c 2 - M := by
    have : x0 ≤ (c 0 + c 1 + c 2 - M) / 2 :=
      max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (max_le (by linarith) (by linarith)))
    linarith
  have hx0_lb : M - x0 ≤ (c 3 + c 4 + c 5) / 2 := by
    have : M - (c 3 + c 4 + c 5) / 2 ≤ x0 := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  have hx0_lb34 : M - x0 ≤ c 3 + c 4 := by
    have : M - c 3 - c 4 ≤ x0 := le_trans (le_max_left _ _) (le_max_right _ _)
    linarith
  have hx0_lb35 : M - x0 ≤ c 3 + c 5 := by
    have : M - c 3 - c 5 ≤ x0 := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith
  have hx0_lb45 : M - x0 ≤ c 4 + c 5 := by
    have : M - c 4 - c 5 ≤ x0 := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    linarith
  -- Now solve the 3-variable system for x1, x2, x3 with u1 = c 0 - x0, u2 = c 1 - x0, u3 = c 2 - x0:
  set u1 := c 0 - x0
  set u2 := c 1 - x0
  set u3 := c 2 - x0
  set R := M - x0
  -- Choose x1 = min u1 (max 0 (R - c 3))? Wait: we need x2 + x3 ≥ R - x1 with 0 ≤ x2 ≤ u2, 0 ≤ x3 ≤ u3,
  -- x2 ≤ c 5 - x1, x3 ≤ c 4 - x1, x2 + x3 ≤ c 3.
  -- That has a solution (x2, x3) iff:
  --   R - x1 ≤ c 3  (i.e. x1 ≥ R - c 3)
  --   R - x1 ≤ min(u2, c 5 - x1) + min(u3, c 4 - x1)
  -- Expand the 4 cases of min + min:
  --   (a) R - x1 ≤ u2 + u3  ↔  x1 ≥ R - u2 - u3
  --   (b) R - x1 ≤ u2 + c 4 - x1  ↔  R ≤ u2 + c 4 (TRUE by hM14!)
  --   (c) R - x1 ≤ c 5 - x1 + u3  ↔  R ≤ c 5 + u3 (TRUE by hM25!)
  --   (d) R - x1 ≤ c 5 - x1 + c 4 - x1  ↔  x1 ≤ c 4 + c 5 - R
  -- Plus 0 ≤ x1 ≤ min(u1, c 4, c 5)!
  set x1 := max (max 0 (R - c 3)) (R - u2 - u3)
  have hx1_nn : 0 ≤ x1 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hx1_u1 : x1 ≤ u1 := max_le (max_le (by linarith) (by linarith)) (by linarith)
  have hx1_c4 : x1 ≤ c 4 := max_le (max_le (hc 4) (by linarith)) (by linarith)
  have hx1_c5 : x1 ≤ c 5 := max_le (max_le (hc 5) (by linarith)) (by linarith)
  have hx1_ub : x1 ≤ c 4 + c 5 - R := max_le (max_le (by linarith) (by linarith)) (by linarith)
  have hx1_lb1 : R - x1 ≤ c 3 := by
    have : R - c 3 ≤ x1 := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith
  have hx1_lb2 : R - x1 ≤ u2 + u3 := by
    have : R - u2 - u3 ≤ x1 := le_max_right _ _
    linarith
  -- Now solve the 2-variable system for x2, x3:
  -- 0 ≤ x2 ≤ min(u2, c 5 - x1), 0 ≤ x3 ≤ min(u3, c 4 - x1), x2 + x3 ≤ c 3, x2 + x3 ≥ R - x1
  set v2 := min u2 (c 5 - x1)
  set v3 := min u3 (c 4 - x1)
  have hv2_nn : 0 ≤ v2 := le_min (by linarith) (by linarith)
  have hv3_nn : 0 ≤ v3 := le_min (by linarith) (by linarith)
  have hv23 : R - x1 ≤ v2 + v3 := by
    dsimp [v2, v3]
    rcases le_total u2 (c 5 - x1) with h2 | h2 <;> rcases le_total u3 (c 4 - x1) with h3 | h3
    · rw [min_eq_left h2, min_eq_left h3]; exact hx1_lb2
    · rw [min_eq_left h2, min_eq_right h3]; linarith
    · rw [min_eq_right h2, min_eq_left h3]; linarith
    · rw [min_eq_right h2, min_eq_right h3]; linarith
  set x2 := min v2 (max 0 (R - x1))
  set x3 := max 0 (R - x1 - x2)
  have hx2_nn : 0 ≤ x2 := le_min hv2_nn (le_max_left _ _)
  have hx2_v2 : x2 ≤ v2 := min_le_left _ _
  have hx3_nn : 0 ≤ x3 := le_max_left _ _
  have hx3_v3 : x3 ≤ v3 := max_le hv3_nn (by
    dsimp [x2]
    rcases le_total v2 (max 0 (R - x1)) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith [le_max_right 0 (R - x1)])
  have hx23_c3 : x2 + x3 ≤ c 3 := by
    dsimp [x2, x3]
    rcases le_total v2 (max 0 (R - x1)) with h | h
    · rw [min_eq_left h]
      rcases le_total (0 : ℝ) (R - x1 - v2) with h' | h'
      · rw [max_eq_right h']; linarith
      · rw [max_eq_left h']
        rcases le_total (0 : ℝ) (R - x1) with hr | hr
        · rw [max_eq_right hr] at h; linarith [hx1_lb1]
        · rw [max_eq_left hr] at h; linarith [hc 3]
    · rw [min_eq_right h]
      have hle0 : R - x1 - max 0 (R - x1) ≤ 0 := by linarith [le_max_right (0 : ℝ) (R - x1)]
      rw [max_eq_left hle0, add_zero]
      exact max_le (hc 3) hx1_lb1
  have hx_tot : M ≤ x0 + x1 + x2 + x3 := by
    have : R - x1 - x2 ≤ x3 := le_max_right _ _
    linarith
  -- Package (x0, x1, x2, x3) as a feasible fractional blocker packing on T0, T1, T2, T3!
  let x : Finset (Fin 6) → ℝ := fun B =>
    if B = T0 then x0 else if B = T1 then x1 else if B = T2 then x2 else if B = T3 then x3 else 0
  have hT_ne : T0 ≠ T1 ∧ T0 ≠ T2 ∧ T0 ≠ T3 ∧ T1 ≠ T2 ∧ T1 ≠ T3 ∧ T2 ≠ T3 := by decide
  have hx_pack : IsFracPacking fanoCols fanoTarget c x := by
    refine ⟨fun B => ?_, fun B hB => ?_, fun j => ?_⟩
    · dsimp [x]; split_ifs <;> linarith
    · dsimp [x] at hB
      split_ifs at hB with h0 h1 h2 h3
      · subst h0; exact hblk0
      · subst h1; exact hblk1
      · subst h2; exact hblk2
      · subst h3; exact hblk3
      · exact absurd hB (lt_irrefl _)
    · -- Compute ∑_{B ∋ j} x B for each j : Fin 6
      have hsupp : ∀ j : Fin 6,
          ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin 6) => j ∈ B), x B =
          (if j ∈ T0 then x0 else 0) + (if j ∈ T1 then x1 else 0) +
          (if j ∈ T2 then x2 else 0) + (if j ∈ T3 then x3 else 0) := by
        intro j
        rw [Finset.sum_filter]
        have hsum4 : ∑ B : Finset (Fin 6), (if j ∈ B then x B else 0) =
            ∑ B ∈ ({T0, T1, T2, T3} : Finset (Finset (Fin 6))), (if j ∈ B then x B else 0) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun B _ hnot => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          simp [x, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2]
        rw [hsum4]
        rw [Finset.sum_insert (by simp [hT_ne.1, hT_ne.2.1, hT_ne.2.2.1]),
            Finset.sum_insert (by simp [hT_ne.2.2.2.1, hT_ne.2.2.2.2.1]),
            Finset.sum_insert (by simp [hT_ne.2.2.2.2.2]), Finset.sum_singleton]
        simp [x, hT_ne.1.symm, hT_ne.2.1.symm, hT_ne.2.2.1.symm,
              hT_ne.2.2.2.1.symm, hT_ne.2.2.2.2.1.symm, hT_ne.2.2.2.2.2.symm]
        ring
      rw [hsupp j]
      fin_cases j
      · simp [T0, T1, T2, T3]; linarith
      · simp [T0, T1, T2, T3]; linarith [le_trans hx2_v2 (min_le_left _ _)]
      · simp [T0, T1, T2, T3]; linarith [le_trans hx3_v3 (min_le_left _ _)]
      · simp [T0, T1, T2, T3]; linarith
      · simp [T0, T1, T2, T3]; linarith [le_trans hx3_v3 (min_le_right _ _)]
      · simp [T0, T1, T2, T3]; linarith [le_trans hx2_v2 (min_le_right _ _)]
  have hsum_x : ∑ B : Finset (Fin 6), x B = x0 + x1 + x2 + x3 := by
    have hsum4 : ∑ B : Finset (Fin 6), x B =
        ∑ B ∈ ({T0, T1, T2, T3} : Finset (Finset (Fin 6))), x B := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun B _ hnot => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [x, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2]
    rw [hsum4, Finset.sum_insert (by simp [hT_ne.1, hT_ne.2.1, hT_ne.2.2.1]),
        Finset.sum_insert (by simp [hT_ne.2.2.2.1, hT_ne.2.2.2.2.1]),
        Finset.sum_insert (by simp [hT_ne.2.2.2.2.2]), Finset.sum_singleton]
    simp [x, hT_ne.1.symm, hT_ne.2.1.symm, hT_ne.2.2.1.symm,
          hT_ne.2.2.2.1.symm, hT_ne.2.2.2.2.1.symm, hT_ne.2.2.2.2.2.symm]
    ring
  have hbdd_pack : BddAbove {w : ℝ | ∃ x' : Finset (Fin 6) → ℝ, IsFracPacking fanoCols fanoTarget c x' ∧ w = ∑ B, x' B} :=
    ⟨∑ j ∈ ({0, 3} : Finset (Fin 6)), c j, by rintro _ ⟨x', hx', rfl⟩; exact fracPacking_le_recoveryCost fanoCols fanoTarget c hx' hrec03⟩
  have hle_wStar : x0 + x1 + x2 + x3 ≤ wStar fanoCols fanoTarget c := by
    rw [← hsum_x]; exact le_csSup hbdd_pack ⟨x, hx_pack, rfl⟩
  linarith

/-- Explicit representation of the dual Fano `e`-port `F₇*` on `Fin 6` in `𝔽₂⁴` with `e = (1,1,1,1)`:
the 4 minimal recoveries are `T₀={0,1,2}`, `T₁={0,4,5}`, `T₂={3,1,5}`, `T₃={3,4,2}`,
and the 7 minimal blockers are `{0,3}`, `{1,4}`, `{2,5}`, `T₀`, `T₁`, `T₂`, `T₃`. -/
def fanoDualCols : Fin 6 → (Fin 4 → ZMod 2)
  | ⟨0, _⟩ => ![1, 0, 0, 0]
  | ⟨1, _⟩ => ![0, 1, 0, 0]
  | ⟨2, _⟩ => ![0, 0, 1, 0]
  | ⟨3, _⟩ => ![0, 1, 1, 1]
  | ⟨4, _⟩ => ![1, 0, 1, 1]
  | ⟨5, _⟩ => ![1, 1, 0, 1]

def fanoDualTarget : Fin 4 → ZMod 2 := ![1, 1, 1, 0]

/-- **Proposition 2, Part 1b (`F₇*` is ideal):**
For every nonnegative capacity vector `c : Fin 6 → ℝ`, `w*(F₇*, e; c) = d_c(F₇*, e)`.
Proved constructively by greedily peeling the 3 matching blockers `{0,3}`, `{1,4}`, `{2,5}`,
after which the residual capacities either contain a `T_a` blocker or have `M' = 0`. -/
theorem fano_dual_port_ideal : IsIdealPort fanoDualCols fanoDualTarget := by
  intro c hc
  let M0 : Finset (Fin 6) := {0, 3}
  let M1 : Finset (Fin 6) := {1, 4}
  let M2 : Finset (Fin 6) := {2, 5}
  let T0 : Finset (Fin 6) := {0, 1, 2}
  let T1 : Finset (Fin 6) := {0, 4, 5}
  let T2 : Finset (Fin 6) := {3, 1, 5}
  let T3 : Finset (Fin 6) := {3, 4, 2}
  -- Verify the 4 recoveries T0, T1, T2, T3
  have hrecT0 : ∑ j ∈ T0, fanoDualCols j = fanoDualTarget := by decide
  have hrecT1 : ∑ j ∈ T1, fanoDualCols j = fanoDualTarget := by decide
  have hrecT2 : ∑ j ∈ T2, fanoDualCols j = fanoDualTarget := by decide
  have hrecT3 : ∑ j ∈ T3, fanoDualCols j = fanoDualTarget := by decide
  have hspan : ∃ S : Finset (Fin 6), ∑ j ∈ S, fanoDualCols j = fanoDualTarget := ⟨T0, hrecT0⟩
  apply le_antisymm (wStar_le_minRecoveryCost fanoDualCols fanoDualTarget c hc hspan)
  -- Verify the 7 blockers via orthogonal vectors
  have hblk_aux : ∀ (B : Finset (Fin 6)) (v : Fin 4 → ZMod 2),
      (∀ j : Fin 6, j ∉ B → dot2 v (fanoDualCols j) = 0) → dot2 v fanoDualTarget = 1 →
      fanoDualTarget ∉ Submodule.span (ZMod 2) (fanoDualCols '' ((Finset.univ \ B : Finset (Fin 6)) : Set (Fin 6))) := by
    intro B v hv hvt
    rw [show fanoDualTarget ∈ _ ↔ InColumnSpan fanoDualCols fanoDualTarget (Finset.univ \ B) from Iff.rfl,
        inColumnSpan_iff_forall_ortho]
    intro h
    have := h v (fun j hj => hv j (Finset.mem_sdiff.mp hj).2)
    change dot2 v fanoDualTarget = 0 at this
    rw [hvt] at this; exact one_ne_zero this
  have hblkM0 := hblk_aux M0 ![1, 0, 0, 1] (by decide) (by decide)
  have hblkM1 := hblk_aux M1 ![0, 1, 0, 1] (by decide) (by decide)
  have hblkM2 := hblk_aux M2 ![0, 0, 1, 1] (by decide) (by decide)
  have hblkT0 := hblk_aux T0 ![1, 1, 1, 0] (by decide) (by decide)
  have hblkT1 := hblk_aux T1 ![1, 0, 0, 0] (by decide) (by decide)
  have hblkT2 := hblk_aux T2 ![0, 1, 0, 0] (by decide) (by decide)
  have hblkT3 := hblk_aux T3 ![0, 0, 1, 0] (by decide) (by decide)
  -- Greedy peeling of the 3 matchings M0, M1, M2
  set a0 := min (c 0) (c 3)
  set a1 := min (c 1) (c 4)
  set a2 := min (c 2) (c 5)
  set r0 := c 0 - a0; set r3 := c 3 - a0
  set r1 := c 1 - a1; set r4 := c 4 - a1
  set r2 := c 2 - a2; set r5 := c 5 - a2
  -- Residual weights on the 4 triangles T0, T1, T2, T3
  set b0 := min r0 (min r1 r2)
  set b1 := min r0 (min r4 r5)
  set b2 := min r3 (min r1 r5)
  set b3 := min r3 (min r4 r2)
  -- Note: since min(r0, r3) = 0, min(r1, r4) = 0, min(r2, r5) = 0, AT MOST ONE of b0, b1, b2, b3 is > 0!
  have hr03 : r0 = 0 ∨ r3 = 0 := by
    rcases le_total (c 0) (c 3) with h | h
    · left; dsimp [r0, a0]; rw [min_eq_left h]; ring
    · right; dsimp [r3, a0]; rw [min_eq_right h]; ring
  have hr14 : r1 = 0 ∨ r4 = 0 := by
    rcases le_total (c 1) (c 4) with h | h
    · left; dsimp [r1, a1]; rw [min_eq_left h]; ring
    · right; dsimp [r4, a1]; rw [min_eq_right h]; ring
  have hr25 : r2 = 0 ∨ r5 = 0 := by
    rcases le_total (c 2) (c 5) with h | h
    · left; dsimp [r2, a2]; rw [min_eq_left h]; ring
    · right; dsimp [r5, a2]; rw [min_eq_right h]; ring
  have hr_nn : 0 ≤ r0 ∧ 0 ≤ r1 ∧ 0 ≤ r2 ∧ 0 ≤ r3 ∧ 0 ≤ r4 ∧ 0 ≤ r5 :=
    ⟨by dsimp [r0, a0]; linarith [min_le_left (c 0) (c 3)],
     by dsimp [r1, a1]; linarith [min_le_left (c 1) (c 4)],
     by dsimp [r2, a2]; linarith [min_le_left (c 2) (c 5)],
     by dsimp [r3, a0]; linarith [min_le_right (c 0) (c 3)],
     by dsimp [r4, a1]; linarith [min_le_right (c 1) (c 4)],
     by dsimp [r5, a2]; linarith [min_le_right (c 2) (c 5)]⟩
  have hb_nn : 0 ≤ b0 ∧ 0 ≤ b1 ∧ 0 ≤ b2 ∧ 0 ≤ b3 :=
    ⟨le_min hr_nn.1 (le_min hr_nn.2.1 hr_nn.2.2.1),
     le_min hr_nn.1 (le_min hr_nn.2.2.2.2.1 hr_nn.2.2.2.2.2),
     le_min hr_nn.2.2.2.1 (le_min hr_nn.2.1 hr_nn.2.2.2.2.2),
     le_min hr_nn.2.2.2.1 (le_min hr_nn.2.2.2.2.1 hr_nn.2.2.1)⟩
  -- Key: total weight a0 + a1 + a2 + b0 + b1 + b2 + b3 ≥ min(c(T0), c(T1), c(T2), c(T3)) ≥ M
  -- AND each coordinate load ≤ c j (since at most one of b0, b1, b2, b3 is nonzero!)
  set M := minRecoveryCost fanoDualCols fanoDualTarget c
  have hbdd_rec : BddBelow {cost : ℝ | ∃ S : Finset (Fin 6), ∑ j ∈ S, fanoDualCols j = fanoDualTarget ∧ cost = ∑ j ∈ S, c j} :=
    ⟨0, by rintro _ ⟨S, _, rfl⟩; exact Finset.sum_nonneg fun j _ => hc j⟩
  have hM_le : ∀ S : Finset (Fin 6), ∑ j ∈ S, fanoDualCols j = fanoDualTarget → M ≤ ∑ j ∈ S, c j :=
    fun S hS => csInf_le hbdd_rec ⟨S, hS, rfl⟩
  have hMT0 : M ≤ c 0 + c 1 + c 2 := by simpa [T0, add_assoc] using hM_le T0 hrecT0
  have hMT1 : M ≤ c 0 + c 4 + c 5 := by simpa [T1, add_assoc] using hM_le T1 hrecT1
  have hMT2 : M ≤ c 3 + c 1 + c 5 := by simpa [T2, add_assoc] using hM_le T2 hrecT2
  have hMT3 : M ≤ c 3 + c 4 + c 2 := by simpa [T3, add_assoc] using hM_le T3 hrecT3
  have htot_ge : M ≤ a0 + a1 + a2 + b0 + b1 + b2 + b3 := by
    -- Case split on the 8 sign patterns of (r0/r3, r1/r4, r2/r5)
    rcases hr03 with h0 | h3 <;> rcases hr14 with h1 | h4 <;> rcases hr25 with h2 | h5
    · -- r0=0, r1=0, r2=0 → c(T0) = a0+a1+a2
      linarith
    · -- r0=0, r1=0, r5=0 → T2 has r3, r1=0, r5=0; T1 has r0=0, r4, r5=0; T3 has r3, r4, r2: b3 = min r3 (min r4 r2)!
      have : min r3 (min r4 r2) = r3 ∨ min r3 (min r4 r2) = r4 ∨ min r3 (min r4 r2) = r2 := by
        rcases min_cases r3 (min r4 r2) with ⟨heq, _⟩ | ⟨heq, _⟩
        · left; exact heq
        · rcases min_cases r4 r2 with ⟨h', _⟩ | ⟨h', _⟩
          · right; left; rw [heq, h']
          · right; right; rw [heq, h']
      rcases this with hb | hb | hb <;> linarith
    · -- r0=0, r4=0, r2=0 → b2 = min r3 (min r1 r5)
      have : min r3 (min r1 r5) = r3 ∨ min r3 (min r1 r5) = r1 ∨ min r3 (min r1 r5) = r5 := by
        rcases min_cases r3 (min r1 r5) with ⟨heq, _⟩ | ⟨heq, _⟩
        · left; exact heq
        · rcases min_cases r1 r5 with ⟨h', _⟩ | ⟨h', _⟩
          · right; left; rw [heq, h']
          · right; right; rw [heq, h']
      rcases this with hb | hb | hb <;> linarith
    · -- r0=0, r4=0, r5=0 → c(T1) = a0+a1+a2
      linarith
    · -- r3=0, r1=0, r2=0 → b1 = min r0 (min r4 r5)
      have : min r0 (min r4 r5) = r0 ∨ min r0 (min r4 r5) = r4 ∨ min r0 (min r4 r5) = r5 := by
        rcases min_cases r0 (min r4 r5) with ⟨heq, _⟩ | ⟨heq, _⟩
        · left; exact heq
        · rcases min_cases r4 r5 with ⟨h', _⟩ | ⟨h', _⟩
          · right; left; rw [heq, h']
          · right; right; rw [heq, h']
      rcases this with hb | hb | hb <;> linarith
    · -- r3=0, r1=0, r5=0 → c(T2) = a0+a1+a2
      linarith
    · -- r3=0, r4=0, r2=0 → c(T3) = a0+a1+a2
      linarith
    · -- r3=0, r4=0, r5=0 → b0 = min r0 (min r1 r2)
      have : min r0 (min r1 r2) = r0 ∨ min r0 (min r1 r2) = r1 ∨ min r0 (min r1 r2) = r2 := by
        rcases min_cases r0 (min r1 r2) with ⟨heq, _⟩ | ⟨heq, _⟩
        · left; exact heq
        · rcases min_cases r1 r2 with ⟨h', _⟩ | ⟨h', _⟩
          · right; left; rw [heq, h']
          · right; right; rw [heq, h']
      rcases this with hb | hb | hb <;> linarith
  -- Verify coordinate loads: b0+b1 ≤ r0, b0+b2 ≤ r1, b0+b3 ≤ r2, b2+b3 ≤ r3, b1+b3 ≤ r4, b1+b2 ≤ r5
  have hload0 : b0 + b1 ≤ r0 := by
    rcases hr14 with h1 | h4
    · have hb00 : b0 = 0 := le_antisymm (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) h1.le)) hb_nn.1
      linarith [min_le_left r0 (min r4 r5)]
    · have hb10 : b1 = 0 := le_antisymm (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) h4.le)) hb_nn.2.1
      linarith [min_le_left r0 (min r1 r2)]
  have hload1 : b0 + b2 ≤ r1 := by
    rcases hr03 with h0 | h3
    · have hb00 : b0 = 0 := le_antisymm (le_trans (min_le_left _ _) h0.le) hb_nn.1
      linarith [le_trans (min_le_right r3 (min r1 r5)) (min_le_left r1 r5)]
    · have hb20 : b2 = 0 := le_antisymm (le_trans (min_le_left _ _) h3.le) hb_nn.2.2.1
      linarith [le_trans (min_le_right r0 (min r1 r2)) (min_le_left r1 r2)]
  have hload2 : b0 + b3 ≤ r2 := by
    rcases hr03 with h0 | h3
    · have hb00 : b0 = 0 := le_antisymm (le_trans (min_le_left _ _) h0.le) hb_nn.1
      linarith [le_trans (min_le_right r3 (min r4 r2)) (min_le_right r4 r2)]
    · have hb30 : b3 = 0 := le_antisymm (le_trans (min_le_left _ _) h3.le) hb_nn.2.2.2
      linarith [le_trans (min_le_right r0 (min r1 r2)) (min_le_right r1 r2)]
  have hload3 : b2 + b3 ≤ r3 := by
    rcases hr14 with h1 | h4
    · have hb20 : b2 = 0 := le_antisymm (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) h1.le)) hb_nn.2.2.1
      linarith [min_le_left r3 (min r4 r2)]
    · have hb30 : b3 = 0 := le_antisymm (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) h4.le)) hb_nn.2.2.2
      linarith [min_le_left r3 (min r1 r5)]
  have hload4 : b1 + b3 ≤ r4 := by
    rcases hr03 with h0 | h3
    · have hb10 : b1 = 0 := le_antisymm (le_trans (min_le_left _ _) h0.le) hb_nn.2.1
      linarith [le_trans (min_le_right r3 (min r4 r2)) (min_le_left r4 r2)]
    · have hb30 : b3 = 0 := le_antisymm (le_trans (min_le_left _ _) h3.le) hb_nn.2.2.2
      linarith [le_trans (min_le_right r0 (min r4 r5)) (min_le_left r4 r5)]
  have hload5 : b1 + b2 ≤ r5 := by
    rcases hr03 with h0 | h3
    · have hb10 : b1 = 0 := le_antisymm (le_trans (min_le_left _ _) h0.le) hb_nn.2.1
      linarith [le_trans (min_le_right r3 (min r1 r5)) (min_le_right r1 r5)]
    · have hb20 : b2 = 0 := le_antisymm (le_trans (min_le_left _ _) h3.le) hb_nn.2.2.1
      linarith [le_trans (min_le_right r0 (min r4 r5)) (min_le_right r4 r5)]
  -- Assemble the 7-blocker packing x
  let x : Finset (Fin 6) → ℝ := fun B =>
    if B = M0 then a0 else if B = M1 then a1 else if B = M2 then a2 else
    if B = T0 then b0 else if B = T1 then b1 else if B = T2 then b2 else if B = T3 then b3 else 0
  let B7 : Finset (Finset (Fin 6)) := {M0, M1, M2, T0, T1, T2, T3}
  have hx_pack : IsFracPacking fanoDualCols fanoDualTarget c x := by
    refine ⟨fun B => ?_, fun B hB => ?_, fun j => ?_⟩
    · dsimp [x]; split_ifs
      · exact le_min (hc 0) (hc 3)
      · exact le_min (hc 1) (hc 4)
      · exact le_min (hc 2) (hc 5)
      · exact hb_nn.1
      · exact hb_nn.2.1
      · exact hb_nn.2.2.1
      · exact hb_nn.2.2.2
      · exact le_rfl
    · dsimp [x] at hB
      split_ifs at hB with h0 h1 h2 h3 h4 h5 h6
      · subst h0; exact hblkM0
      · subst h1; exact hblkM1
      · subst h2; exact hblkM2
      · subst h3; exact hblkT0
      · subst h4; exact hblkT1
      · subst h5; exact hblkT2
      · subst h6; exact hblkT3
      · exact absurd hB (lt_irrefl _)
    · rw [Finset.sum_filter]
      have hsub : ∑ B : Finset (Fin 6), (if j ∈ B then x B else 0) =
          ∑ B ∈ B7, (if j ∈ B then x B else 0) := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun B _ hnot => ?_
        simp only [B7, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        simp [x, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2.1, hnot.2.2.2.2.2.1, hnot.2.2.2.2.2.2]
      have hsum7 : ∀ f : Finset (Fin 6) → ℝ,
          ∑ B ∈ B7, f B = f M0 + f M1 + f M2 + f T0 + f T1 + f T2 + f T3 := fun f => by
        dsimp [B7]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
            Finset.sum_singleton]
        ring
      rw [hsub, hsum7]
      have hxM0 : x M0 = a0 := by simp [x]
      have hxM1 : x M1 = a1 := by simp [x, show M1 ≠ M0 by decide]
      have hxM2 : x M2 = a2 := by simp [x, show M2 ≠ M0 by decide, show M2 ≠ M1 by decide]
      have hxT0 : x T0 = b0 := by simp [x, show T0 ≠ M0 by decide, show T0 ≠ M1 by decide, show T0 ≠ M2 by decide]
      have hxT1 : x T1 = b1 := by simp [x, show T1 ≠ M0 by decide, show T1 ≠ M1 by decide, show T1 ≠ M2 by decide, show T1 ≠ T0 by decide]
      have hxT2 : x T2 = b2 := by simp [x, show T2 ≠ M0 by decide, show T2 ≠ M1 by decide, show T2 ≠ M2 by decide, show T2 ≠ T0 by decide, show T2 ≠ T1 by decide]
      have hxT3 : x T3 = b3 := by simp [x, show T3 ≠ M0 by decide, show T3 ≠ M1 by decide, show T3 ≠ M2 by decide, show T3 ≠ T0 by decide, show T3 ≠ T1 by decide, show T3 ≠ T2 by decide]
      rw [hxM0, hxM1, hxM2, hxT0, hxT1, hxT2, hxT3]
      fin_cases j
      · simp [M0, M1, M2, T0, T1, T2, T3]; linarith [hload0]
      · simp [M0, M1, M2, T0, T1, T2, T3]; linarith [hload1]
      · simp [M0, M1, M2, T0, T1, T2, T3]; linarith [hload2]
      · simp [M0, M1, M2, T0, T1, T2, T3]; linarith [hload3]
      · simp [M0, M1, M2, T0, T1, T2, T3]; linarith [hload4]
      · simp [M0, M1, M2, T0, T1, T2, T3]; linarith [hload5]
  have hsum_x : ∑ B : Finset (Fin 6), x B = a0 + a1 + a2 + b0 + b1 + b2 + b3 := by
    have hsub : ∑ B : Finset (Fin 6), x B = ∑ B ∈ B7, x B := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun B _ hnot => ?_
      simp only [B7, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [x, hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2.1, hnot.2.2.2.2.1, hnot.2.2.2.2.2.1, hnot.2.2.2.2.2.2]
    rw [hsub]
    dsimp [B7]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_singleton]
    have hxM0 : x M0 = a0 := by simp [x]
    have hxM1 : x M1 = a1 := by simp [x, show M1 ≠ M0 by decide]
    have hxM2 : x M2 = a2 := by simp [x, show M2 ≠ M0 by decide, show M2 ≠ M1 by decide]
    have hxT0 : x T0 = b0 := by simp [x, show T0 ≠ M0 by decide, show T0 ≠ M1 by decide, show T0 ≠ M2 by decide]
    have hxT1 : x T1 = b1 := by simp [x, show T1 ≠ M0 by decide, show T1 ≠ M1 by decide, show T1 ≠ M2 by decide, show T1 ≠ T0 by decide]
    have hxT2 : x T2 = b2 := by simp [x, show T2 ≠ M0 by decide, show T2 ≠ M1 by decide, show T2 ≠ M2 by decide, show T2 ≠ T0 by decide, show T2 ≠ T1 by decide]
    have hxT3 : x T3 = b3 := by simp [x, show T3 ≠ M0 by decide, show T3 ≠ M1 by decide, show T3 ≠ M2 by decide, show T3 ≠ T0 by decide, show T3 ≠ T1 by decide, show T3 ≠ T2 by decide]
    rw [hxM0, hxM1, hxM2, hxT0, hxT1, hxT2, hxT3]; ring
  have hbdd_pack : BddAbove {w : ℝ | ∃ x' : Finset (Fin 6) → ℝ, IsFracPacking fanoDualCols fanoDualTarget c x' ∧ w = ∑ B, x' B} :=
    ⟨∑ j ∈ T0, c j, by rintro _ ⟨x', hx', rfl⟩; exact fracPacking_le_recoveryCost fanoDualCols fanoDualTarget c hx' hrecT0⟩
  have hle_wStar : a0 + a1 + a2 + b0 + b1 + b2 + b3 ≤ wStar fanoDualCols fanoDualTarget c := by
    rw [← hsum_x]; exact le_csSup hbdd_pack ⟨x, hx_pack, rfl⟩
  linarith

/-! ### Proposition 2, Parts 2 & 3: Clutter Substitution (`2`-Sum) Idealness Closure & `w*` Multiplicativity -/

/-- Abstract clutter/port structure on a finite ground set `E`:
a pair `(Rec, Blk)` of nonempty families of subsets of `E` where every blocker hits every recovery. -/
structure PortClutter (E : Type*) [Fintype E] [DecidableEq E] where
  isRec : Finset E → Prop
  isBlk : Finset E → Prop
  hit : ∀ S B, isRec S → isBlk B → (S ∩ B).Nonempty

/-- Fractional blocker packing on an abstract port clutter. -/
def PortClutter.IsPacking {E : Type*} [Fintype E] [DecidableEq E]
    (P : PortClutter E) (c : E → ℝ) (x : Finset E → ℝ) : Prop :=
  (∀ B, 0 ≤ x B) ∧ (∀ B, 0 < x B → P.isBlk B) ∧
  (∀ j : E, ∑ B ∈ Finset.univ.filter (fun B : Finset E => j ∈ B), x B ≤ c j)

/-- Fractional blocker cover on an abstract port clutter. -/
def PortClutter.IsCover {E : Type*} [Fintype E] [DecidableEq E]
    (P : PortClutter E) (u : E → ℝ) : Prop :=
  (∀ j : E, 0 ≤ u j) ∧ (∀ B : Finset E, P.isBlk B → 1 ≤ ∑ j ∈ B, u j)

/-- `w*(P; c)` for an abstract port clutter. -/
noncomputable def PortClutter.wStar {E : Type*} [Fintype E] [DecidableEq E]
    (P : PortClutter E) (c : E → ℝ) : ℝ :=
  sSup {w : ℝ | ∃ x : Finset E → ℝ, P.IsPacking c x ∧ w = ∑ B, x B}

/-- `d_c(P)` for an abstract port clutter. -/
noncomputable def PortClutter.minCost {E : Type*} [Fintype E] [DecidableEq E]
    (P : PortClutter E) (c : E → ℝ) : ℝ :=
  sInf {cost : ℝ | ∃ S : Finset E, P.isRec S ∧ cost = ∑ j ∈ S, c j}

/-- Idealness of an abstract port clutter. -/
def PortClutter.IsIdeal {E : Type*} [Fintype E] [DecidableEq E] (P : PortClutter E) : Prop :=
  ∀ c : E → ℝ, (∀ j, 0 ≤ c j) → P.wStar c = P.minCost c

/-- Full `2`-sum substitution clutter `P₁ ∘ P₂` on `E₁ × E₂`:
a recovery is `⋃_{f ∈ S₁} ({f} × S₂(f))` with `S₁ ∈ Rec₁`, `S₂(f) ∈ Rec₂`;
a blocker is `⋃_{f ∈ B₁} ({f} × B₂(f))` with `B₁ ∈ Blk₁`, `B₂(f) ∈ Blk₂`. -/
def PortClutter.fullSubst {E₁ E₂ : Type*} [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    (P₁ : PortClutter E₁) (P₂ : PortClutter E₂) : PortClutter (E₁ × E₂) where
  isRec S := ∃ (S₁ : Finset E₁) (S₂ : E₁ → Finset E₂),
    P₁.isRec S₁ ∧ (∀ f ∈ S₁, P₂.isRec (S₂ f)) ∧
    S = S₁.biUnion (fun f => (S₂ f).image (fun j => (f, j)))
  isBlk B := ∃ (B₁ : Finset E₁) (B₂ : E₁ → Finset E₂),
    P₁.isBlk B₁ ∧ (∀ f ∈ B₁, P₂.isBlk (B₂ f)) ∧
    B = B₁.biUnion (fun f => (B₂ f).image (fun j => (f, j)))
  hit := by
    rintro S B ⟨S₁, S₂, hS₁, hS₂, rfl⟩ ⟨B₁, B₂, hB₁, hB₂, rfl⟩
    obtain ⟨f, hf⟩ := P₁.hit S₁ B₁ hS₁ hB₁
    rw [Finset.mem_inter] at hf
    obtain ⟨j, hj⟩ := P₂.hit (S₂ f) (B₂ f) (hS₂ f hf.1) (hB₂ f hf.2)
    rw [Finset.mem_inter] at hj
    refine ⟨(f, j), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨f, hf.1, Finset.mem_image.mpr ⟨j, hj.1, rfl⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨f, hf.2, Finset.mem_image.mpr ⟨j, hj.2, rfl⟩⟩

/-- **Proposition 2, Part 3 (Exact multiplicativity of `w*` under full `2`-sum substitution, eq. (15)):**
Given optimal primal packings `x₁, x₂` and dual covers `u₁, u₂` attaining `w*(P₁, 1)` and `w*(P₂, 1)`:
`w*(P₁ ∘ P₂, 1) = w*(P₁, 1) * w*(P₂, 1)`. -/
theorem wStar_fullSubst_mul {E₁ E₂ : Type*} [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    (P₁ : PortClutter E₁) (P₂ : PortClutter E₂)
    (x₁ : Finset E₁ → ℝ) (hx₁ : P₁.IsPacking (fun _ => 1) x₁)
    (x₂ : Finset E₂ → ℝ) (hx₂ : P₂.IsPacking (fun _ => 1) x₂)
    (u₁ : E₁ → ℝ) (hu₁ : P₁.IsCover u₁)
    (u₂ : E₂ → ℝ) (hu₂ : P₂.IsCover u₂)
    (hopt₁ : ∑ B, x₁ B = ∑ f : E₁, u₁ f)
    (hopt₂ : ∑ B, x₂ B = ∑ j : E₂, u₂ j)
    (hw₂_pos : 0 < ∑ B, x₂ B) :
    (P₁.fullSubst P₂).wStar (fun _ => 1) = (∑ B, x₁ B) * (∑ B, x₂ B) := by
  set w₁ := ∑ B, x₁ B
  set w₂ := ∑ B, x₂ B
  -- Dual upper bound: u(f, j) = u₁ f * u₂ j is a feasible cover of P₁ ∘ P₂ of weight w₁ * w₂!
  let u : E₁ × E₂ → ℝ := fun p => u₁ p.1 * u₂ p.2
  have hu : (P₁.fullSubst P₂).IsCover u := by
    refine ⟨fun p => mul_nonneg (hu₁.1 p.1) (hu₂.1 p.2), ?_⟩
    rintro B ⟨B₁, B₂, hB₁, hB₂, rfl⟩
    have hdisj : (B₁ : Set E₁).PairwiseDisjoint (fun f => (B₂ f).image (fun j => (f, j))) := by
      intro f1 _ f2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨j1, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨j2, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
    rw [Finset.sum_biUnion hdisj]
    calc (1 : ℝ) ≤ ∑ f ∈ B₁, u₁ f := hu₁.2 B₁ hB₁
      _ ≤ ∑ f ∈ B₁, u₁ f * (∑ j ∈ B₂ f, u₂ j) :=
          Finset.sum_le_sum fun f hf => by
            have := hu₂.2 (B₂ f) (hB₂ f hf)
            nlinarith [hu₁.1 f]
      _ = ∑ f ∈ B₁, ∑ p ∈ (B₂ f).image (fun j => (f, j)), u p := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2), Finset.mul_sum]
  have hcover_sum : ∑ p : E₁ × E₂, u p = w₁ * w₂ := by
    rw [Fintype.sum_prod_type]
    dsimp [u]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← hopt₁, ← hopt₂]
  -- Weak duality for PortClutter: every packing of P₁ ∘ P₂ has weight ≤ ∑ u = w₁ * w₂
  have hweak : ∀ x : Finset (E₁ × E₂) → ℝ, (P₁.fullSubst P₂).IsPacking (fun _ => 1) x →
      ∑ B, x B ≤ w₁ * w₂ := by
    intro x hx
    rw [← hcover_sum]
    calc ∑ B, x B
        ≤ ∑ B, x B * ∑ p ∈ B, u p :=
            Finset.sum_le_sum fun B _ => by
              rcases eq_or_lt_of_le (hx.1 B) with h0 | hpos
              · rw [← h0, zero_mul]
              · nlinarith [hu.2 B (hx.2.1 B hpos)]
      _ = ∑ p : E₁ × E₂, (∑ B ∈ Finset.univ.filter (fun B => p ∈ B), x B) * u p := by
            simp_rw [Finset.mul_sum]
            have h1 : ∑ B : Finset (E₁ × E₂), ∑ p ∈ B, x B * u p =
                ∑ B : Finset (E₁ × E₂), ∑ p : E₁ × E₂, if p ∈ B then x B * u p else 0 :=
              Finset.sum_congr rfl fun B _ => by rw [← Finset.sum_filter]; congr 1; ext p; simp
            rw [h1, Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_mul, Finset.sum_filter]
      _ ≤ ∑ p : E₁ × E₂, 1 * u p := Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hx.2.2 p) (hu.1 p)
      _ = ∑ p : E₁ × E₂, u p := by simp
  -- Primal lower bound: product packing on B₁ × (B₂ : E₁ → Finset E₂)
  -- Assign weight x(B) = w₂ * ∑_{(B₁, B₂) producing B} x₁(B₁) * ∏_{f ∈ B₁} (x₂(B₂ f) / w₂)
  -- (equivalently, normalize y₂(B₂) = x₂(B₂) / w₂ so ∑ y₂ = 1 and each j-load ≤ 1 / w₂,
  --  then scale x₁ by w₂!)
  let y₂ : Finset E₂ → ℝ := fun B₂ => x₂ B₂ / w₂
  have hy₂_nn : ∀ B₂, 0 ≤ y₂ B₂ := fun B₂ => div_nonneg (hx₂.1 B₂) hw₂_pos.le
  have hy₂_sum : ∑ B₂ : Finset E₂, y₂ B₂ = 1 := by
    dsimp [y₂]; rw [← Finset.sum_div, div_self hw₂_pos.ne']
  have hy₂_load : ∀ j : E₂, ∑ B₂ ∈ Finset.univ.filter (fun B₂ => j ∈ B₂), y₂ B₂ ≤ 1 / w₂ := by
    intro j; dsimp [y₂]; rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (hx₂.2.2 j) hw₂_pos.le
  let mkB (B₁ : Finset E₁) (B₂ : E₁ → Finset E₂) : Finset (E₁ × E₂) :=
    B₁.biUnion (fun f => (B₂ f).image (fun j => (f, j)))
  let x : Finset (E₁ × E₂) → ℝ := fun B =>
    ∑ B₁ : Finset E₁, ∑ B₂ : E₁ → Finset E₂,
      if mkB B₁ B₂ = B then (w₂ * x₁ B₁) * ∏ f : E₁, y₂ (B₂ f) else 0
  have hx_pack : (P₁.fullSubst P₂).IsPacking (fun _ => 1) x := by
    refine ⟨fun B => ?_, fun B hB => ?_, fun ⟨f₀, j₀⟩ => ?_⟩
    · refine Finset.sum_nonneg fun B₁ _ => Finset.sum_nonneg fun B₂ _ => ?_
      split_ifs
      · exact mul_nonneg (mul_nonneg hw₂_pos.le (hx₁.1 B₁)) (Finset.prod_nonneg fun _ _ => hy₂_nn _)
      · exact le_rfl
    · -- Some (B₁, B₂) has positive term and mkB B₁ B₂ = B
      by_contra hnot
      have h0 : x B = 0 := by
        refine Finset.sum_eq_zero fun B₁ _ => Finset.sum_eq_zero fun B₂ _ => ?_
        split_ifs with heq
        · by_cases h1 : 0 < x₁ B₁
          · by_cases h2 : ∀ f ∈ B₁, 0 < x₂ (B₂ f)
            · exfalso; exact hnot ⟨B₁, B₂, hx₁.2.1 B₁ h1, fun f hf => hx₂.2.1 (B₂ f) (h2 f hf), heq.symm⟩
            · push Not at h2
              obtain ⟨f, _, hf0⟩ := h2
              have hxf : x₂ (B₂ f) = 0 := le_antisymm hf0 (hx₂.1 _)
              have hp0 : ∏ f' : E₁, y₂ (B₂ f') = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ f) (by simp [y₂, hxf])
              rw [hp0, mul_zero]
          · have hx10 : x₁ B₁ = 0 := le_antisymm (not_lt.mp h1) (hx₁.1 B₁)
            simp [hx10]
        · rfl
      linarith
    · -- Coordinate load at (f₀, j₀) is ≤ 1
      rw [Finset.sum_filter]
      have hcollapse : ∑ B : Finset (E₁ × E₂), (if (f₀, j₀) ∈ B then x B else 0) =
          ∑ B₁ : Finset E₁, ∑ B₂ : E₁ → Finset E₂,
            if f₀ ∈ B₁ ∧ j₀ ∈ B₂ f₀ then (w₂ * x₁ B₁) * ∏ f : E₁, y₂ (B₂ f) else 0 := by
        dsimp [x]
        have h1 : ∀ B : Finset (E₁ × E₂),
            (if (f₀, j₀) ∈ B then ∑ B₁ : Finset E₁, ∑ B₂ : E₁ → Finset E₂,
              if mkB B₁ B₂ = B then (w₂ * x₁ B₁) * ∏ f : E₁, y₂ (B₂ f) else 0 else 0) =
            ∑ B₁ : Finset E₁, ∑ B₂ : E₁ → Finset E₂,
              if mkB B₁ B₂ = B ∧ (f₀, j₀) ∈ B then (w₂ * x₁ B₁) * ∏ f : E₁, y₂ (B₂ f) else 0 := by
          intro B; by_cases h : (f₀, j₀) ∈ B <;> simp [h]
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun B₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun B₂ _ => ?_
        rw [Finset.sum_eq_single (mkB B₁ B₂)]
        · have hmem : (f₀, j₀) ∈ mkB B₁ B₂ ↔ f₀ ∈ B₁ ∧ j₀ ∈ B₂ f₀ := by
            simp [mkB]
          simp [hmem]
        · intro B _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcollapse]
      have hfactor_B₂ : ∀ B₁ : Finset E₁,
          ∑ B₂ : E₁ → Finset E₂,
            (if f₀ ∈ B₁ ∧ j₀ ∈ B₂ f₀ then (w₂ * x₁ B₁) * ∏ f : E₁, y₂ (B₂ f) else 0) =
          (if f₀ ∈ B₁ then w₂ * x₁ B₁ else 0) *
            ∑ B₂ ∈ Finset.univ.filter (fun B₂ : Finset E₂ => j₀ ∈ B₂), y₂ B₂ := by
        intro B₁
        by_cases hf₀ : f₀ ∈ B₁
        · simp only [hf₀, true_and, ite_true]
          have h1 : ∀ B₂ : E₁ → Finset E₂,
              (if j₀ ∈ B₂ f₀ then (w₂ * x₁ B₁) * ∏ f : E₁, y₂ (B₂ f) else 0) =
              (w₂ * x₁ B₁) * ∏ f : E₁, (if f = f₀ then (if j₀ ∈ B₂ f then y₂ (B₂ f) else 0) else y₂ (B₂ f)) := by
            intro B₂
            by_cases hj : j₀ ∈ B₂ f₀
            · rw [if_pos hj]; congr 1
              refine Finset.prod_congr rfl fun f _ => by by_cases hf : f = f₀ <;> simp [hf, hj]
            · rw [if_neg hj]; symm; rw [mul_eq_zero]; right
              exact Finset.prod_eq_zero (Finset.mem_univ f₀) (by simp [hj])
          simp_rw [h1, ← Finset.mul_sum]
          congr 1
          rw [(Fintype.prod_sum (fun (f : E₁) (B : Finset E₂) =>
            if f = f₀ then if j₀ ∈ B then y₂ B else 0 else y₂ B)).symm]
          rw [Finset.prod_eq_single f₀]
          · simp [Finset.sum_filter]
          · intro f _ hne; simp [hne, hy₂_sum]
          · intro h; exact absurd (Finset.mem_univ f₀) h
        · simp [hf₀]
      simp_rw [hfactor_B₂, ← Finset.sum_mul, ← Finset.sum_filter, ← Finset.mul_sum]
      calc w₂ * (∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f₀ ∈ B₁), x₁ B₁) *
            (∑ B₂ ∈ Finset.univ.filter (fun B₂ : Finset E₂ => j₀ ∈ B₂), y₂ B₂)
          ≤ w₂ * 1 * (1 / w₂) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left (hx₁.2.2 f₀) hw₂_pos.le) (hy₂_load j₀)
                (Finset.sum_nonneg fun _ _ => hy₂_nn _) (mul_nonneg hw₂_pos.le zero_le_one)
        _ = 1 := by field_simp [hw₂_pos.ne']
  have hx_sum : ∑ B : Finset (E₁ × E₂), x B = w₁ * w₂ := by
    dsimp [x]
    rw [Finset.sum_comm]
    have h1 : ∀ B₁ : Finset E₁,
        ∑ B : Finset (E₁ × E₂), ∑ B₂ : E₁ → Finset E₂,
          (if mkB B₁ B₂ = B then (w₂ * x₁ B₁) * ∏ f : E₁, y₂ (B₂ f) else 0) =
        w₂ * x₁ B₁ := by
      intro B₁
      rw [Finset.sum_comm]
      have h2 : ∀ B₂ : E₁ → Finset E₂,
          ∑ B : Finset (E₁ × E₂),
            (if mkB B₁ B₂ = B then (w₂ * x₁ B₁) * ∏ f : E₁, y₂ (B₂ f) else 0) =
          (w₂ * x₁ B₁) * ∏ f : E₁, y₂ (B₂ f) := fun B₂ => by
        rw [Finset.sum_eq_single (mkB B₁ B₂)]
        · simp
        · intro B _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h2, ← Finset.mul_sum, ← Fintype.prod_sum, hy₂_sum, Finset.prod_const_one, mul_one]
    simp_rw [h1, ← Finset.mul_sum]; ring
  have hne_s : {w : ℝ | ∃ x' : Finset (E₁ × E₂) → ℝ,
      (P₁.fullSubst P₂).IsPacking (fun _ => 1) x' ∧ w = ∑ B, x' B}.Nonempty :=
    ⟨w₁ * w₂, x, hx_pack, hx_sum.symm⟩
  apply le_antisymm
  · apply csSup_le hne_s
    rintro w ⟨x', hx', rfl⟩
    exact hweak x' hx'
  · exact le_csSup ⟨w₁ * w₂, by rintro w ⟨x', hx', rfl⟩; exact hweak x' hx'⟩ ⟨x, hx_pack, hx_sum.symm⟩

/-- `1`-sum of port clutter `P₁` with an auxiliary ground set `E₂` (whose elements appear in no
recovery or blocker of the port). -/
def PortClutter.oneSum {E₁ E₂ : Type*} [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    (P₁ : PortClutter E₁) : PortClutter (E₁ ⊕ E₂) where
  isRec S := ∃ S₁ : Finset E₁, P₁.isRec S₁ ∧ S = S₁.map ⟨Sum.inl, Sum.inl_injective⟩
  isBlk B := ∃ B₁ : Finset E₁, P₁.isBlk B₁ ∧ B = B₁.map ⟨Sum.inl, Sum.inl_injective⟩
  hit := by
    rintro S B ⟨S₁, hS₁, rfl⟩ ⟨B₁, hB₁, rfl⟩
    obtain ⟨f, hf⟩ := P₁.hit S₁ B₁ hS₁ hB₁
    rw [Finset.mem_inter] at hf
    exact ⟨Sum.inl f, Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨f, hf.1, rfl⟩,
      Finset.mem_map.mpr ⟨f, hf.2, rfl⟩⟩⟩

/-- **Proposition 2, Part 2a (`1`-sum preserves idealness):**
If `P₁` is ideal and has at least one recovery, then `P₁.oneSum` is ideal. -/
theorem ideal_closure_one_sum {E₁ E₂ : Type*} [Fintype E₁] [DecidableEq E₁]
    [Fintype E₂] [DecidableEq E₂] (P₁ : PortClutter E₁)
    (hrec : ∃ S₁, P₁.isRec S₁) (hI₁ : P₁.IsIdeal) :
    (P₁.oneSum (E₂ := E₂)).IsIdeal := by
  intro c hc
  let c₁ : E₁ → ℝ := fun f => c (Sum.inl f)
  have hc₁ : ∀ f, 0 ≤ c₁ f := fun f => hc (Sum.inl f)
  let emb : E₁ ↪ E₁ ⊕ E₂ := ⟨Sum.inl, Sum.inl_injective⟩
  have hmin_eq : (P₁.oneSum (E₂ := E₂)).minCost c = P₁.minCost c₁ := by
    unfold PortClutter.minCost
    congr 1; ext cost
    constructor
    · rintro ⟨S, ⟨S₁, hS₁, rfl⟩, rfl⟩
      exact ⟨S₁, hS₁, by rw [Finset.sum_map]; rfl⟩
    · rintro ⟨S₁, hS₁, rfl⟩
      exact ⟨S₁.map emb, ⟨S₁, hS₁, rfl⟩, by rw [Finset.sum_map]; rfl⟩
  have hw_eq : (P₁.oneSum (E₂ := E₂)).wStar c = P₁.wStar c₁ := by
    unfold PortClutter.wStar
    congr 1; ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      let x₁ : Finset E₁ → ℝ := fun B₁ => x (B₁.map emb)
      refine ⟨x₁, ⟨fun B₁ => hx.1 _, fun B₁ hpos => ?_, fun f => ?_⟩, ?_⟩
      · obtain ⟨B₁', hB₁', heq⟩ := hx.2.1 (B₁.map emb) hpos
        rwa [Finset.map_injective emb heq]
      · have hle : ∑ B₁ ∈ Finset.univ.filter (fun B₁ => f ∈ B₁), x₁ B₁ ≤
            ∑ B ∈ Finset.univ.filter (fun B : Finset (E₁ ⊕ E₂) => Sum.inl f ∈ B), x B := by
          have hmap_sum : ∑ B₁ ∈ Finset.univ.filter (fun B₁ => f ∈ B₁), x₁ B₁ =
              ∑ B ∈ (Finset.univ.filter (fun B₁ => f ∈ B₁)).map ⟨Finset.map emb, Finset.map_injective emb⟩, x B :=
            (Finset.sum_map _ ⟨Finset.map emb, Finset.map_injective emb⟩ x).symm
          rw [hmap_sum]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun B _ _ => hx.1 B)
          intro B hB
          rcases Finset.mem_map.mp hB with ⟨B₁, hB₁, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Finset.mem_map.mpr ⟨f, (Finset.mem_filter.mp hB₁).2, rfl⟩⟩
        exact le_trans hle (hx.2.2 (Sum.inl f))
      · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun B : Finset (E₁ ⊕ E₂) => ∃ B₁ : Finset E₁, B = B₁.map emb)]
        have h0 : ∑ B ∈ Finset.univ.filter (fun B : Finset (E₁ ⊕ E₂) => ¬ ∃ B₁ : Finset E₁, B = B₁.map emb), x B = 0 :=
          Finset.sum_eq_zero fun B hB => by
            by_contra hne
            have hpos : 0 < x B := lt_of_le_of_ne (hx.1 B) (Ne.symm hne)
            obtain ⟨B₁, _, heq⟩ := hx.2.1 B hpos
            exact (Finset.mem_filter.mp hB).2 ⟨B₁, heq⟩
        rw [h0, add_zero]
        symm
        refine Finset.sum_bij (fun B₁ _ => B₁.map emb) ?_ ?_ ?_ ?_
        · intro B₁ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨B₁, rfl⟩⟩
        · intro _ _ _ _ h; exact Finset.map_injective emb h
        · intro B hB; rcases (Finset.mem_filter.mp hB).2 with ⟨B₁, rfl⟩; exact ⟨B₁, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
    · rintro ⟨x₁, hx₁, rfl⟩
      let x : Finset (E₁ ⊕ E₂) → ℝ := fun B =>
        if h : ∃ B₁ : Finset E₁, B = B₁.map emb then x₁ h.choose else 0
      refine ⟨x, ⟨fun B => by dsimp [x]; split_ifs <;> [exact hx₁.1 _; exact le_rfl],
        fun B hpos => ?_, fun j => ?_⟩, ?_⟩
      · dsimp [x] at hpos
        split_ifs at hpos with h
        · exact ⟨h.choose, hx₁.2.1 _ hpos, h.choose_spec⟩
        · linarith
      · cases j with
        | inl f =>
          have hsum_eq : ∑ B ∈ Finset.univ.filter (fun B : Finset (E₁ ⊕ E₂) => Sum.inl f ∈ B), x B =
              ∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f ∈ B₁), x₁ B₁ := by
            rw [← Finset.sum_filter_add_sum_filter_not _ (fun B : Finset (E₁ ⊕ E₂) => ∃ B₁ : Finset E₁, B = B₁.map emb)]
            have h0 : ∑ B ∈ (Finset.univ.filter (fun B : Finset (E₁ ⊕ E₂) => Sum.inl f ∈ B)).filter
                (fun B => ¬ ∃ B₁ : Finset E₁, B = B₁.map emb), x B = 0 :=
              Finset.sum_eq_zero fun B hB => by simp [x, (Finset.mem_filter.mp hB).2]
            rw [h0, add_zero]
            symm
            refine Finset.sum_bij (fun B₁ _ => B₁.map emb) ?_ ?_ ?_ ?_
            · intro B₁ hB₁
              exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Finset.mem_map.mpr ⟨f, (Finset.mem_filter.mp hB₁).2, rfl⟩⟩, ⟨B₁, rfl⟩⟩
            · intro _ _ _ _ h; exact Finset.map_injective emb h
            · intro B hB
              rcases (Finset.mem_filter.mp hB).2 with ⟨B₁, rfl⟩
              have hf : f ∈ B₁ := by
                rcases Finset.mem_map.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hB).1).2 with ⟨a, ha, heq⟩
                exact Sum.inl.inj heq ▸ ha
              exact ⟨B₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, rfl⟩
            · intro B₁ _
              have hex : ∃ B₁' : Finset E₁, B₁.map emb = B₁'.map emb := ⟨B₁, rfl⟩
              simp only [x, dif_pos hex]
              congr 1; exact Finset.map_injective emb hex.choose_spec
          rw [hsum_eq]; exact hx₁.2.2 f
        | inr j₂ =>
          have h0 : ∑ B ∈ Finset.univ.filter (fun B : Finset (E₁ ⊕ E₂) => Sum.inr j₂ ∈ B), x B = 0 :=
            Finset.sum_eq_zero fun B hB => by
              have hnot : ¬ ∃ B₁ : Finset E₁, B = B₁.map emb := by
                rintro ⟨B₁, rfl⟩
                rcases Finset.mem_map.mp (Finset.mem_filter.mp hB).2 with ⟨_, _, h⟩
                exact Sum.inl_ne_inr h
              simp [x, hnot]
          rw [h0]; exact hc (Sum.inr j₂)
      · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun B : Finset (E₁ ⊕ E₂) => ∃ B₁ : Finset E₁, B = B₁.map emb)]
        have h0 : ∑ B ∈ Finset.univ.filter (fun B : Finset (E₁ ⊕ E₂) => ¬ ∃ B₁ : Finset E₁, B = B₁.map emb), x B = 0 :=
          Finset.sum_eq_zero fun B hB => by simp [x, (Finset.mem_filter.mp hB).2]
        rw [h0, add_zero]
        refine Finset.sum_bij (fun B₁ _ => B₁.map emb) ?_ ?_ ?_ ?_
        · intro B₁ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨B₁, rfl⟩⟩
        · intro _ _ _ _ h; exact Finset.map_injective emb h
        · intro B hB; rcases (Finset.mem_filter.mp hB).2 with ⟨B₁, rfl⟩; exact ⟨B₁, Finset.mem_univ _, rfl⟩
        · intro B₁ _
          have hex : ∃ B₁' : Finset E₁, B₁.map emb = B₁'.map emb := ⟨B₁, rfl⟩
          simp only [x, dif_pos hex]
          congr 1; exact Finset.map_injective emb hex.choose_spec
  rw [hw_eq, hmin_eq, hI₁ c₁ hc₁]

/-- Single-element `2`-sum (clutter substitution) of `P₂` into element `f₀ ∈ E₁` of `P₁`:
ground set is `{f : E₁ // f ≠ f₀} ⊕ E₂`. -/
def PortClutter.twoSum {E₁ E₂ : Type*} [Fintype E₁] [DecidableEq E₁] [Fintype E₂] [DecidableEq E₂]
    (P₁ : PortClutter E₁) (f₀ : E₁) (P₂ : PortClutter E₂) :
    PortClutter ({f : E₁ // f ≠ f₀} ⊕ E₂) where
  isRec S :=
    (∃ (S₁ : Finset E₁), P₁.isRec S₁ ∧ ∃ (hf : f₀ ∉ S₁),
      S = S₁.attach.image (fun a => Sum.inl ⟨a.1, fun h => by subst h; exact hf a.2⟩)) ∨
    (∃ (S₁ : Finset E₁) (S₂ : Finset E₂), P₁.isRec S₁ ∧ f₀ ∈ S₁ ∧ P₂.isRec S₂ ∧
      S = (S₁.erase f₀).attach.image (fun a => Sum.inl ⟨a.1, (Finset.mem_erase.mp a.2).1⟩) ∪
          S₂.image Sum.inr)
  isBlk B :=
    (∃ (B₁ : Finset E₁), P₁.isBlk B₁ ∧ ∃ (hf : f₀ ∉ B₁),
      B = B₁.attach.image (fun a => Sum.inl ⟨a.1, fun h => by subst h; exact hf a.2⟩)) ∨
    (∃ (B₁ : Finset E₁) (B₂ : Finset E₂), P₁.isBlk B₁ ∧ f₀ ∈ B₁ ∧ P₂.isBlk B₂ ∧
      B = (B₁.erase f₀).attach.image (fun a => Sum.inl ⟨a.1, (Finset.mem_erase.mp a.2).1⟩) ∪
          B₂.image Sum.inr)
  hit := by
    rintro S B (⟨S₁, hS₁, hfS, hS⟩ | ⟨S₁, S₂, hS₁, hfS, hS₂, hS⟩)
              (⟨B₁, hB₁, hfB, hB⟩ | ⟨B₁, B₂, hB₁, hfB, hB₂, hB⟩)
    · rw [hS, hB]
      obtain ⟨f, hf⟩ := P₁.hit S₁ B₁ hS₁ hB₁
      rw [Finset.mem_inter] at hf
      have hne : f ≠ f₀ := fun h => hfS (h ▸ hf.1)
      refine ⟨Sum.inl ⟨f, hne⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_image.mpr ⟨⟨f, hf.1⟩, Finset.mem_attach _ _, rfl⟩
      · exact Finset.mem_image.mpr ⟨⟨f, hf.2⟩, Finset.mem_attach _ _, rfl⟩
    · rw [hS, hB]
      obtain ⟨f, hf⟩ := P₁.hit S₁ B₁ hS₁ hB₁
      rw [Finset.mem_inter] at hf
      have hne : f ≠ f₀ := fun h => hfS (h ▸ hf.1)
      refine ⟨Sum.inl ⟨f, hne⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_image.mpr ⟨⟨f, hf.1⟩, Finset.mem_attach _ _, rfl⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨f, Finset.mem_erase.mpr ⟨hne, hf.2⟩⟩,
          Finset.mem_attach _ _, rfl⟩)
    · rw [hS, hB]
      obtain ⟨f, hf⟩ := P₁.hit S₁ B₁ hS₁ hB₁
      rw [Finset.mem_inter] at hf
      have hne : f ≠ f₀ := fun h => hfB (h ▸ hf.2)
      refine ⟨Sum.inl ⟨f, hne⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨f, Finset.mem_erase.mpr ⟨hne, hf.1⟩⟩,
          Finset.mem_attach _ _, rfl⟩)
      · exact Finset.mem_image.mpr ⟨⟨f, hf.2⟩, Finset.mem_attach _ _, rfl⟩
    · rw [hS, hB]
      obtain ⟨f, hf⟩ := P₁.hit S₁ B₁ hS₁ hB₁
      rw [Finset.mem_inter] at hf
      by_cases hne : f = f₀
      · obtain ⟨j, hj⟩ := P₂.hit S₂ B₂ hS₂ hB₂
        rw [Finset.mem_inter] at hj
        exact ⟨Sum.inr j, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj.1, rfl⟩),
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj.2, rfl⟩)⟩⟩
      · refine ⟨Sum.inl ⟨f, hne⟩, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨f, Finset.mem_erase.mpr ⟨hne, hf.1⟩⟩,
            Finset.mem_attach _ _, rfl⟩)
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨f, Finset.mem_erase.mpr ⟨hne, hf.2⟩⟩,
            Finset.mem_attach _ _, rfl⟩)

/-- Weak duality for abstract `PortClutter`: every packing weight is `≤` every recovery cost. -/
lemma PortClutter.packing_le_recovery {E : Type*} [Fintype E] [DecidableEq E]
    (P : PortClutter E) {c : E → ℝ} (hc : ∀ j, 0 ≤ c j)
    {x : Finset E → ℝ} (hx : P.IsPacking c x) {S : Finset E} (hS : P.isRec S) :
    ∑ B, x B ≤ ∑ j ∈ S, c j := by
  calc ∑ B, x B
      ≤ ∑ B, x B * ((S ∩ B).card : ℝ) :=
          Finset.sum_le_sum fun B _ => by
            rcases eq_or_lt_of_le (hx.1 B) with h0 | hpos
            · rw [← h0, zero_mul]
            · have hcard : (1 : ℝ) ≤ ((S ∩ B).card : ℝ) := by
                exact_mod_cast (Finset.card_pos.mpr (P.hit S B hS (hx.2.1 B hpos)))
              nlinarith
    _ = ∑ j ∈ S, ∑ B ∈ Finset.univ.filter (fun B : Finset E => j ∈ B), x B := by
          have h1 : ∀ B : Finset E, x B * ((S ∩ B).card : ℝ) = ∑ j ∈ S, if j ∈ B then x B else 0 := by
            intro B
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, Finset.filter_mem_eq_inter]
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ j ∈ S, c j := Finset.sum_le_sum fun j _ => hx.2.2 j

/-- **Proposition 2, Part 2b (`2`-sum / clutter substitution preserves idealness):**
If `P₁` and `P₂` are ideal (and have at least one recovery each), then `P₁.twoSum f₀ P₂` is ideal. -/
theorem ideal_closure_two_sum {E₁ E₂ : Type*} [Fintype E₁] [DecidableEq E₁]
    [Fintype E₂] [DecidableEq E₂] (P₁ : PortClutter E₁) (f₀ : E₁) (P₂ : PortClutter E₂)
    (hrec₁ : ∃ S₁, P₁.isRec S₁) (hrec₂ : ∃ S₂, P₂.isRec S₂)
    (hI₁ : P₁.IsIdeal) (hI₂ : P₂.IsIdeal) :
    (P₁.twoSum f₀ P₂).IsIdeal := by
  intro c hc
  set P := P₁.twoSum f₀ P₂
  let c₂ : E₂ → ℝ := fun j => c (Sum.inr j)
  have hc₂ : ∀ j, 0 ≤ c₂ j := fun j => hc (Sum.inr j)
  have hw₂_eq : P₂.wStar c₂ = P₂.minCost c₂ := hI₂ c₂ hc₂
  have hmin₂_nn : 0 ≤ P₂.minCost c₂ :=
    Real.sInf_nonneg fun _ ⟨S₂, _, h⟩ => h ▸ Finset.sum_nonneg fun j _ => hc₂ j
  let c₁ : E₁ → ℝ := fun f => if h : f = f₀ then P₂.minCost c₂ else c (Sum.inl ⟨f, h⟩)
  have hc₁ : ∀ f, 0 ≤ c₁ f := fun f => by dsimp [c₁]; split_ifs <;> [exact hmin₂_nn; exact hc _]
  have hw₁_eq : P₁.wStar c₁ = P₁.minCost c₁ := hI₁ c₁ hc₁
  -- Step 1: P.minCost c = P₁.minCost c₁
  have hrec_P : ∃ S, P.isRec S := by
    obtain ⟨S₁, hS₁⟩ := hrec₁
    obtain ⟨S₂, hS₂⟩ := hrec₂
    by_cases hf : f₀ ∈ S₁
    · exact ⟨(S₁.erase f₀).attach.image (fun a => Sum.inl ⟨a.1, (Finset.mem_erase.mp a.2).1⟩) ∪
        S₂.image Sum.inr, Or.inr ⟨S₁, S₂, hS₁, hf, hS₂, rfl⟩⟩
    · exact ⟨S₁.attach.image (fun a => Sum.inl ⟨a.1, fun h => by subst h; exact hf a.2⟩),
        Or.inl ⟨S₁, hS₁, hf, rfl⟩⟩
  -- Since E₂ is finite, P₂.minCost c₂ is attained by some S₂*
  have hS₂_att : ∃ S₂ : Finset E₂, P₂.isRec S₂ ∧ ∑ j ∈ S₂, c₂ j = P₂.minCost c₂ := by
    let F := Finset.univ.filter (fun S₂ : Finset E₂ => P₂.isRec S₂)
    have hFne : F.Nonempty := by obtain ⟨S₂, hS₂⟩ := hrec₂; exact ⟨S₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS₂⟩⟩
    obtain ⟨S₂, hS₂F, hmin⟩ := Finset.exists_min_image F (fun S₂ => ∑ j ∈ S₂, c₂ j) hFne
    have hS₂ : P₂.isRec S₂ := (Finset.mem_filter.mp hS₂F).2
    refine ⟨S₂, hS₂, le_antisymm ?_ (csInf_le ⟨0, fun _ ⟨_, _, h⟩ => h ▸ Finset.sum_nonneg fun _ _ => hc₂ _⟩ ⟨S₂, hS₂, rfl⟩)⟩
    refine le_csInf ⟨∑ j ∈ S₂, c₂ j, S₂, hS₂, rfl⟩ ?_
    rintro _ ⟨S₂', hS₂', rfl⟩
    exact hmin S₂' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS₂'⟩)
  obtain ⟨S₂opt, hS₂opt, hS₂opt_cost⟩ := hS₂_att
  have hmin_eq : P.minCost c = P₁.minCost c₁ := by
    apply le_antisymm
    · refine le_csInf (by obtain ⟨S₁, hS₁⟩ := hrec₁; exact ⟨∑ f ∈ S₁, c₁ f, S₁, hS₁, rfl⟩) ?_
      rintro _ ⟨S₁, hS₁, rfl⟩
      by_cases hf : f₀ ∈ S₁
      · let S : Finset ({f : E₁ // f ≠ f₀} ⊕ E₂) :=
            (S₁.erase f₀).attach.image (fun a => Sum.inl ⟨a.1, (Finset.mem_erase.mp a.2).1⟩) ∪
            S₂opt.image Sum.inr
        have hS : P.isRec S := Or.inr ⟨S₁, S₂opt, hS₁, hf, hS₂opt, rfl⟩
        have hcost : ∑ j ∈ S, c j = ∑ f ∈ S₁, c₁ f := by
          dsimp only [S]
          have hdisj : Disjoint
              ((S₁.erase f₀).attach.image (fun a => (Sum.inl ⟨a.1, (Finset.mem_erase.mp a.2).1⟩ : {f : E₁ // f ≠ f₀} ⊕ E₂)))
              (S₂opt.image Sum.inr) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
            exact Sum.inr_ne_inl h
          rw [Finset.sum_union hdisj,
              Finset.sum_image (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj (Sum.inl.inj h))),
              Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)]
          rw [← Finset.add_sum_erase S₁ c₁ hf]
          have h1 : c₁ f₀ = ∑ j ∈ S₂opt, c (Sum.inr j) := by simp [c₁, ← hS₂opt_cost, c₂]
          have h2 : ∑ x ∈ (S₁.erase f₀).attach, c (Sum.inl ⟨x.1, (Finset.mem_erase.mp x.2).1⟩) =
              ∑ f ∈ S₁.erase f₀, c₁ f := by
            rw [← Finset.sum_attach (S₁.erase f₀) c₁]
            refine Finset.sum_congr rfl fun x _ => ?_
            simp [c₁, (Finset.mem_erase.mp x.2).1]
          rw [h1, h2, add_comm]
        rw [← hcost]
        exact csInf_le ⟨0, fun _ ⟨_, _, h⟩ => h ▸ Finset.sum_nonneg fun _ _ => hc _⟩ ⟨S, hS, rfl⟩
      · let S : Finset ({f : E₁ // f ≠ f₀} ⊕ E₂) :=
            S₁.attach.image (fun a => Sum.inl ⟨a.1, fun h => by subst h; exact hf a.2⟩)
        have hS : P.isRec S := Or.inl ⟨S₁, hS₁, hf, rfl⟩
        have hcost : ∑ j ∈ S, c j = ∑ f ∈ S₁, c₁ f := by
          dsimp only [S]
          rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj (Sum.inl.inj h))),
              ← Finset.sum_attach S₁ c₁]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hne : x.1 ≠ f₀ := fun h => hf (h ▸ x.2)
          simp [c₁, hne]
        rw [← hcost]
        exact csInf_le ⟨0, fun _ ⟨_, _, h⟩ => h ▸ Finset.sum_nonneg fun _ _ => hc _⟩ ⟨S, hS, rfl⟩
    · refine le_csInf (by obtain ⟨S, hS⟩ := hrec_P; exact ⟨∑ j ∈ S, c j, S, hS, rfl⟩) ?_
      rintro _ ⟨S, hS, rfl⟩
      rcases hS with ⟨S₁, hS₁, hf, hS⟩ | ⟨S₁, S₂, hS₁, hf, hS₂, hS⟩
      · rw [hS]
        have hcost : ∑ j ∈ S₁.attach.image (fun a => Sum.inl ⟨a.1, fun h => by subst h; exact hf a.2⟩), c j =
            ∑ f ∈ S₁, c₁ f := by
          rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj (Sum.inl.inj h))),
              ← Finset.sum_attach S₁ c₁]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hne : x.1 ≠ f₀ := fun h => hf (h ▸ x.2)
          simp [c₁, hne]
        rw [hcost]
        exact csInf_le ⟨0, fun _ ⟨_, _, h⟩ => h ▸ Finset.sum_nonneg fun _ _ => hc₁ _⟩ ⟨S₁, hS₁, rfl⟩
      · rw [hS]
        have hdisj : Disjoint ((S₁.erase f₀).attach.image (fun a => (Sum.inl ⟨a.1, (Finset.mem_erase.mp a.2).1⟩ : {f : E₁ // f ≠ f₀} ⊕ E₂)))
            (S₂.image Sum.inr) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
          exact Sum.inr_ne_inl h
        have hcost : ∑ f ∈ S₁, c₁ f ≤
            ∑ j ∈ (S₁.erase f₀).attach.image (fun a => (Sum.inl ⟨a.1, (Finset.mem_erase.mp a.2).1⟩ : {f : E₁ // f ≠ f₀} ⊕ E₂)) ∪ S₂.image Sum.inr, c j := by
          rw [Finset.sum_union hdisj,
              Finset.sum_image (fun _ _ _ _ h => Subtype.ext (Subtype.mk.inj (Sum.inl.inj h))),
              Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h),
              ← Finset.add_sum_erase S₁ c₁ hf]
          have h1 : c₁ f₀ ≤ ∑ j ∈ S₂, c (Sum.inr j) := by
            simp only [c₁, ↓reduceDIte]
            exact csInf_le ⟨0, fun _ ⟨_, _, h⟩ => h ▸ Finset.sum_nonneg fun _ _ => hc₂ _⟩ ⟨S₂, hS₂, rfl⟩
          have h2 : ∑ x ∈ (S₁.erase f₀).attach, c (Sum.inl ⟨x.1, (Finset.mem_erase.mp x.2).1⟩) =
              ∑ f ∈ S₁.erase f₀, c₁ f := by
            rw [← Finset.sum_attach (S₁.erase f₀) c₁]
            refine Finset.sum_congr rfl fun x _ => ?_
            simp [c₁, (Finset.mem_erase.mp x.2).1]
          linarith
        exact le_trans (csInf_le ⟨0, fun _ ⟨_, _, h⟩ => h ▸ Finset.sum_nonneg fun _ _ => hc₁ _⟩ ⟨S₁, hS₁, rfl⟩) hcost
  -- Step 2: Weak duality P.wStar c ≤ P.minCost c
  have hbdd_P : BddAbove {w : ℝ | ∃ x, P.IsPacking c x ∧ w = ∑ B, x B} := by
    obtain ⟨S, hS⟩ := hrec_P
    exact ⟨∑ j ∈ S, c j, by rintro _ ⟨x, hx, rfl⟩; exact P.packing_le_recovery hc hx hS⟩
  have hne_P : {w : ℝ | ∃ x, P.IsPacking c x ∧ w = ∑ B, x B}.Nonempty :=
    ⟨0, fun _ => 0, ⟨fun _ => le_rfl, fun _ h => absurd h (lt_irrefl _), fun j => by simp [hc j]⟩, by simp⟩
  apply le_antisymm
  · refine csSup_le hne_P ?_
    rintro _ ⟨x, hx, rfl⟩
    refine le_csInf (by obtain ⟨S, hS⟩ := hrec_P; exact ⟨∑ j ∈ S, c j, S, hS, rfl⟩) ?_
    rintro _ ⟨S, hS, rfl⟩
    exact P.packing_le_recovery hc hx hS
  -- Step 3: Primal lifting P₁.wStar c₁ ≤ P.wStar c (using ε-optimal packings)
  rw [hmin_eq, ← hw₁_eq]
  have hne_P₁ : {w : ℝ | ∃ x₁, P₁.IsPacking c₁ x₁ ∧ w = ∑ B₁, x₁ B₁}.Nonempty :=
    ⟨0, fun _ => 0, ⟨fun _ => le_rfl, fun _ h => absurd h (lt_irrefl _), fun f => by simp [hc₁ f]⟩, by simp⟩
  refine csSup_le hne_P₁ ?_
  rintro _ ⟨x₁, hx₁, rfl⟩
  -- Helper to lift a blocker B₁ (with f₀ ∉ B₁) or (B₁, B₂) (with f₀ ∈ B₁) into E = {f // f ≠ f₀} ⊕ E₂
  let liftNo (B₁ : Finset E₁) : Finset ({f : E₁ // f ≠ f₀} ⊕ E₂) :=
    (B₁.erase f₀).attach.image (fun a => Sum.inl ⟨a.1, (Finset.mem_erase.mp a.2).1⟩)
  let liftYes (B₁ : Finset E₁) (B₂ : Finset E₂) : Finset ({f : E₁ // f ≠ f₀} ⊕ E₂) :=
    liftNo B₁ ∪ B₂.image Sum.inr
  -- Case split on whether c₁ f₀ = P₂.minCost c₂ is 0 or > 0
  rcases eq_or_lt_of_le hmin₂_nn with hzero | hpos₂
  · -- When c₁ f₀ = 0, every B₁ containing f₀ has x₁ B₁ = 0
    have hx₁_zero : ∀ B₁ : Finset E₁, f₀ ∈ B₁ → x₁ B₁ = 0 := by
      intro B₁ hf
      have hle := hx₁.2.2 f₀
      have hc10 : c₁ f₀ = 0 := by simp [c₁, ← hzero]
      rw [hc10] at hle
      have hterm : x₁ B₁ ≤ ∑ B' ∈ Finset.univ.filter (fun B' : Finset E₁ => f₀ ∈ B'), x₁ B' :=
        Finset.single_le_sum (fun B' _ => hx₁.1 B') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
      linarith [hx₁.1 B₁]
    let x : Finset ({f : E₁ // f ≠ f₀} ⊕ E₂) → ℝ := fun B =>
      ∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f₀ ∉ B₁ ∧ liftNo B₁ = B), x₁ B₁
    have hx_pack : P.IsPacking c x := by
      refine ⟨fun B => Finset.sum_nonneg fun _ _ => hx₁.1 _, fun B hB => ?_, fun j => ?_⟩
      · obtain ⟨B₁, hB₁F, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero hB.ne'
        have ⟨hf, heq⟩ := (Finset.mem_filter.mp hB₁F).2
        have hpos' : 0 < x₁ B₁ := lt_of_le_of_ne (hx₁.1 B₁) (Ne.symm hpos)
        refine Or.inl ⟨B₁, hx₁.2.1 B₁ hpos', hf, ?_⟩
        rw [← heq]; ext a; simp [liftNo, Finset.erase_eq_of_notMem hf]
      · cases j with
        | inl f =>
          have hsum_eq : ∑ B ∈ Finset.univ.filter (fun B => Sum.inl f ∈ B), x B =
              ∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f₀ ∉ B₁ ∧ f.1 ∈ B₁), x₁ B₁ := by
            dsimp [x]
            simp_rw [Finset.sum_filter]
            have hpush : ∑ B : Finset ({f : E₁ // f ≠ f₀} ⊕ E₂),
                (if Sum.inl f ∈ B then ∑ B₁ : Finset E₁, if f₀ ∉ B₁ ∧ liftNo B₁ = B then x₁ B₁ else 0 else 0) =
                ∑ B : Finset ({f : E₁ // f ≠ f₀} ⊕ E₂), ∑ B₁ : Finset E₁,
                  if Sum.inl f ∈ B then (if f₀ ∉ B₁ ∧ liftNo B₁ = B then x₁ B₁ else 0) else 0 :=
              Finset.sum_congr rfl fun B _ => by by_cases h : Sum.inl f ∈ B <;> simp [h]
            rw [hpush, Finset.sum_comm]
            refine Finset.sum_congr rfl fun B₁ _ => ?_
            rw [Finset.sum_eq_single (liftNo B₁)]
            · have hmem : Sum.inl f ∈ liftNo B₁ ↔ f.1 ∈ B₁ := by
                constructor
                · intro h; rcases Finset.mem_image.mp h with ⟨⟨a, ha⟩, _, heq⟩
                  exact (Subtype.mk.inj (Sum.inl.inj heq)) ▸ (Finset.mem_erase.mp ha).2
                · intro hf1
                  exact Finset.mem_image.mpr ⟨⟨f.1, Finset.mem_erase.mpr ⟨f.2, hf1⟩⟩, Finset.mem_attach _ _, rfl⟩
              by_cases hf0 : f₀ ∉ B₁ <;> by_cases hf1 : f.1 ∈ B₁ <;> simp [hmem, hf0, hf1]
            · intro B _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hsum_eq]
          have hsub : ∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f₀ ∉ B₁ ∧ f.1 ∈ B₁), x₁ B₁ ≤
              ∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f.1 ∈ B₁), x₁ B₁ :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun B₁ h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2.2⟩)
              (fun B₁ _ _ => hx₁.1 B₁)
          have hcf : c₁ f.1 = c (Sum.inl f) := by simp [c₁, f.2]
          exact le_trans hsub (hcf ▸ hx₁.2.2 f.1)
        | inr j₂ =>
          have h0 : ∑ B ∈ Finset.univ.filter (fun B => Sum.inr j₂ ∈ B), x B = 0 :=
            Finset.sum_eq_zero fun B hB => Finset.sum_eq_zero fun B₁ hB₁ => by
              exfalso
              have hmem := (Finset.mem_filter.mp hB).2
              rw [← (Finset.mem_filter.mp hB₁).2.2] at hmem
              rcases Finset.mem_image.mp hmem with ⟨_, _, h⟩
              exact Sum.inl_ne_inr h
          rw [h0]; exact hc (Sum.inr j₂)
    have hx_sum : ∑ B, x B = ∑ B₁, x₁ B₁ := by
      dsimp [x]
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      have h1 : ∀ B₁ : Finset E₁,
          (∑ B : Finset ({f : E₁ // f ≠ f₀} ⊕ E₂), if f₀ ∉ B₁ ∧ liftNo B₁ = B then x₁ B₁ else 0) =
          if f₀ ∉ B₁ then x₁ B₁ else 0 := fun B₁ => by
        rw [Finset.sum_eq_single (liftNo B₁)]
        · by_cases hf : f₀ ∉ B₁ <;> simp [hf]
        · intro B _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1]
      refine Finset.sum_congr rfl fun B₁ _ => ?_
      by_cases hf : f₀ ∈ B₁
      · simp [hf, hx₁_zero B₁ hf]
      · simp [hf]
    rw [← hx_sum]
    exact le_csSup hbdd_P ⟨x, hx_pack, rfl⟩
  · -- When c₁ f₀ = P₂.minCost c₂ = P₂.wStar c₂ > 0:
    -- For any packing x₂ of P₂ with total weight w₂ = ∑ x₂, lifting gives a packing of P
    -- of weight ≥ (w₂ / c₁ f₀) * (∑ x₁). Taking sup over x₂ gives ∑ x₁ ≤ P.wStar c.
    have hlift : ∀ x₂ : Finset E₂ → ℝ, P₂.IsPacking c₂ x₂ →
        ((∑ B₂, x₂ B₂) / P₂.minCost c₂) * (∑ B₁, x₁ B₁) ≤ P.wStar c := by
      intro x₂ hx₂
      set w₂ := ∑ B₂, x₂ B₂
      have hw₂_le : w₂ ≤ P₂.minCost c₂ := by
        rw [← hS₂opt_cost]; exact P₂.packing_le_recovery hc₂ hx₂ hS₂opt
      let x : Finset ({f : E₁ // f ≠ f₀} ⊕ E₂) → ℝ := fun B =>
        (∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f₀ ∉ B₁ ∧ liftNo B₁ = B), x₁ B₁) +
        (∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f₀ ∈ B₁),
          ∑ B₂ ∈ Finset.univ.filter (fun B₂ : Finset E₂ => liftYes B₁ B₂ = B),
            x₁ B₁ * (x₂ B₂ / P₂.minCost c₂))
      have hx_pack : P.IsPacking c x := by
        refine ⟨fun B => ?_, fun B hB => ?_, fun j => ?_⟩
        · exact add_nonneg (Finset.sum_nonneg fun _ _ => hx₁.1 _)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              mul_nonneg (hx₁.1 _) (div_nonneg (hx₂.1 _) hpos₂.le))
        · dsimp [x] at hB
          have hcases : (0 < ∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f₀ ∉ B₁ ∧ liftNo B₁ = B), x₁ B₁) ∨
              (0 < ∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f₀ ∈ B₁),
                ∑ B₂ ∈ Finset.univ.filter (fun B₂ : Finset E₂ => liftYes B₁ B₂ = B),
                  x₁ B₁ * (x₂ B₂ / P₂.minCost c₂)) := by
            by_contra hnot; push Not at hnot; linarith
          rcases hcases with h1 | h2
          · obtain ⟨B₁, hB₁F, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1.ne'
            have ⟨hf, heq⟩ := (Finset.mem_filter.mp hB₁F).2
            refine Or.inl ⟨B₁, hx₁.2.1 B₁ (lt_of_le_of_ne (hx₁.1 B₁) (Ne.symm hne)), hf, ?_⟩
            rw [← heq]; ext a; simp [liftNo, Finset.erase_eq_of_notMem hf]
          · obtain ⟨B₁, hB₁F, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2.ne'
            obtain ⟨B₂, hB₂F, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
            have hf : f₀ ∈ B₁ := (Finset.mem_filter.mp hB₁F).2
            have heq : liftYes B₁ B₂ = B := (Finset.mem_filter.mp hB₂F).2
            have h1pos : 0 < x₁ B₁ := by
              by_contra hle; have h0 : x₁ B₁ = 0 := le_antisymm (not_lt.mp hle) (hx₁.1 B₁)
              exact hne2 (by simp [h0])
            have h2pos : 0 < x₂ B₂ := by
              by_contra hle; have h0 : x₂ B₂ = 0 := le_antisymm (not_lt.mp hle) (hx₂.1 B₂)
              exact hne2 (by simp [h0])
            exact Or.inr ⟨B₁, B₂, hx₁.2.1 B₁ h1pos, hf, hx₂.2.1 B₂ h2pos, heq.symm⟩
        · cases j with
          | inl f =>
            dsimp [x]
            rw [Finset.sum_add_distrib]
            have hpart1 : ∑ B ∈ Finset.univ.filter (fun B => Sum.inl f ∈ B),
                ∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f₀ ∉ B₁ ∧ liftNo B₁ = B), x₁ B₁ =
                ∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f₀ ∉ B₁ ∧ f.1 ∈ B₁), x₁ B₁ := by
              simp_rw [Finset.sum_filter]
              have hpush : ∑ B : Finset ({f : E₁ // f ≠ f₀} ⊕ E₂),
                  (if Sum.inl f ∈ B then ∑ B₁ : Finset E₁, if f₀ ∉ B₁ ∧ liftNo B₁ = B then x₁ B₁ else 0 else 0) =
                  ∑ B : Finset ({f : E₁ // f ≠ f₀} ⊕ E₂), ∑ B₁ : Finset E₁,
                    if Sum.inl f ∈ B then (if f₀ ∉ B₁ ∧ liftNo B₁ = B then x₁ B₁ else 0) else 0 :=
                Finset.sum_congr rfl fun B _ => by by_cases h : Sum.inl f ∈ B <;> simp [h]
              rw [hpush, Finset.sum_comm]
              refine Finset.sum_congr rfl fun B₁ _ => ?_
              rw [Finset.sum_eq_single (liftNo B₁)]
              · have hmem : Sum.inl f ∈ liftNo B₁ ↔ f.1 ∈ B₁ := by
                  constructor
                  · intro h; rcases Finset.mem_image.mp h with ⟨⟨a, ha⟩, _, heq⟩
                    exact (Subtype.mk.inj (Sum.inl.inj heq)) ▸ (Finset.mem_erase.mp ha).2
                  · intro hf1
                    exact Finset.mem_image.mpr ⟨⟨f.1, Finset.mem_erase.mpr ⟨f.2, hf1⟩⟩, Finset.mem_attach _ _, rfl⟩
                by_cases hf0 : f₀ ∉ B₁ <;> by_cases hf1 : f.1 ∈ B₁ <;> simp [hmem, hf0, hf1]
              · intro B _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            have hpart2 : ∑ B ∈ Finset.univ.filter (fun B => Sum.inl f ∈ B),
                ∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f₀ ∈ B₁),
                  ∑ B₂ ∈ Finset.univ.filter (fun B₂ : Finset E₂ => liftYes B₁ B₂ = B),
                    x₁ B₁ * (x₂ B₂ / P₂.minCost c₂) =
                (w₂ / P₂.minCost c₂) *
                  ∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f₀ ∈ B₁ ∧ f.1 ∈ B₁), x₁ B₁ := by
              simp_rw [Finset.sum_filter]
              have hpush : ∑ B : Finset ({f : E₁ // f ≠ f₀} ⊕ E₂),
                  (if Sum.inl f ∈ B then ∑ B₁ : Finset E₁, if f₀ ∈ B₁ then ∑ B₂ : Finset E₂, if liftYes B₁ B₂ = B then x₁ B₁ * (x₂ B₂ / P₂.minCost c₂) else 0 else 0 else 0) =
                  ∑ B : Finset ({f : E₁ // f ≠ f₀} ⊕ E₂), ∑ B₁ : Finset E₁,
                    if Sum.inl f ∈ B then (if f₀ ∈ B₁ then ∑ B₂ : Finset E₂, if liftYes B₁ B₂ = B then x₁ B₁ * (x₂ B₂ / P₂.minCost c₂) else 0 else 0) else 0 :=
                Finset.sum_congr rfl fun B _ => by by_cases h : Sum.inl f ∈ B <;> simp [h]
              rw [hpush, Finset.sum_comm]
              have hinner : ∀ B₁ : Finset E₁,
                  (∑ B : Finset ({f : E₁ // f ≠ f₀} ⊕ E₂),
                    if Sum.inl f ∈ B then
                      if f₀ ∈ B₁ then ∑ B₂ : Finset E₂, if liftYes B₁ B₂ = B then x₁ B₁ * (x₂ B₂ / P₂.minCost c₂) else 0 else 0
                    else 0) =
                  if f₀ ∈ B₁ ∧ f.1 ∈ B₁ then (w₂ / P₂.minCost c₂) * x₁ B₁ else 0 := by
                intro B₁
                by_cases hf0 : f₀ ∈ B₁
                · simp only [hf0, ite_true, true_and]
                  have hswap : ∑ B : Finset ({f : E₁ // f ≠ f₀} ⊕ E₂),
                      (if Sum.inl f ∈ B then ∑ B₂ : Finset E₂, if liftYes B₁ B₂ = B then x₁ B₁ * (x₂ B₂ / P₂.minCost c₂) else 0 else 0) =
                      ∑ B₂ : Finset E₂, ∑ B : Finset ({f : E₁ // f ≠ f₀} ⊕ E₂),
                        if Sum.inl f ∈ B ∧ liftYes B₁ B₂ = B then x₁ B₁ * (x₂ B₂ / P₂.minCost c₂) else 0 := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun B _ => ?_
                    by_cases h : Sum.inl f ∈ B <;> simp [h]
                  rw [hswap]
                  have hcollapse : ∀ B₂ : Finset E₂,
                      (∑ B : Finset ({f : E₁ // f ≠ f₀} ⊕ E₂),
                        if Sum.inl f ∈ B ∧ liftYes B₁ B₂ = B then x₁ B₁ * (x₂ B₂ / P₂.minCost c₂) else 0) =
                      if f.1 ∈ B₁ then x₁ B₁ * (x₂ B₂ / P₂.minCost c₂) else 0 := fun B₂ => by
                    rw [Finset.sum_eq_single (liftYes B₁ B₂)]
                    · have hmem : Sum.inl f ∈ liftYes B₁ B₂ ↔ f.1 ∈ B₁ := by
                        constructor
                        · intro h
                          rcases Finset.mem_union.mp h with h1 | h2
                          · rcases Finset.mem_image.mp h1 with ⟨⟨a, ha⟩, _, heq⟩
                            exact (Subtype.mk.inj (Sum.inl.inj heq)) ▸ (Finset.mem_erase.mp ha).2
                          · rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
                            exact absurd heq Sum.inr_ne_inl
                        · intro hf1
                          exact Finset.mem_union_left _ (Finset.mem_image.mpr
                            ⟨⟨f.1, Finset.mem_erase.mpr ⟨f.2, hf1⟩⟩, Finset.mem_attach _ _, rfl⟩)
                      simp [hmem]
                    · intro B _ hne; simp [Ne.symm hne]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  simp_rw [hcollapse]
                  by_cases hf1 : f.1 ∈ B₁
                  · simp only [hf1, ite_true, ← Finset.mul_sum, ← Finset.sum_div]; ring
                  · simp [hf1]
                · simp [hf0]
              simp_rw [hinner, Finset.mul_sum]
              refine Finset.sum_congr rfl fun B₁ _ => by split_ifs <;> ring
            rw [hpart1, hpart2]
            have hratio : w₂ / P₂.minCost c₂ ≤ 1 := (div_le_one hpos₂).mpr hw₂_le
            have hle : (∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f₀ ∉ B₁ ∧ f.1 ∈ B₁), x₁ B₁) +
                (w₂ / P₂.minCost c₂) * (∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f₀ ∈ B₁ ∧ f.1 ∈ B₁), x₁ B₁) ≤
                ∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f.1 ∈ B₁), x₁ B₁ := by
              have hsplit : ∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f.1 ∈ B₁), x₁ B₁ =
                  (∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f₀ ∉ B₁ ∧ f.1 ∈ B₁), x₁ B₁) +
                  (∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f₀ ∈ B₁ ∧ f.1 ∈ B₁), x₁ B₁) := by
                rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun B₁ : Finset E₁ => f.1 ∈ B₁))
                    (fun B₁ : Finset E₁ => f₀ ∉ B₁)]
                congr 1 <;> [congr 1; congr 1] <;> ext B₁ <;> simp [and_comm]
              rw [hsplit]
              have hnn : 0 ≤ ∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f₀ ∈ B₁ ∧ f.1 ∈ B₁), x₁ B₁ :=
                Finset.sum_nonneg fun _ _ => hx₁.1 _
              nlinarith
            have hcf : c₁ f.1 = c (Sum.inl f) := by simp [c₁, f.2]
            exact le_trans hle (hcf ▸ hx₁.2.2 f.1)
          | inr j₂ =>
            dsimp [x]
            rw [Finset.sum_add_distrib]
            have hpart1 : ∑ B ∈ Finset.univ.filter (fun B => Sum.inr j₂ ∈ B),
                ∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f₀ ∉ B₁ ∧ liftNo B₁ = B), x₁ B₁ = 0 :=
              Finset.sum_eq_zero fun B hB => Finset.sum_eq_zero fun B₁ hB₁ => by
                exfalso
                have hmem := (Finset.mem_filter.mp hB).2
                rw [← (Finset.mem_filter.mp hB₁).2.2] at hmem
                rcases Finset.mem_image.mp hmem with ⟨_, _, h⟩
                exact Sum.inl_ne_inr h
            rw [hpart1, zero_add]
            have hpart2 : ∑ B ∈ Finset.univ.filter (fun B => Sum.inr j₂ ∈ B),
                ∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f₀ ∈ B₁),
                  ∑ B₂ ∈ Finset.univ.filter (fun B₂ : Finset E₂ => liftYes B₁ B₂ = B),
                    x₁ B₁ * (x₂ B₂ / P₂.minCost c₂) =
                (∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f₀ ∈ B₁), x₁ B₁) *
                  ((∑ B₂ ∈ Finset.univ.filter (fun B₂ : Finset E₂ => j₂ ∈ B₂), x₂ B₂) / P₂.minCost c₂) := by
              simp_rw [Finset.sum_filter]
              have hpush : ∑ B : Finset ({f : E₁ // f ≠ f₀} ⊕ E₂),
                  (if Sum.inr j₂ ∈ B then ∑ B₁ : Finset E₁, if f₀ ∈ B₁ then ∑ B₂ : Finset E₂, if liftYes B₁ B₂ = B then x₁ B₁ * (x₂ B₂ / P₂.minCost c₂) else 0 else 0 else 0) =
                  ∑ B : Finset ({f : E₁ // f ≠ f₀} ⊕ E₂), ∑ B₁ : Finset E₁,
                    if Sum.inr j₂ ∈ B then (if f₀ ∈ B₁ then ∑ B₂ : Finset E₂, if liftYes B₁ B₂ = B then x₁ B₁ * (x₂ B₂ / P₂.minCost c₂) else 0 else 0) else 0 :=
                Finset.sum_congr rfl fun B _ => by by_cases h : Sum.inr j₂ ∈ B <;> simp [h]
              rw [hpush, Finset.sum_comm]
              have hinner : ∀ B₁ : Finset E₁,
                  (∑ B : Finset ({f : E₁ // f ≠ f₀} ⊕ E₂),
                    if Sum.inr j₂ ∈ B then
                      if f₀ ∈ B₁ then ∑ B₂ : Finset E₂, if liftYes B₁ B₂ = B then x₁ B₁ * (x₂ B₂ / P₂.minCost c₂) else 0 else 0
                    else 0) =
                  if f₀ ∈ B₁ then x₁ B₁ * ((∑ B₂ : Finset E₂, if j₂ ∈ B₂ then x₂ B₂ else 0) / P₂.minCost c₂) else 0 := by
                intro B₁
                by_cases hf0 : f₀ ∈ B₁
                · simp only [hf0, ite_true]
                  have hswap : ∑ B : Finset ({f : E₁ // f ≠ f₀} ⊕ E₂),
                      (if Sum.inr j₂ ∈ B then ∑ B₂ : Finset E₂, if liftYes B₁ B₂ = B then x₁ B₁ * (x₂ B₂ / P₂.minCost c₂) else 0 else 0) =
                      ∑ B₂ : Finset E₂, ∑ B : Finset ({f : E₁ // f ≠ f₀} ⊕ E₂),
                        if Sum.inr j₂ ∈ B ∧ liftYes B₁ B₂ = B then x₁ B₁ * (x₂ B₂ / P₂.minCost c₂) else 0 := by
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun B _ => by by_cases h : Sum.inr j₂ ∈ B <;> simp [h]
                  rw [hswap]
                  have hcollapse : ∀ B₂ : Finset E₂,
                      (∑ B : Finset ({f : E₁ // f ≠ f₀} ⊕ E₂),
                        if Sum.inr j₂ ∈ B ∧ liftYes B₁ B₂ = B then x₁ B₁ * (x₂ B₂ / P₂.minCost c₂) else 0) =
                      if j₂ ∈ B₂ then x₁ B₁ * (x₂ B₂ / P₂.minCost c₂) else 0 := fun B₂ => by
                    rw [Finset.sum_eq_single (liftYes B₁ B₂)]
                    · have hmem : Sum.inr j₂ ∈ liftYes B₁ B₂ ↔ j₂ ∈ B₂ := by
                        simp [liftYes, liftNo]
                      simp [hmem]
                    · intro B _ hne; simp [Ne.symm hne]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  simp_rw [hcollapse, Finset.sum_div, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun B₂ _ => by split_ifs <;> ring
                · simp [hf0]
              simp_rw [hinner, Finset.sum_mul]
              refine Finset.sum_congr rfl fun B₁ _ => by split_ifs <;> ring
            rw [hpart2]
            have hload1 : ∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f₀ ∈ B₁), x₁ B₁ ≤ P₂.minCost c₂ := by
              have := hx₁.2.2 f₀; simpa [c₁] using this
            have hload2 : ∑ B₂ ∈ Finset.univ.filter (fun B₂ : Finset E₂ => j₂ ∈ B₂), x₂ B₂ ≤ c (Sum.inr j₂) :=
              hx₂.2.2 j₂
            calc (∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f₀ ∈ B₁), x₁ B₁) *
                  ((∑ B₂ ∈ Finset.univ.filter (fun B₂ : Finset E₂ => j₂ ∈ B₂), x₂ B₂) / P₂.minCost c₂)
                ≤ P₂.minCost c₂ * (c (Sum.inr j₂) / P₂.minCost c₂) :=
                    mul_le_mul hload1 (div_le_div_of_nonneg_right hload2 hpos₂.le)
                      (div_nonneg (Finset.sum_nonneg fun _ _ => hx₂.1 _) hpos₂.le) hpos₂.le
              _ = c (Sum.inr j₂) := mul_div_cancel₀ _ hpos₂.ne'
      have hx_sum : (w₂ / P₂.minCost c₂) * (∑ B₁, x₁ B₁) ≤ ∑ B, x B := by
        dsimp [x]
        rw [Finset.sum_add_distrib]
        have hs1 : ∑ B : Finset ({f : E₁ // f ≠ f₀} ⊕ E₂),
            ∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f₀ ∉ B₁ ∧ liftNo B₁ = B), x₁ B₁ =
            ∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f₀ ∉ B₁), x₁ B₁ := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun B₁ _ => ?_
          rw [Finset.sum_eq_single (liftNo B₁)]
          · by_cases hf : f₀ ∉ B₁ <;> simp [hf]
          · intro B _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hs2 : ∑ B : Finset ({f : E₁ // f ≠ f₀} ⊕ E₂),
            ∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f₀ ∈ B₁),
              ∑ B₂ ∈ Finset.univ.filter (fun B₂ : Finset E₂ => liftYes B₁ B₂ = B),
                x₁ B₁ * (x₂ B₂ / P₂.minCost c₂) =
            (w₂ / P₂.minCost c₂) * ∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f₀ ∈ B₁), x₁ B₁ := by
          rw [Finset.sum_comm]
          have h1 : ∀ B₁ : Finset E₁,
              ∑ B : Finset ({f : E₁ // f ≠ f₀} ⊕ E₂),
                ∑ B₂ ∈ Finset.univ.filter (fun B₂ : Finset E₂ => liftYes B₁ B₂ = B),
                  x₁ B₁ * (x₂ B₂ / P₂.minCost c₂) =
              (w₂ / P₂.minCost c₂) * x₁ B₁ := by
            intro B₁
            simp_rw [Finset.sum_filter]
            rw [Finset.sum_comm]
            have h2 : ∀ B₂ : Finset E₂,
                (∑ B : Finset ({f : E₁ // f ≠ f₀} ⊕ E₂),
                  if liftYes B₁ B₂ = B then x₁ B₁ * (x₂ B₂ / P₂.minCost c₂) else 0) =
                x₁ B₁ * (x₂ B₂ / P₂.minCost c₂) := fun B₂ => by
              rw [Finset.sum_eq_single (liftYes B₁ B₂)]
              · simp
              · intro B _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            simp_rw [h2, ← Finset.mul_sum, ← Finset.sum_div]; ring
          simp_rw [h1, ← Finset.mul_sum]
        rw [hs1, hs2]
        have hsplit : ∑ B₁, x₁ B₁ =
            (∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f₀ ∉ B₁), x₁ B₁) +
            (∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f₀ ∈ B₁), x₁ B₁) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun B₁ : Finset E₁ => f₀ ∉ B₁)]
          congr 1; congr 1; ext B₁; simp
        rw [hsplit, mul_add]
        have hratio : w₂ / P₂.minCost c₂ ≤ 1 := (div_le_one hpos₂).mpr hw₂_le
        have hnn : 0 ≤ ∑ B₁ ∈ Finset.univ.filter (fun B₁ : Finset E₁ => f₀ ∉ B₁), x₁ B₁ :=
          Finset.sum_nonneg fun _ _ => hx₁.1 _
        nlinarith
      exact le_trans hx_sum (le_csSup hbdd_P ⟨x, hx_pack, rfl⟩)
    -- Take supremum over x₂: since P₂.wStar c₂ = P₂.minCost c₂ > 0, ∑ x₁ ≤ P.wStar c!
    by_contra hlt
    push Not at hlt
    have hsum1_pos : 0 < ∑ B₁, x₁ B₁ := by
      have hnn : 0 ≤ P.wStar c := le_csSup hbdd_P ⟨fun _ => 0,
        ⟨fun _ => le_rfl, fun _ h => absurd h (lt_irrefl _), fun j => by simp [hc j]⟩, by simp⟩
      linarith
    have hε : 0 < P₂.minCost c₂ - P₂.minCost c₂ * (P.wStar c / ∑ B₁, x₁ B₁) := by
      have h1 : P.wStar c / ∑ B₁, x₁ B₁ < 1 := (div_lt_one hsum1_pos).mpr hlt
      nlinarith
    have hne_P₂ : {w : ℝ | ∃ x₂, P₂.IsPacking c₂ x₂ ∧ w = ∑ B₂, x₂ B₂}.Nonempty :=
      ⟨0, fun _ => 0, ⟨fun _ => le_rfl, fun _ h => absurd h (lt_irrefl _), fun j => by simp [hc₂ j]⟩, by simp⟩
    have hlt_sup : P₂.minCost c₂ * (P.wStar c / ∑ B₁, x₁ B₁) < P₂.wStar c₂ := by
      rw [hw₂_eq]; linarith
    obtain ⟨w₂, ⟨x₂, hx₂, rfl⟩, hw₂_gt⟩ := exists_lt_of_lt_csSup hne_P₂ hlt_sup
    have hbound := hlift x₂ hx₂
    have hmul : P.wStar c < ((∑ B₂, x₂ B₂) / P₂.minCost c₂) * (∑ B₁, x₁ B₁) := by
      have h1 : P.wStar c / ∑ B₁, x₁ B₁ < (∑ B₂, x₂ B₂) / P₂.minCost c₂ := by
        rw [lt_div_iff₀ hpos₂]; linarith
      have h2 := mul_lt_mul_of_pos_right h1 hsum1_pos
      rwa [div_mul_cancel₀ _ hsum1_pos.ne'] at h2
    linarith

end InfoTheory.PaperProofs.LccConstantRateQueryBoundsSupport
