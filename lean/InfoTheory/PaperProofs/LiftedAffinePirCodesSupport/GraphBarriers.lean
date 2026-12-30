import InfoTheory.PaperProofs.LiftedAffinePirCodesSupport.Kernel
import Mathlib.Tactic

/-!
# Section V: Structural Barriers for Star-Retaining Graph Extensions (Proposition 1 & Theorem 5)

Formalizes:
- Proposition 1 (`prop:max-deg`): Extending a simple graph of maximum degree `Δ` while retaining
  singleton and endpoint-star recoveries requires `Nat.choose h 2 ≥ Δ` extra parities.
- Theorem 5 (`thm:cyclomatic`): Cyclomatic barrier for single-blue-parity graph extensions:
  `r_red ≥ ⌈s / r_blue⌉ - (N - 1)` and `r ≥ min_{b ≥ 1} max {⌈√(2s+1/4)+1/2⌉ + b, b + ⌈s/b⌉ + 1} > (3/√2) √s`.
-/

open Finset BigOperators
open scoped Classical

namespace InfoTheory.PaperProofs.LiftedAffinePirCodes

/-- Incidence of a vertex `v : Fin N` with an edge `e : PairIdx N` (unordered pair `{e.1.1, e.1.2}`). -/
def memEdge {N : ℕ} (v : Fin N) (e : PairIdx N) : Prop :=
  v = e.1.1 ∨ v = e.1.2

instance {N : ℕ} (v : Fin N) (e : PairIdx N) : Decidable (memEdge v e) :=
  inferInstanceAs (Decidable (v = e.1.1 ∨ v = e.1.2))

/-- Vertex-star parity vector `p_v` restricted to the edge set `E`. -/
def starVec {N : ℕ} (E : Finset (PairIdx N)) (v : Fin N) : E → ZMod 2 :=
  fun e => if memEdge v e.val then 1 else 0

/-- Cut indicator `δ(S) = ∑ v ∈ S, p_v` on the edge set `E`. -/
def cutVec {N : ℕ} (E : Finset (PairIdx N)) (S : Finset (Fin N)) : E → ZMod 2 :=
  ∑ v ∈ S, starVec E v

/-- The cut space `Cut(V, E)` of a simple graph `(Fin N, E)` has dimension at most `N - 1`. -/
lemma finrank_cutSpace_le {N : ℕ} (E : Finset (PairIdx N)) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range (starVec E))) ≤ N - 1 := by
  by_cases hN0 : N = 0
  · subst hN0
    have hE0 : IsEmpty E := ⟨fun e => Fin.elim0 e.val.1.1⟩
    have hdim0 : Module.finrank (ZMod 2) (E → ZMod 2) = 0 := by
      rw [Module.finrank_pi]; simp
    have hle := Submodule.finrank_le (Submodule.span (ZMod 2) (Set.range (starVec E)))
    omega
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    -- Linear map `L : (Fin N → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2)` sending `x ↦ ∑ v, x v • starVec E v`.
    let L : (Fin N → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2) :=
      { toFun := fun x => ∑ v : Fin N, x v • starVec E v
        map_add' := fun x y => by ext e; simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c x => by
          ext e
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.sum_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ => by ring }
    have hrange : Submodule.span (ZMod 2) (Set.range (starVec E)) ≤ LinearMap.range L := by
      rw [Submodule.span_le]
      rintro _ ⟨v, rfl⟩
      refine ⟨Pi.single v 1, ?_⟩
      change ∑ w : Fin N, (Pi.single (M := fun _ => ZMod 2) v 1) w • starVec E w = starVec E v
      rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact absurd (Finset.mem_univ v) h
    -- The all-1s vector lies in `ker L` because every edge has two distinct endpoints (`1 + 1 = 0`).
    have hall1_ker : (fun _ : Fin N => (1 : ZMod 2)) ∈ LinearMap.ker L := by
      rw [LinearMap.mem_ker]
      ext e
      change (∑ v : Fin N, (1 : ZMod 2) • starVec E v) e = 0
      simp only [one_smul, Finset.sum_apply, starVec]
      have hne : e.val.1.1 ≠ e.val.1.2 := ne_of_lt e.val.2
      rw [← Finset.sum_subset (s₁ := {e.val.1.1, e.val.1.2}) (Finset.subset_univ _) (by
        intro v _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hnotm : ¬ memEdge v e.val := by
          rintro (h | h)
          · exact hnot.1 h
          · exact hnot.2 h
        simp [hnotm])]
      rw [Finset.sum_pair hne]
      have h1 : memEdge e.val.1.1 e.val := Or.inl rfl
      have h2 : memEdge e.val.1.2 e.val := Or.inr rfl
      simp [h1, h2]
      exact CharTwo.add_self_eq_zero 1
    have hall1_ne : (fun _ : Fin N => (1 : ZMod 2)) ≠ 0 := by
      intro h0
      have := congrFun h0 ⟨0, hN1⟩
      exact one_ne_zero this
    have hker_ge1 : 1 ≤ Module.finrank (ZMod 2) (LinearMap.ker L) := by
      have hsub : Submodule.span (ZMod 2) {(fun _ : Fin N => (1 : ZMod 2))} ≤ LinearMap.ker L :=
        Submodule.span_singleton_le_iff_mem _ _ |>.mpr hall1_ker
      have h1 := Submodule.finrank_mono hsub
      rw [finrank_span_singleton hall1_ne] at h1
      exact h1
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [Module.finrank_fin_fun] at hrn
    have hle := Submodule.finrank_mono hrange
    omega

/-! ### Proposition 1: Max-Degree Quadratic-Rank Obstruction -/

/-- A star-retaining systematic 5-server PIR extension of a simple graph `(Fin N, E)` using `h`
additional binary linear parities `z : Fin h → (E → ZMod 2)`:
for every edge `e ∈ E` (with endpoints `e.1.1, e.1.2`), Recoveries 4 and 5 use disjoint subsets
`A_e, B_e ⊆ Fin h` of extra parities, disjoint subsets `P4_e, P5_e ⊆ Fin N \ {e.1.1, e.1.2}` of
vertex stars, and disjoint subsets `E4_e, E5_e ⊆ E` of systematic edges not incident to `e.1.1`
or `e.1.2`, each summing to `Pi.single e 1`. -/
structure StarRetainingFivePir {N : ℕ} (E : Finset (PairIdx N)) (h : ℕ) where
  z : Fin h → (E → ZMod 2)
  A : E → Finset (Fin h)
  B : E → Finset (Fin h)
  P4 : E → Finset (Fin N)
  P5 : E → Finset (Fin N)
  E4 : E → Finset E
  E5 : E → Finset E
  hAB_disj : ∀ e, Disjoint (A e) (B e)
  hP_disj : ∀ e, Disjoint (P4 e) (P5 e)
  hE_disj : ∀ e, Disjoint (E4 e) (E5 e)
  hP4_avoid : ∀ e, e.val.1.1 ∉ P4 e ∧ e.val.1.2 ∉ P4 e
  hP5_avoid : ∀ e, e.val.1.1 ∉ P5 e ∧ e.val.1.2 ∉ P5 e
  hE4_avoid : ∀ e e', e' ∈ E4 e → ¬ memEdge e.val.1.1 e'.val ∧ ¬ memEdge e.val.1.2 e'.val
  hE5_avoid : ∀ e e', e' ∈ E5 e → ¬ memEdge e.val.1.1 e'.val ∧ ¬ memEdge e.val.1.2 e'.val
  hrec4 : ∀ e, (∑ j ∈ A e, z j) + cutVec E (P4 e) + (∑ e' ∈ E4 e, Pi.single e' (1 : ZMod 2)) =
    Pi.single e 1
  hrec5 : ∀ e, (∑ j ∈ B e, z j) + cutVec E (P5 e) + (∑ e' ∈ E5 e, Pi.single e' (1 : ZMod 2)) =
    Pi.single e 1

/-- Proposition 1 (`prop:max-deg`): If a simple graph `(Fin N, E)` has a vertex `u` of degree `Δ`
and admits a star-retaining systematic 5-server PIR extension with `h` extra parities, then
`Δ ≤ Nat.choose h 2`. -/
theorem proposition1_max_degree_obstruction {N h : ℕ} (E : Finset (PairIdx N))
    (ext5 : StarRetainingFivePir E h) (u : Fin N) :
    (E.filter (fun e => memEdge u e)).card ≤ Nat.choose h 2 := by
  let Eu : Finset E := Finset.univ.filter (fun e : E => memEdge u e.val)
  have hEu_card : Eu.card = (E.filter (fun e => memEdge u e)).card := by
    refine Finset.card_bij (fun (e : E) _ => e.val) ?_ ?_ ?_
    · intro e he
      exact Finset.mem_filter.mpr ⟨e.property, (Finset.mem_filter.mp he).2⟩
    · intro e₁ _ e₂ _ h; exact Subtype.ext h
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heE, heu⟩
      exact ⟨⟨e, heE⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heu⟩, rfl⟩
  rw [← hEu_card]
  -- Define linear evaluation map `Ψ : (PairIdx h → ZMod 2) →ₗ[ZMod 2] (Eu → ZMod 2)`
  -- sending `c ↦ (fun e' => ∑ p : PairIdx h, c p * z p.1 e' * z p.2 e')`.
  let Ψ : (PairIdx h → ZMod 2) →ₗ[ZMod 2] (Eu → ZMod 2) :=
    { toFun := fun c e' => ∑ p : PairIdx h, c p * ext5.z p.1.1 e'.val * ext5.z p.1.2 e'.val
      map_add' := fun c₁ c₂ => by ext e'; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun a c => by
        ext e'
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring }
  -- Show `Ψ` is surjective by mapping `wedge (indVec (A e)) (indVec (B e)) ↦ Pi.single e 1`.
  have hsurj : Function.Surjective Ψ := by
    have hbasis : ∀ e : Eu, Ψ (wedge (indVec (ext5.A e.val)) (indVec (ext5.B e.val))) = Pi.single e 1 := by
      intro e
      have hu_mem : memEdge u e.val.val := (Finset.mem_filter.mp e.property).2
      -- First prove `Ψ (wedge (indVec A) (indVec B)) e' = (∑ j ∈ A, z j e') * (∑ j ∈ B, z j e')`.
      have hdisj_AB : ∀ j : Fin h, indVec (ext5.A e.val) j * indVec (ext5.B e.val) j = 0 := by
        intro j
        by_cases hj : j ∈ ext5.A e.val
        · have hnot := Finset.disjoint_left.mp (ext5.hAB_disj e.val) hj
          simp [indVec, hj, hnot]
        · simp [indVec, hj]
      -- Use `evalMap_wedge_disjoint` on a `1 × h` matrix (or directly!).
      have hprod : ∀ e' : Eu,
          Ψ (wedge (indVec (ext5.A e.val)) (indVec (ext5.B e.val))) e' =
            (∑ j ∈ ext5.A e.val, ext5.z j e'.val) * (∑ j ∈ ext5.B e.val, ext5.z j e'.val) := by
        intro e'
        let M : Matrix (Fin 1) (Fin h) (ZMod 2) := Matrix.of fun _ j => ext5.z j e'.val
        have h1 := congrFun (evalMap_wedge_disjoint M hdisj_AB) 0
        have hlhs : evalMap M (wedge (indVec (ext5.A e.val)) (indVec (ext5.B e.val))) 0 =
            Ψ (wedge (indVec (ext5.A e.val)) (indVec (ext5.B e.val))) e' := rfl
        have hmulA : M.mulVec (indVec (ext5.A e.val)) 0 = ∑ j ∈ ext5.A e.val, ext5.z j e'.val := by
          simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, indVec]
          calc ∑ j : Fin h, ext5.z j e'.val * (if j ∈ ext5.A e.val then 1 else 0)
              = ∑ j : Fin h, if j ∈ ext5.A e.val then ext5.z j e'.val else 0 :=
                Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
            _ = ∑ j ∈ ext5.A e.val, ext5.z j e'.val := by rw [Finset.sum_ite_mem, Finset.univ_inter]
        have hmulB : M.mulVec (indVec (ext5.B e.val)) 0 = ∑ j ∈ ext5.B e.val, ext5.z j e'.val := by
          simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, indVec]
          calc ∑ j : Fin h, ext5.z j e'.val * (if j ∈ ext5.B e.val then 1 else 0)
              = ∑ j : Fin h, if j ∈ ext5.B e.val then ext5.z j e'.val else 0 :=
                Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
            _ = ∑ j ∈ ext5.B e.val, ext5.z j e'.val := by rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [← hlhs, h1, hmulA, hmulB]
      ext e'
      rw [hprod e', Pi.single_apply]
      have h4 := congrFun (ext5.hrec4 e.val) e'.val
      have h5 := congrFun (ext5.hrec5 e.val) e'.val
      simp only [Pi.add_apply, Finset.sum_apply, Pi.single_apply] at h4 h5
      -- Since `u` is an endpoint of both `e` and `e'`, `e'` is NOT in `E4 e` or `E5 e`!
      have he'_u : memEdge u e'.val.val := (Finset.mem_filter.mp e'.property).2
      have hnotE4 : e'.val ∉ ext5.E4 e.val := fun hm => by
        rcases hu_mem with h1 | h2
        · exact (ext5.hE4_avoid e.val e'.val hm).1 (h1 ▸ he'_u)
        · exact (ext5.hE4_avoid e.val e'.val hm).2 (h2 ▸ he'_u)
      have hnotE5 : e'.val ∉ ext5.E5 e.val := fun hm => by
        rcases hu_mem with h1 | h2
        · exact (ext5.hE5_avoid e.val e'.val hm).1 (h1 ▸ he'_u)
        · exact (ext5.hE5_avoid e.val e'.val hm).2 (h2 ▸ he'_u)
      rw [Finset.sum_ite_eq, if_neg hnotE4, add_zero] at h4
      rw [Finset.sum_ite_eq, if_neg hnotE5, add_zero] at h5
      by_cases heq : e' = e
      · subst heq
        rw [if_pos rfl]
        -- Neither endpoint of `e` is in `P4 e` or `P5 e`, so `cutVec E (P4 e) e = 0` and `cutVec E (P5 e) e = 0`.
        have hcut4 : cutVec E (ext5.P4 e'.val) e'.val = 0 := by
          simp only [cutVec, Finset.sum_apply, starVec]
          refine Finset.sum_eq_zero fun v hv => ?_
          have hnotm : ¬ memEdge v e'.val.val := by
            rintro (rfl | rfl)
            · exact (ext5.hP4_avoid e'.val).1 hv
            · exact (ext5.hP4_avoid e'.val).2 hv
          simp [hnotm]
        have hcut5 : cutVec E (ext5.P5 e'.val) e'.val = 0 := by
          simp only [cutVec, Finset.sum_apply, starVec]
          refine Finset.sum_eq_zero fun v hv => ?_
          have hnotm : ¬ memEdge v e'.val.val := by
            rintro (rfl | rfl)
            · exact (ext5.hP5_avoid e'.val).1 hv
            · exact (ext5.hP5_avoid e'.val).2 hv
          simp [hnotm]
        rw [hcut4, add_zero, if_pos rfl] at h4
        rw [hcut5, add_zero, if_pos rfl] at h5
        rw [h4, h5, mul_one]
      · rw [if_neg heq]
        have hne_val : e'.val ≠ e.val := fun h => heq (Subtype.ext h)
        rw [if_neg hne_val] at h4 h5
        -- `u ∉ P4 e` and `u ∉ P5 e`. The other endpoint `w ≠ u` of `e'` is in at most one of `P4 e, P5 e`.
        have hu_not4 : u ∉ ext5.P4 e.val := by
          rcases hu_mem with h1 | h2
          · rw [h1]; exact (ext5.hP4_avoid e.val).1
          · rw [h2]; exact (ext5.hP4_avoid e.val).2
        have hu_not5 : u ∉ ext5.P5 e.val := by
          rcases hu_mem with h1 | h2
          · rw [h1]; exact (ext5.hP5_avoid e.val).1
          · rw [h2]; exact (ext5.hP5_avoid e.val).2
        -- Let `w` be the endpoint of `e'` other than `u`.
        have hex_w : ∃ w : Fin N, w ≠ u ∧ ∀ v : Fin N, memEdge v e'.val.val ↔ v = u ∨ v = w := by
          rcases he'_u with h1 | h2
          · refine ⟨e'.val.val.1.2, (h1 ▸ ne_of_lt e'.val.val.2).symm, fun v => ?_⟩
            simp [memEdge, h1]
          · refine ⟨e'.val.val.1.1, h2 ▸ ne_of_lt e'.val.val.2, fun v => ?_⟩
            simp [memEdge, h2, or_comm]
        rcases hex_w with ⟨w, hwu, hw_iff⟩
        have hcut_eq : ∀ P : Finset (Fin N), u ∉ P →
            cutVec E P e'.val = if w ∈ P then 1 else 0 := by
          intro P huP
          simp only [cutVec, Finset.sum_apply, starVec]
          by_cases hwP : w ∈ P
          · rw [if_pos hwP, Finset.sum_eq_single w]
            · simp [(hw_iff w).mpr (Or.inr rfl)]
            · intro v hvP hvw
              have hnotm : ¬ memEdge v e'.val.val := by
                rw [hw_iff]; rintro (rfl | rfl)
                · exact huP hvP
                · exact hvw rfl
              simp [hnotm]
            · intro h; exact absurd hwP h
          · rw [if_neg hwP]
            refine Finset.sum_eq_zero fun v hvP => ?_
            have hnotm : ¬ memEdge v e'.val.val := by
              rw [hw_iff]; rintro (rfl | rfl)
              · exact huP hvP
              · exact hwP hvP
            simp [hnotm]
        rw [hcut_eq (ext5.P4 e.val) hu_not4] at h4
        rw [hcut_eq (ext5.P5 e.val) hu_not5] at h5
        by_cases hw4 : w ∈ ext5.P4 e.val
        · have hw5 : w ∉ ext5.P5 e.val := Finset.disjoint_left.mp (ext5.hP_disj e.val) hw4
          rw [if_neg hw5, add_zero] at h5
          rw [h5, mul_zero]
        · rw [if_neg hw4, add_zero] at h4
          rw [h4, zero_mul]
    intro v
    refine ⟨∑ e : Eu, v e • wedge (indVec (ext5.A e.val)) (indVec (ext5.B e.val)), ?_⟩
    rw [map_sum]
    simp_rw [map_smul, hbasis]
    ext e'
    simp [Finset.sum_apply, Pi.single_apply]
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, card_pairIdx] at hle
  exact hle

/-! ### Theorem 5: Cyclomatic Barrier for Single-Blue-Parity Graph Extensions -/

/-- Theorem 5 (`thm:cyclomatic`): Cyclomatic barrier for single-blue-parity graph extensions. -/
theorem theorem5_cyclomatic_barrier {N r_blue r_red : ℕ} (E : Finset (PairIdx N))
    (hs : 1 ≤ E.card) (hb : 1 ≤ r_blue)
    (B : Fin r_blue → Finset (PairIdx N))
    (ℋ : Submodule (ZMod 2) (E → ZMod 2)) (hℋ : Module.finrank (ZMod 2) ℋ ≤ r_red)
    (jOf : E → Fin r_blue) (hmem_B : ∀ e : E, e.val ∈ B (jOf e))
    (HOf : E → (E → ZMod 2)) (hH_mem : ∀ e : E, HOf e ∈ ℋ)
    (S5 : E → Finset (Fin N))
    (h1 : ∀ e : E, (HOf e + cutVec E (S5 e)) e = 1)
    (h0 : ∀ e e' : E, e' ≠ e → e'.val ∈ B (jOf e) → (HOf e + cutVec E (S5 e)) e' = 0) :
    let s := E.card
    let r := N + r_blue + r_red
    (s + r_blue - 1) / r_blue ≤ r_red + (N - 1) ∧
    (∃ b : ℕ, 1 ≤ b ∧
      max (Nat.ceil (Real.sqrt (2 * (s : ℝ) + 1 / 4) + 1 / 2) + b)
          (b + (s + b - 1) / b + 1) ≤ r) ∧
    (∀ b : ℕ, 1 ≤ b →
      (3 / Real.sqrt 2) * Real.sqrt (s : ℝ) <
        ((max (Nat.ceil (Real.sqrt (2 * (s : ℝ) + 1 / 4) + 1 / 2) + b)
              (b + (s + b - 1) / b + 1) : ℕ) : ℝ)) ∧
    (3 / Real.sqrt 2) * Real.sqrt (s : ℝ) < (r : ℝ) := by
  intro s r
  -- Step 1: Partition `E` by `jOf` and find `j*` with `|E_{j*}| ≥ ⌈s / r_blue⌉`.
  let Ej : Fin r_blue → Finset E := fun j => Finset.univ.filter (fun e : E => jOf e = j)
  have hsum_card : ∑ j : Fin r_blue, (Ej j).card = s := by
    have h1' := Finset.card_eq_sum_card_fiberwise (f := jOf) (s := (Finset.univ : Finset E))
      (t := (Finset.univ : Finset (Fin r_blue))) (fun _ _ => Finset.mem_univ _)
    simpa [Ej, s, Fintype.card_coe] using h1'.symm
  have hex_j : ∃ jstar : Fin r_blue, (s + r_blue - 1) / r_blue ≤ (Ej jstar).card := by
    by_contra hall
    push Not at hall
    have hle : ∑ j : Fin r_blue, (Ej j).card ≤ r_blue * ((s + r_blue - 1) / r_blue - 1) := by
      calc ∑ j : Fin r_blue, (Ej j).card
          ≤ ∑ _j : Fin r_blue, ((s + r_blue - 1) / r_blue - 1) :=
            Finset.sum_le_sum fun j _ => Nat.le_sub_one_of_lt (hall j)
        _ = r_blue * ((s + r_blue - 1) / r_blue - 1) := by simp
    rw [hsum_card] at hle
    have hq_pos : 1 ≤ (s + r_blue - 1) / r_blue := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < r_blue)]
      omega
    have hdiv := Nat.div_add_mod (s + r_blue - 1) r_blue
    have hmod := Nat.mod_lt (s + r_blue - 1) (by omega : 0 < r_blue)
    have hsub : r_blue * ((s + r_blue - 1) / r_blue - 1) + r_blue =
        r_blue * ((s + r_blue - 1) / r_blue) := by
      conv_rhs => rw [show (s + r_blue - 1) / r_blue = ((s + r_blue - 1) / r_blue - 1) + 1 by omega]
      ring
    omega
  rcases hex_j with ⟨jstar, hjstar⟩
  -- Step 2: Restrict to `E_{j*}` and compare dimensions: `|E_{j*}| ≤ finrank ℋ + (N - 1)`.
  let E_sub : Finset (PairIdx N) := (Ej jstar).image Subtype.val
  have hE_sub_card : E_sub.card = (Ej jstar).card :=
    Finset.card_image_of_injective _ Subtype.val_injective
  let rest : (E → ZMod 2) →ₗ[ZMod 2] (Ej jstar → ZMod 2) :=
    { toFun := fun f e => f e.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let CutSub : Submodule (ZMod 2) (Ej jstar → ZMod 2) :=
    Submodule.span (ZMod 2) (Set.range (fun v : Fin N => rest (starVec E v)))
  -- `finrank CutSub ≤ N - 1` (by transferring `finrank_cutSpace_le E_sub`).
  have hdim_Cut : Module.finrank (ZMod 2) CutSub ≤ N - 1 := by
    let eSub : Ej jstar ≃ E_sub :=
      { toFun := fun x => ⟨x.val.val, Finset.mem_image_of_mem Subtype.val x.property⟩
        invFun := fun y =>
          have hy : ∃ x ∈ Ej jstar, x.val = y.val := Finset.mem_image.mp y.property
          ⟨Classical.choose hy, (Classical.choose_spec hy).1⟩
        left_inv := fun x => by
          apply Subtype.ext; apply Subtype.ext
          exact (Classical.choose_spec (Finset.mem_image.mp
            (Finset.mem_image_of_mem Subtype.val x.property))).2
        right_inv := fun y => by
          apply Subtype.ext
          exact (Classical.choose_spec (Finset.mem_image.mp y.property)).2 }
    let iso : (E_sub → ZMod 2) ≃ₗ[ZMod 2] (Ej jstar → ZMod 2) :=
      LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) eSub
    have hmap : Submodule.map iso.toLinearMap (Submodule.span (ZMod 2) (Set.range (starVec E_sub))) = CutSub := by
      rw [Submodule.map_span]
      congr 1
      ext f
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
      refine exists_congr fun v => ?_
      constructor <;> (intro h; ext x; exact congrFun h x)
    rw [← hmap, LinearEquiv.finrank_map_eq]
    exact finrank_cutSpace_le E_sub
  -- Every standard basis vector `Pi.single e 1` in `Ej jstar → ZMod 2` lies in `map rest ℋ ⊔ CutSub`.
  have htop : Submodule.map rest ℋ ⊔ CutSub = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hbasis : ∀ e : Ej jstar, Pi.single e (1 : ZMod 2) ∈ Submodule.map rest ℋ ⊔ CutSub := by
      intro e
      have he_eq : Pi.single e (1 : ZMod 2) = rest (HOf e.val) + rest (cutVec E (S5 e.val)) := by
        ext e'
        simp only [Pi.single_apply, Pi.add_apply, rest, LinearMap.coe_mk, AddHom.coe_mk]
        have hj_e : jOf e.val = jstar := (Finset.mem_filter.mp e.property).2
        have hj_e' : jOf e'.val = jstar := (Finset.mem_filter.mp e'.property).2
        by_cases heq : e' = e
        · subst heq
          rw [if_pos rfl]
          exact (h1 e'.val).symm
        · rw [if_neg heq]
          have hne_val : e'.val ≠ e.val := fun h => heq (Subtype.ext h)
          have hmB : e'.val.val ∈ B (jOf e.val) := by
            have hmB' := hmem_B e'.val
            rw [hj_e'] at hmB'
            rw [hj_e]
            exact hmB'
          exact (h0 e.val e'.val hne_val hmB).symm
      rw [he_eq]
      refine Submodule.add_mem_sup ?_ ?_
      · exact Submodule.mem_map_of_mem (hH_mem e.val)
      · change rest (∑ v ∈ S5 e.val, starVec E v) ∈ CutSub
        rw [map_sum]
        exact Submodule.sum_mem _ fun v _ => Submodule.subset_span ⟨v, rfl⟩
    have hv : v = ∑ e : Ej jstar, v e • Pi.single e (1 : ZMod 2) := by
      ext e'; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    exact Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (hbasis e)
  have hdim_tot : (Ej jstar).card ≤ Module.finrank (ZMod 2) (Submodule.map rest ℋ) +
      Module.finrank (ZMod 2) CutSub := by
    have h1' := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.map rest ℋ) CutSub
    rw [htop, finrank_top, Module.finrank_pi, Fintype.card_coe] at h1'
    omega
  have hdim_map : Module.finrank (ZMod 2) (Submodule.map rest ℋ) ≤ r_red := by
    have h1' : Module.finrank (ZMod 2) (Submodule.map rest ℋ) ≤ Module.finrank (ZMod 2) ℋ := by
      have hrange : Submodule.map rest ℋ = LinearMap.range (rest.domRestrict ℋ) := by
        ext x; simp [Submodule.mem_map]
      rw [hrange]
      exact LinearMap.finrank_range_le _
    omega
  have hred_bound : (s + r_blue - 1) / r_blue ≤ r_red + (N - 1) := by omega
  -- Step 3: `N ≥ ⌈√(2s + 1/4) + 1/2⌉` since `s ≤ Nat.choose N 2`.
  have hs_le_choose : s ≤ Nat.choose N 2 := by
    calc s = E.card := rfl
      _ ≤ (Finset.univ : Finset (PairIdx N)).card := Finset.card_le_univ E
      _ = Nat.choose N 2 := by rw [Finset.card_univ, card_pairIdx]
  have hN_ge : Nat.ceil (Real.sqrt (2 * (s : ℝ) + 1 / 4) + 1 / 2) ≤ N := by
    have hmul : 2 * s ≤ N * (N - 1) := by
      rw [Nat.choose_two_right] at hs_le_choose
      have hev : 2 ∣ N * (N - 1) := (Nat.even_mul_pred_self N).two_dvd
      have := Nat.mul_le_mul_left 2 hs_le_choose
      rwa [Nat.mul_div_cancel' hev] at this
    have hN1 : 1 ≤ N := by
      by_contra h0
      have : N = 0 := by omega
      subst this; simp at hmul; omega
    have := nat_ceil_sqrt_le_of_mul_pred (c := 2 * s) hN1 hmul
    simpa [Nat.cast_mul, Nat.cast_ofNat] using this
  -- Step 4: `max (...) (...) ≤ r` at `b = r_blue`.
  have hmax_le : max (Nat.ceil (Real.sqrt (2 * (s : ℝ) + 1 / 4) + 1 / 2) + r_blue)
      (r_blue + (s + r_blue - 1) / r_blue + 1) ≤ r := by
    apply max_le
    · omega
    · have hN1 : 1 ≤ N := by
        by_contra h0
        have : N = 0 := by omega
        subst this
        simp [Nat.choose] at hs_le_choose
        omega
      omega
  -- Step 5: For every `b ≥ 1`, `(3 / √2) √s < max (...) (...)`.
  have hstrict : ∀ b : ℕ, 1 ≤ b →
      (3 / Real.sqrt 2) * Real.sqrt (s : ℝ) <
        ((max (Nat.ceil (Real.sqrt (2 * (s : ℝ) + 1 / 4) + 1 / 2) + b)
              (b + (s + b - 1) / b + 1) : ℕ) : ℝ) := by
    intro b hb1
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    have hsqrt_s : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hs_pos
    have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    let α : ℝ := (b : ℝ) / Real.sqrt (s : ℝ)
    have hα_pos : 0 < α := div_pos (by exact_mod_cast hb1) hsqrt_s
    have hb_eq : (b : ℝ) = α * Real.sqrt (s : ℝ) := (div_mul_cancel₀ _ (ne_of_gt hsqrt_s)).symm
    by_cases hα : 1 / Real.sqrt 2 ≤ α
    · -- First branch: `⌈√(2s + 1/4) + 1/2⌉ + b > √(2s) + (1/√2)√s = (3/√2)√s`.
      have hceil_gt : Real.sqrt 2 * Real.sqrt (s : ℝ) <
          (Nat.ceil (Real.sqrt (2 * (s : ℝ) + 1 / 4) + 1 / 2) : ℝ) := by
        have h1' : Real.sqrt 2 * Real.sqrt (s : ℝ) < Real.sqrt (2 * (s : ℝ) + 1 / 4) + 1 / 2 := by
          rw [← Real.sqrt_mul (by norm_num)]
          have : Real.sqrt (2 * (s : ℝ)) ≤ Real.sqrt (2 * (s : ℝ) + 1 / 4) :=
            Real.sqrt_le_sqrt (by linarith)
          linarith
        exact lt_of_lt_of_le h1' (Nat.le_ceil _)
      have hbranch : ((Nat.ceil (Real.sqrt (2 * (s : ℝ) + 1 / 4) + 1 / 2) + b : ℕ) : ℝ) ≤
          ((max (Nat.ceil (Real.sqrt (2 * (s : ℝ) + 1 / 4) + 1 / 2) + b)
                (b + (s + b - 1) / b + 1) : ℕ) : ℝ) := by
        exact_mod_cast le_max_left _ _
      have h32 : 3 / Real.sqrt 2 = Real.sqrt 2 + 1 / Real.sqrt 2 := by
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp
        nlinarith
      calc (3 / Real.sqrt 2) * Real.sqrt (s : ℝ)
          = Real.sqrt 2 * Real.sqrt (s : ℝ) + (1 / Real.sqrt 2) * Real.sqrt (s : ℝ) := by
            rw [h32]; ring
        _ ≤ Real.sqrt 2 * Real.sqrt (s : ℝ) + α * Real.sqrt (s : ℝ) := by
            have := mul_le_mul_of_nonneg_right hα (le_of_lt hsqrt_s); linarith
        _ = Real.sqrt 2 * Real.sqrt (s : ℝ) + (b : ℝ) := by rw [← hb_eq]
        _ < (Nat.ceil (Real.sqrt (2 * (s : ℝ) + 1 / 4) + 1 / 2) : ℝ) + (b : ℝ) := by linarith
        _ = ((Nat.ceil (Real.sqrt (2 * (s : ℝ) + 1 / 4) + 1 / 2) + b : ℕ) : ℝ) := by push_cast; ring
        _ ≤ _ := hbranch
    · -- Second branch: `0 < α < 1/√2`, so `α + 1/α > 1/√2 + √2 = 3/√2`, and `b + ⌈s/b⌉ + 1 ≥ (α + 1/α)√s + 1`.
      have hα_lt : α < 1 / Real.sqrt 2 := not_le.mp hα
      have hdiv_ge : (s : ℝ) / (b : ℝ) ≤ ((s + b - 1) / b : ℕ) := by
        have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
        rw [div_le_iff₀ hb_r]
        have hnat : s ≤ ((s + b - 1) / b) * b := by
          have h1' := Nat.div_add_mod (s + b - 1) b
          have h2' := Nat.mod_lt (s + b - 1) (by omega : 0 < b)
          have hmul : b * ((s + b - 1) / b) = ((s + b - 1) / b) * b := mul_comm _ _
          omega
        exact_mod_cast hnat
      have hbranch : ((b + (s + b - 1) / b + 1 : ℕ) : ℝ) ≤
          ((max (Nat.ceil (Real.sqrt (2 * (s : ℝ) + 1 / 4) + 1 / 2) + b)
                (b + (s + b - 1) / b + 1) : ℕ) : ℝ) := by
        exact_mod_cast le_max_right _ _
      have hs_div_b : (s : ℝ) / (b : ℝ) = (1 / α) * Real.sqrt (s : ℝ) := by
        rw [hb_eq]
        have hsq : Real.sqrt (s : ℝ) * Real.sqrt (s : ℝ) = (s : ℝ) := Real.mul_self_sqrt (le_of_lt hs_pos)
        field_simp
        linarith
      have hα_ineq : 3 / Real.sqrt 2 < α + 1 / α := by
        have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hlt2 : 1 / Real.sqrt 2 < Real.sqrt 2 := by
          rw [div_lt_iff₀ hsqrt2]; nlinarith
        have hprod : 0 < (1 / Real.sqrt 2 - α) * (Real.sqrt 2 - α) :=
          mul_pos (by linarith) (by linarith)
        have hexp : (1 / Real.sqrt 2 - α) * (Real.sqrt 2 - α) =
            α ^ 2 - (3 / Real.sqrt 2) * α + 1 := by
          field_simp; nlinarith
        have hquad : (3 / Real.sqrt 2) * α < α ^ 2 + 1 := by linarith
        have hdiv := div_lt_div_of_pos_right hquad hα_pos
        have hrhs : (α ^ 2 + 1) / α = α + 1 / α := by field_simp
        have hlhs : (3 / Real.sqrt 2) * α / α = 3 / Real.sqrt 2 := mul_div_cancel_right₀ _ (ne_of_gt hα_pos)
        linarith
      calc (3 / Real.sqrt 2) * Real.sqrt (s : ℝ)
          < (α + 1 / α) * Real.sqrt (s : ℝ) := mul_lt_mul_of_pos_right hα_ineq hsqrt_s
        _ = (b : ℝ) + (s : ℝ) / (b : ℝ) := by rw [add_mul, ← hb_eq, ← hs_div_b]
        _ < (b : ℝ) + ((s + b - 1) / b : ℕ) + 1 := by linarith
        _ = ((b + (s + b - 1) / b + 1 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ _ := hbranch
  have hr_gt : (3 / Real.sqrt 2) * Real.sqrt (s : ℝ) < (r : ℝ) :=
    lt_of_lt_of_le (hstrict r_blue hb) (by exact_mod_cast hmax_le)
  exact ⟨hred_bound, ⟨r_blue, hb, hmax_le⟩, hstrict, hr_gt⟩

end InfoTheory.PaperProofs.LiftedAffinePirCodes
