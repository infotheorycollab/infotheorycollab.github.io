import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.Defs
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.CitedInputs
import Lean.Util.CollectAxioms

/-!
# Theorem 3 & Lemma 2: Convexity–Polyhedrality Equivalence and Synchronization Obstructions

This module formalizes:
- **Theorem 3** (`thm:conv-equiv`):
  1. For every `N ≥ 2` and every interference-monotone $N$-user MPR channel,
     `conv(S_ALOHA) = C`, hence `S_ALOHA` is convex ↔ `S_ALOHA = C` (and ↔ `S_ALOHA` is a
     polyhedron whenever `C` is a polyhedron).
  2. At `N = 3`, persistent-ALOHA optimality (`S_ALOHA = S_ALOHA(1)`) strictly separates
     from convexity, polyhedrality, and MAC-optimality, even when `q_{i | S} > 0` everywhere
     and every pairwise parameter satisfies `D_{ij} > 1` (via Channel I).
- **Lemma 2** (`lem:sync`, Universal Flow Balance and Synchronization Obstructions):
  1. Universal flow balance `λ^{(n)} = ∑_S w_S^{(n)} v(S)`.
  2. Type I obstruction (mandatory all-active vertex `U ∈ F` on any supporting face `F`).
  3. Type II obstruction (no perfectly synchronized pair `(j, k)` with positive weight on
     both `{j, k ∈ S}` and `{j, k ∉ S}`, and resulting non-membership `λ* ∉ S_ALOHA`).
-/

noncomputable section

open scoped BigOperators
open Set Finset Filter Topology

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

/-! ### 0. Local Filter Helpers for Finite Sums and Products -/

lemma tendsto_finset_sum' {ι α : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → α → ℝ}
    {l : Filter α} {a : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma tendsto_finset_prod' {ι α : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → α → ℝ}
    {l : Filter α} {a : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x => ∏ i ∈ s, f i x) l (nhds (∏ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma finset_prod_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    have h1 := hfg i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj => hfg j (Finset.mem_insert_of_mem hj))
    have h3 : 0 ≤ ∏ j ∈ s, f j := Finset.prod_nonneg fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have h4 : 0 ≤ g i := le_trans (hf i (Finset.mem_insert_self i s)) h1
    exact mul_le_mul h1 h2 h3 h4

/-! ### 1. Basic Properties of Polyhedra -/

/-- Every finite polyhedron `{x | ∀ k, ∑_j c_{k,j} x_j ≤ b_k}` is convex. -/
theorem isPolyhedron_convex {N : ℕ} {S : Set (Fin N → ℝ)} (hP : IsPolyhedron S) :
    Convex ℝ S := by
  rcases hP with ⟨m, c, b, rfl⟩
  intro x hx y hy a b' ha hb' hab k
  have h1 : ∑ j : Fin N, c k j * (a * x j + b' * y j) =
      a * (∑ j : Fin N, c k j * x j) + b' * (∑ j : Fin N, c k j * y j) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm (c k _) a, mul_assoc,
      ← Finset.mul_sum]
    congr 1
    simp_rw [← mul_assoc, mul_comm (c k _) b', mul_assoc, ← Finset.mul_sum]
  change (∑ j : Fin N, c k j * (a * x j + b' * y j)) ≤ b k
  rw [h1]
  have hxk : (∑ j : Fin N, c k j * x j) ≤ b k := hx k
  have hyk : (∑ j : Fin N, c k j * y j) ≤ b k := hy k
  calc a * (∑ j : Fin N, c k j * x j) + b' * (∑ j : Fin N, c k j * y j)
      ≤ a * b k + b' * b k :=
        add_le_add (mul_le_mul_of_nonneg_left hxk ha) (mul_le_mul_of_nonneg_left hyk hb')
    _ = (a + b') * b k := by ring
    _ = b k := by rw [hab, one_mul]

/-! ### 2. Theorem 3, Part 1: `conv(S_ALOHA) = C` -/

/-- Every throughput vertex `v(S)` lies in `S_ALOHA` for an interference-monotone channel. -/
theorem vertex_mem_stabUnion {N : ℕ} (C : MprChannel N) (hA : AlohaStabilityInput)
    (hmono : C.InterferenceMonotone) (S : Finset (Fin N)) :
    C.vertex S ∈ hA.stabUnion C := by
  let p : Fin N → ℝ := fun i => if i ∈ S then 1 else 0
  have hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i; dsimp [p]; split_ifs <;> norm_num
  have hmem_seq : ∀ n : ℕ, (1 - 1 / ((n : ℝ) + 2)) • C.vertex S ∈ hA.stabUnion C := by
    intro n
    have hη0 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    have hη1 : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have h1 := hA.dominant_vertex_stab C hmono S (1 / ((n : ℝ) + 2)) hη0 hη1
    rw [hA.stabUnion_eq C]
    apply subset_closure
    exact Set.mem_biUnion hp h1
  have htend : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) • C.vertex S)
      atTop (nhds ((1 - (0 : ℝ)) • C.vertex S)) := by
    apply Tendsto.smul_const
    apply Tendsto.const_sub
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop h1
  rw [sub_zero, one_smul] at htend
  have hclosed : IsClosed (hA.stabUnion C) := by
    rw [hA.stabUnion_eq C]; exact isClosed_closure
  exact hclosed.mem_of_tendsto htend (Eventually.of_forall hmem_seq)

/-- **Theorem 3, Part 1 (`thm:conv-equiv`):**
    For every interference-monotone $N$-user MPR channel, `conv(S_ALOHA) = C`.
    Consequently, `S_ALOHA` is convex iff `S_ALOHA = C`, and every polyhedron `S_ALOHA`
    equals `C` (with full equivalence to `IsPolyhedron` whenever `C` is a polyhedron). -/
theorem theorem3_part1_conv_eq_capacity {N : ℕ} (C : MprChannel N) (hA : AlohaStabilityInput)
    (hmono : C.InterferenceMonotone) :
    convexHull ℝ (hA.stabUnion C) = C.capacityRegion ∧
    (Convex ℝ (hA.stabUnion C) ↔ hA.stabUnion C = C.capacityRegion) ∧
    (IsPolyhedron (hA.stabUnion C) → hA.stabUnion C = C.capacityRegion) ∧
    (IsPolyhedron C.capacityRegion →
      (Convex ℝ (hA.stabUnion C) ↔ IsPolyhedron (hA.stabUnion C)) ∧
      (IsPolyhedron (hA.stabUnion C) ↔ hA.stabUnion C = C.capacityRegion)) := by
  have hconv : convexHull ℝ (hA.stabUnion C) = C.capacityRegion := by
    apply Set.Subset.antisymm
    · calc convexHull ℝ (hA.stabUnion C)
          ⊆ convexHull ℝ C.capacityRegion := convexHull_mono (hA.stabUnion_subset_capacity C)
        _ = C.capacityRegion := (convex_capacityRegion C).convexHull_eq
    · apply convexHull_mono
      rintro _ ⟨S, rfl⟩
      exact vertex_mem_stabUnion C hA hmono S
  have hequiv : Convex ℝ (hA.stabUnion C) ↔ hA.stabUnion C = C.capacityRegion := by
    constructor
    · intro hC; rw [← hconv, hC.convexHull_eq]
    · intro heq; rw [heq]; exact convex_capacityRegion C
  have hpoly_imp : IsPolyhedron (hA.stabUnion C) → hA.stabUnion C = C.capacityRegion :=
    fun hP => hequiv.mp (isPolyhedron_convex hP)
  refine ⟨hconv, hequiv, hpoly_imp, fun hCP => ?_⟩
  constructor
  · exact ⟨fun hC => (hequiv.mp hC) ▸ hCP, isPolyhedron_convex⟩
  · exact ⟨hpoly_imp, fun heq => heq ▸ hCP⟩

/-! ### 3. Theorem 3, Part 2: Persistent-ALOHA Separation at `N = 3` -/

/-- Exact stability region `S_I` of 3-user Channel I from eq. (eq:SI-exact). -/
def channelIStabSet (q eps : ℝ) : Set (Fin 3 → ℝ) :=
  {lam | (∀ i, 0 ≤ lam i) ∧ lam 1 ≤ q ∧ lam 2 ≤ q ∧
    lam 0 ≤ eps + (1 - eps) * (1 - lam 1 / q) * (1 - lam 2 / q)}

/-- **Theorem 3, Part 2 (`thm:conv-equiv`):**
    For `q ∈ (0, 1)` and `ε ∈ (0, 1)`, the exact stability region `channelIStabSet q eps`
    contains `(1, 0, 0)` and `(ε, q, q)` but NOT their midpoint `((1+ε)/2, q/2, q/2)`,
    so it is non-convex (hence neither a polyhedron nor equal to `C`). -/
theorem theorem3_part2_channelI_nonconvex {q eps : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (he0 : 0 < eps) (he1 : eps < 1) :
    ¬ Convex ℝ (channelIStabSet q eps) := by
  intro hconv
  let x : Fin 3 → ℝ := ![1, 0, 0]
  let y : Fin 3 → ℝ := ![eps, q, q]
  have hx : x ∈ channelIStabSet q eps := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [x]
    · simp [x]; linarith
    · simp [x]; linarith
    · simp [x]
  have hy : y ∈ channelIStabSet q eps := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [y] <;> linarith
    · simp [y]
    · simp [y]
    · simp [y, div_self (ne_of_gt hq0)]
  have hmid := hconv hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have h0 := hmid.2.2.2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x, y, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h0
  have hq_ne : q ≠ 0 := ne_of_gt hq0
  have hcalc : eps + (1 - eps) * (1 - (1 / 2 * 0 + 1 / 2 * q) / q) *
      (1 - (1 / 2 * 0 + 1 / 2 * q) / q) = (1 + 3 * eps) / 4 := by
    field_simp; ring
  rw [hcalc] at h0
  linarith

/-! ### 4. Lemma 2: Universal Flow Balance and Synchronization Obstructions -/

/-- Auxiliary: if `w` is a probability distribution on `Finset (Fin N)` and `c^T v(S) ≤ 1`
    for all `S ⊆ U` with `F = {S ⊆ U : c^T v(S) = 1}`, then the mass outside `F` vanishes
    when `c^T λ^{(n)} → 1` and `∑_{S ⊄ U} w_S^{(n)} → 0`. -/
theorem lemma2_off_face_vanishes {N : ℕ} (C : MprChannel N) (U : Finset (Fin N))
    (c : Fin N → ℝ)
    (hsupp : ∀ S : Finset (Fin N), S ⊆ U → (∑ i ∈ U, c i * C.vertex S i) ≤ 1)
    (lamSeq : ℕ → Fin N → ℝ) (lamStar : Fin N → ℝ)
    (pSeq : ℕ → Fin N → ℝ)
    (snap : ∀ n, StationaryAlohaSnapshot C (pSeq n) (lamSeq n))
    (hlam_tend : Tendsto lamSeq atTop (nhds lamStar))
    (hface_eq : ∑ i ∈ U, c i * lamStar i = 1)
    (hoffU : Tendsto (fun n => ∑ S ∈ Finset.univ.filter (fun S => ¬ S ⊆ U), (snap n).w S)
      atTop (nhds 0)) :
    let F := Finset.univ.filter (fun S : Finset (Fin N) => S ⊆ U ∧ ∑ i ∈ U, c i * C.vertex S i = 1)
    Tendsto (fun n => ∑ S ∈ Finset.univ.filter (fun S => S ∉ F), (snap n).w S) atTop (nhds 0) := by
  intro F
  let G := Finset.univ.filter (fun S : Finset (Fin N) => S ⊆ U ∧ S ∉ F)
  let H := Finset.univ.filter (fun S : Finset (Fin N) => ¬ S ⊆ U)
  have hsplit : ∀ n, ∑ S ∈ Finset.univ.filter (fun S => S ∉ F), (snap n).w S =
      (∑ S ∈ G, (snap n).w S) + (∑ S ∈ H, (snap n).w S) := by
    intro n
    rw [← Finset.sum_union]
    · congr 1; ext S; simp only [G, H, F, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      by_cases hSU : S ⊆ U <;> simp [hSU]
    · rw [Finset.disjoint_left]
      intro S hSG hSH
      simp only [G, H, Finset.mem_filter] at hSG hSH
      exact hSH.2 hSG.2.1
  -- Show ∑_{S ∈ G} w_S → 0
  have hG_tend : Tendsto (fun n => ∑ S ∈ G, (snap n).w S) atTop (nhds 0) := by
    by_cases hGe : G = ∅
    · simp [hGe]
    · have hGne : G.Nonempty := Finset.nonempty_iff_ne_empty.mpr hGe
      let Mval := G.sup' hGne (fun S => ∑ i ∈ U, c i * C.vertex S i)
      let η := 1 - Mval
      have hη : 0 < η := by
        dsimp [η, Mval]
        have ⟨S0, hS0, hS0_eq⟩ := Finset.exists_mem_eq_sup' hGne
          (fun S => ∑ i ∈ U, c i * C.vertex S i)
        rw [hS0_eq]
        simp only [G, F, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hS0
        have hle := hsupp S0 hS0.1
        have hne := hS0.2 hS0.1
        linarith [lt_of_le_of_ne hle hne]
      -- Bound c^T λ^{(n)} using flow balance
      let K : ℝ := Finset.univ.sup' Finset.univ_nonempty
        (fun S : Finset (Fin N) => |∑ i ∈ U, c i * C.vertex S i - 1|)
      have hbound : ∀ n, η * (∑ S ∈ G, (snap n).w S) ≤
          (1 - ∑ i ∈ U, c i * lamSeq n i) + K * (∑ S ∈ H, (snap n).w S) := by
        intro n
        have hfb : ∑ i ∈ U, c i * lamSeq n i =
            ∑ S : Finset (Fin N), (snap n).w S * (∑ i ∈ U, c i * C.vertex S i) := by
          simp_rw [(snap n).flow_balance, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro S _
          apply Finset.sum_congr rfl; intro i _; ring
        have h1 : 1 - ∑ i ∈ U, c i * lamSeq n i =
            ∑ S : Finset (Fin N), (snap n).w S * (1 - ∑ i ∈ U, c i * C.vertex S i) := by
          conv_lhs => rw [hfb, ← (snap n).w_sum_one]
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro S _; ring
        rw [h1]
        have hdecomp : ∑ S : Finset (Fin N), (snap n).w S * (1 - ∑ i ∈ U, c i * C.vertex S i) =
            (∑ S ∈ F, (snap n).w S * (1 - ∑ i ∈ U, c i * C.vertex S i)) +
            (∑ S ∈ G, (snap n).w S * (1 - ∑ i ∈ U, c i * C.vertex S i)) +
            (∑ S ∈ H, (snap n).w S * (1 - ∑ i ∈ U, c i * C.vertex S i)) := by
          have hFG : Disjoint F G := by
            rw [Finset.disjoint_left]; intro S h1 h2
            simp only [G, Finset.mem_filter] at h2; exact h2.2.2 h1
          have hFGH : Disjoint (F ∪ G) H := by
            rw [Finset.disjoint_left]; intro S h1 h2
            simp only [F, G, H, Finset.mem_union, Finset.mem_filter] at h1 h2
            rcases h1 with h1 | h1 <;> exact h2.2 h1.2.1
          rw [← Finset.sum_union hFG, ← Finset.sum_union hFGH]
          congr 1; ext S
          simp only [F, G, H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hSU : S ⊆ U <;> by_cases hEq : ∑ i ∈ U, c i * C.vertex S i = 1 <;>
            simp [hSU, hEq]
        rw [hdecomp]
        have hF0 : ∑ S ∈ F, (snap n).w S * (1 - ∑ i ∈ U, c i * C.vertex S i) = 0 := by
          apply Finset.sum_eq_zero; intro S hS
          simp only [F, Finset.mem_filter] at hS
          rw [hS.2.2, sub_self, mul_zero]
        have hGle : η * (∑ S ∈ G, (snap n).w S) ≤
            ∑ S ∈ G, (snap n).w S * (1 - ∑ i ∈ U, c i * C.vertex S i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro S hS
          have hle : ∑ i ∈ U, c i * C.vertex S i ≤ Mval :=
            Finset.le_sup' (fun S => ∑ i ∈ U, c i * C.vertex S i) hS
          have hw := (snap n).w_nonneg S
          dsimp [η]; nlinarith
        have hHle : -(K * (∑ S ∈ H, (snap n).w S)) ≤
            ∑ S ∈ H, (snap n).w S * (1 - ∑ i ∈ U, c i * C.vertex S i) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          apply Finset.sum_le_sum
          intro S _
          have hK : |∑ i ∈ U, c i * C.vertex S i - 1| ≤ K :=
            Finset.le_sup' (fun S : Finset (Fin N) => |∑ i ∈ U, c i * C.vertex S i - 1|)
              (Finset.mem_univ S)
          have hlow : -K ≤ 1 - ∑ i ∈ U, c i * C.vertex S i := by
            have := (abs_le.mp hK).2; linarith
          have hw := (snap n).w_nonneg S
          nlinarith
        linarith
      -- Squeeze to 0
      apply squeeze_zero
      · intro n; exact Finset.sum_nonneg fun S _ => (snap n).w_nonneg S
      · intro n
        exact (le_div_iff₀' hη).mpr (hbound n)
      · have hlim1 : Tendsto (fun n => 1 - ∑ i ∈ U, c i * lamSeq n i) atTop (nhds 0) := by
          have h1 : Tendsto (fun n => ∑ i ∈ U, c i * lamSeq n i) atTop
              (nhds (∑ i ∈ U, c i * lamStar i)) := by
            apply tendsto_finset_sum'
            intro i _
            exact tendsto_const_nhds.mul ((tendsto_pi_nhds.mp hlam_tend) i)
          rw [hface_eq] at h1
          have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub h1
          simpa using hsub
        have hlim2 : Tendsto (fun n => K * ∑ S ∈ H, (snap n).w S) atTop (nhds 0) := by
          simpa using tendsto_const_nhds.mul hoffU
        have hlim := (hlim1.add hlim2).div_const η
        simpa using hlim
  simp_rw [hsplit]
  simpa using hG_tend.add hoffU

/-- Summing `prob_T11 + prob_T10 + prob_T01 + prob_T00` gives `π00 + π10 + π01 + π11 = 1`. -/
lemma snapshot_pi_sum_one {N : ℕ} {C : MprChannel N} {p lam : Fin N → ℝ}
    (snap : StationaryAlohaSnapshot C p lam) {j k : Fin N} (hjk : j ≠ k) :
    snap.pi00 j k + snap.pi10 j k + snap.pi01 j k + snap.pi11 j k = 1 := by
  have h1 := snap.prob_T11 j k hjk
  have h2 := snap.prob_T10 j k hjk
  have h3 := snap.prob_T01 j k hjk
  have h4 := snap.prob_T00 j k hjk
  have htot :
      (∑ S ∈ Finset.univ.filter (fun S => j ∈ S ∧ k ∈ S), snap.w S) +
      (∑ S ∈ Finset.univ.filter (fun S => j ∈ S ∧ k ∉ S), snap.w S) +
      (∑ S ∈ Finset.univ.filter (fun S => j ∉ S ∧ k ∈ S), snap.w S) +
      (∑ S ∈ Finset.univ.filter (fun S => j ∉ S ∧ k ∉ S), snap.w S) =
      ∑ S : Finset (Fin N), snap.w S := by
    have h12 : Disjoint (Finset.univ.filter (fun S : Finset (Fin N) => j ∈ S ∧ k ∈ S))
        (Finset.univ.filter (fun S : Finset (Fin N) => j ∈ S ∧ k ∉ S)) := by
      rw [Finset.disjoint_left]; intro S ha hb; simp only [Finset.mem_filter] at ha hb
      exact hb.2.2 ha.2.2
    have h34 : Disjoint (Finset.univ.filter (fun S : Finset (Fin N) => j ∉ S ∧ k ∈ S))
        (Finset.univ.filter (fun S : Finset (Fin N) => j ∉ S ∧ k ∉ S)) := by
      rw [Finset.disjoint_left]; intro S ha hb; simp only [Finset.mem_filter] at ha hb
      exact hb.2.2 ha.2.2
    have h1234 : Disjoint
        (Finset.univ.filter (fun S : Finset (Fin N) => j ∈ S ∧ k ∈ S) ∪
         Finset.univ.filter (fun S : Finset (Fin N) => j ∈ S ∧ k ∉ S))
        (Finset.univ.filter (fun S : Finset (Fin N) => j ∉ S ∧ k ∈ S) ∪
         Finset.univ.filter (fun S : Finset (Fin N) => j ∉ S ∧ k ∉ S)) := by
      rw [Finset.disjoint_left]; intro S ha hb
      simp only [Finset.mem_union, Finset.mem_filter] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> exact hb.2.1 ha.2.1
    rw [← Finset.sum_union h12, add_assoc, ← Finset.sum_union h34, ← Finset.sum_union h1234]
    congr 1; ext S
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases hj : j ∈ S <;> by_cases hk : k ∈ S <;> simp [hj, hk]
  rw [h1, h2, h3, h4, snap.w_sum_one] at htot
  linarith

/-- For `N ≥ 2`, `∑_{S ∋ i} w_S ≤ p_i` in any stationary snapshot. -/
lemma snapshot_prob_mem_le_p {N : ℕ} (hN : 2 ≤ N) {C : MprChannel N} {p lam : Fin N → ℝ}
    (snap : StationaryAlohaSnapshot C p lam) (hp : ∀ i, 0 ≤ p i) (i : Fin N) :
    ∑ S ∈ Finset.univ.filter (fun S => i ∈ S), snap.w S ≤ p i := by
  have ⟨k, hik⟩ : ∃ k : Fin N, i ≠ k := by
    by_cases hi0 : i = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [hi0]; intro h; simp [Fin.ext_iff] at h⟩
    · exact ⟨⟨0, by omega⟩, hi0⟩
  have hsplit : ∑ S ∈ Finset.univ.filter (fun S => i ∈ S), snap.w S =
      (∑ S ∈ Finset.univ.filter (fun S => i ∈ S ∧ k ∈ S), snap.w S) +
      (∑ S ∈ Finset.univ.filter (fun S => i ∈ S ∧ k ∉ S), snap.w S) := by
    rw [← Finset.sum_union]
    · congr 1; ext S; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hk : k ∈ S <;> simp [hk]
    · rw [Finset.disjoint_left]; intro S ha hb; simp only [Finset.mem_filter] at ha hb
      exact hb.2.2 ha.2.2
  rw [hsplit, snap.prob_T11 i k hik, snap.prob_T10 i k hik]
  have hsum := snapshot_pi_sum_one snap hik
  obtain ⟨h00, _, h01, _⟩ := snap.pi_nonneg i k
  have hle : snap.pi10 i k + snap.pi11 i k ≤ 1 := by linarith
  have hfac : p i * p k * snap.pi11 i k + (p i * snap.pi10 i k + p i * (1 - p k) * snap.pi11 i k) =
      p i * (snap.pi10 i k + snap.pi11 i k) := by ring
  rw [hfac]
  nlinarith [hp i]

/-- If `λ_r^{(n)} → 0` for all `r ∉ U` and marginals are strictly positive, then
    `∑_{S ⊄ U} w_S^{(n)} → 0`. -/
theorem lemma2_outside_U_vanishes {N : ℕ} (C : MprChannel N)
    (hpos : C.StrictlyPositiveMarginals) (U : Finset (Fin N))
    (lamSeq : ℕ → Fin N → ℝ) (lamStar : Fin N → ℝ)
    (pSeq : ℕ → Fin N → ℝ)
    (snap : ∀ n, StationaryAlohaSnapshot C (pSeq n) (lamSeq n))
    (hlam_tend : Tendsto lamSeq atTop (nhds lamStar))
    (hlam_zero : ∀ r, r ∉ U → lamStar r = 0) :
    Tendsto (fun n => ∑ S ∈ Finset.univ.filter (fun S => ¬ S ⊆ U), (snap n).w S)
      atTop (nhds 0) := by
  have hper_r : ∀ r, r ∉ U →
      Tendsto (fun n => ∑ S ∈ Finset.univ.filter (fun S => r ∈ S), (snap n).w S)
        atTop (nhds 0) := by
    intro r hr
    let Sr := Finset.univ.filter (fun S : Finset (Fin N) => r ∈ S)
    have hSr_ne : Sr.Nonempty := ⟨{r}, by simp [Sr]⟩
    let qmin := Sr.inf' hSr_ne (fun S => C.marginal S r)
    have hqmin : 0 < qmin := by
      obtain ⟨S0, hS0, hS0_eq⟩ := Finset.exists_mem_eq_inf' hSr_ne (fun S => C.marginal S r)
      dsimp [qmin]; rw [hS0_eq]
      exact hpos S0 r (Finset.mem_filter.mp hS0).2
    apply squeeze_zero (g := fun n => lamSeq n r / qmin)
    · intro n; exact Finset.sum_nonneg fun S _ => (snap n).w_nonneg S
    · intro n
      rw [le_div_iff₀ hqmin, Finset.sum_mul]
      calc ∑ S ∈ Sr, (snap n).w S * qmin
          ≤ ∑ S ∈ Sr, (snap n).w S * C.vertex S r := by
            apply Finset.sum_le_sum
            intro S hS
            apply mul_le_mul_of_nonneg_left _ ((snap n).w_nonneg S)
            rw [C.vertex_eq_marginal]
            exact Finset.inf'_le (fun S => C.marginal S r) hS
        _ = ∑ S : Finset (Fin N), (snap n).w S * C.vertex S r := by
            apply Finset.sum_subset (Finset.filter_subset _ _)
            intro S _ hS
            simp only [Sr, Finset.mem_filter, Finset.mem_univ, true_and] at hS
            rw [C.vertex_eq_marginal, C.marginal_eq_zero_of_not_mem hS, mul_zero]
        _ = lamSeq n r := ((snap n).flow_balance r).symm
    · have hlim := (tendsto_pi_nhds.mp hlam_tend) r
      rw [hlam_zero r hr] at hlim
      have hdiv := hlim.div_const qmin
      simpa using hdiv
  apply squeeze_zero
  · intro n; exact Finset.sum_nonneg fun S _ => (snap n).w_nonneg S
  · intro n
    have hsub : ∑ S ∈ Finset.univ.filter (fun S => ¬ S ⊆ U), (snap n).w S ≤
        ∑ r ∈ Finset.univ.filter (fun r => r ∉ U),
          ∑ S ∈ Finset.univ.filter (fun S => r ∈ S), (snap n).w S := by
      calc ∑ S ∈ Finset.univ.filter (fun S => ¬ S ⊆ U), (snap n).w S
          ≤ ∑ S ∈ Finset.univ.filter (fun S => ¬ S ⊆ U),
              ∑ r ∈ Finset.univ.filter (fun r => r ∉ U ∧ r ∈ S), (snap n).w S := by
            apply Finset.sum_le_sum
            intro S hS
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_subset] at hS
            obtain ⟨r0, hr0S, hr0U⟩ := hS
            have hmem : r0 ∈ Finset.univ.filter (fun r => r ∉ U ∧ r ∈ S) := by
              simp [hr0U, hr0S]
            exact Finset.single_le_sum (fun _ _ => (snap n).w_nonneg S) hmem
        _ = ∑ r ∈ Finset.univ.filter (fun r => r ∉ U),
              ∑ S ∈ Finset.univ.filter (fun S => ¬ S ⊆ U ∧ r ∈ S), (snap n).w S := by
            have h1 : ∀ S : Finset (Fin N),
                (if ¬ S ⊆ U then ∑ r : Fin N, if r ∉ U ∧ r ∈ S then (snap n).w S else 0 else 0) =
                ∑ r : Fin N, if ¬ S ⊆ U ∧ r ∉ U ∧ r ∈ S then (snap n).w S else 0 := by
              intro S
              by_cases hSU : ¬ S ⊆ U
              · simp [hSU]
              · simp [hSU]
            have h2 : ∀ r : Fin N,
                (if r ∉ U then ∑ S : Finset (Fin N), if ¬ S ⊆ U ∧ r ∈ S then (snap n).w S else 0 else 0) =
                ∑ S : Finset (Fin N), if ¬ S ⊆ U ∧ r ∉ U ∧ r ∈ S then (snap n).w S else 0 := by
              intro r
              by_cases hrU : r ∉ U
              · simp [hrU]
              · simp [hrU]
            simp_rw [Finset.sum_filter, h1, h2]
            exact Finset.sum_comm
        _ ≤ ∑ r ∈ Finset.univ.filter (fun r => r ∉ U),
              ∑ S ∈ Finset.univ.filter (fun S => r ∈ S), (snap n).w S := by
            apply Finset.sum_le_sum
            intro r _
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro S hS; simp only [Finset.mem_filter] at hS ⊢; exact ⟨hS.1, hS.2.2⟩
            · intro S _ _; exact (snap n).w_nonneg S
    exact hsub
  · have hsum := tendsto_finset_sum' (Finset.univ.filter (fun r => r ∉ U)) fun r hr =>
      hper_r r (Finset.mem_filter.mp hr).2
    simpa using hsum

/-- **Lemma 2, Part 2 (Type I — Mandatory all-active vertex `U ∈ F` on subsystem `U`):**
    Applies to any `U ⊆ M` (including `U = Finset.univ` for Lemma 2(2) and proper `U`
    for Theorem 4's induction). -/
theorem lemma2_typeI_subsystem {N : ℕ} (hN : 2 ≤ N) (C : MprChannel N)
    (hpos : C.StrictlyPositiveMarginals) (hmono : C.InterferenceMonotone)
    (U : Finset (Fin N)) (c : Fin N → ℝ)
    (hsupp : ∀ S : Finset (Fin N), S ⊆ U → (∑ i ∈ U, c i * C.vertex S i) ≤ 1)
    (lamSeq : ℕ → Fin N → ℝ) (lamStar : Fin N → ℝ)
    (pSeq : ℕ → Fin N → ℝ)
    (snap : ∀ n, StationaryAlohaSnapshot C (pSeq n) (lamSeq n))
    (rhoPosLim : Fin N → ℝ)
    (hlam_tend : Tendsto lamSeq atTop (nhds lamStar))
    (hlam_pos : ∀ i ∈ U, 0 < lamStar i)
    (hlam_zero : ∀ r, r ∉ U → lamStar r = 0)
    (hp_bound : ∀ n i, pSeq n i ∈ Set.Icc (0 : ℝ) 1)
    (hrho_pos : ∀ i ∈ U, 0 < rhoPosLim i ∧
      Tendsto (fun n => (snap n).rhoPos i) atTop (nhds (rhoPosLim i)))
    (hface_eq : ∑ i ∈ U, c i * lamStar i = 1) :
    let F := Finset.univ.filter (fun S : Finset (Fin N) => S ⊆ U ∧ ∑ i ∈ U, c i * C.vertex S i = 1)
    Tendsto (fun n => ∑ S ∈ Finset.univ.filter (fun S => S ∉ F), (snap n).w S) atTop (nhds 0) ∧
    U ∈ F := by
  intro F
  have hoffU := lemma2_outside_U_vanishes C hpos U lamSeq lamStar pSeq snap hlam_tend hlam_zero
  have hoffF := lemma2_off_face_vanishes C U c hsupp lamSeq lamStar pSeq snap
    hlam_tend hface_eq hoffU
  refine ⟨hoffF, ?_⟩
  by_contra hU_not
  -- Show p_i^{(n)} ≥ λ_i^{(n)} / q_{i|{i}} for all n, i
  have hp_lb : ∀ n i, lamSeq n i / C.marginal {i} i ≤ pSeq n i := by
    intro n i
    have hqi : 0 < C.marginal {i} i := hpos {i} i (Finset.mem_singleton_self i)
    rw [div_le_iff₀ hqi, (snap n).flow_balance i]
    calc ∑ S : Finset (Fin N), (snap n).w S * C.vertex S i
        = ∑ S ∈ Finset.univ.filter (fun S => i ∈ S), (snap n).w S * C.vertex S i := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro S _ hS
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
          rw [C.vertex_eq_marginal, C.marginal_eq_zero_of_not_mem hS, mul_zero]
      _ ≤ ∑ S ∈ Finset.univ.filter (fun S => i ∈ S), (snap n).w S * C.marginal {i} i := by
          apply Finset.sum_le_sum
          intro S hS
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
          apply mul_le_mul_of_nonneg_left _ ((snap n).w_nonneg S)
          rw [C.vertex_eq_marginal]
          exact hmono (Finset.singleton_subset_iff.mpr hS) i (Finset.mem_singleton_self i)
      _ = (∑ S ∈ Finset.univ.filter (fun S => i ∈ S), (snap n).w S) * C.marginal {i} i := by
          rw [← Finset.sum_mul]
      _ ≤ pSeq n i * C.marginal {i} i := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt hqi)
          exact snapshot_prob_mem_le_p hN (snap n) (fun j => (hp_bound n j).1) i
  -- Bound ∏_{i ∈ U} (λ_i^{(n)} / q_{i|{i}} * rhoPos_i) ≤ ∑_{S ⊇ U} w_S ≤ w_U + ∑_{S ⊄ U} w_S
  have hprod_lb : ∀ n,
      (∏ i ∈ U, (lamSeq n i / C.marginal {i} i) * (snap n).rhoPos i) ≤
      (snap n).w U + ∑ S ∈ Finset.univ.filter (fun S => ¬ S ⊆ U), (snap n).w S := by
    intro n
    have h1 : (∏ i ∈ U, (lamSeq n i / C.marginal {i} i) * (snap n).rhoPos i) ≤
        ∏ i ∈ U, pSeq n i * (snap n).rhoPos i := by
      apply finset_prod_le_prod U
      · intro i _
        have hlam_nn : 0 ≤ lamSeq n i := by
          rw [(snap n).flow_balance i]
          exact Finset.sum_nonneg fun S _ => mul_nonneg ((snap n).w_nonneg S) (C.vertex_nonneg S i)
        exact mul_nonneg (div_nonneg hlam_nn (le_of_lt (hpos {i} i (Finset.mem_singleton_self i))))
          ((snap n).rhoPos_nonneg i)
      · intro i _
        exact mul_le_mul_of_nonneg_right (hp_lb n i) ((snap n).rhoPos_nonneg i)
    have h2 := (snap n).subset_active_lb U
    have h3 : ∑ S ∈ Finset.univ.filter (fun S => U ⊆ S), (snap n).w S ≤
        (snap n).w U + ∑ S ∈ Finset.univ.filter (fun S => ¬ S ⊆ U), (snap n).w S := by
      have hsub : Finset.univ.filter (fun S => U ⊆ S) ⊆
          insert U (Finset.univ.filter (fun S => ¬ S ⊆ U)) := by
        intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hS ⊢
        by_cases hSU : S ⊆ U
        · exact Or.inl (Finset.Subset.antisymm hSU hS)
        · exact Or.inr hSU
      calc ∑ S ∈ Finset.univ.filter (fun S => U ⊆ S), (snap n).w S
          ≤ ∑ S ∈ insert U (Finset.univ.filter (fun S => ¬ S ⊆ U)), (snap n).w S :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun S _ _ => (snap n).w_nonneg S)
        _ = (snap n).w U + ∑ S ∈ Finset.univ.filter (fun S => ¬ S ⊆ U), (snap n).w S := by
            rw [Finset.sum_insert]
            simp
    linarith
  -- Meanwhile w_U ≤ ∑_{S ∉ F} w_S → 0, contradicting positive limit of the LHS product
  have hRHS_tend : Tendsto (fun n =>
      (snap n).w U + ∑ S ∈ Finset.univ.filter (fun S => ¬ S ⊆ U), (snap n).w S) atTop (nhds 0) := by
    have hwU_tend : Tendsto (fun n => (snap n).w U) atTop (nhds 0) := by
      apply squeeze_zero (fun n => (snap n).w_nonneg U) _ hoffF
      intro n
      exact Finset.single_le_sum (fun S _ => (snap n).w_nonneg S)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hU_not⟩)
    simpa using hwU_tend.add hoffU
  have hLHS_tend : Tendsto (fun n =>
      ∏ i ∈ U, (lamSeq n i / C.marginal {i} i) * (snap n).rhoPos i) atTop
      (nhds (∏ i ∈ U, (lamStar i / C.marginal {i} i) * rhoPosLim i)) := by
    apply tendsto_finset_prod'
    intro i hi
    exact (((tendsto_pi_nhds.mp hlam_tend) i).div_const (C.marginal {i} i)).mul (hrho_pos i hi).2
  have hlim_le : (∏ i ∈ U, (lamStar i / C.marginal {i} i) * rhoPosLim i) ≤ 0 :=
    le_of_tendsto_of_tendsto hLHS_tend hRHS_tend (Eventually.of_forall hprod_lb)
  have hlim_pos : 0 < ∏ i ∈ U, (lamStar i / C.marginal {i} i) * rhoPosLim i := by
    apply Finset.prod_pos
    intro i hi
    exact mul_pos (div_pos (hlam_pos i hi) (hpos {i} i (Finset.mem_singleton_self i)))
      (hrho_pos i hi).1
  linarith

/-- **Lemma 2, Part 3 (Type II — No perfectly synchronized pair `(j, k)`):**
    If distinct `j, k ∈ U` satisfy `∀ S ∈ F, (j ∈ S ↔ k ∈ S)`, then no limit point `wStar`
    of `(snap n).w` puts positive weight on both `{S ∈ F : j ∈ S ∧ k ∈ S}` and
    `{S ∈ F : j ∉ S ∧ k ∉ S}`. -/
theorem lemma2_typeII_no_sync_pair {N : ℕ} (C : MprChannel N)
    (F : Finset (Finset (Fin N))) (j k : Fin N) (hjk : j ≠ k)
    (hsync : ∀ S ∈ F, j ∈ S ↔ k ∈ S)
    (lamSeq : ℕ → Fin N → ℝ) (pSeq : ℕ → Fin N → ℝ)
    (snap : ∀ n, StationaryAlohaSnapshot C (pSeq n) (lamSeq n))
    (rhoPosJ rhoZeroK : ℝ) (hrhoPosJ : 0 < rhoPosJ) (hrhoZeroK : 0 < rhoZeroK)
    (hrhoPosJ_tend : Tendsto (fun n => (snap n).rhoPos j) atTop (nhds rhoPosJ))
    (hrhoZeroK_tend : Tendsto (fun n => (snap n).rhoZero k) atTop (nhds rhoZeroK))
    (hp_bound : ∀ n i, pSeq n i ∈ Set.Icc (0 : ℝ) 1)
    (hoffF : Tendsto (fun n => ∑ S ∈ Finset.univ.filter (fun S => S ∉ F), (snap n).w S)
      atTop (nhds 0))
    (wStar : Finset (Fin N) → ℝ)
    (hw_tend : Tendsto (fun n => (snap n).w) atTop (nhds wStar))
    (hc1 : 0 < ∑ S ∈ F.filter (fun S => j ∈ S ∧ k ∈ S), wStar S)
    (hc0 : 0 < ∑ S ∈ F.filter (fun S => j ∉ S ∧ k ∉ S), wStar S) : False := by
  set c1 := ∑ S ∈ F.filter (fun S => j ∈ S ∧ k ∈ S), wStar S
  set c0 := ∑ S ∈ F.filter (fun S => j ∉ S ∧ k ∉ S), wStar S
  -- Step 1: P(T_j ≠ T_k) → 0 since j ∈ S ↔ k ∈ S on F
  have hT10_tend : Tendsto (fun n =>
      ∑ S ∈ Finset.univ.filter (fun S => j ∈ S ∧ k ∉ S), (snap n).w S) atTop (nhds 0) := by
    apply squeeze_zero (fun n => Finset.sum_nonneg fun S _ => (snap n).w_nonneg S) _ hoffF
    intro n
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      intro hSF; exact hS.2 ((hsync S hSF).mp hS.1)
    · intro S _ _; exact (snap n).w_nonneg S
  have hT01_tend : Tendsto (fun n =>
      ∑ S ∈ Finset.univ.filter (fun S => j ∉ S ∧ k ∈ S), (snap n).w S) atTop (nhds 0) := by
    apply squeeze_zero (fun n => Finset.sum_nonneg fun S _ => (snap n).w_nonneg S) _ hoffF
    intro n
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      intro hSF; exact hS.1 ((hsync S hSF).mpr hS.2)
    · intro S _ _; exact (snap n).w_nonneg S
  -- Step 2: wStar vanishes outside F, so P(T11) → c1 and P(T00) → c0
  have hwStar_out : ∀ S, S ∉ F → wStar S = 0 := by
    intro S hSF
    have h1 : Tendsto (fun n => (snap n).w S) atTop (nhds (wStar S)) :=
      (tendsto_pi_nhds.mp hw_tend) S
    have h2 : Tendsto (fun n => (snap n).w S) atTop (nhds 0) := by
      apply squeeze_zero (fun n => (snap n).w_nonneg S) _ hoffF
      intro n
      exact Finset.single_le_sum (fun T _ => (snap n).w_nonneg T)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSF⟩)
    exact tendsto_nhds_unique h1 h2
  have hT11_tend : Tendsto (fun n => pSeq n j * pSeq n k * (snap n).pi11 j k)
      atTop (nhds c1) := by
    have h1 : ∀ n, pSeq n j * pSeq n k * (snap n).pi11 j k =
        ∑ S ∈ Finset.univ.filter (fun S => j ∈ S ∧ k ∈ S), (snap n).w S :=
      fun n => ((snap n).prob_T11 j k hjk).symm
    simp_rw [h1]
    have hlim : Tendsto (fun n => ∑ S ∈ Finset.univ.filter (fun S => j ∈ S ∧ k ∈ S), (snap n).w S)
        atTop (nhds (∑ S ∈ Finset.univ.filter (fun S => j ∈ S ∧ k ∈ S), wStar S)) :=
      tendsto_finset_sum' _ fun S _ => (tendsto_pi_nhds.mp hw_tend) S
    have heq : ∑ S ∈ Finset.univ.filter (fun S => j ∈ S ∧ k ∈ S), wStar S = c1 := by
      symm
      apply Finset.sum_subset
      · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢; exact hS.2
      · intro S hS hSF
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hSF
        exact hwStar_out S (fun h => hSF ⟨h, hS⟩)
    rwa [heq] at hlim
  have hT00_tend : Tendsto (fun n =>
      (snap n).pi00 j k + (1 - pSeq n j) * (snap n).pi10 j k +
      (1 - pSeq n k) * (snap n).pi01 j k + (1 - pSeq n j) * (1 - pSeq n k) * (snap n).pi11 j k)
      atTop (nhds c0) := by
    have h1 : ∀ n, (snap n).pi00 j k + (1 - pSeq n j) * (snap n).pi10 j k +
        (1 - pSeq n k) * (snap n).pi01 j k + (1 - pSeq n j) * (1 - pSeq n k) * (snap n).pi11 j k =
        ∑ S ∈ Finset.univ.filter (fun S => j ∉ S ∧ k ∉ S), (snap n).w S :=
      fun n => ((snap n).prob_T00 j k hjk).symm
    simp_rw [h1]
    have hlim : Tendsto (fun n => ∑ S ∈ Finset.univ.filter (fun S => j ∉ S ∧ k ∉ S), (snap n).w S)
        atTop (nhds (∑ S ∈ Finset.univ.filter (fun S => j ∉ S ∧ k ∉ S), wStar S)) :=
      tendsto_finset_sum' _ fun S _ => (tendsto_pi_nhds.mp hw_tend) S
    have heq : ∑ S ∈ Finset.univ.filter (fun S => j ∉ S ∧ k ∉ S), wStar S = c0 := by
      symm
      apply Finset.sum_subset
      · intro S hS; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢; exact hS.2
      · intro S hS hSF
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS hSF
        exact hwStar_out S (fun h => hSF ⟨h, hS⟩)
    rwa [heq] at hlim
  -- Step 3: p_j^{(n)} → 1 and p_k^{(n)} → 1
  have h1mpk_tend : Tendsto (fun n => 1 - pSeq n k) atTop (nhds 0) := by
    have hnum_tend : Tendsto (fun n => pSeq n j * (1 - pSeq n k) * (snap n).pi11 j k)
        atTop (nhds 0) := by
      apply squeeze_zero
        (g := fun n => ∑ S ∈ Finset.univ.filter (fun S => j ∈ S ∧ k ∉ S), (snap n).w S)
      · intro n
        obtain ⟨_, _, _, h11⟩ := (snap n).pi_nonneg j k
        exact mul_nonneg (mul_nonneg (hp_bound n j).1 (sub_nonneg.mpr (hp_bound n k).2)) h11
      · intro n
        rw [(snap n).prob_T10 j k hjk]
        obtain ⟨_, h10, _, _⟩ := (snap n).pi_nonneg j k
        linarith [mul_nonneg (hp_bound n j).1 h10]
      · exact hT10_tend
    have hdiv := hnum_tend.div hT11_tend (ne_of_gt hc1)
    rw [zero_div] at hdiv
    have hev : ∀ᶠ n in atTop, 0 < pSeq n j * pSeq n k * (snap n).pi11 j k :=
      hT11_tend.eventually (lt_mem_nhds hc1)
    apply squeeze_zero' (Eventually.of_forall fun n => sub_nonneg.mpr (hp_bound n k).2)
      (hev.mono fun n hn => ?_) hdiv
    have hpk_le : pSeq n k ≤ 1 := (hp_bound n k).2
    have hpk_pos : 0 < pSeq n k := by
      by_contra hle; push_neg at hle
      have h0 : pSeq n k = 0 := le_antisymm hle (hp_bound n k).1
      rw [h0, mul_zero, zero_mul] at hn; exact lt_irrefl 0 hn
    have hpj11_pos : 0 < pSeq n j * (snap n).pi11 j k := by nlinarith
    have hfrac : pSeq n j * (1 - pSeq n k) * (snap n).pi11 j k /
        (pSeq n j * pSeq n k * (snap n).pi11 j k) = (1 - pSeq n k) / pSeq n k := by
      have h1 : pSeq n j ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hpj11_pos; exact lt_irrefl 0 hpj11_pos
      have h2 : (snap n).pi11 j k ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hpj11_pos; exact lt_irrefl 0 hpj11_pos
      have h3 : pSeq n k ≠ 0 := ne_of_gt hpk_pos
      field_simp [h1, h2, h3]
    simp only [Pi.div_apply]
    rw [hfrac, le_div_iff₀ hpk_pos]
    nlinarith
  have h1mpj_tend : Tendsto (fun n => 1 - pSeq n j) atTop (nhds 0) := by
    have hnum_tend : Tendsto (fun n => (1 - pSeq n j) * pSeq n k * (snap n).pi11 j k)
        atTop (nhds 0) := by
      apply squeeze_zero
        (g := fun n => ∑ S ∈ Finset.univ.filter (fun S => j ∉ S ∧ k ∈ S), (snap n).w S)
      · intro n
        obtain ⟨_, _, _, h11⟩ := (snap n).pi_nonneg j k
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hp_bound n j).2) (hp_bound n k).1) h11
      · intro n
        rw [(snap n).prob_T01 j k hjk]
        obtain ⟨_, _, h01, _⟩ := (snap n).pi_nonneg j k
        linarith [mul_nonneg (hp_bound n k).1 h01]
      · exact hT01_tend
    have hdiv := hnum_tend.div hT11_tend (ne_of_gt hc1)
    rw [zero_div] at hdiv
    have hev : ∀ᶠ n in atTop, 0 < pSeq n j * pSeq n k * (snap n).pi11 j k :=
      hT11_tend.eventually (lt_mem_nhds hc1)
    apply squeeze_zero' (Eventually.of_forall fun n => sub_nonneg.mpr (hp_bound n j).2)
      (hev.mono fun n hn => ?_) hdiv
    have hpj_le : pSeq n j ≤ 1 := (hp_bound n j).2
    have hpj_pos : 0 < pSeq n j := by
      by_contra hle; push_neg at hle
      have h0 : pSeq n j = 0 := le_antisymm hle (hp_bound n j).1
      rw [h0, zero_mul, zero_mul] at hn; exact lt_irrefl 0 hn
    have hpk11_pos : 0 < pSeq n k * (snap n).pi11 j k := by nlinarith
    have hfrac : (1 - pSeq n j) * pSeq n k * (snap n).pi11 j k /
        (pSeq n j * pSeq n k * (snap n).pi11 j k) = (1 - pSeq n j) / pSeq n j := by
      have h1 : pSeq n k ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hpk11_pos; exact lt_irrefl 0 hpk11_pos
      have h2 : (snap n).pi11 j k ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hpk11_pos; exact lt_irrefl 0 hpk11_pos
      have h3 : pSeq n j ≠ 0 := ne_of_gt hpj_pos
      field_simp [h1, h2, h3]
    simp only [Pi.div_apply]
    rw [hfrac, le_div_iff₀ hpj_pos]
    nlinarith
  have hpj_tend : Tendsto (fun n => pSeq n j) atTop (nhds 1) := by
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub h1mpj_tend
    simpa using h1
  -- Step 4: π00 → c0
  have hpi00_tend : Tendsto (fun n => (snap n).pi00 j k) atTop (nhds c0) := by
    have hrem_tend : Tendsto (fun n =>
        (1 - pSeq n j) * (snap n).pi10 j k +
        (1 - pSeq n k) * (snap n).pi01 j k +
        (1 - pSeq n j) * (1 - pSeq n k) * (snap n).pi11 j k) atTop (nhds 0) := by
      apply squeeze_zero
        (g := fun n => (1 - pSeq n j) + (1 - pSeq n k) + (1 - pSeq n j) * (1 - pSeq n k))
      · intro n
        obtain ⟨_, h10, h01, h11⟩ := (snap n).pi_nonneg j k
        have hj := (hp_bound n j).2; have hk := (hp_bound n k).2
        nlinarith [mul_nonneg (show 0 ≤ 1 - pSeq n j by linarith) h10,
          mul_nonneg (show 0 ≤ 1 - pSeq n k by linarith) h01,
          mul_nonneg (mul_nonneg (show 0 ≤ 1 - pSeq n j by linarith)
            (show 0 ≤ 1 - pSeq n k by linarith)) h11]
      · intro n
        have hsum := snapshot_pi_sum_one (snap n) hjk
        obtain ⟨h00, h10, h01, h11⟩ := (snap n).pi_nonneg j k
        have hj1 := (hp_bound n j).2; have hk1 := (hp_bound n k).2
        have h10_le : (snap n).pi10 j k ≤ 1 := by linarith
        have h01_le : (snap n).pi01 j k ≤ 1 := by linarith
        have h11_le : (snap n).pi11 j k ≤ 1 := by linarith
        nlinarith [mul_nonneg (show 0 ≤ 1 - pSeq n j by linarith) (show 0 ≤ 1 - pSeq n k by linarith)]
      · have h := (h1mpj_tend.add h1mpk_tend).add (h1mpj_tend.mul h1mpk_tend)
        simpa using h
    have hsub := hT00_tend.sub hrem_tend
    simpa [sub_zero] using hsub
  -- Step 5: Contradiction via one_step_10: p_j * pi10 ≥ p_j * pi00 * rhoPos_j * rhoZero_k → c0 * ρ_j^+ * ρ_k^0 > 0
  have hlb_tend : Tendsto (fun n =>
      pSeq n j * ((snap n).pi00 j k * (snap n).rhoPos j * (snap n).rhoZero k))
      atTop (nhds (1 * (c0 * rhoPosJ * rhoZeroK))) :=
    hpj_tend.mul ((hpi00_tend.mul hrhoPosJ_tend).mul hrhoZeroK_tend)
  have hlb_le : ∀ n,
      pSeq n j * ((snap n).pi00 j k * (snap n).rhoPos j * (snap n).rhoZero k) ≤
      ∑ S ∈ Finset.univ.filter (fun S => j ∈ S ∧ k ∉ S), (snap n).w S := by
    intro n
    rw [(snap n).prob_T10 j k hjk]
    obtain ⟨_, _, _, h11⟩ := (snap n).pi_nonneg j k
    have h1 := (snap n).one_step_10 j k hjk
    have h2 : 0 ≤ pSeq n j * (1 - pSeq n k) * (snap n).pi11 j k :=
      mul_nonneg (mul_nonneg (hp_bound n j).1 (by linarith [(hp_bound n k).2])) h11
    nlinarith [mul_le_mul_of_nonneg_left h1 (hp_bound n j).1]
  have hcontr := le_of_tendsto_of_tendsto hlb_tend hT10_tend (Eventually.of_forall hlb_le)
  have hpos : 0 < 1 * (c0 * rhoPosJ * rhoZeroK) := by positivity
  linarith

/-- **Lemma 2, Part 3 Corollary (`λ* ∉ S_ALOHA`):**
    If `λ* ∈ (0, 1)^U` (and `0` outside `U`), `c^T λ ≤ 1` supports `C^{(U)}` with active face
    `F`, distinct `j, k ∈ U` satisfy `(j ∈ S ↔ k ∈ S)` on `F`, and EVERY probability vector `w`
    on `F` representing `λ* = ∑_{S ∈ F} w_S v(S)` puts positive weight on both
    `{S ∈ F : j, k ∈ S}` and `{S ∈ F : j, k ∉ S}`, then `λ* ∉ S_ALOHA`. -/
theorem lemma2_typeII_not_mem_stabUnion {N : ℕ} (C : MprChannel N) (hA : AlohaStabilityInput)
    (hpos : C.StrictlyPositiveMarginals) (U : Finset (Fin N)) (c : Fin N → ℝ)
    (hsupp : ∀ S : Finset (Fin N), S ⊆ U → (∑ i ∈ U, c i * C.vertex S i) ≤ 1)
    (lamStar : Fin N → ℝ)
    (hlam_pos : ∀ i ∈ U, 0 < lamStar i)
    (hlam_lt1 : ∀ i ∈ U, lamStar i < 1)
    (hlam_zero : ∀ r, r ∉ U → lamStar r = 0)
    (hface_eq : ∑ i ∈ U, c i * lamStar i = 1)
    (j k : Fin N) (hj : j ∈ U) (hk : k ∈ U) (hjk : j ≠ k)
    (hsync : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin N) =>
        S ⊆ U ∧ ∑ i ∈ U, c i * C.vertex S i = 1), j ∈ S ↔ k ∈ S)
    (hrep : ∀ w : Finset (Fin N) → ℝ,
      (∀ S, 0 ≤ w S) →
      (∑ S : Finset (Fin N), w S = 1) →
      (∀ S, S ∉ Finset.univ.filter (fun S : Finset (Fin N) =>
          S ⊆ U ∧ ∑ i ∈ U, c i * C.vertex S i = 1) → w S = 0) →
      (∀ i : Fin N, lamStar i = ∑ S : Finset (Fin N), w S * C.vertex S i) →
      0 < (∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin N) =>
          S ⊆ U ∧ ∑ i ∈ U, c i * C.vertex S i = 1)).filter (fun S => j ∈ S ∧ k ∈ S), w S) ∧
      0 < (∑ S ∈ (Finset.univ.filter (fun S : Finset (Fin N) =>
          S ⊆ U ∧ ∑ i ∈ U, c i * C.vertex S i = 1)).filter (fun S => j ∉ S ∧ k ∉ S), w S)) :
    lamStar ∉ hA.stabUnion C := by
  intro hmem
  set F := Finset.univ.filter (fun S : Finset (Fin N) =>
    S ⊆ U ∧ ∑ i ∈ U, c i * C.vertex S i = 1)
  obtain ⟨lamSeq, pSeq, snap, rhoPosLim, rhoZeroLim, hlam_tend, hp_bound, hrhoPos, hrhoZero⟩ :=
    hA.stationary_seq_of_mem C U lamStar hmem hlam_pos hlam_zero
  have hoffU := lemma2_outside_U_vanishes C hpos U lamSeq lamStar pSeq snap hlam_tend hlam_zero
  have hoffF := lemma2_off_face_vanishes C U c hsupp lamSeq lamStar pSeq snap
    hlam_tend hface_eq hoffU
  -- Compactness of [0, 1]^{2^N} gives a convergent subsequence of (snap n).w
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Finset (Fin N) => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hw_in : ∀ n, (snap n).w ∈ Set.pi Set.univ (fun _ : Finset (Fin N) => Set.Icc (0 : ℝ) 1) := by
    intro n S _
    refine ⟨(snap n).w_nonneg S, ?_⟩
    calc (snap n).w S ≤ ∑ T : Finset (Fin N), (snap n).w T :=
          Finset.single_le_sum (fun T _ => (snap n).w_nonneg T) (Finset.mem_univ S)
      _ = 1 := (snap n).w_sum_one
  obtain ⟨wStar, hwStar_in, φ, hφ_mono, hw_sub_tend⟩ := hcomp.tendsto_subseq hw_in
  have hφ_tend : Tendsto φ atTop atTop := hφ_mono.tendsto_atTop
  -- Verify wStar is a valid representation on F
  have hwStar_nn : ∀ S, 0 ≤ wStar S := fun S => (hwStar_in S (Set.mem_univ S)).1
  have hwStar_sum : ∑ S : Finset (Fin N), wStar S = 1 := by
    have h1 : Tendsto (fun n => ∑ S : Finset (Fin N), (snap (φ n)).w S) atTop
        (nhds (∑ S : Finset (Fin N), wStar S)) :=
      tendsto_finset_sum' _ fun S _ => (tendsto_pi_nhds.mp hw_sub_tend) S
    have h2 : (fun n => ∑ S : Finset (Fin N), (snap (φ n)).w S) = fun _ => 1 := by
      ext n; exact (snap (φ n)).w_sum_one
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hwStar_out : ∀ S, S ∉ F → wStar S = 0 := by
    intro S hSF
    have h1 := (tendsto_pi_nhds.mp hw_sub_tend) S
    have h2 : Tendsto (fun n => (snap (φ n)).w S) atTop (nhds 0) := by
      apply squeeze_zero (fun n => (snap (φ n)).w_nonneg S) _ (hoffF.comp hφ_tend)
      intro n
      exact Finset.single_le_sum (fun T _ => (snap (φ n)).w_nonneg T)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSF⟩)
    exact tendsto_nhds_unique h1 h2
  have hwStar_fb : ∀ i : Fin N, lamStar i = ∑ S : Finset (Fin N), wStar S * C.vertex S i := by
    intro i
    have h1 : Tendsto (fun n => lamSeq (φ n) i) atTop (nhds (lamStar i)) :=
      ((tendsto_pi_nhds.mp hlam_tend) i).comp hφ_tend
    have h2 : Tendsto (fun n => ∑ S : Finset (Fin N), (snap (φ n)).w S * C.vertex S i) atTop
        (nhds (∑ S : Finset (Fin N), wStar S * C.vertex S i)) :=
      tendsto_finset_sum' _ fun S _ => ((tendsto_pi_nhds.mp hw_sub_tend) S).mul_const _
    have heq : (fun n => lamSeq (φ n) i) =
        fun n => ∑ S : Finset (Fin N), (snap (φ n)).w S * C.vertex S i := by
      ext n; exact (snap (φ n)).flow_balance i
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  obtain ⟨hc1, hc0⟩ := hrep wStar hwStar_nn hwStar_sum hwStar_out hwStar_fb
  exact lemma2_typeII_no_sync_pair C F j k hjk hsync (lamSeq ∘ φ) (pSeq ∘ φ) (fun n => snap (φ n))
    (rhoPosLim j) (rhoZeroLim k) (hrhoPos j hj).1 (hrhoZero k hk (hlam_lt1 k hk)).1
    ((hrhoPos j hj).2.comp hφ_tend) ((hrhoZero k hk (hlam_lt1 k hk)).2.comp hφ_tend)
    (fun n => hp_bound (φ n)) (hoffF.comp hφ_tend) wStar hw_sub_tend hc1 hc0

open Lean Elab Command in
run_cmd do
  for declaration in #[
      ``isPolyhedron_convex,
      ``vertex_mem_stabUnion,
      ``theorem3_part1_conv_eq_capacity,
      ``theorem3_part2_channelI_nonconvex,
      ``lemma2_off_face_vanishes,
      ``snapshot_pi_sum_one,
      ``snapshot_prob_mem_le_p,
      ``lemma2_outside_U_vanishes,
      ``lemma2_typeI_subsystem,
      ``lemma2_typeII_no_sync_pair,
      ``lemma2_typeII_not_mem_stabUnion] do
    let extra := (← Lean.collectAxioms declaration).filter
      (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{declaration} depends on disallowed axioms {extra}"

end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

