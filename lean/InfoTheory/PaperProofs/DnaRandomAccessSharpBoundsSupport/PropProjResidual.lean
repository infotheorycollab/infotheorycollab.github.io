import InfoTheory.PaperProofs.DnaRandomAccessSharpBoundsSupport.SubspaceMobiusAndProj
import Mathlib.Order.Lattice.Nat

/-!
# Simultaneous-Recovery Projection Residual (Proposition 1, `prop:proj-residual`)

Formalizes all three parts of **Proposition 1 (`prop:proj-residual`)** of
`paper/dna-random-access-sharp-bounds/main.tex`:
1. Same-clock event equivalence `{τ_{i,j}^- < τ_i} = {τ_i = τ_j}`, innovation-chain
   representation `R_avg(P) = (1/(k(k-1))) ∑_{V < ⊤} Ψ(V) S_V`, and exact Möbius
   projection identity (eq. (22)).
2. Universal lower bound `R_avg(P) ≥ 2 (1 - W_1) / (k (k - 1))` and two-line proof of
   `T_avg(P) ≥ 2√2 - 1` at `k = 2`.
3. Asymptotic upper bound `R_avg(G_k) ≤ (1 - W_1) T*_avg + o(1)` with exact equality
   characterization (eq. (23)).
-/

noncomputable section
namespace InfoTheory.PaperProofs.DnaRandomAccessSharpBounds
open Finset BigOperators

section PropProjResidual

open Classical

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ### Part 1a: Same-Clock Event Equivalence `{τ_{i,j}^- < τ_i} ↔ {τ_i = τ_j}` -/

/-- Discrete span `U_t = span {L_0, ..., L_{t-1}}` after `t` reads. -/
def discreteSpan {k : ℕ} (L : ℕ → ProjLine F k) (t : ℕ) : Submodule F (Fin k → F) :=
  ⨆ (s : ℕ) (_ : s < t), (L s).1

omit [Fintype F] [DecidableEq F] in
lemma discreteSpan_zero {k : ℕ} (L : ℕ → ProjLine F k) : discreteSpan L 0 = ⊥ := by
  unfold discreteSpan
  simp

omit [Fintype F] [DecidableEq F] in
lemma discreteSpan_mono {k : ℕ} (L : ℕ → ProjLine F k) {s t : ℕ} (h : s ≤ t) :
    discreteSpan L s ≤ discreteSpan L t := by
  unfold discreteSpan
  exact iSup₂_le fun r hr => le_iSup₂_of_le r (lt_of_lt_of_le hr h) le_rfl

omit [Fintype F] [DecidableEq F] in
lemma discreteSpan_succ {k : ℕ} (L : ℕ → ProjLine F k) (t : ℕ) :
    discreteSpan L (t + 1) = discreteSpan L t ⊔ (L t).1 := by
  unfold discreteSpan
  apply le_antisymm
  · refine iSup₂_le fun s hs => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
    · exact (le_iSup₂_of_le (f := fun s (_ : s < t) => (L s).1) s hlt le_rfl).trans le_sup_left
    · exact le_sup_right
  · refine sup_le ?_ (le_iSup₂_of_le t (Nat.lt_succ_self t) le_rfl)
    exact iSup₂_le fun s hs => le_iSup₂_of_le s (Nat.lt_succ_of_lt hs) le_rfl

/-- Discrete recovery time `τ_i = inf {t ≥ 0 : e_i ∈ U_t}`. -/
def hitTime {k : ℕ} (L : ℕ → ProjLine F k) (i : Fin k) : ℕ :=
  sInf {t : ℕ | stdBasisVec F i ∈ discreteSpan L t}

/-- Projected discrete recovery time `τ_{i,j}^- = inf {t ≥ 0 : e_i ∈ U_t ⊔ ⟨e_j⟩}`. -/
def projHitTime {k : ℕ} (L : ℕ → ProjLine F k) (i j : Fin k) : ℕ :=
  sInf {t : ℕ | stdBasisVec F i ∈ discreteSpan L t ⊔ (stdBasisLine F j).1}

omit [Fintype F] [DecidableEq F] in
/-- **Proposition 1(1), event equivalence:**
On the common discrete read clock, `{τ_{i,j}^- < τ_i} ↔ {τ_i = τ_j}`. -/
theorem prop_proj_residual_part1_event {k : ℕ} (L : ℕ → ProjLine F k) {i j : Fin k} (_hij : i ≠ j)
    (hi : ∃ t, stdBasisVec F i ∈ discreteSpan L t)
    (hj : ∃ t, stdBasisVec F j ∈ discreteSpan L t) :
    projHitTime L i j < hitTime L i ↔ hitTime L i = hitTime L j := by
  have hmem_i : stdBasisVec F i ∈ discreteSpan L (hitTime L i) :=
    Nat.sInf_mem (show {t : ℕ | stdBasisVec F i ∈ discreteSpan L t}.Nonempty from hi)
  have hmem_j : stdBasisVec F j ∈ discreteSpan L (hitTime L j) :=
    Nat.sInf_mem (show {t : ℕ | stdBasisVec F j ∈ discreteSpan L t}.Nonempty from hj)
  have hproj_ne : Set.Nonempty {t : ℕ | stdBasisVec F i ∈ discreteSpan L t ⊔ (stdBasisLine F j).1} := by
    rcases hi with ⟨t, ht⟩
    exact ⟨t, Submodule.mem_sup_left ht⟩
  have hmem_p : stdBasisVec F i ∈ discreteSpan L (projHitTime L i j) ⊔ (stdBasisLine F j).1 :=
    Nat.sInf_mem hproj_ne
  have hnot_lt_i : ∀ t < hitTime L i, stdBasisVec F i ∉ discreteSpan L t :=
    fun t ht hmem => not_le_of_gt ht (Nat.sInf_le hmem)
  have hnot_lt_j : ∀ t < hitTime L j, stdBasisVec F j ∉ discreteSpan L t :=
    fun t ht hmem => not_le_of_gt ht (Nat.sInf_le hmem)
  constructor
  · -- Direction (→): τ_{i,j}^- < τ_i → τ_i = τ_j
    intro hlt
    set m := projHitTime L i j
    have hi_not : stdBasisVec F i ∉ discreteSpan L m := hnot_lt_i m hlt
    rcases Submodule.mem_sup.mp hmem_p with ⟨u, hu, v, hv, huv⟩
    rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    have hc : c ≠ 0 := by
      intro hc0; subst hc0; simp only [zero_smul, add_zero] at huv
      exact hi_not (huv ▸ hu)
    -- Show e_i ∈ U_t ↔ e_j ∈ U_t for all t ≥ m
    have hiff : ∀ t ≥ m, stdBasisVec F i ∈ discreteSpan L t ↔ stdBasisVec F j ∈ discreteSpan L t := by
      intro t htm
      have hu_t : u ∈ discreteSpan L t := discreteSpan_mono L htm hu
      constructor
      · intro hit
        have hce : c • stdBasisVec F j = stdBasisVec F i - u := by
          rw [← huv]; abel
        have hmem_cj : c • stdBasisVec F j ∈ discreteSpan L t := by
          rw [hce]; exact (discreteSpan L t).sub_mem hit hu_t
        have : stdBasisVec F j = c⁻¹ • (c • stdBasisVec F j) := by
          rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        rw [this]; exact (discreteSpan L t).smul_mem c⁻¹ hmem_cj
      · intro hjt
        rw [← huv]
        exact (discreteSpan L t).add_mem hu_t ((discreteSpan L t).smul_mem c hjt)
    have hj_not_m : stdBasisVec F j ∉ discreteSpan L m := by
      intro hjm; exact hi_not ((hiff m le_rfl).mpr hjm)
    have hmj : m < hitTime L j := by
      by_contra hle; push Not at hle
      exact hj_not_m (discreteSpan_mono L hle hmem_j)
    apply le_antisymm
    · exact Nat.sInf_le ((hiff (hitTime L j) (le_of_lt hmj)).mpr hmem_j)
    · exact Nat.sInf_le ((hiff (hitTime L i) (le_of_lt hlt)).mp hmem_i)
  · -- Direction (←): τ_i = τ_j → τ_{i,j}^- < τ_i
    intro heq
    set m := hitTime L i
    have hm_pos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      rw [hm0, discreteSpan_zero, Submodule.mem_bot] at hmem_i
      have := congr_fun hmem_i i; simp [stdBasisVec] at this
    have hi_prev : stdBasisVec F i ∉ discreteSpan L (m - 1) := hnot_lt_i (m - 1) (by omega)
    have hj_prev : stdBasisVec F j ∉ discreteSpan L (m - 1) := hnot_lt_j (m - 1) (by omega)
    have hsucc : discreteSpan L m = discreteSpan L (m - 1) ⊔ (L (m - 1)).1 := by
      have hm1 : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm1]
      exact discreteSpan_succ L (m - 1)
    have hmem_i' : stdBasisVec F i ∈ discreteSpan L (m - 1) ⊔ (L (m - 1)).1 := hsucc ▸ hmem_i
    have hmem_j' : stdBasisVec F j ∈ discreteSpan L (m - 1) ⊔ (L (m - 1)).1 := hsucc ▸ (heq ▸ hmem_j)
    -- Pick a nonzero generator w of the 1-dim line (L (m - 1)).1
    have hne_bot : (L (m - 1)).1 ≠ ⊥ := by
      intro h; have := (L (m - 1)).2; rw [h, finrank_bot] at this; omega
    obtain ⟨w, hwL, hw0⟩ : ∃ w ∈ (L (m - 1)).1, w ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hspan_w : Submodule.span F {w} = (L (m - 1)).1 :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwL))
        (by rw [finrank_span_singleton hw0, (L (m - 1)).2])
    rcases Submodule.mem_sup.mp hmem_i' with ⟨u1, hu1, v1, hv1, huv1⟩
    rcases Submodule.mem_sup.mp hmem_j' with ⟨u2, hu2, v2, hv2, huv2⟩
    rcases Submodule.mem_span_singleton.mp (hspan_w.symm ▸ hv1) with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp (hspan_w.symm ▸ hv2) with ⟨b, rfl⟩
    have hb : b ≠ 0 := by
      intro hb0; subst hb0; simp only [zero_smul, add_zero] at huv2
      exact hj_prev (huv2 ▸ hu2)
    -- Express e_i = (u1 - (a * b⁻¹) • u2) + (a * b⁻¹) • e_j ∈ U_{m-1} ⊔ ⟨e_j⟩
    have hcomb : stdBasisVec F i = (u1 - (a * b⁻¹) • u2) + (a * b⁻¹) • stdBasisVec F j := by
      rw [← huv1, ← huv2, smul_add, smul_smul, mul_assoc, inv_mul_cancel₀ hb, mul_one]
      abel
    have hmem_pm : stdBasisVec F i ∈ discreteSpan L (m - 1) ⊔ (stdBasisLine F j).1 := by
      rw [hcomb]
      apply Submodule.add_mem_sup
      · exact (discreteSpan L (m - 1)).sub_mem hu1 ((discreteSpan L (m - 1)).smul_mem _ hu2)
      · exact Submodule.mem_span_singleton.mpr ⟨a * b⁻¹, rfl⟩
    have hle : projHitTime L i j ≤ m - 1 := Nat.sInf_le hmem_pm
    omega

/-! ### Part 1b: Innovation-Chain and Möbius Identities for `R_avg(P)` -/

/-- Projected expected recovery time `E[τ_{i,j}^-(P)] = ∑_{V, e_i ∉ V ⊔ ⟨e_j⟩} S_V`. -/
def expTauProj {k : ℕ} (P : ProjDist F k) (i j : Fin k) : ℝ :=
  ∑ V ∈ univ.filter (fun V : Submodule F (Fin k → F) =>
    stdBasisVec F i ∉ V ⊔ (stdBasisLine F j).1), occTime P V

/-- Simultaneous-recovery count `Ψ(V) = |{(i, j) : i ≠ j, e_i ∉ V, e_i ∈ V ⊔ ⟨e_j⟩}|`. -/
def simRecCount {k : ℕ} (V : Submodule F (Fin k → F)) : ℕ :=
  ((univ ×ˢ univ).filter (fun p : Fin k × Fin k =>
    p.1 ≠ p.2 ∧ stdBasisVec F p.1 ∉ V ∧ stdBasisVec F p.1 ∈ V ⊔ (stdBasisLine F p.2).1)).card

/-- Average projection residual `R_avg(P) = (1/(k(k-1))) ∑_{i ≠ j} (E[τ_i(P)] - E[τ_{i,j}^-(P)])`. -/
def Ravg {k : ℕ} (P : ProjDist F k) : ℝ :=
  (1 / ((k : ℝ) * ((k : ℝ) - 1))) *
    ∑ i : Fin k, ∑ j ∈ univ.erase i, (expTau P i - expTauProj P i j)

/-- **Proposition 1(1), innovation-chain representation:**
`R_avg(P) = (1/(k(k-1))) ∑_{V < ⊤} Ψ(V) S_V`. -/
theorem prop_proj_residual_part1_innovation {k : ℕ} (P : ProjDist F k) :
    Ravg P = (1 / ((k : ℝ) * ((k : ℝ) - 1))) *
      ∑ V ∈ univ.filter (fun V : Submodule F (Fin k → F) => V ≠ ⊤),
        (simRecCount V : ℝ) * occTime P V := by
  unfold Ravg
  congr 1
  -- First express expTau P i - expTauProj P i j as sum over {V | e_i ∉ V ∧ e_i ∈ V ⊔ ⟨e_j⟩}
  have hdiff : ∀ i j : Fin k,
      expTau P i - expTauProj P i j =
        ∑ V ∈ univ.filter (fun V : Submodule F (Fin k → F) =>
          stdBasisVec F i ∉ V ∧ stdBasisVec F i ∈ V ⊔ (stdBasisLine F j).1), occTime P V := by
    intro i j
    unfold expTau expTauProj
    have hsub : (univ.filter fun V : Submodule F (Fin k → F) => stdBasisVec F i ∉ V ⊔ (stdBasisLine F j).1) ⊆
        (univ.filter fun V : Submodule F (Fin k → F) => stdBasisVec F i ∉ V) := by
      intro V hV
      exact mem_filter.mpr ⟨mem_univ _, fun hi => (mem_filter.mp hV).2 (Submodule.mem_sup_left hi)⟩
    rw [← sum_sdiff hsub]
    have hsdiff : (univ.filter fun V : Submodule F (Fin k → F) => stdBasisVec F i ∉ V) \
        (univ.filter fun V : Submodule F (Fin k → F) => stdBasisVec F i ∉ V ⊔ (stdBasisLine F j).1) =
        univ.filter (fun V : Submodule F (Fin k → F) =>
          stdBasisVec F i ∉ V ∧ stdBasisVec F i ∈ V ⊔ (stdBasisLine F j).1) := by
      ext V; simp
    rw [hsdiff, add_sub_cancel_right]
  simp_rw [hdiff]
  -- Combine ∑_i ∑_{j ≠ i} into ∑_{p : Fin k × Fin k} with p.1 ≠ p.2, then swap with ∑_V
  have hpair :
      ∑ i : Fin k, ∑ j ∈ univ.erase i,
        ∑ V ∈ univ.filter (fun V : Submodule F (Fin k → F) =>
          stdBasisVec F i ∉ V ∧ stdBasisVec F i ∈ V ⊔ (stdBasisLine F j).1), occTime P V =
      ∑ p ∈ (univ ×ˢ univ : Finset (Fin k × Fin k)),
        ∑ V : Submodule F (Fin k → F),
          if p.1 ≠ p.2 ∧ stdBasisVec F p.1 ∉ V ∧ stdBasisVec F p.1 ∈ V ⊔ (stdBasisLine F p.2).1
          then occTime P V else 0 := by
    rw [Finset.sum_product]
    apply sum_congr rfl; intro i _
    have herase : ∀ f : Fin k → ℝ, ∑ j ∈ univ.erase i, f j = ∑ j : Fin k, if i ≠ j then f j else 0 := by
      intro f
      rw [← Finset.sum_filter]
      congr 1; ext j; simp [ne_comm]
    rw [herase]
    apply sum_congr rfl; intro j _
    by_cases hij : i ≠ j
    · rw [ite_eq_left hij, Finset.sum_filter]
      apply sum_congr rfl; intro V _
      simp [hij]
    · rw [ite_eq_right hij]
      symm; apply sum_eq_zero; intro V _; simp [hij]
  rw [hpair, Finset.sum_comm]
  have htop_zero : (simRecCount (⊤ : Submodule F (Fin k → F)) : ℝ) * occTime P ⊤ = 0 := by
    unfold simRecCount
    have : (univ ×ˢ univ).filter (fun p : Fin k × Fin k =>
      p.1 ≠ p.2 ∧ stdBasisVec F p.1 ∉ (⊤ : Submodule F (Fin k → F)) ∧
      stdBasisVec F p.1 ∈ (⊤ : Submodule F (Fin k → F)) ⊔ (stdBasisLine F p.2).1) = ∅ := by
      ext p; simp
    rw [this, card_empty, Nat.cast_zero, zero_mul]
  rw [Finset.sum_filter]
  apply sum_congr rfl
  intro V _
  by_cases hV : V ≠ ⊤
  · rw [ite_eq_left hV]
    unfold simRecCount
    rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
  · rw [ite_eq_right hV]
    have hVt : V = ⊤ := not_not.mp hV
    subst hVt
    apply sum_eq_zero; intro p _; simp

/-- **Proposition 1(1), Möbius identity (eq. (22)):**
`R_avg(P) = (1/(k(k-1))) ∑_{U < ⊤} N(U)(N(U) - 1) ∏_{r=1}^{k-1-dim U} (1 - q^r) / (1 - P(U))`. -/
theorem prop_proj_residual_part1_mobius {k : ℕ} (P : ProjDist F k) :
    Ravg P = (1 / ((k : ℝ) * ((k : ℝ) - 1))) *
      ∑ U ∈ univ.filter (fun U : Submodule F (Fin k → F) => U ≠ ⊤),
        ((numOmitted U : ℝ) * ((numOmitted U : ℝ) - 1)) *
          (∏ r ∈ Ico 1 (k - Module.finrank F U), (1 - (Fintype.card F : ℝ) ^ r)) /
            (1 - subProb P U) := by
  -- First prove for every distinct i ≠ j:
  -- expTauProj P i j = ∑_{U, e_i ∉ U ∧ e_j ∈ U} c(k - dim U) / (1 - P(U))
  -- Wait: even simpler! Expand expTauProj P i j = ∑_{V, e_i ∉ V ⊔ ⟨e_j⟩} occTime P V
  -- using occTime_eq_mobius_sum and swap sums!
  have hproj_mobius : ∀ i j : Fin k, i ≠ j →
      expTauProj P i j =
        ∑ U ∈ univ.filter (fun U : Submodule F (Fin k → F) =>
            stdBasisVec F i ∉ U ∧ stdBasisVec F j ∈ U),
          (∏ r ∈ Ico 1 (k - Module.finrank F U), (1 - (Fintype.card F : ℝ) ^ r)) /
            (1 - subProb P U) := by
    intro i j hij
    unfold expTauProj
    have hrew :
        ∑ V ∈ univ.filter (fun V : Submodule F (Fin k → F) => stdBasisVec F i ∉ V ⊔ (stdBasisLine F j).1),
          occTime P V =
        ∑ V ∈ univ.filter (fun V : Submodule F (Fin k → F) => stdBasisVec F i ∉ V ⊔ (stdBasisLine F j).1),
          ∑ U ∈ univ.filter (fun U : Submodule F (Fin k → F) => U ≤ V),
            mobiusSub (Fintype.card F : ℝ) U V / (1 - subProb P U) := by
      apply sum_congr rfl; intro V hV
      have hVtop : V ≠ ⊤ := fun h => (mem_filter.mp hV).2 (by rw [h, top_sup_eq]; exact Submodule.mem_top)
      exact occTime_eq_mobius_sum P hVtop
    rw [hrew]
    -- Swap sums over (V, U)
    have hswap :
        ∑ V ∈ univ.filter (fun V : Submodule F (Fin k → F) => stdBasisVec F i ∉ V ⊔ (stdBasisLine F j).1),
          ∑ U ∈ univ.filter (fun U : Submodule F (Fin k → F) => U ≤ V),
            mobiusSub (Fintype.card F : ℝ) U V / (1 - subProb P U) =
        ∑ U : Submodule F (Fin k → F),
          (∑ V ∈ univ.filter (fun V : Submodule F (Fin k → F) =>
            U ≤ V ∧ stdBasisVec F i ∉ V ⊔ (stdBasisLine F j).1),
            mobiusSub (Fintype.card F : ℝ) U V) / (1 - subProb P U) := by
      simp_rw [Finset.sum_filter]
      have hpush : ∀ a : Submodule F (Fin k → F),
          (if stdBasisVec F i ∉ a ⊔ (stdBasisLine F j).1 then
            ∑ b, if b ≤ a then mobiusSub (Fintype.card F : ℝ) b a / (1 - subProb P b) else 0
          else 0) =
          ∑ b, if stdBasisVec F i ∉ a ⊔ (stdBasisLine F j).1 then
            (if b ≤ a then mobiusSub (Fintype.card F : ℝ) b a / (1 - subProb P b) else 0)
          else 0 := by intro a; split_ifs <;> simp
      simp_rw [hpush]
      rw [Finset.sum_comm]
      apply sum_congr rfl; intro U _
      rw [sum_div]
      apply sum_congr rfl; intro V _
      by_cases h1 : stdBasisVec F i ∉ V ⊔ (stdBasisLine F j).1 <;> by_cases h2 : U ≤ V <;> simp [h1, h2]
    rw [hswap]
    -- For each U:
    -- Case 1: e_i ∈ U ⊔ ⟨e_j⟩ → no V ≥ U has e_i ∉ V ⊔ ⟨e_j⟩, so inner sum = 0.
    -- Case 2: e_i ∉ U ⊔ ⟨e_j⟩ and e_j ∉ U → inner sum over V ≥ U with e_i ∉ V ⊔ ⟨e_j⟩ equals 0!
    --   Why? Pair V ≥ U by V ↦ V ⊔ ⟨e_j⟩, OR notice {V ≥ U : e_i ∉ V ⊔ ⟨e_j⟩} = {V ≥ U : V ∩ ⟨e_i, e_j⟩ ...}
    --   Actually, even simpler: in M = F^k / U, let H = ⟨e_j⟩ mod U (dim 1) and e_i mod U ∉ H!
    --   Wait: ∑_{V ≥ U, e_i ∉ V ⊔ ⟨e_j⟩} μ(U, V) = ∑_{W ≥ U ⊔ ⟨e_j⟩, e_i ∉ W} ∑_{V ≥ U, V ⊔ ⟨e_j⟩ = W} μ(U, V).
    --   Wait: for fixed W ≥ U ⊔ ⟨e_j⟩, the V ≥ U with V ⊔ ⟨e_j⟩ = W are:
    --   V = W (dim d) and q^(d-1) subspaces V ⋖ W not containing e_j (each of dim d-1)!
    --   WAIT A SECOND! What is μ(U, W) + q^(d-1) * μ(U, V)?
    --   Let r = dim W - dim U ≥ 1. Then:
    --   μ(U, W) = (-1)^r * q^{r(r-1)/2},
    --   and each V ⋖ W not containing e_j has dim V - dim U = r - 1, so:
    --   μ(U, V) = (-1)^(r-1) * q^{(r-1)(r-2)/2}!
    --   Multiply by q^(r-1):
    --   q^(r-1) * (-1)^(r-1) * q^{(r-1)(r-2)/2} = - (-1)^r * q^{(r-1)(r-2)/2 + (r-1)} = - (-1)^r * q^{r(r-1)/2} = - μ(U, W)!!
    --   THEY CANCEL IDENTICALLY TO ZERO FOR EVERY SINGLE W!!
    -- OMG WHAT A MIRACULOUS 3-LINE PROOF!!
    -- Case 3: e_i ∉ U and e_j ∈ U → V ⊔ ⟨e_j⟩ = V for all V ≥ U, so inner sum is literally
    --   ∑_{V ≥ U, e_i ∉ V} μ(U, V) = ∏_{r=1}^{k - dim U - 1} (1 - q^r) (already proved in thm_A4_upper_part1_mobius!).
    rw [Finset.sum_filter]
    apply sum_congr rfl
    intro U _
    by_cases hUj : stdBasisVec F j ∈ U
    · by_cases hUi : stdBasisVec F i ∉ U
      · rw [ite_eq_left ⟨hUi, hUj⟩]
        congr 1
        have hset : univ.filter (fun V : Submodule F (Fin k → F) => U ≤ V ∧ stdBasisVec F i ∉ V ⊔ (stdBasisLine F j).1) =
            univ.filter (fun V : Submodule F (Fin k → F) => U ≤ V ∧ stdBasisVec F i ∉ V) := by
          ext V
          simp only [mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨hUV, hni⟩; exact ⟨hUV, fun hi => hni (Submodule.mem_sup_left hi)⟩
          · rintro ⟨hUV, hni⟩
            have hle : (stdBasisLine F j).1 ≤ V :=
              (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hUj)).trans hUV
            rw [sup_eq_left.mpr hle]; exact ⟨hUV, hni⟩
        rw [hset]
        -- Reuse the exact computation from thm_A4_upper_part1_mobius
        have hUtop : U ≠ ⊤ := fun h => hUi (h ▸ Submodule.mem_top)
        have hsum_all : ∑ V ∈ univ.filter (fun V : Submodule F (Fin k → F) => U ≤ V),
            mobiusSub (Fintype.card F : ℝ) U V = 0 := by
          have h := sum_mobiusSub_left (U := U) (V := ⊤) le_top
          simp only [le_top, and_true, ite_eq_right hUtop] at h; exact h
        have hsplit :
            (∑ V ∈ univ.filter (fun V : Submodule F (Fin k → F) => U ≤ V ∧ stdBasisVec F i ∉ V),
              mobiusSub (Fintype.card F : ℝ) U V) +
            (∑ V ∈ univ.filter (fun V : Submodule F (Fin k → F) => U ≤ V ∧ stdBasisVec F i ∈ V),
              mobiusSub (Fintype.card F : ℝ) U V) = 0 := by
          rw [← sum_union]
          · convert hsum_all using 2; ext V; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
          · rw [Finset.disjoint_filter]; intro V _ h1 h2; exact h1.2 h2.2
        set U1 : Submodule F (Fin k → F) := U ⊔ (stdBasisLine F i).1
        have hU1_set : univ.filter (fun V : Submodule F (Fin k → F) => U ≤ V ∧ stdBasisVec F i ∈ V) =
            univ.filter (fun V : Submodule F (Fin k → F) => U1 ≤ V ∧ V ≤ ⊤) := by
          ext V; simp only [mem_filter, mem_univ, true_and, le_top, and_true, U1, sup_le_iff, stdBasisLine]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, Submodule.span_le.mpr (Set.singleton_subset_iff.mpr h2)⟩,
            fun ⟨h1, h2⟩ => ⟨h1, h2 (Submodule.subset_span (Set.mem_singleton _))⟩⟩
        have hdimU1 : Module.finrank F U1 = Module.finrank F U + 1 := by
          have hnot : ¬ (stdBasisLine F i).1 ≤ U := fun h => hUi (h (Submodule.subset_span (Set.mem_singleton _)))
          exact (sup_line_isSubspaceCover (le_top : U ≤ ⊤) (le_top : (stdBasisLine F i).1 ≤ ⊤) hnot).1.2.symm
        have hdim_top : Module.finrank F (⊤ : Submodule F (Fin k → F)) = k := by
          rw [finrank_top, Module.finrank_fin_fun]
        have hdimU_lt : Module.finrank F U < k := by
          have hle := Submodule.finrank_le U1; rw [Module.finrank_fin_fun] at hle; omega
        set m := k - Module.finrank F U
        have hdim_diff : Module.finrank F (⊤ : Submodule F (Fin k → F)) - Module.finrank F U1 = m - 1 := by omega
        have hsum_U1 :
            ∑ V ∈ univ.filter (fun V : Submodule F (Fin k → F) => U1 ≤ V ∧ V ≤ ⊤),
              mobiusSub (Fintype.card F : ℝ) U V =
            - (∏ r ∈ Ico 1 m, (1 - (Fintype.card F : ℝ) ^ r)) := by
          have hmaps : ∀ V ∈ univ.filter (fun V : Submodule F (Fin k → F) => U1 ≤ V ∧ V ≤ ⊤),
              Module.finrank F V - Module.finrank F U1 ∈ range m := by
            intro V _; have hle := Submodule.finrank_le V; rw [Module.finrank_fin_fun] at hle
            exact mem_range.mpr (by omega)
          rw [← Finset.sum_fiberwise_of_maps_to hmaps]
          have hterm : ∀ r ∈ range m,
              ∑ V ∈ (univ.filter (fun V : Submodule F (Fin k → F) => U1 ≤ V ∧ V ≤ ⊤)).filter
                (fun V : Submodule F (Fin k → F) => Module.finrank F V - Module.finrank F U1 = r),
                mobiusSub (Fintype.card F : ℝ) U V =
              - ((-1 : ℝ) ^ r * qBinom (Fintype.card F : ℝ) (m - 1) r *
                  (Fintype.card F : ℝ) ^ (r.choose 2) * (Fintype.card F : ℝ) ^ r) := by
            intro r _
            have hconst : ∀ V ∈ (univ.filter (fun V : Submodule F (Fin k → F) => U1 ≤ V ∧ V ≤ ⊤)).filter
                (fun V : Submodule F (Fin k → F) => Module.finrank F V - Module.finrank F U1 = r),
                mobiusSub (Fintype.card F : ℝ) U V =
                  - ((-1 : ℝ) ^ r * (Fintype.card F : ℝ) ^ (r.choose 2) * (Fintype.card F : ℝ) ^ r) := by
              intro V hV
              have ⟨hV1, hVdim⟩ := mem_filter.mp hV
              have hle1 := Submodule.finrank_mono (mem_filter.mp hV1).2.1
              have hsub : Module.finrank F V - Module.finrank F U = r + 1 := by omega
              unfold mobiusSub
              rw [hsub, pow_succ, Nat.choose_succ_succ, Nat.choose_one_right, add_comm, pow_add]; ring
            rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul,
              card_intermediate_subspaces (le_top : U1 ≤ ⊤) r, hdim_diff]; ring
          rw [sum_congr rfl hterm, sum_neg_distrib, qBinom_mobius_coeff, ite_eq_right (by omega : m ≠ 0)]
        rw [hU1_set, hsum_U1] at hsplit; linarith
      · rw [ite_eq_right (fun h => hUi h.1)]
        have hempty : univ.filter (fun V : Submodule F (Fin k → F) => U ≤ V ∧ stdBasisVec F i ∉ V ⊔ (stdBasisLine F j).1) = ∅ := by
          ext V; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          rintro ⟨hUV, hni⟩; exact hni (Submodule.mem_sup_left (hUV (not_not.mp hUi)))
        rw [hempty, sum_empty, zero_div]
    · -- Case e_j ∉ U: fiber over W = V ⊔ ⟨e_j⟩ cancels identically!
      rw [ite_eq_right (fun h => hUj h.2)]
      suffices h0 : ∑ V ∈ univ.filter (fun V : Submodule F (Fin k → F) =>
          U ≤ V ∧ stdBasisVec F i ∉ V ⊔ (stdBasisLine F j).1),
          mobiusSub (Fintype.card F : ℝ) U V = 0 by rw [h0, zero_div]
      set Uj : Submodule F (Fin k → F) := U ⊔ (stdBasisLine F j).1
      have hmaps : ∀ V ∈ univ.filter (fun V : Submodule F (Fin k → F) =>
          U ≤ V ∧ stdBasisVec F i ∉ V ⊔ (stdBasisLine F j).1),
          V ⊔ (stdBasisLine F j).1 ∈ univ.filter (fun W : Submodule F (Fin k → F) =>
            Uj ≤ W ∧ stdBasisVec F i ∉ W) := by
        intro V hV
        have ⟨hUV, hni⟩ := (mem_filter.mp hV).2
        exact mem_filter.mpr ⟨mem_univ _, sup_le (hUV.trans le_sup_left) le_sup_right, hni⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      apply sum_eq_zero
      intro W hW
      have ⟨hUjW, hniW⟩ := (mem_filter.mp hW).2
      have hUW : U ≤ W := le_sup_left.trans hUjW
      have hWmem : W ∈ (univ.filter (fun V : Submodule F (Fin k → F) =>
          U ≤ V ∧ stdBasisVec F i ∉ V ⊔ (stdBasisLine F j).1)).filter
          (fun V => V ⊔ (stdBasisLine F j).1 = W) := by
        have hle : (stdBasisLine F j).1 ≤ W := le_sup_right.trans hUjW
        simp [mem_filter, hUW, sup_eq_left.mpr hle, hniW]
      rw [← Finset.add_sum_erase _ _ hWmem]
      -- Every V ≠ W in the fiber has U ≤ V < W and V ⊔ ⟨e_j⟩ = W, hence dim W = dim V + 1 and e_j ∉ V!
      set r := Module.finrank F W - Module.finrank F U
      have hdim_Uj : Module.finrank F Uj = Module.finrank F U + 1 := by
        have hnot : ¬ (stdBasisLine F j).1 ≤ U := fun h => hUj (h (Submodule.subset_span (Set.mem_singleton _)))
        exact (sup_line_isSubspaceCover (le_top : U ≤ ⊤) (le_top : (stdBasisLine F j).1 ≤ ⊤) hnot).1.2.symm
      have hr_pos : 1 ≤ r := by
        have := Submodule.finrank_mono hUjW; omega
      have hconst : ∀ V ∈ ((univ.filter (fun V : Submodule F (Fin k → F) =>
          U ≤ V ∧ stdBasisVec F i ∉ V ⊔ (stdBasisLine F j).1)).filter
          (fun V => V ⊔ (stdBasisLine F j).1 = W)).erase W,
          mobiusSub (Fintype.card F : ℝ) U V =
            (-1 : ℝ) ^ (r - 1) * (Fintype.card F : ℝ) ^ ((r - 1).choose 2) := by
        intro V hV
        have ⟨hVne, hV1⟩ := mem_erase.mp hV
        have ⟨hV2, hVsup⟩ := mem_filter.mp hV1
        have hUV : U ≤ V := (mem_filter.mp hV2).2.1
        have hVW : V ≤ W := hVsup ▸ le_sup_left
        have hnotj : ¬ (stdBasisLine F j).1 ≤ V := fun hle =>
          hVne (by rw [← hVsup, sup_eq_left.mpr hle])
        have hcov := sup_line_isSubspaceCover hVW (le_sup_right.trans hUjW) hnotj
        rw [hVsup] at hcov
        have hdimV : Module.finrank F V - Module.finrank F U = r - 1 := by
          have := hcov.1.2; have := Submodule.finrank_mono hUV; omega
        unfold mobiusSub; rw [hdimV]
      rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
      -- Count of such V equals q^(r - 1): in M = W / U (dim r), lines L = ⟨e_j⟩ mod U (dim 1),
      -- hyperplanes H ⊂ M not containing L have count = [r choose r-1]_q - [r-1 choose r-2]_q = q^(r-1)!
      have hcard_V :
          ((((univ.filter (fun V : Submodule F (Fin k → F) =>
            U ≤ V ∧ stdBasisVec F i ∉ V ⊔ (stdBasisLine F j).1)).filter
            (fun V => V ⊔ (stdBasisLine F j).1 = W)).erase W).card : ℝ) =
          (Fintype.card F : ℝ) ^ (r - 1) := by
        by_cases hr1 : r = 1
        · -- When r = 1, W = Uj, so the unique V ≠ W with U ≤ V and V ⊔ ⟨e_j⟩ = W is V = U.
          have hsetU : ((univ.filter (fun V : Submodule F (Fin k → F) =>
              U ≤ V ∧ stdBasisVec F i ∉ V ⊔ (stdBasisLine F j).1)).filter
              (fun V => V ⊔ (stdBasisLine F j).1 = W)).erase W = {U} := by
            ext V
            simp only [mem_erase, mem_filter, mem_univ, true_and, mem_singleton]
            constructor
            · rintro ⟨hVne, ⟨hUV, _⟩, hVsup⟩
              have hVW : V ≤ W := hVsup ▸ le_sup_left
              have hlt : V < W := lt_of_le_of_ne hVW hVne
              have hdimlt := Submodule.finrank_lt_finrank_of_lt hlt
              have hdimge := Submodule.finrank_mono hUV
              exact (Submodule.eq_of_le_of_finrank_eq hUV (by omega)).symm
            · intro h; rw [h]
              have hUjEq : Uj = W := Submodule.eq_of_le_of_finrank_eq hUjW (by omega)
              have hUne : U ≠ W := fun hEq => by
                have hr0 : r = 0 := by show Module.finrank F W - Module.finrank F U = 0; rw [hEq, Nat.sub_self]
                omega
              exact ⟨hUne, ⟨le_rfl, show stdBasisVec F i ∉ Uj from hUjEq ▸ hniW⟩, hUjEq⟩
          rw [hsetU, card_singleton, hr1]; simp
        · -- When r ≥ 2, set equals {U ≤ V ≤ W : dim V - dim U = r - 1} \ {Uj ≤ V ≤ W : dim V - dim Uj = r - 2}
          have hr2 : 2 ≤ r := by omega
          have hset_eq :
              ((univ.filter (fun V : Submodule F (Fin k → F) =>
                U ≤ V ∧ stdBasisVec F i ∉ V ⊔ (stdBasisLine F j).1)).filter
                (fun V : Submodule F (Fin k → F) => V ⊔ (stdBasisLine F j).1 = W)).erase W =
              ((univ.filter (fun V : Submodule F (Fin k → F) => U ≤ V ∧ V ≤ W)).filter
                (fun V : Submodule F (Fin k → F) => Module.finrank F V - Module.finrank F U = r - 1)) \
              ((univ.filter (fun V : Submodule F (Fin k → F) => Uj ≤ V ∧ V ≤ W)).filter
                (fun V : Submodule F (Fin k → F) => Module.finrank F V - Module.finrank F Uj = r - 2)) := by
            ext V
            simp only [mem_erase, mem_filter, mem_univ, true_and, mem_sdiff]
            constructor
            · rintro ⟨hVne, ⟨hUV, _⟩, hVsup⟩
              have hVW : V ≤ W := hVsup ▸ le_sup_left
              have hnotj : ¬ (stdBasisLine F j).1 ≤ V := fun hle => hVne (by rw [← hVsup, sup_eq_left.mpr hle])
              have hcov := sup_line_isSubspaceCover hVW (le_sup_right.trans hUjW) hnotj
              rw [hVsup] at hcov
              have := Submodule.finrank_mono hUV
              refine ⟨⟨⟨hUV, hVW⟩, by have := hcov.1.2; omega⟩, ?_⟩
              rintro ⟨⟨hUjV, _⟩, _⟩
              exact hnotj (le_sup_right.trans hUjV)
            · rintro ⟨⟨⟨hUV, hVW⟩, hdimV⟩, hnotUj⟩
              have hnotj : ¬ (stdBasisLine F j).1 ≤ V := by
                intro hle
                have hUjV : Uj ≤ V := sup_le hUV hle
                apply hnotUj
                have := Submodule.finrank_mono hUjV
                exact ⟨⟨hUjV, hVW⟩, by omega⟩
              have hcov := sup_line_isSubspaceCover hVW (le_sup_right.trans hUjW) hnotj
              have hdimW_le := Submodule.finrank_mono hUV
              have hsup : V ⊔ (stdBasisLine F j).1 = W :=
                Submodule.eq_of_le_of_finrank_eq hcov.2 (by have := hcov.1.2; omega)
              have hVne : V ≠ W := fun h => by rw [h] at hdimV; omega
              exact ⟨hVne, ⟨hUV, hsup ▸ hniW⟩, hsup⟩
          have hsub : ((univ.filter (fun V : Submodule F (Fin k → F) => Uj ≤ V ∧ V ≤ W)).filter
              (fun V : Submodule F (Fin k → F) => Module.finrank F V - Module.finrank F Uj = r - 2)) ⊆
              ((univ.filter (fun V : Submodule F (Fin k → F) => U ≤ V ∧ V ≤ W)).filter
              (fun V : Submodule F (Fin k → F) => Module.finrank F V - Module.finrank F U = r - 1)) := by
            intro V hV
            simp only [mem_filter] at hV ⊢
            rcases hV with ⟨⟨_, hUjV, hVW⟩, hdimV⟩
            have hle := Submodule.finrank_mono hUjV
            exact ⟨⟨mem_univ _, le_sup_left.trans hUjV, hVW⟩, by omega⟩
          rw [hset_eq, Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
          rw [card_intermediate_subspaces hUW (r - 1), card_intermediate_subspaces hUjW (r - 2)]
          have hdim_UjW : Module.finrank F W - Module.finrank F Uj = r - 1 := by
            have := Submodule.finrank_mono hUjW; omega
          rw [hdim_UjW]
          -- [r choose r - 1]_q - [r - 1 choose r - 2]_q = q^(r - 1)
          obtain ⟨m, hm⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
          have h1 : qBinom (Fintype.card F : ℝ) (m + 2) (m + 1) -
              qBinom (Fintype.card F : ℝ) (m + 1) m = (Fintype.card F : ℝ) ^ (m + 1) := by
            have hs1 := qBinom_symm (Fintype.card F : ℝ) (m + 2) 1 (by omega)
            have hs2 := qBinom_symm (Fintype.card F : ℝ) (m + 1) 1 (by omega)
            simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega] at hs1 hs2
            rw [hs1, hs2]
            have hrec := qBinom_succ_alt (Fintype.card F : ℝ) (m + 1) 0 (Nat.zero_le _)
            have hq0 : qBinom (Fintype.card F : ℝ) (m + 1) 0 = 1 := rfl
            rw [hq0, mul_one, Nat.sub_zero] at hrec
            linarith
          have hsub1 : r - 1 = m + 1 := by omega
          have hsub2 : r - 2 = m := by omega
          have hW_sub : Module.finrank F W - Module.finrank F U = m + 2 := hm
          rw [hW_sub, hsub1, hsub2]
          exact h1
      rw [hcard_V]
      unfold mobiusSub
      have hpow : (Fintype.card F : ℝ) ^ (r - 1) * (Fintype.card F : ℝ) ^ ((r - 1).choose 2) =
          (Fintype.card F : ℝ) ^ (r.choose 2) := by
        rw [← pow_add]
        congr 1
        obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        rw [hr', Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.choose_one_right]
      have hsign : (-1 : ℝ) ^ r + (-1 : ℝ) ^ (r - 1) = 0 := by
        obtain ⟨r', hr'⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        rw [hr', Nat.add_sub_cancel, pow_succ]; ring
      calc
        (-1 : ℝ) ^ r * (Fintype.card F : ℝ) ^ r.choose 2 +
            (Fintype.card F : ℝ) ^ (r - 1) * ((-1 : ℝ) ^ (r - 1) * (Fintype.card F : ℝ) ^ (r - 1).choose 2)
          = ((-1 : ℝ) ^ r + (-1 : ℝ) ^ (r - 1)) * (Fintype.card F : ℝ) ^ r.choose 2 := by
              linear_combination (-1 : ℝ) ^ (r - 1) * hpow
        _ = 0 := by rw [hsign, zero_mul]
  -- Now finish eq. (22) from thm_A4_upper_part1_mobius and hproj_mobius!
  unfold Ravg
  congr 1
  have hterm : ∀ i : Fin k, ∀ j ∈ univ.erase i,
      expTau P i - expTauProj P i j =
        ∑ U ∈ univ.filter (fun U : Submodule F (Fin k → F) =>
            stdBasisVec F i ∉ U ∧ stdBasisVec F j ∉ U),
          (∏ r ∈ Ico 1 (k - Module.finrank F U), (1 - (Fintype.card F : ℝ) ^ r)) /
            (1 - subProb P U) := by
    intro i j hj
    have hij : i ≠ j := (mem_erase.mp hj).1.symm
    rw [thm_A4_upper_part1_mobius P i, hproj_mobius i j hij]
    have hsub : (univ.filter fun U : Submodule F (Fin k → F) => stdBasisVec F i ∉ U ∧ stdBasisVec F j ∈ U) ⊆
        (univ.filter fun U : Submodule F (Fin k → F) => stdBasisVec F i ∉ U) := fun U hU =>
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hU).2.1⟩
    rw [← sum_sdiff hsub]
    have hsdiff : (univ.filter fun U : Submodule F (Fin k → F) => stdBasisVec F i ∉ U) \
        (univ.filter fun U : Submodule F (Fin k → F) => stdBasisVec F i ∉ U ∧ stdBasisVec F j ∈ U) =
        univ.filter (fun U : Submodule F (Fin k → F) => stdBasisVec F i ∉ U ∧ stdBasisVec F j ∉ U) := by
      ext U; simp only [mem_sdiff, mem_filter, mem_univ, true_and]; tauto
    rw [hsdiff, add_sub_cancel_right]
  have hsum_ij :
      ∑ i : Fin k, ∑ j ∈ univ.erase i, (expTau P i - expTauProj P i j) =
      ∑ i : Fin k, ∑ j ∈ univ.erase i,
        ∑ U ∈ univ.filter (fun U : Submodule F (Fin k → F) =>
            stdBasisVec F i ∉ U ∧ stdBasisVec F j ∉ U),
          (∏ r ∈ Ico 1 (k - Module.finrank F U), (1 - (Fintype.card F : ℝ) ^ r)) /
            (1 - subProb P U) := by
    apply sum_congr rfl; intro i _; exact sum_congr rfl (hterm i)
  rw [hsum_ij]
  -- Swap sums: each U < ⊤ is counted exactly N(U) * (N(U) - 1) times!
  have hpair :
      ∑ i : Fin k, ∑ j ∈ univ.erase i,
        ∑ U ∈ univ.filter (fun U : Submodule F (Fin k → F) =>
            stdBasisVec F i ∉ U ∧ stdBasisVec F j ∉ U),
          (∏ r ∈ Ico 1 (k - Module.finrank F U), (1 - (Fintype.card F : ℝ) ^ r)) /
            (1 - subProb P U) =
      ∑ p ∈ (univ ×ˢ univ : Finset (Fin k × Fin k)),
        ∑ U : Submodule F (Fin k → F),
          if p.1 ≠ p.2 ∧ stdBasisVec F p.1 ∉ U ∧ stdBasisVec F p.2 ∉ U
          then (∏ r ∈ Ico 1 (k - Module.finrank F U), (1 - (Fintype.card F : ℝ) ^ r)) /
            (1 - subProb P U) else 0 := by
    rw [Finset.sum_product]
    apply sum_congr rfl; intro i _
    have herase : ∀ f : Fin k → ℝ, ∑ j ∈ univ.erase i, f j = ∑ j : Fin k, if i ≠ j then f j else 0 := by
      intro f; rw [← Finset.sum_filter]; congr 1; ext j; simp [ne_comm]
    rw [herase]
    apply sum_congr rfl; intro j _
    by_cases hij : i ≠ j
    · rw [ite_eq_left hij, Finset.sum_filter]; apply sum_congr rfl; intro U _; simp [hij]
    · rw [ite_eq_right hij]; symm; apply sum_eq_zero; intro U _; simp [hij]
  rw [hpair, Finset.sum_comm, Finset.sum_filter]
  apply sum_congr rfl; intro U _
  by_cases hU : U ≠ ⊤
  · rw [ite_eq_left hU, ← Finset.sum_filter, sum_const, nsmul_eq_mul]
    rw [mul_div_assoc]
    congr 1
    -- Count of (i, j) with i ≠ j, e_i ∉ U, e_j ∉ U equals N(U) * (N(U) - 1)
    set S := univ.filter (fun i : Fin k => stdBasisVec F i ∉ U)
    have hcard : ((univ ×ˢ univ).filter (fun p : Fin k × Fin k =>
        p.1 ≠ p.2 ∧ stdBasisVec F p.1 ∉ U ∧ stdBasisVec F p.2 ∉ U)).card = S.card * (S.card - 1) := by
      have hset : (univ ×ˢ univ).filter (fun p : Fin k × Fin k =>
          p.1 ≠ p.2 ∧ stdBasisVec F p.1 ∉ U ∧ stdBasisVec F p.2 ∉ U) =
          (S ×ˢ S).filter (fun p => p.1 ≠ p.2) := by
        ext ⟨i, j⟩; simp [S]; tauto
      rw [hset]
      have hdiag : ((S ×ˢ S).filter (fun p => p.1 = p.2)).card = S.card := by
        apply Finset.card_bij (fun p _ => p.1)
        · intro p hp; exact (mem_product.mp (mem_filter.mp hp).1).1
        · intro p1 hp1 p2 hp2 heq
          have h1 := (mem_filter.mp hp1).2
          have h2 := (mem_filter.mp hp2).2
          exact Prod.ext heq (by rw [← h1, ← h2, heq])
        · intro i hi; exact ⟨(i, i), mem_filter.mpr ⟨mem_product.mpr ⟨hi, hi⟩, rfl⟩, rfl⟩
      have htot := Finset.card_filter_add_card_filter_not (s := S ×ˢ S) (p := fun p => p.1 = p.2)
      rw [card_product, hdiag] at htot
      have : (S ×ˢ S).filter (fun p => p.1 ≠ p.2) = (S ×ˢ S).filter (fun p => ¬ p.1 = p.2) := rfl
      rw [this]
      cases hSc : S.card with
      | zero => rw [hSc] at htot; omega
      | succ m =>
        rw [hSc] at htot
        have : (m + 1) * (m + 1) = (m + 1) + (m + 1) * (m + 1 - 1) := by simp; ring
        omega
    rw [hcard]
    unfold numOmitted
    change ((S.card * (S.card - 1) : ℕ) : ℝ) = (S.card : ℝ) * ((S.card : ℝ) - 1)
    cases hSc : S.card with
    | zero => simp
    | succ m => push_cast; ring
  · rw [ite_eq_right hU]
    have hUt : U = ⊤ := not_not.mp hU
    subst hUt
    apply sum_eq_zero; intro p _; simp

/-! ### Part 2: Universal Lower Bound `R_avg(P) ≥ 2(1 - W_1)/(k(k-1))` and `A_2 ≥ 2√2 - 1` -/

/-- Total weight-1 probability `W_1(P) = ∑_{i} P(⟨e_i⟩)`. -/
def totalWeightOne {k : ℕ} (P : ProjDist F k) : ℝ :=
  ∑ i : Fin k, P.prob (stdBasisLine F i)

/-- Expected future simultaneous-recovery count starting from subspace `V`:
`futurePsi P ⊤ = 0`, and for `V ≠ ⊤`,
`futurePsi P V = Ψ(V)/(1 - P(V)) + ∑_{V ⋖ W} ((P(W) - P(V))/(1 - P(V))) * futurePsi P W`. -/
def futurePsi {k : ℕ} (P : ProjDist F k) (V : Submodule F (Fin k → F)) : ℝ :=
  if V = ⊤ then 0
  else (simRecCount V : ℝ) / (1 - subProb P V) +
    ∑ W ∈ (univ.filter (fun W : Submodule F (Fin k → F) => isSubspaceCover V W)).attach,
      ((subProb P W.1 - subProb P V) / (1 - subProb P V)) * futurePsi P W.1
  termination_by k - Module.finrank F V
  decreasing_by
    have hcov := (mem_filter.mp W.2).2
    have hle := Submodule.finrank_le W.1
    rw [Module.finrank_fin_fun] at hle
    have hdim := hcov.2
    omega

lemma futurePsi_top {k : ℕ} (P : ProjDist F k) : futurePsi P ⊤ = 0 := by
  rw [futurePsi]; simp

lemma futurePsi_of_ne_top {k : ℕ} (P : ProjDist F k) {V : Submodule F (Fin k → F)} (hV : V ≠ ⊤) :
    futurePsi P V = (simRecCount V : ℝ) / (1 - subProb P V) +
      ∑ W ∈ univ.filter (fun W : Submodule F (Fin k → F) => isSubspaceCover V W),
        ((subProb P W - subProb P V) / (1 - subProb P V)) * futurePsi P W := by
  rw [futurePsi, ite_eq_right hV]
  congr 1
  exact Finset.sum_attach (univ.filter (fun W => isSubspaceCover V W))
    (fun W => ((subProb P W - subProb P V) / (1 - subProb P V)) * futurePsi P W)

lemma futurePsi_nonneg {k : ℕ} (P : ProjDist F k) (V : Submodule F (Fin k → F)) :
    0 ≤ futurePsi P V := by
  induction hd : k - Module.finrank F V using Nat.strong_induction_on generalizing V with
  | ind d ih =>
    by_cases htop : V = ⊤
    · rw [htop, futurePsi_top]
    · rw [futurePsi_of_ne_top P htop]
      have hpos : 0 < 1 - subProb P V := sub_pos.mpr (subProb_lt_one P htop)
      apply add_nonneg (div_nonneg (Nat.cast_nonneg _) hpos.le)
      apply sum_nonneg; intro W hW
      have hcov := (mem_filter.mp hW).2
      have hle := Submodule.finrank_le W
      rw [Module.finrank_fin_fun] at hle
      have hWnn : 0 ≤ futurePsi P W := ih (k - Module.finrank F W) (by have := hcov.2; omega) W rfl
      exact mul_nonneg (div_nonneg (sub_nonneg.mpr (subProb_mono P hcov.1)) hpos.le) hWnn

lemma sum_occTime_simRecCount_eq_futurePsi_bot {k : ℕ} (P : ProjDist F k) :
    ∑ V ∈ univ.filter (fun V : Submodule F (Fin k → F) => V ≠ ⊤),
      (simRecCount V : ℝ) * occTime P V = futurePsi P ⊥ := by
  by_cases hbot_top : (⊥ : Submodule F (Fin k → F)) = ⊤
  · have hempty : univ.filter (fun V : Submodule F (Fin k → F) => V ≠ ⊤) = ∅ := by
      ext V; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_not]
      exact top_unique (hbot_top ▸ bot_le)
    rw [hempty, sum_empty, hbot_top, futurePsi_top]
  · -- Expand ∑_{V ≠ ⊤} occTime P V * (1 - P(V)) * futurePsi P V in two ways!
    have h1 :
        ∑ V ∈ univ.filter (fun V : Submodule F (Fin k → F) => V ≠ ⊤),
          occTime P V * (1 - subProb P V) * futurePsi P V =
        (∑ V ∈ univ.filter (fun V : Submodule F (Fin k → F) => V ≠ ⊤),
          (simRecCount V : ℝ) * occTime P V) +
        ∑ V ∈ univ.filter (fun V : Submodule F (Fin k → F) => V ≠ ⊤),
          ∑ W ∈ univ.filter (fun W : Submodule F (Fin k → F) => isSubspaceCover V W),
            occTime P V * (subProb P W - subProb P V) * futurePsi P W := by
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro V hV
      have hVne : V ≠ ⊤ := (mem_filter.mp hV).2
      have hpos : 1 - subProb P V ≠ 0 := ne_of_gt (sub_pos.mpr (subProb_lt_one P hVne))
      rw [futurePsi_of_ne_top P hVne, mul_add, mul_sum]
      congr 1
      · field_simp [hpos]
      · apply sum_congr rfl; intro W _
        field_simp [hpos]
    have hswap :
        ∑ V ∈ univ.filter (fun V : Submodule F (Fin k → F) => V ≠ ⊤),
          ∑ W ∈ univ.filter (fun W : Submodule F (Fin k → F) => isSubspaceCover V W),
            occTime P V * (subProb P W - subProb P V) * futurePsi P W =
        ∑ W ∈ (univ.filter (fun V : Submodule F (Fin k → F) => V ≠ ⊤)).erase ⊥,
          occTime P W * (1 - subProb P W) * futurePsi P W := by
      -- Push filter inside, swap V and W, and apply occTime_of_ne_bot!
      simp_rw [Finset.sum_filter]
      have hpush : ∀ V : Submodule F (Fin k → F),
          (if V ≠ ⊤ then ∑ W, if isSubspaceCover V W then occTime P V * (subProb P W - subProb P V) * futurePsi P W else 0 else 0) =
          ∑ W, if V ≠ ⊤ then (if isSubspaceCover V W then occTime P V * (subProb P W - subProb P V) * futurePsi P W else 0) else 0 := by
        intro V; split_ifs <;> simp
      simp_rw [hpush]
      rw [Finset.sum_comm]
      have herase_eq : ∑ W ∈ (univ.filter (fun V : Submodule F (Fin k → F) => V ≠ ⊤)).erase ⊥,
          occTime P W * (1 - subProb P W) * futurePsi P W =
          ∑ W : Submodule F (Fin k → F),
            if W ≠ ⊥ ∧ W ≠ ⊤ then occTime P W * (1 - subProb P W) * futurePsi P W else 0 := by
        rw [← Finset.sum_filter]
        congr 1; ext W; simp
      rw [herase_eq]
      apply sum_congr rfl; intro W _
      by_cases hW : W ≠ ⊥ ∧ W ≠ ⊤
      · rw [ite_eq_left hW]
        have hpos : 1 - subProb P W ≠ 0 := ne_of_gt (sub_pos.mpr (subProb_lt_one P hW.2))
        rw [occTime_of_ne_bot P hW.1]
        have hcancel : (1 - subProb P W)⁻¹ *
            (∑ W_1 ∈ univ.filter (fun W_1 => isSubspaceCover W_1 W), occTime P W_1 * (subProb P W - subProb P W_1)) *
            (1 - subProb P W) * futurePsi P W =
            (∑ W_1 ∈ univ.filter (fun W_1 => isSubspaceCover W_1 W), occTime P W_1 * (subProb P W - subProb P W_1)) *
            futurePsi P W := by field_simp [hpos]
        rw [hcancel, sum_mul, Finset.sum_filter]
        apply sum_congr rfl; intro V _
        by_cases hcov : isSubspaceCover V W
        · have hVne : V ≠ ⊤ := fun h => hW.2 (top_unique (h ▸ hcov.1))
          simp [hcov, hVne]
        · simp [hcov]
      · rw [ite_eq_right hW]
        apply sum_eq_zero; intro V _
        by_cases hWtop : W = ⊤
        · subst hWtop; simp [futurePsi_top]
        · have hWbot : W = ⊥ := by tauto
          subst hWbot
          have hnotcov : ¬ isSubspaceCover V ⊥ := fun h => by have := h.2; rw [finrank_bot] at this; omega
          simp [hnotcov]
    have hbot_mem : (⊥ : Submodule F (Fin k → F)) ∈ univ.filter (fun V : Submodule F (Fin k → F) => V ≠ ⊤) :=
      mem_filter.mpr ⟨mem_univ _, hbot_top⟩
    rw [← Finset.add_sum_erase _ _ hbot_mem, occTime_bot, subProb_bot, sub_zero, one_mul, one_mul, hswap] at h1
    linarith

lemma futurePsi_ge_two {k : ℕ} (P : ProjDist F k) (V : Submodule F (Fin k → F))
    (hV : V ≠ ⊤) (hgt : k < Module.finrank F V + numOmitted V) :
    2 ≤ futurePsi P V := by
  induction hd : k - Module.finrank F V using Nat.strong_induction_on generalizing V with
  | ind d ih =>
    rw [futurePsi_of_ne_top P hV]
    have hpos : 0 < 1 - subProb P V := sub_pos.mpr (subProb_lt_one P hV)
    have hle1 : 1 - subProb P V ≤ 1 := by linarith [subProb_nonneg P V]
    by_cases hpsi2 : 2 ≤ simRecCount V
    · have h1 : (2 : ℝ) ≤ (simRecCount V : ℝ) / (1 - subProb P V) := by
        rw [le_div_iff₀ hpos]
        have : (2 : ℝ) ≤ (simRecCount V : ℝ) := Nat.cast_le.mpr hpsi2
        nlinarith
      have h2 : 0 ≤ ∑ W ∈ univ.filter (fun W : Submodule F (Fin k → F) => isSubspaceCover V W),
          ((subProb P W - subProb P V) / (1 - subProb P V)) * futurePsi P W := by
        apply sum_nonneg; intro W hW
        have hcov := (mem_filter.mp hW).2
        exact mul_nonneg (div_nonneg (sub_nonneg.mpr (subProb_mono P hcov.1)) hpos.le) (futurePsi_nonneg P W)
      linarith
    · -- Since simRecCount V is symmetric in (i, j), simRecCount V < 2 implies simRecCount V = 0!
      have hpsi0 : simRecCount V = 0 := by
        by_contra hne0
        unfold simRecCount at hne0 hpsi2
        obtain ⟨⟨i, j⟩, hij_mem⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne0)
        have ⟨hij, hi_not, hi_sup⟩ := (mem_filter.mp hij_mem).2
        rcases Submodule.mem_sup.mp hi_sup with ⟨v, hv, w, hw, hvw⟩
        rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
        have hc : c ≠ 0 := by
          intro h0; subst h0; simp only [zero_smul, add_zero] at hvw; exact hi_not (hvw ▸ hv)
        have hj_not : stdBasisVec F j ∉ V := by
          intro hjV
          exact hi_not (hvw ▸ V.add_mem hv (V.smul_mem c hjV))
        have hj_sup : stdBasisVec F j ∈ V ⊔ (stdBasisLine F i).1 := by
          have heq : stdBasisVec F j = (-c⁻¹) • v + c⁻¹ • stdBasisVec F i := by
            rw [← hvw, smul_add, smul_smul, inv_mul_cancel₀ hc, one_smul]; module
          rw [heq]
          exact Submodule.add_mem_sup (V.smul_mem _ hv) (Submodule.mem_span_singleton.mpr ⟨c⁻¹, rfl⟩)
        have hji_mem : (j, i) ∈ (univ ×ˢ univ).filter (fun p : Fin k × Fin k =>
            p.1 ≠ p.2 ∧ stdBasisVec F p.1 ∉ V ∧ stdBasisVec F p.1 ∈ V ⊔ (stdBasisLine F p.2).1) :=
          mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hij.symm, hj_not, hj_sup⟩
        have hpair_sub : ({(i, j), (j, i)} : Finset (Fin k × Fin k)) ⊆
            (univ ×ˢ univ).filter (fun p : Fin k × Fin k =>
              p.1 ≠ p.2 ∧ stdBasisVec F p.1 ∉ V ∧ stdBasisVec F p.1 ∈ V ⊔ (stdBasisLine F p.2).1) := by
          intro p hp; rcases mem_insert.mp hp with rfl | hp'
          · exact hij_mem
          · rw [mem_singleton.mp hp']; exact hji_mem
        have hne_pair : (i, j) ≠ (j, i) := fun h => hij (congr_arg Prod.fst h)
        have hcard2 := Finset.card_le_card hpair_sub
        rw [Finset.card_pair hne_pair] at hcard2
        omega
      -- For every cover W of V, numOmitted V ≤ numOmitted W + 1, hence k < finrank W + numOmitted W and W ≠ ⊤!
      have hW_ge2 : ∀ W ∈ univ.filter (fun W : Submodule F (Fin k → F) => isSubspaceCover V W),
          2 ≤ futurePsi P W := by
        intro W hW
        have hcov := (mem_filter.mp hW).2
        have hnum_drop : numOmitted V ≤ numOmitted W + 1 := by
          unfold numOmitted
          have hsub : univ.filter (fun i : Fin k => stdBasisVec F i ∉ W) ⊆
              univ.filter (fun i : Fin k => stdBasisVec F i ∉ V) := fun i hi =>
            mem_filter.mpr ⟨mem_univ _, fun hiV => (mem_filter.mp hi).2 (hcov.1 hiV)⟩
          have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
          have hcard_le1 : ((univ.filter (fun i : Fin k => stdBasisVec F i ∉ V)) \
              (univ.filter (fun i : Fin k => stdBasisVec F i ∉ W))).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro i hi j hj
            by_contra hij
            have ⟨hiV, hiW⟩ := mem_sdiff.mp hi
            have ⟨hjV, hjW⟩ := mem_sdiff.mp hj
            have hi_notV : stdBasisVec F i ∉ V := (mem_filter.mp hiV).2
            have hi_inW : stdBasisVec F i ∈ W := by
              by_contra h; exact hiW (mem_filter.mpr ⟨mem_univ _, h⟩)
            have hj_notV : stdBasisVec F j ∉ V := (mem_filter.mp hjV).2
            have hj_inW : stdBasisVec F j ∈ W := by
              by_contra h; exact hjW (mem_filter.mpr ⟨mem_univ _, h⟩)
            have hnotj : ¬ (stdBasisLine F j).1 ≤ V := fun h =>
              hj_notV (h (Submodule.subset_span (Set.mem_singleton _)))
            have hsc := sup_line_isSubspaceCover hcov.1
              (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hj_inW)) hnotj
            have hWeq : V ⊔ (stdBasisLine F j).1 = W :=
              Submodule.eq_of_le_of_finrank_eq hsc.2 (by have := hsc.1.2; have := hcov.2; omega)
            have hmem : (i, j) ∈ (univ ×ˢ univ).filter (fun p : Fin k × Fin k =>
                p.1 ≠ p.2 ∧ stdBasisVec F p.1 ∉ V ∧ stdBasisVec F p.1 ∈ V ⊔ (stdBasisLine F p.2).1) :=
              mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hij, hi_notV, hWeq.symm ▸ hi_inW⟩
            have hpos_card : 0 < simRecCount V := Finset.card_pos.mpr ⟨(i, j), hmem⟩
            omega
          omega
        have hWgt : k < Module.finrank F W + numOmitted W := by have := hcov.2; omega
        have hWtop : W ≠ ⊤ := by
          intro h; subst h
          have hntop : numOmitted (⊤ : Submodule F (Fin k → F)) = 0 := by unfold numOmitted; simp
          rw [finrank_top, Module.finrank_fin_fun, hntop] at hWgt; omega
        have hleW := Submodule.finrank_le W
        rw [Module.finrank_fin_fun] at hleW
        exact ih (k - Module.finrank F W) (by have := hcov.2; omega) W hWtop hWgt rfl
      have hsum_ge :
          ∑ W ∈ univ.filter (fun W : Submodule F (Fin k → F) => isSubspaceCover V W),
            ((subProb P W - subProb P V) / (1 - subProb P V)) * 2 ≤
          ∑ W ∈ univ.filter (fun W : Submodule F (Fin k → F) => isSubspaceCover V W),
            ((subProb P W - subProb P V) / (1 - subProb P V)) * futurePsi P W := by
        apply sum_le_sum; intro W hW
        have hcov := (mem_filter.mp hW).2
        exact mul_le_mul_of_nonneg_left (hW_ge2 W hW)
          (div_nonneg (sub_nonneg.mpr (subProb_mono P hcov.1)) hpos.le)
      have hsum_eq :
          ∑ W ∈ univ.filter (fun W : Submodule F (Fin k → F) => isSubspaceCover V W),
            ((subProb P W - subProb P V) / (1 - subProb P V)) * 2 = 2 := by
        rw [← sum_mul, ← sum_div]
        have hfilt : univ.filter (fun W : Submodule F (Fin k → F) => isSubspaceCover V W) =
            univ.filter (fun W : Submodule F (Fin k → F) => isSubspaceCover V W ∧ W ≤ ⊤) := by
          ext W; simp
        rw [hfilt, sum_cover_subProb_sub P (le_top : V ≤ ⊤), subProb_top, div_self hpos.ne', one_mul]
      have h0 : 0 ≤ (simRecCount V : ℝ) / (1 - subProb P V) := div_nonneg (Nat.cast_nonneg _) hpos.le
      linarith

/-- **Proposition 1(2) (`prop:proj-residual`), universal simultaneous-recovery floor:**
For every dimension `k ≥ 2` and every full-rank distribution `P` on `PP(F^k)`,
`R_avg(P) ≥ 2 (1 - W_1(P)) / (k (k - 1))`. -/
theorem prop_proj_residual_part2_lower {k : ℕ} (hk : 2 ≤ k) (P : ProjDist F k) :
    2 * (1 - totalWeightOne P) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ Ravg P := by
  rw [prop_proj_residual_part1_innovation, sum_occTime_simRecCount_eq_futurePsi_bot]
  have hdenom : 0 < (k : ℝ) * ((k : ℝ) - 1) := by
    have : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk; nlinarith
  rw [div_eq_inv_mul, one_div]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hdenom.le)
  -- Expand futurePsi P ⊥ over covers (which are precisely the projective lines L : ProjLine F k)
  have hbot_ne : (⊥ : Submodule F (Fin k → F)) ≠ ⊤ := by
    intro h; have := congr_arg (fun V : Submodule F (Fin k → F) => Module.finrank F V) h
    rw [finrank_bot, finrank_top, Module.finrank_fin_fun] at this; omega
  rw [futurePsi_of_ne_top P hbot_ne, subProb_bot, sub_zero, div_one]
  have hcov_lines : univ.filter (fun W : Submodule F (Fin k → F) => isSubspaceCover ⊥ W) =
      univ.image (fun L : ProjLine F k => L.1) := by
    ext W
    simp only [mem_filter, mem_univ, true_and, mem_image, isSubspaceCover, bot_le, finrank_bot, zero_add]
    exact ⟨fun h => ⟨⟨W, h.symm⟩, rfl⟩, fun ⟨L, hL⟩ => hL ▸ L.2.symm⟩
  rw [hcov_lines, Finset.sum_image (fun L1 _ L2 _ h => Subtype.ext h)]
  have hsimp : ∑ L : ProjLine F k, (subProb P L.1 - 0) / 1 * futurePsi P L.1 =
      ∑ L : ProjLine F k, P.prob L * futurePsi P L.1 := by
    apply sum_congr rfl; intro L _; rw [sub_zero, div_one, subProb_line]
  rw [hsimp]
  -- Drop standard basis lines (nonneg) and bound futurePsi P L.1 ≥ 2 on every non-basis line!
  set nonBasis := univ.filter (fun L : ProjLine F k => ∀ i : Fin k, L ≠ stdBasisLine F i)
  have hge1 : ∑ L ∈ nonBasis, P.prob L * futurePsi P L.1 ≤
      ∑ L : ProjLine F k, P.prob L * futurePsi P L.1 :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun L _ _ => mul_nonneg (P.nonneg L) (futurePsi_nonneg P L.1))
  have hge2 : ∑ L ∈ nonBasis, P.prob L * 2 ≤ ∑ L ∈ nonBasis, P.prob L * futurePsi P L.1 := by
    apply sum_le_sum; intro L hL
    have hnot_basis := (mem_filter.mp hL).2
    have hLtop : L.1 ≠ ⊤ := fun h => by
      have := L.2; rw [h, finrank_top, Module.finrank_fin_fun] at this; omega
    have hNom : numOmitted L.1 = k := by
      unfold numOmitted
      have : univ.filter (fun i : Fin k => stdBasisVec F i ∉ L.1) = univ := by
        ext i; simp only [mem_filter, mem_univ, true_and, iff_true]
        intro hi
        have hle : (stdBasisLine F i).1 ≤ L.1 := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hi)
        have heq : (stdBasisLine F i).1 = L.1 := Submodule.eq_of_le_of_finrank_eq hle ((stdBasisLine F i).2.trans L.2.symm)
        exact hnot_basis i (Subtype.ext heq.symm)
      rw [this, card_fin]
    have hgt : k < Module.finrank F L.1 + numOmitted L.1 := by rw [L.2, hNom]; omega
    exact mul_le_mul_of_nonneg_left (futurePsi_ge_two P L.1 hLtop hgt) (P.nonneg L)
  have hsum_nb : ∑ L ∈ nonBasis, P.prob L = 1 - totalWeightOne P := by
    have hinj : Function.Injective (stdBasisLine F (k := k)) := by
      intro i j h
      have hmem : stdBasisVec F i ∈ (stdBasisLine F j).1 := by
        rw [← h]; exact Submodule.subset_span (Set.mem_singleton _)
      rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
      by_contra hij
      have := congr_fun hc i
      simp [stdBasisVec, Pi.single_eq_of_ne hij] at this
    have hbasis_sum : ∑ L ∈ univ.image (stdBasisLine F (k := k)), P.prob L = totalWeightOne P := by
      rw [Finset.sum_image (fun i _ j _ h => hinj h)]; rfl
    have hcomp : nonBasis = univ \ univ.image (stdBasisLine F (k := k)) := by
      ext L; simp [nonBasis, eq_comm]
    rw [hcomp, Finset.sum_sdiff_eq_sub (subset_univ _), P.sum_one, hbasis_sum]
  have hge3 : 2 * (1 - totalWeightOne P) = ∑ L ∈ nonBasis, P.prob L * 2 := by
    rw [← sum_mul, hsum_nb, mul_comm]
  have h0 : 0 ≤ (simRecCount (⊥ : Submodule F (Fin k → F)) : ℝ) := Nat.cast_nonneg _
  linarith

/-- **Proposition 1(2), two-line proof of `A_2 ≥ 2√2 - 1`:**
For any full-rank distribution `P` on `PP(F^2)`, `T_avg(P) ≥ 2√2 - 1`. -/
theorem prop_proj_residual_part2_A2 (P : ProjDist F 2) :
    2 * Real.sqrt 2 - 1 ≤ Tavg P := by
  let p0 := P.prob (stdBasisLine F (0 : Fin 2))
  let p1 := P.prob (stdBasisLine F (1 : Fin 2))
  let W1 := p0 + p1
  have hp0_nn : 0 ≤ p0 := P.nonneg _
  have hp1_nn : 0 ≤ p1 := P.nonneg _
  have hp0_lt : p0 < 1 := by
    have hne : (stdBasisLine F (0 : Fin 2)).1 ≠ ⊤ := by
      intro h; have := (stdBasisLine F (0 : Fin 2)).2; rw [h, finrank_top, Module.finrank_fin_fun] at this; omega
    simpa [p0, subProb_line] using subProb_lt_one P hne
  have hp1_lt : p1 < 1 := by
    have hne : (stdBasisLine F (1 : Fin 2)).1 ≠ ⊤ := by
      intro h; have := (stdBasisLine F (1 : Fin 2)).2; rw [h, finrank_top, Module.finrank_fin_fun] at this; omega
    simpa [p1, subProb_line] using subProb_lt_one P hne
  have hW1_le : W1 ≤ 1 := by
    have hdisj : stdBasisLine F (0 : Fin 2) ≠ stdBasisLine F (1 : Fin 2) := by
      intro h
      have hmem : stdBasisVec F (0 : Fin 2) ∈ (stdBasisLine F (1 : Fin 2)).1 := by
        rw [← h]; exact Submodule.subset_span (Set.mem_singleton _)
      rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
      have h0 := congr_fun hc 0
      simp [stdBasisVec] at h0
    have hsub : ({stdBasisLine F (0 : Fin 2), stdBasisLine F (1 : Fin 2)} : Finset (ProjLine F 2)) ⊆ univ := subset_univ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun L _ _ => P.nonneg L)
    rw [Finset.sum_pair hdisj, P.sum_one] at hsum
    exact hsum
  -- Compute Tavg P = (1/2) * (E[τ_0] + E[τ_1]) directly from sum_expTau_eq_sum_numOmitted:
  -- Proper subspaces of F^2 are ⊥ (N=2, S=1), ⟨e_0⟩ (N=1, S=p0/(1-p0)), ⟨e_1⟩ (N=1, S=p1/(1-p1)),
  -- and all other lines L (N=2, S=P(L)/(1-P(L)) ≥ P(L))!
  have hTavg_ge : (1 / 2 : ℝ) * (1 / (1 - p1) + 1 / (1 - p0)) + (1 - W1) ≤ Tavg P := by
    unfold Tavg
    rw [sum_expTau_eq_sum_numOmitted]
    -- Keep ⊥, ⟨e_0⟩, ⟨e_1⟩, and all other lines L ≠ ⟨e_0⟩, ⟨e_1⟩
    have hlines_sum :
        ∑ L ∈ (univ.erase (stdBasisLine F (0 : Fin 2))).erase (stdBasisLine F (1 : Fin 2)), P.prob L = 1 - W1 := by
      have hne01 : stdBasisLine F (1 : Fin 2) ≠ stdBasisLine F (0 : Fin 2) := by
        intro h
        have hmem : stdBasisVec F (0 : Fin 2) ∈ (stdBasisLine F (1 : Fin 2)).1 := by
          rw [h]; exact Submodule.subset_span (Set.mem_singleton _)
        rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
        have h0 := congr_fun hc 0; simp [stdBasisVec] at h0
      have h1 : stdBasisLine F (1 : Fin 2) ∈ univ.erase (stdBasisLine F (0 : Fin 2)) := mem_erase.mpr ⟨hne01, mem_univ _⟩
      have h0 : stdBasisLine F (0 : Fin 2) ∈ (univ : Finset (ProjLine F 2)) := mem_univ _
      have hs := P.sum_one
      rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1] at hs
      linarith
    -- Every line L has occTime P L.1 = P(L)/(1 - P(L)) ≥ P(L)
    have hother_ge :
        2 + p0 / (1 - p0) + p1 / (1 - p1) + 2 * (1 - W1) ≤
        ∑ V : Submodule F (Fin 2 → F), (numOmitted V : ℝ) * occTime P V := by
      -- Subspaces of F^2 are ⊥, all 1-dim lines L, and ⊤ (where numOmitted ⊤ = 0)
      have hsub_ge :
          (numOmitted (⊥ : Submodule F (Fin 2 → F)) : ℝ) * occTime P ⊥ +
          ∑ L : ProjLine F 2, (numOmitted L.1 : ℝ) * occTime P L.1 ≤
          ∑ V : Submodule F (Fin 2 → F), (numOmitted V : ℝ) * occTime P V := by
        let S : Finset (Submodule F (Fin 2 → F)) :=
          insert ⊥ (univ.image (fun L : ProjLine F 2 => L.1))
        have hle1 : ∑ V ∈ S, (numOmitted V : ℝ) * occTime P V ≤
            ∑ V : Submodule F (Fin 2 → F), (numOmitted V : ℝ) * occTime P V := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
          intro V _ _
          by_cases hV : V = ⊤
          · rw [hV]; unfold numOmitted; simp
          · exact mul_nonneg (Nat.cast_nonneg _) (occTime_nonneg P V hV)
        have hbot_not : (⊥ : Submodule F (Fin 2 → F)) ∉ univ.image (fun L : ProjLine F 2 => L.1) := by
          simp only [mem_image, mem_univ, true_and, not_exists]
          intro L hL; have := L.2; rw [hL, finrank_bot] at this; omega
        rw [Finset.sum_insert hbot_not, Finset.sum_image (fun L1 _ L2 _ h => Subtype.ext h)] at hle1
        exact hle1
      have hNbot : numOmitted (⊥ : Submodule F (Fin 2 → F)) = 2 := by
        unfold numOmitted
        have : univ.filter (fun i : Fin 2 => stdBasisVec F i ∉ (⊥ : Submodule F (Fin 2 → F))) = univ := by
          ext i; simp only [mem_filter, mem_univ, true_and, Submodule.mem_bot, iff_true]
          intro h; have := congr_fun h i; simp [stdBasisVec] at this
        rw [this, card_fin]
      have hN0 : numOmitted (stdBasisLine F (0 : Fin 2)).1 = 1 := by
        unfold numOmitted
        have h0in : stdBasisVec F (0 : Fin 2) ∈ (stdBasisLine F (0 : Fin 2)).1 :=
          Submodule.mem_span_singleton_self _
        have h1out : stdBasisVec F (1 : Fin 2) ∉ (stdBasisLine F (0 : Fin 2)).1 := by
          intro h; rcases Submodule.mem_span_singleton.mp h with ⟨c, hc⟩
          have := congr_fun hc 1; simp [stdBasisVec] at this
        have : univ.filter (fun i : Fin 2 => stdBasisVec F i ∉ (stdBasisLine F (0 : Fin 2)).1) = {1} := by
          ext i; fin_cases i
          · simp [h0in]
          · simp [h1out]
        rw [this, card_singleton]
      have hN1 : numOmitted (stdBasisLine F (1 : Fin 2)).1 = 1 := by
        unfold numOmitted
        have h1in : stdBasisVec F (1 : Fin 2) ∈ (stdBasisLine F (1 : Fin 2)).1 :=
          Submodule.mem_span_singleton_self _
        have h0out : stdBasisVec F (0 : Fin 2) ∉ (stdBasisLine F (1 : Fin 2)).1 := by
          intro h; rcases Submodule.mem_span_singleton.mp h with ⟨c, hc⟩
          have := congr_fun hc 0; simp [stdBasisVec] at this
        have : univ.filter (fun i : Fin 2 => stdBasisVec F i ∉ (stdBasisLine F (1 : Fin 2)).1) = {0} := by
          ext i; fin_cases i
          · simp [h0out]
          · simp [h1in]
        rw [this, card_singleton]
      have hNother : ∀ L : ProjLine F 2, L ≠ stdBasisLine F (0 : Fin 2) → L ≠ stdBasisLine F (1 : Fin 2) → numOmitted L.1 = 2 := by
        intro L h0 h1
        unfold numOmitted
        have : univ.filter (fun i : Fin 2 => stdBasisVec F i ∉ L.1) = univ := by
          ext i; simp only [mem_filter, mem_univ, true_and, iff_true]
          intro hi
          have hle : (stdBasisLine F i).1 ≤ L.1 := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hi)
          have heq : (stdBasisLine F i).1 = L.1 := Submodule.eq_of_le_of_finrank_eq hle ((stdBasisLine F i).2.trans L.2.symm)
          fin_cases i
          · exact h0 (Subtype.ext heq.symm)
          · exact h1 (Subtype.ext heq.symm)
        rw [this, card_fin]
      have hne01 : stdBasisLine F (1 : Fin 2) ≠ stdBasisLine F (0 : Fin 2) := by
        intro h; have hmem : stdBasisVec F 0 ∈ (stdBasisLine F (1 : Fin 2)).1 := by
          rw [h]; exact Submodule.subset_span (Set.mem_singleton _)
        rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
        have := congr_fun hc 0; simp [stdBasisVec] at this
      have hL_split :
          ∑ L : ProjLine F 2, (numOmitted L.1 : ℝ) * occTime P L.1 =
          p0 / (1 - p0) + p1 / (1 - p1) +
          ∑ L ∈ (univ.erase (stdBasisLine F (0 : Fin 2))).erase (stdBasisLine F (1 : Fin 2)),
            2 * (P.prob L / (1 - P.prob L)) := by
        have h0 : stdBasisLine F (0 : Fin 2) ∈ (univ : Finset (ProjLine F 2)) := mem_univ _
        have h1 : stdBasisLine F (1 : Fin 2) ∈ univ.erase (stdBasisLine F (0 : Fin 2)) := mem_erase.mpr ⟨hne01, mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h1]
        have hne_top : ∀ L : ProjLine F 2, L.1 ≠ ⊤ := fun L h => by
          have := L.2; rw [h, finrank_top, Module.finrank_fin_fun] at this; omega
        rw [hN0, hN1, occTime_line P _ (hne_top _), occTime_line P _ (hne_top _)]
        simp only [Nat.cast_one, one_mul, add_assoc]
        congr 2
        apply sum_congr rfl; intro L hL
        have hne1 : L ≠ stdBasisLine F (1 : Fin 2) := (mem_erase.mp hL).1
        have hne0 : L ≠ stdBasisLine F (0 : Fin 2) := (mem_erase.mp (mem_erase.mp hL).2).1
        rw [hNother L hne0 hne1, occTime_line P L (hne_top L)]; norm_num
      have hge_other :
          2 * (1 - W1) ≤
          ∑ L ∈ (univ.erase (stdBasisLine F (0 : Fin 2))).erase (stdBasisLine F (1 : Fin 2)),
            2 * (P.prob L / (1 - P.prob L)) := by
        rw [← hlines_sum, mul_sum]
        apply sum_le_sum; intro L _
        have hne_top : L.1 ≠ ⊤ := fun h => by
          have := L.2; rw [h, finrank_top, Module.finrank_fin_fun] at this; omega
        have hlt1 : P.prob L < 1 := by simpa [subProb_line] using subProb_lt_one P hne_top
        have hnn : 0 ≤ P.prob L := P.nonneg L
        have h1 : P.prob L ≤ P.prob L / (1 - P.prob L) := by
          rw [le_div_iff₀ (by linarith)]
          nlinarith
        linarith
      rw [hNbot, occTime_bot, hL_split] at hsub_ge
      norm_num at hsub_ge
      linarith
    have hident : 1 / (1 - p1) + 1 / (1 - p0) = 2 + p0 / (1 - p0) + p1 / (1 - p1) := by
      field_simp; ring
    have h2cast : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2cast]
    linarith
  -- Now convexity (1/(1-p0) + 1/(1-p1))/2 ≥ 1/(1 - W1/2) and AM--GM ≥ 2√2 - 1!
  have hconv : 1 / (1 - W1 / 2) ≤ (1 / 2 : ℝ) * (1 / (1 - p1) + 1 / (1 - p0)) := by
    have h1 : 0 < 1 - p0 := by linarith
    have h2 : 0 < 1 - p1 := by linarith
    have h3 : 0 < 1 - W1 / 2 := by linarith
    rw [div_le_iff₀ h3]
    have hsq : 0 ≤ (p0 - p1) ^ 2 / ((1 - p0) * (1 - p1)) := div_nonneg (sq_nonneg _) (mul_pos h1 h2).le
    have hid : (1 / 2 : ℝ) * (1 / (1 - p1) + 1 / (1 - p0)) * (1 - W1 / 2) - 1 =
        (1 / 4 : ℝ) * ((p0 - p1) ^ 2 / ((1 - p0) * (1 - p1))) := by
      simp only [W1]; field_simp; ring
    linarith
  have hamgm : 2 * Real.sqrt 2 - 1 ≤ 1 / (1 - W1 / 2) + (1 - W1) := by
    set u := 1 - W1 / 2
    have hu : 0 < u := by simp only [u]; linarith
    have hsq : 0 ≤ (Real.sqrt 2 * u - 1) ^ 2 := sq_nonneg _
    have hrt : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h1 : 2 * Real.sqrt 2 * u ≤ 2 * u ^ 2 + 1 := by
      nlinarith [hsq, hrt]
    have h2 : 2 * Real.sqrt 2 ≤ 2 * u + 1 / u := by
      rw [← mul_le_mul_iff_left₀ hu]
      calc
        2 * Real.sqrt 2 * u ≤ 2 * u ^ 2 + 1 := h1
        _ = (2 * u + 1 / u) * u := by field_simp
    have h3 : 1 - W1 = 2 * u - 1 := by simp only [u]; ring
    linarith
  linarith

/-! ### Part 3: Asymptotic Upper Bound `R_avg(G_k) ≤ (1 - W_1) T*_avg + o(1)` (eq. (23)) -/

/-- **Proposition 1(3) (eq. (23)):**
Exact finite-`k` identity and asymptotic upper bound for `R_avg(G_k)` in terms of `T*_avg`
and projected average expectations `T_avg(G_{k,-j})`. -/
theorem prop_proj_residual_part3_identity {k : ℕ} (hk : 1 ≤ k) (Tstar_avg : ℝ)
    (Tavg_k : ℝ) (Tavg_proj : Fin k → ℝ) (p : Fin k → ℝ)
    (_hp_nn : ∀ j, 0 ≤ p j) (hp_lt : ∀ j, p j < 1)
    (_hproj_lb : ∀ j, ((k : ℝ) - 1) * Tstar_avg ≤ Tavg_proj j) :
    let W1 := ∑ j : Fin k, p j
    let R := Tavg_k - (1 / (k : ℝ)) * ∑ j : Fin k, Tavg_proj j / (1 - p j)
    let Delta := fun j => Tavg_proj j - ((k : ℝ) - 1) * Tstar_avg
    R = (Tavg_k - (k : ℝ) * Tstar_avg) + (1 - W1) * Tstar_avg -
        ((k : ℝ) - 1) * Tstar_avg / (k : ℝ) * (∑ j : Fin k, p j ^ 2 / (1 - p j)) +
        Tstar_avg / (k : ℝ) * W1 -
        (1 / (k : ℝ)) * ∑ j : Fin k, Delta j / (1 - p j) := by
  intro W1 R Delta
  have hk_pos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ j : Fin k,
      Tavg_proj j / (1 - p j) =
        ((k : ℝ) - 1) * Tstar_avg * (1 + p j + p j ^ 2 / (1 - p j)) + Delta j / (1 - p j) := by
    intro j
    have h1 : 1 - p j ≠ 0 := ne_of_gt (sub_pos.mpr (hp_lt j))
    simp only [Delta]
    field_simp
    ring
  have hsum : ∑ j : Fin k, Tavg_proj j / (1 - p j) =
      ((k : ℝ) - 1) * Tstar_avg * ((k : ℝ) + W1 + ∑ j : Fin k, p j ^ 2 / (1 - p j)) +
      ∑ j : Fin k, Delta j / (1 - p j) := by
    simp_rw [hterm, sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, card_fin, nsmul_eq_mul, mul_one]
    rfl
  simp only [R]
  rw [hsum]
  field_simp
  ring

end PropProjResidual

end InfoTheory.PaperProofs.DnaRandomAccessSharpBounds
