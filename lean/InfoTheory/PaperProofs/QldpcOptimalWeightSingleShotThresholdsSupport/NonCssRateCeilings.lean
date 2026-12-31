import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.SuperlogConverses
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.RateDual
import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.RateCeilings

/-!
# End-to-End Non-CSS Rate Ceilings (Theorem 1(b), `thm:rate-ceilings`)

Connects `ExistsBinaryStabilizerCode n k d w` (with `d_n / ln n → ∞`) directly to
`RateDual.Rows` (`I3`–`I8`, `I9''`, `I10`–`I13`) and proves the full end-to-end asymptotic
rate ceilings of Theorem 1(b):
- `w = 3`: `limsup (k_n / n) ≤ 0`,
- `w = 4`: `limsup (k_n / n) ≤ 5 / 42`,
- `w ≥ 5`: `limsup (k_n / n) ≤ (w - 3) * (w - 2) / (w^2 + 1)`.

Key stages:
1. `SiteCode` and `lem_site_deletion`: `T` rounds of unit-syndrome greedy pivot deletion on
   any coordinate-aligned subspace `∏_q U_q ⊆ Pauli m` with retained original check rows
   `kept ⊆ Fin s`, preserving `K = (∑ dim U_q) - |kept|`, linear independence of `kept`,
   original check weights `≤ w`, and logical cost `≥ d`.
2. `siteCode_moore_bound`: applies `IncidenceMoore.lem_graph_moore` (`t = 0`) to any set of
   weight-`2`-syndrome single-site vectors in `∏_q U_q` on light sites.
3. End-to-end derivation of `RateDual.Rows` from `ExistsBinaryStabilizerCode n k d w` via
   `lem_quantum_deletion`, `V_sel ⊕ span P`, `W_J` (`I3`), `W_J^0` (`I4, I7, I8, I9'', I10–I13`),
   and `RateDual.{dual_three, dual_four, dual_wide}`.
-/

noncomputable section

open scoped BigOperators Matrix
open Filter Topology

namespace InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.NonCssRateCeilings

open InfoTheory.Problems.QuantumLdpcRateDistance
open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.WeightedDeletion
open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.IncidenceMoore
open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.SuperlogConverses
open InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.RateDual
open InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.RateCeilings

/-! ### 1. Coordinate-Aligned Site Code & Unit-Syndrome Pivot Deletion -/

/-- A Pauli vector `v : Pauli m` lies in the coordinate-aligned subspace `∏_q U_q` iff
`(v.1 q, v.2 q) ∈ U q` for every qubit `q : Fin m`. -/
def inSiteSpace {m : ℕ} (U : Fin m → Submodule (ZMod 2) (ZMod 2 × ZMod 2)) (v : Pauli m) : Prop :=
  ∀ q : Fin m, (v.1 q, v.2 q) ∈ U q

/-- Coordinate-aligned binary symplectic subspace code with retained original check rows
`kept ⊆ Fin s` (each of Pauli weight `≤ w`), positive site costs `c`, and minimum logical cost `d`. -/
structure SiteCode (m s w : ℕ) (d : ℝ) where
  R : Fin s → Pauli m
  row_wt : ∀ a : Fin s, pauliWeight (R a) ≤ w
  kept : Finset (Fin s)
  U : Fin m → Submodule (ZMod 2) (ZMod 2 × ZMod 2)
  c : Fin m → ℝ
  c_pos : ∀ q : Fin m, 0 < c q
  ker_dist : ∀ v : Pauli m, inSiteSpace U v → v ≠ 0 →
    (∀ a ∈ kept, symp (R a) v = 0) → d ≤ pauliCost c v

/-- Total site-space dimension `∑_q dim(U_q)`. -/
def SiteCode.totalDim {m s w : ℕ} {d : ℝ} (sc : SiteCode m s w d) : ℕ :=
  ∑ q : Fin m, Module.finrank (ZMod 2) (sc.U q)

/-- Total site cost `∑_q c_q`. -/
def SiteCode.totalCost {m s w : ℕ} {d : ℝ} (sc : SiteCode m s w d) : ℝ :=
  ∑ q : Fin m, sc.c q

/-- Syndrome weight of a single-site vector `singlePauli q p` on the retained rows `sc.kept`. -/
def SiteCode.keptSyndWt {m s w : ℕ} {d : ℝ} (sc : SiteCode m s w d)
    (q : Fin m) (p : ZMod 2 × ZMod 2) : ℕ :=
  (sc.kept.filter fun a => symp (sc.R a) (singlePauli q p) ≠ 0).card

/-- A site `q` is *unit-bad* at cost threshold `M` if `c_q ≤ M` and `U_q` contains a nonzero
vector `p` with syndrome weight `1` on `sc.kept`. -/
def SiteCode.IsUnitBad {m s w : ℕ} {d : ℝ} (sc : SiteCode m s w d) (M : ℝ) (q : Fin m) : Prop :=
  sc.c q ≤ M ∧ ∃ p ∈ sc.U q, p ≠ 0 ∧ sc.keptSyndWt q p = 1

/-- Every 1- or 2-dimensional subspace `U ≤ ZMod 2 × ZMod 2` containing `p ≠ 0` has a
complementary subspace `U' ≤ U` with `p ∉ U'` and `finrank U' + 1 = finrank U`. -/
lemma exists_complement_in_zmod2_pair (U : Submodule (ZMod 2) (ZMod 2 × ZMod 2))
    {p : ZMod 2 × ZMod 2} (hpU : p ∈ U) (hp0 : p ≠ 0) :
    ∃ U' : Submodule (ZMod 2) (ZMod 2 × ZMod 2),
      U' ≤ U ∧ p ∉ U' ∧ Module.finrank (ZMod 2) U' + 1 = Module.finrank (ZMod 2) U := by
  classical
  have h1 : 1 ≤ Module.finrank (ZMod 2) U := by
    have hsp : Submodule.span (ZMod 2) ({p} : Set (ZMod 2 × ZMod 2)) ≤ U :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hpU)
    have hdim1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) ({p} : Set (ZMod 2 × ZMod 2))) = 1 :=
      finrank_span_singleton hp0
    exact hdim1 ▸ Submodule.finrank_mono hsp
  have hle2 : Module.finrank (ZMod 2) U ≤ 2 := by
    have := Submodule.finrank_le U
    simpa [Module.finrank_prod, Module.finrank_self] using this
  by_cases hdim : Module.finrank (ZMod 2) U = 1
  · refine ⟨⊥, bot_le, fun h => hp0 (by simpa using h), ?_⟩
    simp [hdim]
  · have hdim2 : Module.finrank (ZMod 2) U = 2 := by omega
    -- `U = ⊤`, so pick any `q ≠ 0, q ≠ p` in `ZMod 2 × ZMod 2`
    have htop : U = ⊤ := Submodule.eq_top_of_finrank_eq (by
      simpa [Module.finrank_prod, Module.finrank_self] using hdim2)
    have hex : ∃ q : ZMod 2 × ZMod 2, q ≠ 0 ∧ q ≠ p := by
      rcases p with ⟨a, b⟩
      fin_cases a <;> fin_cases b
      · exact absurd rfl hp0
      · exact ⟨(1, 0), by decide, by decide⟩
      · exact ⟨(0, 1), by decide, by decide⟩
      · exact ⟨(1, 0), by decide, by decide⟩
    obtain ⟨q, hq0, hqp⟩ := hex
    refine ⟨Submodule.span (ZMod 2) {q}, by rw [htop]; exact le_top, ?_, ?_⟩
    · intro hmem
      rw [Submodule.mem_span_singleton] at hmem
      obtain ⟨c, hc⟩ := hmem
      fin_cases c
      · change (0 : ZMod 2) • q = p at hc; rw [zero_smul] at hc; exact hp0 hc.symm
      · change (1 : ZMod 2) • q = p at hc; rw [one_smul] at hc; exact hqp hc
    · rw [finrank_span_singleton hq0, hdim2]

/-- Greedy selection of a batch `W ⊆ U1` with distinct pivot rows `piv : Fin m → Fin s`:
since every row `R a` has support size `≤ w`, `w * W.card ≥ U1.card`. -/
lemma greedy_distinct_pivots {m s w : ℕ} (R : Fin s → Pauli m)
    (hwt : ∀ a : Fin s, pauliWeight (R a) ≤ w)
    (U1 : Finset (Fin m)) (piv : Fin m → Fin s)
    (hinc : ∀ q ∈ U1, q ∈ pauliSupp (R (piv q))) :
    ∃ W ⊆ U1, Set.InjOn piv W ∧ U1.card ≤ w * W.card := by
  classical
  induction hcard : U1.card using Nat.strong_induction_on generalizing U1 with
  | _ k ih =>
    by_cases hne : U1.Nonempty
    · obtain ⟨q0, hq0⟩ := hne
      let U1' := U1.filter fun q => piv q ≠ piv q0
      have hsub : U1' ⊆ U1 := Finset.filter_subset _ _
      have hq0_not : q0 ∉ U1' := fun h => (Finset.mem_filter.mp h).2 rfl
      have hlt : U1'.card < k := by
        rw [← hcard]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => hq0_not (h ▸ hq0)⟩)
      obtain ⟨W', hW'sub, hW'inj, hW'card⟩ := ih U1'.card hlt U1' (fun q hq => hinc q (hsub hq)) rfl
      have hrem : (U1 \ U1').card ≤ w := by
        have hsub_supp : U1 \ U1' ⊆ pauliSupp (R (piv q0)) := by
          intro q hq
          obtain ⟨hqU, hqnot⟩ := Finset.mem_sdiff.mp hq
          have hpiv_eq : piv q = piv q0 := by
            by_contra hne'
            exact hqnot (Finset.mem_filter.mpr ⟨hqU, hne'⟩)
          rw [← hpiv_eq]; exact hinc q hqU
        exact (Finset.card_le_card hsub_supp).trans (hwt (piv q0))
      have hq0_notW' : q0 ∉ W' := fun h => hq0_not (hW'sub h)
      refine ⟨insert q0 W', Finset.insert_subset hq0 (hW'sub.trans hsub), ?_, ?_⟩
      · intro q1 hq1 q2 hq2 heq
        rcases Finset.mem_insert.mp hq1 with rfl | h1 <;>
        rcases Finset.mem_insert.mp hq2 with rfl | h2
        · rfl
        · exact absurd heq.symm (Finset.mem_filter.mp (hW'sub h2)).2
        · exact absurd heq (Finset.mem_filter.mp (hW'sub h1)).2
        · exact hW'inj h1 h2 heq
      · rw [Finset.card_insert_of_notMem hq0_notW', mul_add, mul_one]
        have hU1_split : U1.card = U1'.card + (U1 \ U1').card := by
          have := Finset.card_sdiff_add_card_eq_card hsub
          omega
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      have hk0 : k = 0 := by simpa using hcard.symm
      subst hk0
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩

open Classical in
/-- **One Unit-Syndrome Pivot Deletion Round on `SiteCode`:**
Given a `SiteCode` with `U1 = {q | sc.IsUnitBad M q}`, produces a new `SiteCode sc'` on the
SAME original check rows `sc.R` with:
- `sc'.kept ⊆ sc.kept` (pure subset of original rows!),
- `sc'.U q ≤ sc.U q` for every `q`,
- `sc'.totalDim + Δ = sc.totalDim` and `sc'.kept.card + Δ = sc.kept.card` where `U1.card ≤ w * Δ`,
- `sc'.totalCost ≤ w * sc.totalCost` (for `1 ≤ w`). -/
theorem site_deletion_one_round {m s w : ℕ} {d M : ℝ} (hw : 1 ≤ w)
    (sc : SiteCode m s w d) :
    let U1 : Finset (Fin m) := Finset.univ.filter fun q => sc.IsUnitBad M q
    ∃ (sc' : SiteCode m s w d) (Δ : ℕ),
      sc'.R = sc.R ∧
      sc'.kept ⊆ sc.kept ∧
      (∀ q, sc'.U q ≤ sc.U q) ∧
      sc'.totalDim + Δ = sc.totalDim ∧
      sc'.kept.card + Δ = sc.kept.card ∧
      U1.card ≤ w * Δ ∧
      sc'.totalCost ≤ (w : ℝ) * sc.totalCost := by
  intro U1
  by_cases hU1_empty : U1 = ∅
  · refine ⟨sc, 0, rfl, Finset.Subset.refl _, fun _ => le_rfl, rfl, rfl, by simp [hU1_empty], ?_⟩
    have hw1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    have hcost_nn : 0 ≤ sc.totalCost := Finset.sum_nonneg fun q _ => (sc.c_pos q).le
    nlinarith
  have hU1_ne : U1.Nonempty := Finset.nonempty_iff_ne_empty.mpr hU1_empty
  obtain ⟨q_def, hq_def⟩ := hU1_ne
  -- For each `q ∈ U1`, choose its unit-syndrome vector `v_q ∈ sc.U q` and unique pivot row `a_q ∈ sc.kept`
  have hpick : ∀ q : Fin m, q ∈ U1 →
      ∃ (p : ZMod 2 × ZMod 2) (a : Fin s),
        p ∈ sc.U q ∧ p ≠ 0 ∧ a ∈ sc.kept ∧
        symp (sc.R a) (singlePauli q p) = 1 ∧
        ∀ b ∈ sc.kept, symp (sc.R b) (singlePauli q p) ≠ 0 → b = a := by
    intro q hq
    obtain ⟨_, p, hpU, hp0, hwt1⟩ := (Finset.mem_filter.mp hq).2
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hwt1
    have ha_mem : a ∈ sc.kept.filter fun b => symp (sc.R b) (singlePauli q p) ≠ 0 := by
      rw [ha_eq]; exact Finset.mem_singleton_self a
    obtain ⟨ha_kept, ha_ne⟩ := Finset.mem_filter.mp ha_mem
    have ha_one : symp (sc.R a) (singlePauli q p) = 1 := by
      have hz1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      exact hz1 _ ha_ne
    refine ⟨p, a, hpU, hp0, ha_kept, ha_one, fun b hb hne => ?_⟩
    have hb_mem : b ∈ sc.kept.filter fun b => symp (sc.R b) (singlePauli q p) ≠ 0 :=
      Finset.mem_filter.mpr ⟨hb, hne⟩
    rw [ha_eq, Finset.mem_singleton] at hb_mem
    exact hb_mem
  let a_def : Fin s := (hpick q_def hq_def).choose_spec.choose
  let vOf (q : Fin m) : ZMod 2 × ZMod 2 :=
    if hq : q ∈ U1 then (hpick q hq).choose else 0
  let piv (q : Fin m) : Fin s :=
    if hq : q ∈ U1 then (hpick q hq).choose_spec.choose else a_def
  have hinc : ∀ q ∈ U1, q ∈ pauliSupp (sc.R (piv q)) := by
    intro q hq
    have hspec := (hpick q hq).choose_spec.choose_spec
    have hsymp1 : symp (sc.R (piv q)) (singlePauli q (vOf q)) = 1 := by
      simp only [vOf, piv, hq, ↓reduceDIte]; exact hspec.2.2.2.1
    rw [symp_single] at hsymp1
    simp only [pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hzero
    push Not at hzero
    rw [hzero.1, hzero.2] at hsymp1
    simp at hsymp1
  obtain ⟨W, hW_sub, hW_inj, hW_card⟩ := greedy_distinct_pivots sc.R sc.row_wt U1 piv hinc
  -- Choose complementary subspaces `U' q ≤ sc.U q` for each `q ∈ W`
  have hcomp : ∀ q : Fin m, q ∈ W →
      ∃ U' : Submodule (ZMod 2) (ZMod 2 × ZMod 2),
        U' ≤ sc.U q ∧ vOf q ∉ U' ∧
        Module.finrank (ZMod 2) U' + 1 = Module.finrank (ZMod 2) (sc.U q) := by
    intro q hqW
    have hqU := hW_sub hqW
    have hspec := (hpick q hqU).choose_spec.choose_spec
    exact exists_complement_in_zmod2_pair (sc.U q)
      (by simp only [vOf, hqU, ↓reduceDIte]; exact hspec.1)
      (by simp only [vOf, hqU, ↓reduceDIte]; exact hspec.2.1)
  let U' (q : Fin m) : Submodule (ZMod 2) (ZMod 2 × ZMod 2) :=
    if hq : q ∈ W then (hcomp q hq).choose else sc.U q
  let kept' : Finset (Fin s) := sc.kept \ W.image piv
  let c' (i : Fin m) : ℝ :=
    sc.c i + ∑ j ∈ W.filter (fun j => i ∈ pauliSupp (sc.R (piv j)) \ {j}), sc.c j
  have hc'_pos : ∀ i : Fin m, 0 < c' i := fun i =>
    add_pos_of_pos_of_nonneg (sc.c_pos i) (Finset.sum_nonneg fun j _ => (sc.c_pos j).le)
  -- Key lifting lemma: any nonzero `w' ∈ ∏ U' q` orthogonal to `kept'` lifts to a nonzero `w ∈ ∏ U q`
  -- orthogonal to `sc.kept` with `pauliCost sc.c w ≤ pauliCost c' w'`!
  have hker_dist : ∀ w' : Pauli m, inSiteSpace U' w' → w' ≠ 0 →
      (∀ a ∈ kept', symp (sc.R a) w' = 0) → d ≤ pauliCost c' w' := by
    intro w' hw'U hw'0 hw'orth
    let coeff (j : Fin m) : ZMod 2 := symp (sc.R (piv j)) w'
    let w : Pauli m := w' + ∑ j ∈ W, coeff j • singlePauli j (vOf j)
    have hw_in : inSiteSpace sc.U w := by
      intro q
      have hw'_in : (w'.1 q, w'.2 q) ∈ sc.U q := by
        have h1 := hw'U q
        by_cases hq : q ∈ W
        · simp only [U', hq, ↓reduceDIte] at h1; exact (hcomp q hq).choose_spec.1 h1
        · simp only [U', hq, ↓reduceDIte] at h1; exact h1
      have hsum_in : ((∑ j ∈ W, coeff j • singlePauli j (vOf j)).1 q,
                      (∑ j ∈ W, coeff j • singlePauli j (vOf j)).2 q) ∈ sc.U q := by
        have h1 : (∑ j ∈ W, coeff j • singlePauli j (vOf j)).1 q =
            ∑ j ∈ W, coeff j * (singlePauli j (vOf j)).1 q := by
          simp [Prod.fst_sum, Finset.sum_apply, smul_eq_mul]
        have h2 : (∑ j ∈ W, coeff j • singlePauli j (vOf j)).2 q =
            ∑ j ∈ W, coeff j * (singlePauli j (vOf j)).2 q := by
          simp [Prod.snd_sum, Finset.sum_apply, smul_eq_mul]
        rw [h1, h2]
        by_cases hq : q ∈ W
        · rw [Finset.sum_eq_single q (fun j _ hj => by simp [singlePauli, Pi.single_eq_of_ne (Ne.symm hj)])
                (fun h => absurd hq h),
              Finset.sum_eq_single q (fun j _ hj => by simp [singlePauli, Pi.single_eq_of_ne (Ne.symm hj)])
                (fun h => absurd hq h)]
          simp only [singlePauli, Pi.single_eq_same]
          have hvq : vOf q ∈ sc.U q := by
            simp only [vOf, hW_sub hq, ↓reduceDIte]; exact (hpick q (hW_sub hq)).choose_spec.choose_spec.1
          exact (sc.U q).smul_mem (coeff q) hvq
        · rw [Finset.sum_eq_zero (fun j hj => by
                have hne : q ≠ j := fun h => hq (h ▸ hj)
                simp [singlePauli, Pi.single_eq_of_ne hne]),
              Finset.sum_eq_zero (fun j hj => by
                have hne : q ≠ j := fun h => hq (h ▸ hj)
                simp [singlePauli, Pi.single_eq_of_ne hne])]
          exact (sc.U q).zero_mem
      have heq : (w.1 q, w.2 q) = (w'.1 q, w'.2 q) +
          ((∑ j ∈ W, coeff j • singlePauli j (vOf j)).1 q,
           (∑ j ∈ W, coeff j • singlePauli j (vOf j)).2 q) := rfl
      rw [heq]; exact (sc.U q).add_mem hw'_in hsum_in
    have hw_ne0 : w ≠ 0 := by
      intro hw0
      apply hw'0
      -- Show `w' = 0` coordinate by coordinate
      apply Prod.ext <;> funext q
      · have hq0 : (w.1 q, w.2 q) = (0, 0) := by rw [hw0]; rfl
        by_cases hq : q ∈ W
        · -- On `q ∈ W`: `(w'.1 q, w'.2 q) ∈ U' q`, while `vOf q ∉ U' q`!
          have hpair : (w'.1 q, w'.2 q) + coeff q • vOf q = (0, 0) := by
            convert hq0 using 1
            refine Prod.ext ?_ ?_
            · simp only [w, Prod.fst_add, Pi.add_apply, Prod.fst_sum, Finset.sum_apply,
                Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
              congr 1
              rw [Finset.sum_eq_single q (fun j _ hj => by simp [singlePauli, Pi.single_eq_of_ne (Ne.symm hj)])
                (fun h => absurd hq h)]
              simp [singlePauli]
            · simp only [w, Prod.snd_add, Pi.add_apply, Prod.snd_sum, Finset.sum_apply,
                Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
              congr 1
              rw [Finset.sum_eq_single q (fun j _ hj => by simp [singlePauli, Pi.single_eq_of_ne (Ne.symm hj)])
                (fun h => absurd hq h)]
              simp [singlePauli]
          have hcq0 : coeff q = 0 := by
            by_contra hcne
            have hc1 : coeff q = 1 := by
              have hz1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
              exact hz1 _ hcne
            rw [hc1, one_smul] at hpair
            have heq_v : vOf q = (w'.1 q, w'.2 q) := by
              have hz2 : ∀ a b : ZMod 2 × ZMod 2, a + b = (0, 0) → b = a := by decide
              exact hz2 _ _ hpair
            have hmemU' : (w'.1 q, w'.2 q) ∈ (hcomp q hq).choose := by
              have h1 := hw'U q; simp only [U', hq, ↓reduceDIte] at h1; exact h1
            rw [← heq_v] at hmemU'
            exact (hcomp q hq).choose_spec.2.1 hmemU'
          rw [hcq0, zero_smul, add_zero] at hpair
          exact congrArg Prod.fst hpair
        · have h1 : (∑ j ∈ W, coeff j • singlePauli j (vOf j)).1 q = 0 := by
            simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
            exact Finset.sum_eq_zero fun j hj => by
              have hne : q ≠ j := fun h => hq (h ▸ hj)
              simp [singlePauli, Pi.single_eq_of_ne hne]
          have hq1 := congrArg Prod.fst hq0
          simp only [w, Prod.fst_add, Pi.add_apply, h1, add_zero] at hq1
          exact hq1
      · have hq0 : (w.1 q, w.2 q) = (0, 0) := by rw [hw0]; rfl
        by_cases hq : q ∈ W
        · have hpair : (w'.1 q, w'.2 q) + coeff q • vOf q = (0, 0) := by
            convert hq0 using 1
            refine Prod.ext ?_ ?_
            · simp only [w, Prod.fst_add, Pi.add_apply, Prod.fst_sum, Finset.sum_apply,
                Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
              congr 1
              rw [Finset.sum_eq_single q (fun j _ hj => by simp [singlePauli, Pi.single_eq_of_ne (Ne.symm hj)])
                (fun h => absurd hq h)]
              simp [singlePauli]
            · simp only [w, Prod.snd_add, Pi.add_apply, Prod.snd_sum, Finset.sum_apply,
                Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
              congr 1
              rw [Finset.sum_eq_single q (fun j _ hj => by simp [singlePauli, Pi.single_eq_of_ne (Ne.symm hj)])
                (fun h => absurd hq h)]
              simp [singlePauli]
          have hcq0 : coeff q = 0 := by
            by_contra hcne
            have hc1 : coeff q = 1 := by
              have hz1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
              exact hz1 _ hcne
            rw [hc1, one_smul] at hpair
            have heq_v : vOf q = (w'.1 q, w'.2 q) := by
              have hz2 : ∀ a b : ZMod 2 × ZMod 2, a + b = (0, 0) → b = a := by decide
              exact hz2 _ _ hpair
            have hmemU' : (w'.1 q, w'.2 q) ∈ (hcomp q hq).choose := by
              have h1 := hw'U q; simp only [U', hq, ↓reduceDIte] at h1; exact h1
            rw [← heq_v] at hmemU'
            exact (hcomp q hq).choose_spec.2.1 hmemU'
          rw [hcq0, zero_smul, add_zero] at hpair
          exact congrArg Prod.snd hpair
        · have h2 : (∑ j ∈ W, coeff j • singlePauli j (vOf j)).2 q = 0 := by
            simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
            exact Finset.sum_eq_zero fun j hj => by
              have hne : q ≠ j := fun h => hq (h ▸ hj)
              simp [singlePauli, Pi.single_eq_of_ne hne]
          have hq2 := congrArg Prod.snd hq0
          simp only [w, Prod.snd_add, Pi.add_apply, h2, add_zero] at hq2
          exact hq2
    have hw_orth : ∀ a ∈ sc.kept, symp (sc.R a) w = 0 := by
      intro a ha
      rw [show w = w' + ∑ j ∈ W, coeff j • singlePauli j (vOf j) from rfl,
          symp_add_right, symp_sum_right]
      by_cases hap : a ∈ W.image piv
      · obtain ⟨j0, hj0W, rfl⟩ := Finset.mem_image.mp hap
        rw [Finset.sum_eq_single j0]
        · rw [symp_smul_right]
          have h1 : symp (sc.R (piv j0)) (singlePauli j0 (vOf j0)) = 1 := by
            simp only [vOf, piv, hW_sub hj0W, ↓reduceDIte]
            exact (hpick j0 (hW_sub hj0W)).choose_spec.choose_spec.2.2.2.1
          rw [h1, mul_one]; exact CharTwo.add_self_eq_zero _
        · intro j hjW hjne
          rw [symp_smul_right]
          have h0 : symp (sc.R (piv j0)) (singlePauli j (vOf j)) = 0 := by
            by_contra hne0
            have heq := (hpick j (hW_sub hjW)).choose_spec.choose_spec.2.2.2.2 (piv j0) ha
              (by simpa only [vOf, hW_sub hjW, ↓reduceDIte] using hne0)
            have hpiv_eq : piv j0 = piv j := by simpa only [piv, hW_sub hjW, ↓reduceDIte] using heq
            exact hjne (hW_inj hjW hj0W hpiv_eq.symm)
          rw [h0, mul_zero]
        · intro h; exact absurd hj0W h
      · have ha' : a ∈ kept' := Finset.mem_sdiff.mpr ⟨ha, hap⟩
        rw [hw'orth a ha', zero_add]
        apply Finset.sum_eq_zero
        intro j hjW
        rw [symp_smul_right]
        have h0 : symp (sc.R a) (singlePauli j (vOf j)) = 0 := by
          by_contra hne0
          have heq := (hpick j (hW_sub hjW)).choose_spec.choose_spec.2.2.2.2 a ha
            (by simpa only [vOf, hW_sub hjW, ↓reduceDIte] using hne0)
          exact hap (Finset.mem_image.mpr ⟨j, hjW, by simpa only [piv, hW_sub hjW, ↓reduceDIte] using heq.symm⟩)
        rw [h0, mul_zero]
    -- Cost bound: `pauliCost sc.c w ≤ pauliCost c' w'`
    have hcost_le : pauliCost sc.c w ≤ pauliCost c' w' := by
      have hsupp : pauliSupp w ⊆ pauliSupp w' ∪ W.filter (fun j => coeff j ≠ 0) := by
        intro q hq
        by_cases hqw' : q ∈ pauliSupp w'
        · exact Finset.mem_union_left _ hqw'
        · refine Finset.mem_union_right _ ?_
          have hqW : q ∈ W := by
            by_contra hnot
            apply hqw'
            simp only [pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
            have h1 : (∑ j ∈ W, coeff j • singlePauli j (vOf j)).1 q = 0 := by
              simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
              exact Finset.sum_eq_zero fun j hj => by
                have hne : q ≠ j := fun h => hnot (h ▸ hj)
                simp [singlePauli, Pi.single_eq_of_ne hne]
            have h2 : (∑ j ∈ W, coeff j • singlePauli j (vOf j)).2 q = 0 := by
              simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
              exact Finset.sum_eq_zero fun j hj => by
                have hne : q ≠ j := fun h => hnot (h ▸ hj)
                simp [singlePauli, Pi.single_eq_of_ne hne]
            simpa only [w, Prod.fst_add, Prod.snd_add, Pi.add_apply, h1, h2, add_zero] using hq
          refine Finset.mem_filter.mpr ⟨hqW, ?_⟩
          intro hcq0
          apply hqw'
          simp only [pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          have h1 : (∑ j ∈ W, coeff j • singlePauli j (vOf j)).1 q = 0 := by
            simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_eq_single q (fun j _ hj => by simp [singlePauli, Pi.single_eq_of_ne (Ne.symm hj)])
              (fun h => absurd hqW h)]
            simp [hcq0]
          have h2 : (∑ j ∈ W, coeff j • singlePauli j (vOf j)).2 q = 0 := by
            simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
            rw [Finset.sum_eq_single q (fun j _ hj => by simp [singlePauli, Pi.single_eq_of_ne (Ne.symm hj)])
              (fun h => absurd hqW h)]
            simp [hcq0]
          simpa only [w, Prod.fst_add, Prod.snd_add, Pi.add_apply, h1, h2, add_zero] using hq
      -- Every `j ∈ W` with `coeff j ≠ 0` and `j ∉ pauliSupp w'` must have SOME `i ∈ pauliSupp w'`
      -- with `i ∈ pauliSupp (sc.R (piv j)) \ {j}`!
      have hcov : ∀ j ∈ W.filter (fun j => coeff j ≠ 0) \ pauliSupp w',
          ∃ i ∈ pauliSupp w', i ∈ pauliSupp (sc.R (piv j)) \ {j} := by
        intro j hj
        obtain ⟨hjF, hjnot⟩ := Finset.mem_sdiff.mp hj
        obtain ⟨_, hcj⟩ := Finset.mem_filter.mp hjF
        by_contra hnone
        push Not at hnone
        apply hcj
        simp only [coeff, symp, dotProduct]
        have hzero : ∀ i : Fin m, (sc.R (piv j)).1 i * w'.2 i + (sc.R (piv j)).2 i * w'.1 i = 0 := by
          intro i
          by_cases hiw' : i ∈ pauliSupp w'
          · have hni : i ∉ pauliSupp (sc.R (piv j)) \ {j} := hnone i hiw'
            have hij : i ≠ j := fun h => hjnot (h ▸ hiw')
            have hnr : i ∉ pauliSupp (sc.R (piv j)) := fun h =>
              hni (Finset.mem_sdiff.mpr ⟨h, Finset.notMem_singleton.mpr hij⟩)
            simp only [pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hnr
            rw [hnr.1, hnr.2]; simp
          · simp only [pauliSupp, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hiw'
            rw [hiw'.1, hiw'.2]; simp
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun i _ => hzero i
      calc pauliCost sc.c w
          ≤ ∑ i ∈ pauliSupp w' ∪ (W.filter (fun j => coeff j ≠ 0) \ pauliSupp w'), sc.c i := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => (sc.c_pos i).le)
            intro q hq
            rcases Finset.mem_union.mp (hsupp hq) with h1 | h2
            · exact Finset.mem_union_left _ h1
            · by_cases h1 : q ∈ pauliSupp w'
              · exact Finset.mem_union_left _ h1
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h2, h1⟩)
        _ = (∑ i ∈ pauliSupp w', sc.c i) +
            ∑ j ∈ W.filter (fun j => coeff j ≠ 0) \ pauliSupp w', sc.c j :=
            Finset.sum_union Finset.disjoint_sdiff
        _ ≤ (∑ i ∈ pauliSupp w', sc.c i) +
            ∑ i ∈ pauliSupp w', ∑ j ∈ W.filter (fun j => i ∈ pauliSupp (sc.R (piv j)) \ {j}), sc.c j := by
            refine add_le_add le_rfl ?_
            -- Each `j` on the LHS appears at least once on the RHS!
            have hswap : ∑ j ∈ W, ∑ i ∈ pauliSupp w',
                (if i ∈ pauliSupp (sc.R (piv j)) \ {j} then sc.c j else 0) =
                ∑ i ∈ pauliSupp w', ∑ j ∈ W.filter (fun j => i ∈ pauliSupp (sc.R (piv j)) \ {j}), sc.c j := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
            rw [← hswap]
            calc ∑ j ∈ W.filter (fun j => coeff j ≠ 0) \ pauliSupp w', sc.c j
                ≤ ∑ j ∈ W.filter (fun j => coeff j ≠ 0) \ pauliSupp w',
                    ∑ i ∈ pauliSupp w', (if i ∈ pauliSupp (sc.R (piv j)) \ {j} then sc.c j else 0) := by
                  refine Finset.sum_le_sum fun j hj => ?_
                  obtain ⟨i0, hi0w', hi0r⟩ := hcov j hj
                  calc sc.c j = (if i0 ∈ pauliSupp (sc.R (piv j)) \ {j} then sc.c j else 0) := by
                        rw [ite_eq_left hi0r]
                    _ ≤ ∑ i ∈ pauliSupp w', (if i ∈ pauliSupp (sc.R (piv j)) \ {j} then sc.c j else 0) :=
                        Finset.single_le_sum (f := fun i => if i ∈ pauliSupp (sc.R (piv j)) \ {j} then sc.c j else 0)
                          (fun i _ => by split_ifs <;> [exact (sc.c_pos j).le; exact le_rfl]) hi0w'
              _ ≤ ∑ j ∈ W, ∑ i ∈ pauliSupp w', (if i ∈ pauliSupp (sc.R (piv j)) \ {j} then sc.c j else 0) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
                    (fun j _ _ => Finset.sum_nonneg fun i _ => by split_ifs <;> [exact (sc.c_pos j).le; exact le_rfl])
        _ = pauliCost c' w' := by
            unfold pauliCost; rw [← Finset.sum_add_distrib]
    exact (sc.ker_dist w hw_in hw_ne0 hw_orth).trans hcost_le
  -- Construct `sc'`
  let sc' : SiteCode m s w d :=
    { R := sc.R, row_wt := sc.row_wt, kept := kept', U := U', c := c', c_pos := hc'_pos,
      ker_dist := hker_dist }
  refine ⟨sc', W.card, rfl, Finset.sdiff_subset, ?_, ?_, ?_, hW_card, ?_⟩
  · intro q; by_cases hq : q ∈ W
    · simp only [sc', U', hq, ↓reduceDIte]; exact (hcomp q hq).choose_spec.1
    · simp only [sc', U', hq, ↓reduceDIte]; exact le_rfl
  · -- `sc'.totalDim + W.card = sc.totalDim`
    unfold SiteCode.totalDim
    have hsplit : ∑ q : Fin m, Module.finrank (ZMod 2) (sc.U q) =
        (∑ q ∈ W, Module.finrank (ZMod 2) (sc.U q)) +
        (∑ q ∈ Wᶜ, Module.finrank (ZMod 2) (sc.U q)) :=
      (Finset.sum_add_sum_compl W _).symm
    have hsplit' : ∑ q : Fin m, Module.finrank (ZMod 2) (sc'.U q) =
        (∑ q ∈ W, Module.finrank (ZMod 2) (sc'.U q)) +
        (∑ q ∈ Wᶜ, Module.finrank (ZMod 2) (sc'.U q)) :=
      (Finset.sum_add_sum_compl W _).symm
    rw [hsplit, hsplit']
    have hcomp_eq : ∑ q ∈ Wᶜ, Module.finrank (ZMod 2) (sc'.U q) =
        ∑ q ∈ Wᶜ, Module.finrank (ZMod 2) (sc.U q) :=
      Finset.sum_congr rfl fun q hq => by
        have hnq : q ∉ W := Finset.mem_compl.mp hq
        have hUq : sc'.U q = sc.U q := by simp only [sc', U', hnq, ↓reduceDIte]
        rw [hUq]
    have hW_eq : (∑ q ∈ W, Module.finrank (ZMod 2) (sc'.U q)) + W.card =
        ∑ q ∈ W, Module.finrank (ZMod 2) (sc.U q) := by
      rw [show W.card = ∑ _q ∈ W, 1 by simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hUq : sc'.U q = (hcomp q hq).choose := by simp only [sc', U', hq, ↓reduceDIte]
      rw [hUq]
      exact (hcomp q hq).choose_spec.2.2
    omega
  · -- `sc'.kept.card + W.card = sc.kept.card`
    have himg_sub : W.image piv ⊆ sc.kept := by
      intro a ha
      obtain ⟨q, hqW, rfl⟩ := Finset.mem_image.mp ha
      simp only [piv, hW_sub hqW, ↓reduceDIte]
      exact (hpick q (hW_sub hqW)).choose_spec.choose_spec.2.2.1
    have himg_card : (W.image piv).card = W.card := Finset.card_image_of_injOn hW_inj
    have hsdiff := Finset.card_sdiff_add_card_eq_card himg_sub
    simpa only [sc', kept', himg_card] using hsdiff
  · -- `sc'.totalCost ≤ w * sc.totalCost`
    unfold SiteCode.totalCost
    simp only [sc', c']
    rw [Finset.sum_add_distrib]
    have hswap : (∑ i : Fin m, ∑ j ∈ W.filter (fun j => i ∈ pauliSupp (sc.R (piv j)) \ {j}), sc.c j) ≤
        ((w : ℝ) - 1) * ∑ q : Fin m, sc.c q := by
      have h1 : (∑ i : Fin m, ∑ j ∈ W.filter (fun j => i ∈ pauliSupp (sc.R (piv j)) \ {j}), sc.c j) =
          ∑ j ∈ W, ((pauliSupp (sc.R (piv j)) \ {j}).card : ℝ) * sc.c j := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1; exact congrArg (fun S : Finset (Fin m) => (S.card : ℝ)) (by ext i; simp)
      rw [h1]
      calc ∑ j ∈ W, ((pauliSupp (sc.R (piv j)) \ {j}).card : ℝ) * sc.c j
          ≤ ∑ j ∈ W, ((w : ℝ) - 1) * sc.c j := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hmem : j ∈ pauliSupp (sc.R (piv j)) := hinc j (hW_sub hj)
            have hlt : (pauliSupp (sc.R (piv j)) \ {j}).card ≤ w - 1 := by
              have hcard_sdiff : (pauliSupp (sc.R (piv j)) \ {j}).card = pauliWeight (sc.R (piv j)) - 1 := by
                rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hmem), Finset.card_singleton]
                rfl
              have hle := sc.row_wt (piv j)
              omega
            have hcast : ((pauliSupp (sc.R (piv j)) \ {j}).card : ℝ) ≤ (w : ℝ) - 1 := by
              have : ((w - 1 : ℕ) : ℝ) = (w : ℝ) - 1 := Nat.cast_sub hw
              rw [← this]; exact_mod_cast hlt
            exact mul_le_mul_of_nonneg_right hcast (sc.c_pos j).le
        _ = ((w : ℝ) - 1) * ∑ j ∈ W, sc.c j := (Finset.mul_sum _ _ _).symm
        _ ≤ ((w : ℝ) - 1) * ∑ q : Fin m, sc.c q := by
            have hw1 : 0 ≤ (w : ℝ) - 1 := by
              have : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
              linarith
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ W) fun q _ _ => (sc.c_pos q).le) hw1
    linarith

open Classical in
/-- **`T`-Round Unit-Syndrome Pivot Deletion on `SiteCode` (`lem_site_deletion`):**
Starting from `sc0 : SiteCode m s w d` with `sc0.totalCost ≤ C0`, running up to `T` rounds
of `site_deletion_one_round` finds a stage `sc` with:
- `sc.R = sc0.R`, `sc.kept ⊆ sc0.kept`, `∀ q, sc.U q ≤ sc0.U q`,
- `sc.totalDim - sc.kept.card = sc0.totalDim - sc0.kept.card` (exact dimension conservation),
- `sc.totalCost ≤ w^T * C0`,
- `#{q | sc.IsUnitBad M q} ≤ (w * sc0.totalDim) / T` (for any cost threshold `M`)! -/
theorem lem_site_deletion {m s w T : ℕ} {d M C0 : ℝ}
    (hw : 1 ≤ w) (hT : 1 ≤ T) (hC0 : 0 ≤ C0)
    (sc0 : SiteCode m s w d) (hcost0 : sc0.totalCost ≤ C0) :
    ∃ sc : SiteCode m s w d,
      sc.R = sc0.R ∧
      sc.kept ⊆ sc0.kept ∧
      (∀ q, sc.U q ≤ sc0.U q) ∧
      sc.totalDim + sc0.kept.card = sc0.totalDim + sc.kept.card ∧
      sc.totalCost ≤ (w : ℝ) ^ T * C0 ∧
      ((Finset.univ.filter fun q => sc.IsUnitBad M q).card : ℝ) ≤
        (w : ℝ) * (sc0.totalDim : ℝ) / (T : ℝ) := by
  have hstep : ∀ sc : SiteCode m s w d,
      ∃ sc' : SiteCode m s w d,
        sc'.R = sc.R ∧ sc'.kept ⊆ sc.kept ∧ (∀ q, sc'.U q ≤ sc.U q) ∧
        sc'.totalDim + sc.kept.card = sc.totalDim + sc'.kept.card ∧
        sc'.totalCost ≤ (w : ℝ) * sc.totalCost ∧
        (Finset.univ.filter fun q => sc.IsUnitBad M q).card ≤ w * (sc.totalDim - sc'.totalDim) ∧
        sc'.totalDim ≤ sc.totalDim := by
    intro sc
    obtain ⟨sc', Δ, hR, hk, hU, hD, hK, hU1, hC⟩ := site_deletion_one_round (M := M) hw sc
    refine ⟨sc', hR, hk, hU, by omega, hC, ?_, by omega⟩
    have : sc.totalDim - sc'.totalDim = Δ := by omega
    rwa [this]
  let seq : ℕ → SiteCode m s w d := Nat.rec sc0 (fun _ prev => (hstep prev).choose)
  have hseq_zero : seq 0 = sc0 := rfl
  have hseq_succ : ∀ t, seq (t + 1) = (hstep (seq t)).choose := fun _ => rfl
  have hseq_R : ∀ t, (seq t).R = sc0.R := by
    intro t; induction t with
    | zero => rfl
    | succ t ih => exact (hstep (seq t)).choose_spec.1.trans ih
  have hseq_kept : ∀ t, (seq t).kept ⊆ sc0.kept := by
    intro t; induction t with
    | zero => exact Finset.Subset.refl _
    | succ t ih => exact (hstep (seq t)).choose_spec.2.1.trans ih
  have hseq_U : ∀ t q, (seq t).U q ≤ sc0.U q := by
    intro t q; induction t with
    | zero => exact le_rfl
    | succ t ih => exact (hstep (seq t)).choose_spec.2.2.1 q |>.trans ih
  have hseq_dim : ∀ t, (seq t).totalDim + sc0.kept.card = sc0.totalDim + (seq t).kept.card := by
    intro t; induction t with
    | zero => rfl
    | succ t ih =>
      have h1 := (hstep (seq t)).choose_spec.2.2.2.1
      rw [hseq_succ]
      omega
  have hseq_cost : ∀ t, (seq t).totalCost ≤ (w : ℝ) ^ t * C0 := by
    intro t; induction t with
    | zero => rw [hseq_zero, pow_zero, one_mul]; exact hcost0
    | succ t ih =>
      have h1 := (hstep (seq t)).choose_spec.2.2.2.2.1
      have hw_nn : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
      calc (seq (t + 1)).totalCost ≤ (w : ℝ) * (seq t).totalCost := h1
        _ ≤ (w : ℝ) * ((w : ℝ) ^ t * C0) := mul_le_mul_of_nonneg_left ih hw_nn
        _ = (w : ℝ) ^ (t + 1) * C0 := by rw [pow_succ']; ring
  -- Pigeonhole across `t ∈ Finset.range T`: `∑_{t < T} |U1(seq t)| ≤ w * sc0.totalDim`
  have hsum_bad : ∑ t ∈ Finset.range T, (Finset.univ.filter fun q => (seq t).IsUnitBad M q).card ≤
      w * sc0.totalDim := by
    have htele : ∀ k : ℕ,
        ∑ t ∈ Finset.range k, ((seq t).totalDim - (seq (t + 1)).totalDim) =
        sc0.totalDim - (seq k).totalDim := by
      intro k; induction k with
      | zero => simp [seq]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have hle1 : (seq (k + 1)).totalDim ≤ (seq k).totalDim :=
          (hstep (seq k)).choose_spec.2.2.2.2.2.2
        have hle2 : (seq k).totalDim ≤ sc0.totalDim := by
          clear ih hle1
          induction k with
          | zero => exact le_rfl
          | succ k ihk => exact ((hstep (seq k)).choose_spec.2.2.2.2.2.2).trans ihk
        omega
    calc ∑ t ∈ Finset.range T, (Finset.univ.filter fun q => (seq t).IsUnitBad M q).card
        ≤ ∑ t ∈ Finset.range T, w * ((seq t).totalDim - (seq (t + 1)).totalDim) :=
          Finset.sum_le_sum fun t _ => (hstep (seq t)).choose_spec.2.2.2.2.2.1
      _ = w * ∑ t ∈ Finset.range T, ((seq t).totalDim - (seq (t + 1)).totalDim) :=
          (Finset.mul_sum _ _ _).symm
      _ = w * (sc0.totalDim - (seq T).totalDim) := by rw [htele T]
      _ ≤ w * sc0.totalDim := Nat.mul_le_mul_left w (Nat.sub_le _ _)
  -- Pick `t0 ∈ Finset.range T` minimizing `|U1(seq t)|`
  have hne : (Finset.range T).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨t0, ht0_mem, ht0_min⟩ := Finset.exists_min_image (Finset.range T)
    (fun t => (Finset.univ.filter fun q => (seq t).IsUnitBad M q).card) hne
  have ht0_lt : t0 < T := Finset.mem_range.mp ht0_mem
  have hmin_le : T * (Finset.univ.filter fun q => (seq t0).IsUnitBad M q).card ≤ w * sc0.totalDim := by
    calc T * (Finset.univ.filter fun q => (seq t0).IsUnitBad M q).card
        = ∑ _t ∈ Finset.range T, (Finset.univ.filter fun q => (seq t0).IsUnitBad M q).card := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range T, (Finset.univ.filter fun q => (seq t).IsUnitBad M q).card :=
          Finset.sum_le_sum fun t ht => ht0_min t ht
      _ ≤ w * sc0.totalDim := hsum_bad
  have hw_ge1 : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have hpow_le : (w : ℝ) ^ t0 ≤ (w : ℝ) ^ T := pow_le_pow_right₀ hw_ge1 ht0_lt.le
  refine ⟨seq t0, hseq_R t0, hseq_kept t0, hseq_U t0, hseq_dim t0,
    (hseq_cost t0).trans (mul_le_mul_of_nonneg_right hpow_le hC0), ?_⟩
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hT_pos, mul_comm]
  exact_mod_cast hmin_le

/-! ### 2. Classical Irregular Moore Bound on `SiteCode` (`t = 0`) -/

/-- **Classical Irregular Moore Bound on `SiteCode`:**
For any `sc : SiteCode m s w d`, if `ε : Fin l → Pauli m` are linearly independent vectors in
`inSiteSpace sc.U` each of cost `≤ M` and syndrome weight `2` on `sc.kept`, and
`sc.kept.card ≤ n`, `1 ≤ n`, `4 ≤ B`, `8 * B * ln(2n) * M ≤ d`, then
`(l : ℝ) < (sc.kept.card : ℝ) + (n : ℝ) / B`. -/
theorem siteCode_moore_bound {m s w n l : ℕ} {d B M : ℝ}
    (hn : 1 ≤ n) (hB : 4 ≤ B) (hM : 0 < M)
    (hd : 8 * B * Real.log (2 * (n : ℝ)) * M ≤ d)
    (sc : SiteCode m s w d) (hkept_le : sc.kept.card ≤ n)
    (ε : Fin l → Pauli m)
    (hli : LinearIndependent (ZMod 2) ε)
    (hin : ∀ i, inSiteSpace sc.U (ε i))
    (hcost : ∀ i, pauliCost sc.c (ε i) ≤ M)
    (hwt2 : ∀ i, (sc.kept.filter fun a => symp (sc.R a) (ε i) ≠ 0).card = 2) :
    (l : ℝ) < (sc.kept.card : ℝ) + (n : ℝ) / B := by
  classical
  let p := sc.kept.card
  let eK : Fin p ≃ sc.kept := sc.kept.equivFin.symm
  let H : Matrix (Fin p) (Fin l) (ZMod 2) := fun a idx => symp (sc.R (eK a).val) (ε idx)
  have hcol : ∀ idx : Fin l, binWeight (fun a : Fin p => H a idx) = 2 := by
    intro idx
    unfold binWeight
    have hbij : (Finset.univ.filter fun a : Fin p => H a idx ≠ 0).card =
        (sc.kept.filter fun a => symp (sc.R a) (ε idx) ≠ 0).card := by
      refine Finset.card_bij (fun a _ => (eK a).val)
        (fun a ha => Finset.mem_filter.mpr ⟨(eK a).property, (Finset.mem_filter.mp ha).2⟩)
        (fun a1 _ a2 _ h => eK.injective (Subtype.ext h))
        (fun b hb => ⟨eK.symm ⟨b, (Finset.mem_filter.mp hb).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [H] using (Finset.mem_filter.mp hb).2⟩,
          by simp⟩)
    rw [hbij, hwt2 idx]
  let S : Submodule (ZMod 2) (Pauli m) := ⊥
  have hS_ker : ∀ c : Fin l → ZMod 2, (∑ idx : Fin l, c idx • ε idx) ∈ S → H *ᵥ c = 0 := by
    intro c hc
    have h0 : ∑ idx : Fin l, c idx • ε idx = 0 := by simpa [S] using hc
    have hc0 := Fintype.linearIndependent_iff.mp hli c h0
    funext a; simp [Matrix.mulVec, dotProduct, hc0]
  set g : ℝ := 8 * B * Real.log (2 * (n : ℝ))
  have hshort : ∀ C : Finset (Fin l), C.Nonempty → C.card < Nat.floor g →
      (∀ a : Fin p, ∑ idx ∈ C, H a idx = 0) → (∑ idx ∈ C, ε idx) ∈ S := by
    intro C _ hClt hCcyc
    rw [Submodule.mem_bot]
    by_contra hne0
    have hv_in : inSiteSpace sc.U (∑ idx ∈ C, ε idx) := by
      intro q
      have h1 : (∑ idx ∈ C, ε idx).1 q = ∑ idx ∈ C, (ε idx).1 q := by simp [Prod.fst_sum]
      have h2 : (∑ idx ∈ C, ε idx).2 q = ∑ idx ∈ C, (ε idx).2 q := by simp [Prod.snd_sum]
      have heq : ((∑ idx ∈ C, ε idx).1 q, (∑ idx ∈ C, ε idx).2 q) =
          ∑ idx ∈ C, ((ε idx).1 q, (ε idx).2 q) := by
        apply Prod.ext
        · simp [h1, Prod.fst_sum]
        · simp [h2, Prod.snd_sum]
      rw [heq]
      exact Submodule.sum_mem _ fun idx _ => hin idx q
    have hv_orth : ∀ a ∈ sc.kept, symp (sc.R a) (∑ idx ∈ C, ε idx) = 0 := by
      intro a ha
      rw [symp_sum_right]
      have := hCcyc (eK.symm ⟨a, ha⟩)
      simpa [H] using this
    have hv_cost_ge : d ≤ pauliCost sc.c (∑ idx ∈ C, ε idx) :=
      sc.ker_dist _ hv_in hne0 hv_orth
    have hv_cost_lt : pauliCost sc.c (∑ idx ∈ C, ε idx) < d := by
      have hsum_le : ∀ T : Finset (Fin l), pauliCost sc.c (∑ idx ∈ T, ε idx) ≤ ∑ idx ∈ T, pauliCost sc.c (ε idx) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp [pauliCost, pauliSupp]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (pauliCost_add_le (fun q => (sc.c_pos q).le) _ _).trans (by linarith)
      calc pauliCost sc.c (∑ idx ∈ C, ε idx)
          ≤ ∑ idx ∈ C, pauliCost sc.c (ε idx) := hsum_le C
        _ ≤ ∑ _idx ∈ C, M := Finset.sum_le_sum fun idx _ => hcost idx
        _ = (C.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < (Nat.floor g : ℝ) * M := mul_lt_mul_of_pos_right (by exact_mod_cast hClt) hM
        _ ≤ g * M := mul_le_mul_of_nonneg_right (Nat.floor_le (by
            have : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * n))
            positivity)) hM.le
        _ ≤ d := hd
    linarith
  have hgm := lem_graph_moore hn (Or.inl hkept_le) H hcol S ε hli hS_ker hB (le_refl g) hshort
  have hS_dim : Module.finrank (ZMod 2) ↥(S ⊓ Submodule.span (ZMod 2) (Set.range ε)) = 0 := by
    simp [S]
  have hrk_le : H.rank ≤ p := by
    rw [Matrix.rank]
    exact (Submodule.finrank_le _).trans_eq (by rw [Module.finrank_pi, Fintype.card_fin])
  have h1 : H.rank ≤ l := by have := hgm.1; omega
  have h2 : ((l - H.rank : ℕ) : ℝ) < (n : ℝ) / B := by simpa [hS_dim] using hgm.2
  rw [Nat.cast_sub h1] at h2
  have hrkR : (H.rank : ℝ) ≤ (p : ℝ) := by exact_mod_cast hrk_le
  linarith

/-! ### 3. Local Pauli Selection & Derivation of `I3` on Any `SiteCode` -/

/-- Helper: incidence count of `sc.kept` at qubit `q`. -/
def SiteCode.keptInc {m s w : ℕ} {d : ℝ} (sc : SiteCode m s w d) (q : Fin m) : ℕ :=
  (sc.kept.filter fun a => (sc.R a).1 q ≠ 0 ∨ (sc.R a).2 q ≠ 0).card

/-- Double-counting incidences across all qubits `q : Fin m`:
`∑ q, sc.keptInc q ≤ w * sc.kept.card`. -/
lemma SiteCode.sum_keptInc_le {m s w : ℕ} {d : ℝ} (sc : SiteCode m s w d) :
    ∑ q : Fin m, sc.keptInc q ≤ w * sc.kept.card := by
  have hswap : ∑ q : Fin m, sc.keptInc q = ∑ a ∈ sc.kept, pauliWeight (sc.R a) := by
    simp only [SiteCode.keptInc, pauliWeight, pauliSupp, Finset.card_eq_sum_ones]
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  calc ∑ a ∈ sc.kept, pauliWeight (sc.R a)
      ≤ ∑ _a ∈ sc.kept, w := Finset.sum_le_sum fun a _ => sc.row_wt a
    _ = w * sc.kept.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- For a light non-unit-bad site `q` (`sc.c q ≤ M < d`, `¬ sc.IsUnitBad M q`), every nonzero
`p ∈ sc.U q` has `sc.keptSyndWt q p ≥ 2`. -/
lemma SiteCode.keptSyndWt_ge_two_of_light_good {m s w : ℕ} {d M : ℝ}
    (hMd : M < d) (sc : SiteCode m s w d) {q : Fin m}
    (hlight : sc.c q ≤ M) (hgood : ¬ sc.IsUnitBad M q)
    {p : ZMod 2 × ZMod 2} (hpU : p ∈ sc.U q) (hp0 : p ≠ 0) :
    2 ≤ sc.keptSyndWt q p := by
  have hne0 : sc.keptSyndWt q p ≠ 0 := by
    intro h0
    have horth : ∀ a ∈ sc.kept, symp (sc.R a) (singlePauli q p) = 0 := by
      intro a ha
      by_contra hne
      have hmem : a ∈ sc.kept.filter fun a => symp (sc.R a) (singlePauli q p) ≠ 0 :=
        Finset.mem_filter.mpr ⟨ha, hne⟩
      have hpos : 0 < sc.keptSyndWt q p := Finset.card_pos.mpr ⟨a, hmem⟩
      omega
    have hin : inSiteSpace sc.U (singlePauli q p) := by
      intro q'
      by_cases hqq' : q' = q
      · subst hqq'; simpa [singlePauli] using hpU
      · simp only [singlePauli, Pi.single_eq_of_ne hqq']; exact (sc.U q').zero_mem
    have hsp0 : singlePauli q p ≠ 0 := by
      intro hzero
      apply hp0
      have h1 := congrFun (congrArg Prod.fst hzero) q
      have h2 := congrFun (congrArg Prod.snd hzero) q
      exact Prod.ext (by simpa [singlePauli] using h1) (by simpa [singlePauli] using h2)
    have hcost_ge := sc.ker_dist (singlePauli q p) hin hsp0 horth
    have hcost_eq : pauliCost sc.c (singlePauli q p) = sc.c q := by
      rw [pauliCost, pauliSupp_single_of_ne q hp0, Finset.sum_singleton]
    linarith
  have hne1 : sc.keptSyndWt q p ≠ 1 := fun h1 => hgood ⟨hlight, p, hpU, hp0, h1⟩
  omega

/-- Local weight-2-syndrome Pauli selection on a light non-unit-bad site `q` of `SiteCode`:
- If `finrank (sc.U q) = 0`: `P_q = []`.
- If `finrank (sc.U q) = 1`: `|P_q| ≤ 1` and `2 * (keptInc q + |P_q|) ≥ 6 ≥ 5 * 1`.
- If `finrank (sc.U q) = 2`: `|P_q| ≤ 2` and `keptInc q + |P_q| ≥ 5`, so `2 * (keptInc q + |P_q|) ≥ 10 = 5 * 2`.
In ALL cases, `5 * finrank (sc.U q) ≤ 2 * (sc.keptInc q + P_q.length)`! -/
lemma SiteCode.local_pauli_select {m s w : ℕ} {d M : ℝ}
    (hMd : M < d) (sc : SiteCode m s w d) {q : Fin m}
    (hlight : sc.c q ≤ M) (hgood : ¬ sc.IsUnitBad M q) :
    ∃ P_q : List (ZMod 2 × ZMod 2),
      5 * Module.finrank (ZMod 2) (sc.U q) ≤ 2 * (sc.keptInc q + P_q.length) ∧
      (∀ p ∈ P_q, p ∈ sc.U q ∧ p ≠ 0 ∧ sc.keptSyndWt q p = 2) ∧
      LinearIndependent (ZMod 2) (fun i : Fin P_q.length => P_q[i.val]) := by
  classical
  have hle2 : Module.finrank (ZMod 2) (sc.U q) ≤ 2 := by
    have := Submodule.finrank_le (sc.U q)
    simpa [Module.finrank_prod, Module.finrank_self] using this
  by_cases hd0 : Module.finrank (ZMod 2) (sc.U q) = 0
  · refine ⟨[], by omega, by simp, ?_⟩
    rw [Fintype.linearIndependent_iff]; intro _ _ i; exact Fin.elim0 i
  · by_cases hd1 : Module.finrank (ZMod 2) (sc.U q) = 1
    · -- Pick the unique nonzero `p ∈ sc.U q`
      have hne_bot : sc.U q ≠ ⊥ := fun h => by rw [h, finrank_bot] at hd1; omega
      obtain ⟨p, hpU, hp0⟩ : ∃ p ∈ sc.U q, p ≠ 0 := by
        by_contra hnone; push Not at hnone
        apply hne_bot; rw [Submodule.eq_bot_iff]; exact hnone
      have hwt_ge2 : 2 ≤ sc.keptSyndWt q p :=
        sc.keptSyndWt_ge_two_of_light_good hMd hlight hgood hpU hp0
      have hinc_ge : sc.keptSyndWt q p ≤ sc.keptInc q := by
        refine Finset.card_le_card fun a ha => ?_
        obtain ⟨haK, hne⟩ := Finset.mem_filter.mp ha
        refine Finset.mem_filter.mpr ⟨haK, ?_⟩
        rw [symp_single] at hne
        by_contra hzero; push Not at hzero
        rw [hzero.1, hzero.2] at hne; simp at hne
      by_cases hwt2 : sc.keptSyndWt q p = 2
      · refine ⟨[p], by simp; omega, fun p' hp' => by simp at hp'; subst hp'; exact ⟨hpU, hp0, hwt2⟩, ?_⟩
        rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
        have hc0 : c 0 • p = 0 := by simpa using hc
        rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (c 0) with h0 | h1
        · exact h0
        · rw [h1, one_smul] at hc0; exact absurd hc0 hp0
      · refine ⟨[], by simp; omega, by simp, ?_⟩
        rw [Fintype.linearIndependent_iff]; intro _ _ i; exact Fin.elim0 i
    · have hd2 : Module.finrank (ZMod 2) (sc.U q) = 2 := by omega
      have htop : sc.U q = ⊤ := Submodule.eq_top_of_finrank_eq (by
        simpa [Module.finrank_prod, Module.finrank_self] using hd2)
      let S_q := sc.kept.filter fun a => (sc.R a).1 q ≠ 0 ∨ (sc.R a).2 q ≠ 0
      let SX := S_q.filter fun a => (sc.R a).1 q = 1 ∧ (sc.R a).2 q = 0
      let SZ := S_q.filter fun a => (sc.R a).1 q = 0 ∧ (sc.R a).2 q = 1
      let SY := S_q.filter fun a => (sc.R a).1 q = 1 ∧ (sc.R a).2 q = 1
      set uX := SX.card
      set uZ := SZ.card
      set uY := SY.card
      have hz01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      have hsum : uX + uZ + uY = sc.keptInc q := by
        have hcov : (SX ∪ SZ) ∪ SY = S_q := by
          ext a; simp only [Finset.mem_union, SX, SZ, SY, Finset.mem_filter, S_q]
          constructor
          · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
          · intro h; rcases hz01 ((sc.R a).1 q) with h1 | h1 <;> rcases hz01 ((sc.R a).2 q) with h2 | h2
            · exfalso; rcases h.2 with h' | h' <;> simp [h1, h2] at h'
            · exact Or.inl (Or.inr ⟨h, h1, h2⟩)
            · exact Or.inl (Or.inl ⟨h, h1, h2⟩)
            · exact Or.inr ⟨h, h1, h2⟩
        have hd1' : Disjoint SX SZ := Finset.disjoint_left.mpr fun a h1 h2 =>
          one_ne_zero ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
        have hd2' : Disjoint (SX ∪ SZ) SY := Finset.disjoint_left.mpr fun a h1 h2 => by
          rcases Finset.mem_union.mp h1 with h1 | h1
          · exact one_ne_zero ((Finset.mem_filter.mp h2).2.2.symm.trans (Finset.mem_filter.mp h1).2.2)
          · exact one_ne_zero ((Finset.mem_filter.mp h2).2.1.symm.trans (Finset.mem_filter.mp h1).2.1)
        change uX + uZ + uY = S_q.card
        rw [← hcov, Finset.card_union_of_disjoint hd2', Finset.card_union_of_disjoint hd1']
      have hwtX : sc.keptSyndWt q (1, 0) = uZ + uY := by
        unfold SiteCode.keptSyndWt
        have hd' : Disjoint SZ SY := Finset.disjoint_left.mpr fun a h1 h2 =>
          one_ne_zero ((Finset.mem_filter.mp h2).2.1.symm.trans (Finset.mem_filter.mp h1).2.1)
        have heq : (sc.kept.filter fun a => symp (sc.R a) (singlePauli q (1, 0)) ≠ 0) = SZ ∪ SY := by
          ext a; simp only [Finset.mem_filter, symp_single, mul_zero, zero_add, mul_one,
            Finset.mem_union, SZ, SY, S_q]
          rcases hz01 ((sc.R a).1 q) with h1 | h1 <;> rcases hz01 ((sc.R a).2 q) with h2 | h2 <;>
            simp [h1, h2]
        rw [heq, Finset.card_union_of_disjoint hd']
      have hwtZ : sc.keptSyndWt q (0, 1) = uX + uY := by
        unfold SiteCode.keptSyndWt
        have hd' : Disjoint SX SY := Finset.disjoint_left.mpr fun a h1 h2 =>
          one_ne_zero ((Finset.mem_filter.mp h2).2.2.symm.trans (Finset.mem_filter.mp h1).2.2)
        have heq : (sc.kept.filter fun a => symp (sc.R a) (singlePauli q (0, 1)) ≠ 0) = SX ∪ SY := by
          ext a; simp only [Finset.mem_filter, symp_single, mul_zero, add_zero, mul_one,
            Finset.mem_union, SX, SY, S_q]
          rcases hz01 ((sc.R a).1 q) with h1 | h1 <;> rcases hz01 ((sc.R a).2 q) with h2 | h2 <;>
            simp [h1, h2]
        rw [heq, Finset.card_union_of_disjoint hd']
      have hwtY : sc.keptSyndWt q (1, 1) = uX + uZ := by
        unfold SiteCode.keptSyndWt
        have hd' : Disjoint SX SZ := Finset.disjoint_left.mpr fun a h1 h2 =>
          one_ne_zero ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
        have heq : (sc.kept.filter fun a => symp (sc.R a) (singlePauli q (1, 1)) ≠ 0) = SX ∪ SZ := by
          ext a; simp only [Finset.mem_filter, symp_single, mul_one, Finset.mem_union, SX, SZ, S_q]
          rcases hz01 ((sc.R a).1 q) with h1 | h1 <;> rcases hz01 ((sc.R a).2 q) with h2 | h2 <;>
            simp [h1, h2, CharTwo.add_self_eq_zero]
        rw [heq, Finset.card_union_of_disjoint hd']
      have hgeX : 2 ≤ uZ + uY := hwtX ▸ sc.keptSyndWt_ge_two_of_light_good hMd hlight hgood (by rw [htop]; trivial) (by decide)
      have hgeZ : 2 ≤ uX + uY := hwtZ ▸ sc.keptSyndWt_ge_two_of_light_good hMd hlight hgood (by rw [htop]; trivial) (by decide)
      have hgeY : 2 ≤ uX + uZ := hwtY ▸ sc.keptSyndWt_ge_two_of_light_good hMd hlight hgood (by rw [htop]; trivial) (by decide)
      by_cases hq3 : sc.keptInc q = 3
      · refine ⟨[(1, 0), (0, 1)], by simp; omega, ?_, ?_⟩
        · intro p hp; simp at hp; rcases hp with rfl | rfl
          · exact ⟨by rw [htop]; trivial, by decide, by rw [hwtX]; omega⟩
          · exact ⟨by rw [htop]; trivial, by decide, by rw [hwtZ]; omega⟩
        · rw [Fintype.linearIndependent_iff]; intro c hc
          have h1 := congrArg Prod.fst hc; have h2 := congrArg Prod.snd hc
          simp [Fin.sum_univ_two] at h1 h2
          intro i; fin_cases i <;> assumption
      · by_cases hq4 : sc.keptInc q = 4
        · have hor : uX = 2 ∨ uZ = 2 ∨ uY = 2 := by omega
          rcases hor with h | h | h
          · refine ⟨[(1, 0)], by simp; omega, fun p hp => by
                simp at hp; subst hp; exact ⟨by rw [htop]; trivial, by decide, by rw [hwtX]; omega⟩, ?_⟩
            rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
            have := congrArg Prod.fst hc; simpa using this
          · refine ⟨[(0, 1)], by simp; omega, fun p hp => by
                simp at hp; subst hp; exact ⟨by rw [htop]; trivial, by decide, by rw [hwtZ]; omega⟩, ?_⟩
            rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
            have := congrArg Prod.snd hc; simpa using this
          · refine ⟨[(1, 1)], by simp; omega, fun p hp => by
                simp at hp; subst hp; exact ⟨by rw [htop]; trivial, by decide, by rw [hwtY]; omega⟩, ?_⟩
            rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
            have := congrArg Prod.fst hc; simpa using this
        · refine ⟨[], by simp; omega, by simp, ?_⟩
          rw [Fintype.linearIndependent_iff]; intro _ _ i; exact Fin.elim0 i

/-- **Derivation of Inequality `I3` on Any `SiteCode` (`siteCode_I3_from_deletion`):**
Running `T` rounds of unit-syndrome pivot deletion (`lem_site_deletion`) + `siteCode_moore_bound`
on `sc0 : SiteCode m s w d` with `sc0.kept.card ≤ n`, `sc0.totalDim ≤ 2 * n`, and
`sc0.totalCost ≤ B * n` (`B = (w + 1)^T`, `M2 = B^5`, `8 * B * ln(2n) * M2 ≤ d`) yields:
`5 * ((sc0.totalDim : ℝ) - (sc0.kept.card : ℝ)) ≤ (2 * w - 3) * (sc0.kept.card : ℝ) + 12 * (n / B) + 20 * w * n / T`!
On `W_J` (where `sc0.totalDim - sc0.kept.card ≥ 2 k - E` and `sc0.kept.card = s - t`), this is
literally `10 k - (2 w - 3)(s - t) ≤ O(E + n / T)` (`I3`)! -/
theorem siteCode_I3_from_deletion {m s w n T : ℕ} {d : ℝ}
    (hn : 1 ≤ n) (hw : 3 ≤ w) (hT : 1 ≤ T)
    (sc0 : SiteCode m s w d)
    (hkept0 : sc0.kept.card ≤ n)
    (hdim0 : sc0.totalDim ≤ 2 * n)
    (hcost0 : sc0.totalCost ≤ ((w + 1 : ℕ) : ℝ) ^ T * (n : ℝ))
    (hd : 8 * ((w + 1 : ℕ) : ℝ) ^ (6 * T) * Real.log (2 * (n : ℝ)) ≤ d) :
    let B : ℝ := ((w + 1 : ℕ) : ℝ) ^ T
    5 * ((sc0.totalDim : ℝ) - (sc0.kept.card : ℝ)) ≤
      (2 * (w : ℝ) - 3) * (sc0.kept.card : ℝ) + 12 * ((n : ℝ) / B) + 20 * (w : ℝ) * (n : ℝ) / (T : ℝ) := by
  classical
  intro B
  have hB_ge4 : 4 ≤ B := by
    calc (4 : ℝ) = ((4 : ℕ) : ℝ) ^ 1 := by norm_num
      _ ≤ ((w + 1 : ℕ) : ℝ) ^ T := by
          have : 4 ^ 1 ≤ (w + 1) ^ T :=
            (Nat.pow_le_pow_left (by omega : 4 ≤ w + 1) 1).trans
              (Nat.pow_le_pow_right (by omega : 1 ≤ w + 1) hT)
          exact_mod_cast this
  have hB_pos : 0 < B := by linarith
  set M2 : ℝ := B ^ 5
  have hM2_pos : 0 < M2 := pow_pos hB_pos 5
  have hd_M2 : 8 * B * Real.log (2 * (n : ℝ)) * M2 ≤ d := by
    have hpow : B * M2 = ((w + 1 : ℕ) : ℝ) ^ (6 * T) := by
      simp only [B, M2]; rw [← pow_mul, ← pow_add]; congr 1; omega
    calc 8 * B * Real.log (2 * (n : ℝ)) * M2
        = 8 * (B * M2) * Real.log (2 * (n : ℝ)) := by ring
      _ = 8 * ((w + 1 : ℕ) : ℝ) ^ (6 * T) * Real.log (2 * (n : ℝ)) := by rw [hpow]
      _ ≤ d := hd
  have hM2_lt_d : M2 < d := by
    have hlog : 1 / 2 ≤ Real.log (2 * (n : ℝ)) := by
      have h2 : (2 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * n)
      have h2_gt : Real.exp (1 / 2) ≤ 2 := by
        have := Real.exp_one_lt_d9
        have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
        _ ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (Real.exp_pos _) (h2_gt.trans h2)
    have h8B : 1 < 8 * B * Real.log (2 * (n : ℝ)) := by nlinarith
    nlinarith
  have hC0_nn : 0 ≤ B * (n : ℝ) := by positivity
  obtain ⟨sc, _, hkept_sub, _, hdim_cons, hcost_le, hbad_le⟩ :=
    lem_site_deletion (M := M2) (by omega : 1 ≤ w) hT hC0_nn sc0 hcost0
  -- Bound heavy sites (`sc.c q > M2`) by `n / B`
  let Heavy : Finset (Fin m) := Finset.univ.filter fun q => M2 < sc.c q
  let U1 : Finset (Fin m) := Finset.univ.filter fun q => sc.IsUnitBad M2 q
  let LG : Finset (Fin m) := Finset.univ.filter fun q => sc.c q ≤ M2 ∧ ¬ sc.IsUnitBad M2 q
  have hheavy_le : (Heavy.card : ℝ) ≤ (n : ℝ) / B := by
    have hsum : (Heavy.card : ℝ) * M2 ≤ sc.totalCost := by
      calc (Heavy.card : ℝ) * M2 = ∑ _q ∈ Heavy, M2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ q ∈ Heavy, sc.c q := Finset.sum_le_sum fun q hq => (Finset.mem_filter.mp hq).2.le
        _ ≤ ∑ q : Fin m, sc.c q := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun q _ _ => (sc.c_pos q).le
    have hwT_le : (w : ℝ) ^ T ≤ B := by
      have : (w : ℝ) ≤ ((w + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact pow_le_pow_left₀ (Nat.cast_nonneg w) this T
    have hcost_B2 : sc.totalCost ≤ B ^ 2 * (n : ℝ) := by
      calc sc.totalCost ≤ (w : ℝ) ^ T * (B * (n : ℝ)) := hcost_le
        _ ≤ B * (B * (n : ℝ)) := mul_le_mul_of_nonneg_right hwT_le hC0_nn
        _ = B ^ 2 * (n : ℝ) := by ring
    have h1 : (Heavy.card : ℝ) * B ^ 5 ≤ B ^ 2 * (n : ℝ) := by linarith
    have h2 : (Heavy.card : ℝ) * B ≤ (n : ℝ) := by
      have hB4_pos : 0 < B ^ 4 := pow_pos hB_pos 4
      have hB2_le : B ^ 2 ≤ B ^ 4 := by
        have h1B : 1 ≤ B := by linarith
        exact pow_le_pow_right₀ h1B (by norm_num)
      nlinarith [show 0 ≤ (Heavy.card : ℝ) by positivity]
    exact (le_div_iff₀ hB_pos).mpr h2
  -- Select local weight-2-syndrome Paulis on `LG`
  have hsel : ∀ q ∈ LG, ∃ P_q : List (ZMod 2 × ZMod 2),
      5 * Module.finrank (ZMod 2) (sc.U q) ≤ 2 * (sc.keptInc q + P_q.length) ∧
      (∀ p ∈ P_q, p ∈ sc.U q ∧ p ≠ 0 ∧ sc.keptSyndWt q p = 2) ∧
      LinearIndependent (ZMod 2) (fun i : Fin P_q.length => P_q[i.val]) := fun q hq =>
    sc.local_pauli_select hM2_lt_d (Finset.mem_filter.mp hq).2.1 (Finset.mem_filter.mp hq).2.2
  let l := Fintype.card (Σ q : Fin m, Fin (if hq : q ∈ LG then (hsel q hq).choose.length else 0))
  let eL : Fin l ≃ (Σ q : Fin m, Fin (if hq : q ∈ LG then (hsel q hq).choose.length else 0)) :=
    (Fintype.equivFin _).symm
  let ε : Fin l → Pauli m := fun idx =>
    let ⟨q, i⟩ := eL idx
    if hq : q ∈ LG then
      singlePauli q ((hsel q hq).choose[i.val]'(by simpa [hq] using i.isLt))
    else 0
  have hl_eq : l = ∑ q ∈ LG, if hq : q ∈ LG then (hsel q hq).choose.length else 0 := by
    rw [show l = Fintype.card _ from rfl, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [← Finset.sum_subset (Finset.subset_univ LG)]
    intro q _ hq; simp [hq]
  -- Apply `siteCode_moore_bound` to `ε`
  have hl_lt : (l : ℝ) < (sc.kept.card : ℝ) + (n : ℝ) / B := by
    refine siteCode_moore_bound hn hB_ge4 hM2_pos hd_M2 sc
      ((Finset.card_le_card hkept_sub).trans hkept0) ε ?_ ?_ ?_ ?_
    · -- Linear independence of `ε`
      rw [Fintype.linearIndependent_iff]; intro c hc idx
      obtain ⟨⟨q, i⟩, he⟩ : ∃ p, eL idx = p := ⟨eL idx, rfl⟩
      have hq : q ∈ LG := by by_contra hnot; have := i.isLt; simp [hnot] at this
      have hpt : ∑ j : Fin (hsel q hq).choose.length,
          c (eL.symm ⟨q, ⟨j.val, by simpa [hq] using j.isLt⟩⟩) • (hsel q hq).choose[j.val] = 0 := by
        have hq1 := congrFun (congrArg Prod.fst hc) q
        have hq2 := congrFun (congrArg Prod.snd hc) q
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Prod.fst_zero, Pi.zero_apply] at hq1 ⊢
          have hsum_eq : ∑ j : Fin (hsel q hq).choose.length,
              c (eL.symm ⟨q, ⟨j.val, by simpa [hq] using j.isLt⟩⟩) * (hsel q hq).choose[j.val].1 =
              ∑ idx : Fin l, c idx * (ε idx).1 q := by
            symm; rw [← eL.symm.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single q]
            · symm; refine Finset.sum_bij (fun j _ => ⟨j.val, by simpa [hq] using j.isLt⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun j _ => ⟨⟨j.val, by simpa [hq] using j.isLt⟩, Finset.mem_univ _, rfl⟩)
                (fun j _ => by
                  have hε : ε (eL.symm ⟨q, ⟨j.val, by simpa [hq] using j.isLt⟩⟩) =
                      singlePauli q (hsel q hq).choose[j.val] := by
                    dsimp only [ε]; rw [Equiv.apply_symm_apply]; dsimp only; exact dite_eq_left hq
                  rw [hε]; simp [singlePauli])
            · intro q' _ hne; apply Finset.sum_eq_zero; intro j _
              by_cases hq' : q' ∈ LG
              · have hε : ε (eL.symm ⟨q', j⟩) = singlePauli q' ((hsel q' hq').choose[j.val]'(by simpa [hq'] using j.isLt)) := by
                  dsimp only [ε]; rw [Equiv.apply_symm_apply]; dsimp only; exact dite_eq_left hq'
                rw [hε]; simp [singlePauli, Pi.single_eq_of_ne (Ne.symm hne)]
              · have hε : ε (eL.symm ⟨q', j⟩) = 0 := by
                  dsimp only [ε]; rw [Equiv.apply_symm_apply]; dsimp only; exact dite_eq_right hq'
                rw [hε]; simp
            · intro h; exact absurd (Finset.mem_univ _) h
          exact hsum_eq.trans hq1
        · simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Prod.snd_zero, Pi.zero_apply] at hq2 ⊢
          have hsum_eq : ∑ j : Fin (hsel q hq).choose.length,
              c (eL.symm ⟨q, ⟨j.val, by simpa [hq] using j.isLt⟩⟩) * (hsel q hq).choose[j.val].2 =
              ∑ idx : Fin l, c idx * (ε idx).2 q := by
            symm; rw [← eL.symm.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single q]
            · symm; refine Finset.sum_bij (fun j _ => ⟨j.val, by simpa [hq] using j.isLt⟩)
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun j _ => ⟨⟨j.val, by simpa [hq] using j.isLt⟩, Finset.mem_univ _, rfl⟩)
                (fun j _ => by
                  have hε : ε (eL.symm ⟨q, ⟨j.val, by simpa [hq] using j.isLt⟩⟩) =
                      singlePauli q (hsel q hq).choose[j.val] := by
                    dsimp only [ε]; rw [Equiv.apply_symm_apply]; dsimp only; exact dite_eq_left hq
                  rw [hε]; simp [singlePauli])
            · intro q' _ hne; apply Finset.sum_eq_zero; intro j _
              by_cases hq' : q' ∈ LG
              · have hε : ε (eL.symm ⟨q', j⟩) = singlePauli q' ((hsel q' hq').choose[j.val]'(by simpa [hq'] using j.isLt)) := by
                  dsimp only [ε]; rw [Equiv.apply_symm_apply]; dsimp only; exact dite_eq_left hq'
                rw [hε]; simp [singlePauli, Pi.single_eq_of_ne (Ne.symm hne)]
              · have hε : ε (eL.symm ⟨q', j⟩) = 0 := by
                  dsimp only [ε]; rw [Equiv.apply_symm_apply]; dsimp only; exact dite_eq_right hq'
                rw [hε]; simp
            · intro h; exact absurd (Finset.mem_univ _) h
          exact hsum_eq.trans hq2
      have h0 := Fintype.linearIndependent_iff.mp (hsel q hq).choose_spec.2.2 _ hpt
        ⟨i.val, by simpa [hq] using i.isLt⟩
      have hidx : eL.symm ⟨q, i⟩ = idx := eL.symm_apply_eq.mpr he.symm
      simpa [hidx] using h0
    · intro idx
      obtain ⟨⟨q, i⟩, he⟩ : ∃ p, eL idx = p := ⟨eL idx, rfl⟩
      have hq : q ∈ LG := by by_contra hnot; have := i.isLt; simp [hnot] at this
      have hi : i.val < (hsel q hq).choose.length := by simpa [hq] using i.isLt
      have hε : ε idx = singlePauli q (hsel q hq).choose[i.val] := by
        dsimp only [ε]; rw [he]; dsimp only; exact dite_eq_left hq
      rw [hε]; intro q'
      by_cases hqq' : q' = q
      · have hmem : (hsel q hq).choose[i.val] ∈ sc.U q :=
          ((hsel q hq).choose_spec.2.1 _ (List.getElem_mem hi)).1
        rw [hqq']; simpa [singlePauli] using hmem
      · simp only [singlePauli, Pi.single_eq_of_ne hqq']; exact (sc.U q').zero_mem
    · intro idx
      obtain ⟨⟨q, i⟩, he⟩ : ∃ p, eL idx = p := ⟨eL idx, rfl⟩
      have hq : q ∈ LG := by by_contra hnot; have := i.isLt; simp [hnot] at this
      have hi : i.val < (hsel q hq).choose.length := by simpa [hq] using i.isLt
      have hε : ε idx = singlePauli q (hsel q hq).choose[i.val] := by
        dsimp only [ε]; rw [he]; dsimp only; exact dite_eq_left hq
      have hp0 : (hsel q hq).choose[i.val] ≠ 0 := ((hsel q hq).choose_spec.2.1 _ (List.getElem_mem hi)).2.1
      rw [hε, pauliCost, pauliSupp_single_of_ne q hp0, Finset.sum_singleton]
      exact (Finset.mem_filter.mp hq).2.1
    · intro idx
      obtain ⟨⟨q, i⟩, he⟩ : ∃ p, eL idx = p := ⟨eL idx, rfl⟩
      have hq : q ∈ LG := by by_contra hnot; have := i.isLt; simp [hnot] at this
      have hi : i.val < (hsel q hq).choose.length := by simpa [hq] using i.isLt
      have hε : ε idx = singlePauli q (hsel q hq).choose[i.val] := by
        dsimp only [ε]; rw [he]; dsimp only; exact dite_eq_left hq
      rw [hε]
      exact ((hsel q hq).choose_spec.2.1 _ (List.getElem_mem hi)).2.2
  -- Sum `5 * finrank (sc.U q) ≤ 2 * (sc.keptInc q + |P_q|)` over `LG` and bound `LGᶜ ⊆ Heavy ∪ U1`
  have hcomp_sub : LGᶜ ⊆ Heavy ∪ U1 := by
    intro q hq
    have hnot : ¬ (sc.c q ≤ M2 ∧ ¬ sc.IsUnitBad M2 q) := by
      simpa [LG] using Finset.mem_compl.mp hq
    by_cases h1 : M2 < sc.c q
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · push Not at h1
      have h2 : sc.IsUnitBad M2 q := by by_contra hnb; exact hnot ⟨h1, hnb⟩
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  have hcomp_dim : ∑ q ∈ LGᶜ, Module.finrank (ZMod 2) (sc.U q) ≤ 2 * (Heavy.card + U1.card) := by
    calc ∑ q ∈ LGᶜ, Module.finrank (ZMod 2) (sc.U q)
        ≤ ∑ _q ∈ LGᶜ, 2 := Finset.sum_le_sum fun q _ => by
            have := Submodule.finrank_le (sc.U q)
            simpa [Module.finrank_prod, Module.finrank_self] using this
      _ = 2 * LGᶜ.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 2 * (Heavy.card + U1.card) :=
          Nat.mul_le_mul_left 2 ((Finset.card_le_card hcomp_sub).trans (Finset.card_union_le _ _))
  have hLG_sum : 5 * (∑ q ∈ LG, Module.finrank (ZMod 2) (sc.U q)) ≤ 2 * (w * sc.kept.card + l) := by
    calc 5 * (∑ q ∈ LG, Module.finrank (ZMod 2) (sc.U q))
        = ∑ q ∈ LG, 5 * Module.finrank (ZMod 2) (sc.U q) := Finset.mul_sum _ _ _
      _ ≤ ∑ q ∈ LG, 2 * (sc.keptInc q + if hq : q ∈ LG then (hsel q hq).choose.length else 0) :=
          Finset.sum_le_sum fun q hq => by simp only [hq, dite_true]; exact (hsel q hq).choose_spec.1
      _ = 2 * ((∑ q ∈ LG, sc.keptInc q) + l) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, hl_eq]
      _ ≤ 2 * (w * sc.kept.card + l) :=
          Nat.mul_le_mul_left 2 (Nat.add_le_add_right
            ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ LG) fun _ _ _ => Nat.zero_le _).trans
              sc.sum_keptInc_le) l)
  have htot_split : sc.totalDim = (∑ q ∈ LG, Module.finrank (ZMod 2) (sc.U q)) +
      ∑ q ∈ LGᶜ, Module.finrank (ZMod 2) (sc.U q) :=
    (Finset.sum_add_sum_compl LG _).symm
  have h5_tot : (5 : ℝ) * (sc.totalDim : ℝ) ≤
      2 * ((w : ℝ) * (sc.kept.card : ℝ) + (l : ℝ)) + 10 * ((Heavy.card : ℝ) + (U1.card : ℝ)) := by
    have hnat : 5 * sc.totalDim ≤ 2 * (w * sc.kept.card + l) + 10 * (Heavy.card + U1.card) := by
      omega
    exact_mod_cast hnat
  have hU1_le : (U1.card : ℝ) ≤ 2 * (w : ℝ) * (n : ℝ) / (T : ℝ) := by
    have hdim0_r : (sc0.totalDim : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hdim0
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    calc (U1.card : ℝ) ≤ (w : ℝ) * (sc0.totalDim : ℝ) / (T : ℝ) := hbad_le
      _ ≤ (w : ℝ) * (2 * (n : ℝ)) / (T : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdim0_r (Nat.cast_nonneg w)) hT_pos.le
      _ = 2 * (w : ℝ) * (n : ℝ) / (T : ℝ) := by ring
  have hkept_le_0 : (sc.kept.card : ℝ) ≤ (sc0.kept.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hkept_sub)
  have hdim_r : (sc.totalDim : ℝ) + (sc0.kept.card : ℝ) = (sc0.totalDim : ℝ) + (sc.kept.card : ℝ) := by
    exact_mod_cast hdim_cons
  have hw2_nn : 0 ≤ 2 * (w : ℝ) - 3 := by
    have : (3 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
    linarith
  have hmul_kept := mul_le_mul_of_nonneg_left hkept_le_0 hw2_nn
  have h20 : 10 * (2 * (w : ℝ) * (n : ℝ) / (T : ℝ)) = 20 * (w : ℝ) * (n : ℝ) / (T : ℝ) := by ring
  linarith

/-! ### 4. Full LP-Row Extraction (`I4, I7, I8, I9'', I10–I13`) on `W_J^0` -/

/-- **Extraction of LP Rows `I4, I7, I8, I9'', I10–I13` from `W_J^0` (`siteCode_WJ0_LP_rows`):**
Given `sc0 : SiteCode m s w d` representing the zeroed subcode `W_J^0` with:
- `sc0.kept.card ≤ s - t`, `sc0.kept.card ≤ n`, `sc0.totalDim ≤ 2 * n`, `sc0.totalCost ≤ B * n`,
- `sc0.totalDim - sc0.kept.card ≥ 2 * k - (s - a) - E0` (where `E0 = n / B`),
- Disjoint subsets `A3, A4, A5 : Finset (Fin m)` with `(A3 ∪ A4 ∪ A5)ᶜ.card ≤ D_st`,
  `∀ q ∈ A3, sc0.U q = ⊥`, and `∀ q ∈ A4, finrank (sc0.U q) ≤ 1 ∧ ∀ p ∈ sc0.U q, sc0.keptSyndWt q p ≤ 2`,
- Block ranks `r : Finset (Fin s) → Fin m → ℕ` on retained subsets `kept' ⊆ sc0.kept` satisfying:
  - `kept'.card ≤ ∑ q, r kept' q`,
  - `∀ q, r kept' q ≤ (kept'.filter fun a => (sc0.R a).1 q ≠ 0 ∨ (sc0.R a).2 q ≠ 0).card`,
  - `∀ q, finrank (sc0.U q) = 2 → r kept' q = 0`,
  - `∀ q, (∃ p ∈ sc0.U q, p ≠ 0 ∧ 3 ≤ sc0.keptSyndWt q p) → r kept' q = 0`,
  - `∀ q, sc0.U q ≠ ⊥ → r kept' q ≤ 1`,
running `T` rounds of unit-syndrome pivot deletion (`lem_site_deletion`) + `siteCode_moore_bound`
+ `RateCeilings.rank_strengthened_I9` produces `(p, x, y, u, Q, E_2)` satisfying ALL EIGHT
LP inequalities `I4, I7, I8, I9'', I10, I11, I12, I13` with explicit `O(n/B + w n/T)` slack! -/
theorem siteCode_WJ0_LP_rows {m s w n T k a t : ℕ} {d D_st : ℝ}
    (hn : 1 ≤ n) (hw : 3 ≤ w) (hT : 1 ≤ T)
    (sc0 : SiteCode m s w d)
    (hkept_st : sc0.kept.card + t ≤ s)
    (hkept0 : sc0.kept.card ≤ n)
    (hdim0 : sc0.totalDim ≤ 2 * n)
    (hcost0 : sc0.totalCost ≤ ((w + 1 : ℕ) : ℝ) ^ T * (n : ℝ))
    (hd : 8 * ((w + 1 : ℕ) : ℝ) ^ (6 * T) * Real.log (2 * (n : ℝ)) ≤ d)
    (hK0 : 2 * (k : ℝ) - ((s : ℝ) - (a : ℝ)) - (n : ℝ) / ((w + 1 : ℕ) : ℝ) ^ T ≤
      (sc0.totalDim : ℝ) - (sc0.kept.card : ℝ))
    (A3 A4 A5 : Finset (Fin m))
    (hNonLG : (((A3 ∪ A4 ∪ A5)ᶜ : Finset (Fin m)).card : ℝ) ≤ D_st)
    (hA3 : ∀ q ∈ A3, sc0.U q = ⊥)
    (hA4 : ∀ q ∈ A4, Module.finrank (ZMod 2) (sc0.U q) ≤ 1 ∧
      ∀ p ∈ sc0.U q, sc0.keptSyndWt q p ≤ 2)
    (r : Finset (Fin s) → Fin m → ℕ)
    (hr_sum : ∀ kept' ⊆ sc0.kept, kept'.card ≤ ∑ q : Fin m, r kept' q)
    (hr_le : ∀ kept' ⊆ sc0.kept, ∀ q : Fin m,
      r kept' q ≤ (kept'.filter fun a => (sc0.R a).1 q ≠ 0 ∨ (sc0.R a).2 q ≠ 0).card)
    (hr_dim2 : ∀ kept' ⊆ sc0.kept, ∀ q : Fin m, Module.finrank (ZMod 2) (sc0.U q) = 2 → r kept' q = 0)
    (hr_wt3 : ∀ kept' ⊆ sc0.kept, ∀ q : Fin m,
      (∃ p ∈ sc0.U q, p ≠ 0 ∧ 3 ≤ sc0.keptSyndWt q p) → r kept' q = 0)
    (hr_ne_bot : ∀ kept' ⊆ sc0.kept, ∀ q : Fin m, sc0.U q ≠ ⊥ → r kept' q ≤ 1) :
    let B : ℝ := ((w + 1 : ℕ) : ℝ) ^ T
    let ε_slack : ℝ := max (3 * ((n : ℝ) / B) + 4 * (w : ℝ) * (n : ℝ) / (T : ℝ)) D_st
    ∃ (p x y u Q E2 : ℝ),
      0 ≤ y ∧
      -(s : ℝ) + (t : ℝ) + p ≤ ε_slack ∧
      2 * (k : ℝ) - (s : ℝ) + (a : ℝ) - x - y - 2 * u + p ≤ ε_slack ∧
      2 * x + 3 * y + Q - (w : ℝ) * p ≤ ε_slack ∧
      x + 3 * y + Q - ((w : ℝ) - 1) * p ≤ ε_slack ∧
      x + E2 - p ≤ ε_slack ∧
      5 * u - Q - E2 ≤ ε_slack ∧
      -(A4.card : ℝ) - (A5.card : ℝ) + x + y + u ≤ ε_slack ∧
      -(A5.card : ℝ) + y + u ≤ ε_slack := by
  classical
  intro B ε_slack
  have hB_ge4 : 4 ≤ B := by
    calc (4 : ℝ) = ((4 : ℕ) : ℝ) ^ 1 := by norm_num
      _ ≤ ((w + 1 : ℕ) : ℝ) ^ T := by
          have : 4 ^ 1 ≤ (w + 1) ^ T :=
            (Nat.pow_le_pow_left (by omega : 4 ≤ w + 1) 1).trans
              (Nat.pow_le_pow_right (by omega : 1 ≤ w + 1) hT)
          exact_mod_cast this
  have hB_pos : 0 < B := by linarith
  have hε_nn : 0 ≤ ε_slack := le_trans (by positivity) (le_max_left _ _)
  have hε_ge1 : 3 * ((n : ℝ) / B) + 4 * (w : ℝ) * (n : ℝ) / (T : ℝ) ≤ ε_slack := le_max_left _ _
  have hε_geD : D_st ≤ ε_slack := le_max_right _ _
  set M2 : ℝ := B ^ 5
  have hM2_pos : 0 < M2 := pow_pos hB_pos 5
  have hd_M2 : 8 * B * Real.log (2 * (n : ℝ)) * M2 ≤ d := by
    have hpow : B * M2 = ((w + 1 : ℕ) : ℝ) ^ (6 * T) := by
      simp only [B, M2]; rw [← pow_mul, ← pow_add]; congr 1; omega
    calc 8 * B * Real.log (2 * (n : ℝ)) * M2
        = 8 * (B * M2) * Real.log (2 * (n : ℝ)) := by ring
      _ = 8 * ((w + 1 : ℕ) : ℝ) ^ (6 * T) * Real.log (2 * (n : ℝ)) := by rw [hpow]
      _ ≤ d := hd
  have hM2_lt_d : M2 < d := by
    have hlog : 1 / 2 ≤ Real.log (2 * (n : ℝ)) := by
      have h2 : (2 : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * n)
      have h2_gt : Real.exp (1 / 2) ≤ 2 := by
        have := Real.exp_one_lt_d9
        have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp _).symm
        _ ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (Real.exp_pos _) (h2_gt.trans h2)
    have h8B : 1 < 8 * B * Real.log (2 * (n : ℝ)) := by nlinarith
    nlinarith
  have hC0_nn : 0 ≤ B * (n : ℝ) := by positivity
  obtain ⟨sc, hR_eq, hkept_sub, hU_sub, hdim_cons, hcost_le, hbad_le⟩ :=
    lem_site_deletion (M := M2) (by omega : 1 ≤ w) hT hC0_nn sc0 hcost0
  let Heavy : Finset (Fin m) := Finset.univ.filter fun q => M2 < sc.c q
  let U1 : Finset (Fin m) := Finset.univ.filter fun q => sc.IsUnitBad M2 q
  let LG : Finset (Fin m) := Finset.univ.filter fun q => sc.c q ≤ M2 ∧ ¬ sc.IsUnitBad M2 q
  have hheavy_le : (Heavy.card : ℝ) ≤ (n : ℝ) / B := by
    have hsum : (Heavy.card : ℝ) * M2 ≤ sc.totalCost := by
      calc (Heavy.card : ℝ) * M2 = ∑ _q ∈ Heavy, M2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ q ∈ Heavy, sc.c q := Finset.sum_le_sum fun q hq => (Finset.mem_filter.mp hq).2.le
        _ ≤ ∑ q : Fin m, sc.c q := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun q _ _ => (sc.c_pos q).le
    have hwT_le : (w : ℝ) ^ T ≤ B := by
      have : (w : ℝ) ≤ ((w + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact pow_le_pow_left₀ (Nat.cast_nonneg w) this T
    have hcost_B2 : sc.totalCost ≤ B ^ 2 * (n : ℝ) := by
      calc sc.totalCost ≤ (w : ℝ) ^ T * (B * (n : ℝ)) := hcost_le
        _ ≤ B * (B * (n : ℝ)) := mul_le_mul_of_nonneg_right hwT_le hC0_nn
        _ = B ^ 2 * (n : ℝ) := by ring
    have h1 : (Heavy.card : ℝ) * B ^ 5 ≤ B ^ 2 * (n : ℝ) := by linarith
    have h2 : (Heavy.card : ℝ) * B ≤ (n : ℝ) := by
      have hB2_le : B ^ 2 ≤ B ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
      nlinarith [show 0 ≤ (Heavy.card : ℝ) by positivity, pow_pos hB_pos 4]
    exact (le_div_iff₀ hB_pos).mpr h2
  have hU1_le : (U1.card : ℝ) ≤ 2 * (w : ℝ) * (n : ℝ) / (T : ℝ) := by
    have hdim0_r : (sc0.totalDim : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hdim0
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    calc (U1.card : ℝ) ≤ (w : ℝ) * (sc0.totalDim : ℝ) / (T : ℝ) := hbad_le
      _ ≤ (w : ℝ) * (2 * (n : ℝ)) / (T : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdim0_r (Nat.cast_nonneg w)) hT_pos.le
      _ = 2 * (w : ℝ) * (n : ℝ) / (T : ℝ) := by ring
  -- Partition `LG` into `S0, S12, S13, S2`
  let S12 : Finset (Fin m) := LG.filter fun q =>
    Module.finrank (ZMod 2) (sc.U q) = 1 ∧ ∃ p ∈ sc.U q, p ≠ 0 ∧ sc.keptSyndWt q p = 2
  let S13 : Finset (Fin m) := LG.filter fun q =>
    Module.finrank (ZMod 2) (sc.U q) = 1 ∧ ∀ p ∈ sc.U q, p ≠ 0 → 3 ≤ sc.keptSyndWt q p
  let S2 : Finset (Fin m) := LG.filter fun q => Module.finrank (ZMod 2) (sc.U q) = 2
  have hd_S2_S13 : Disjoint S2 S13 := Finset.disjoint_left.mpr fun q h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
  have hd_S2_S12 : Disjoint S2 S12 := Finset.disjoint_left.mpr fun q h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2.1; omega
  have hd_S13_S12 : Disjoint S13 S12 := Finset.disjoint_left.mpr fun q h1 h2 => by
    obtain ⟨p, hpU, hp0, hwt2⟩ := (Finset.mem_filter.mp h2).2.2
    have hge3 := (Finset.mem_filter.mp h1).2.2 p hpU hp0
    omega
  -- Local Pauli selection on `LG` (explicitly: length 1 on `S12`, 0 on `S13`, `P_q` on `S2`, 0 on `dim = 0`)
  have hsel2 : ∀ q ∈ S2, ∃ P_q : List (ZMod 2 × ZMod 2),
      5 ≤ sc.keptInc q + P_q.length ∧
      (∀ p ∈ P_q, p ∈ sc.U q ∧ p ≠ 0 ∧ sc.keptSyndWt q p = 2) ∧
      LinearIndependent (ZMod 2) (fun i : Fin P_q.length => P_q[i.val]) := by
    intro q hq
    have hqLG := (Finset.mem_filter.mp hq).1
    have hd2 := (Finset.mem_filter.mp hq).2
    obtain ⟨P_q, h5, hmem, hli⟩ := sc.local_pauli_select hM2_lt_d
      (Finset.mem_filter.mp hqLG).2.1 (Finset.mem_filter.mp hqLG).2.2
    rw [hd2] at h5
    exact ⟨P_q, by omega, hmem, hli⟩
  have hsel12 : ∀ q ∈ S12, ∃ p : ZMod 2 × ZMod 2, p ∈ sc.U q ∧ p ≠ 0 ∧ sc.keptSyndWt q p = 2 :=
    fun q hq => (Finset.mem_filter.mp hq).2.2
  -- Combined Moore Pauli selection across `S12 ∪ S2`
  let listOf (q : Fin m) : List (ZMod 2 × ZMod 2) :=
    if h12 : q ∈ S12 then [(hsel12 q h12).choose]
    else if h2 : q ∈ S2 then (hsel2 q h2).choose
    else []
  let l := Fintype.card (Σ q : Fin m, Fin (listOf q).length)
  let eL : Fin l ≃ (Σ q : Fin m, Fin (listOf q).length) := (Fintype.equivFin _).symm
  let ε : Fin l → Pauli m := fun idx =>
    let ⟨q, i⟩ := eL idx
    singlePauli q (listOf q)[i.val]
  let Q_nat : ℕ := ∑ q ∈ S2, sc.keptInc q
  let E2_nat : ℕ := ∑ q ∈ S2, if h2 : q ∈ S2 then (hsel2 q h2).choose.length else 0
  have hl_eq : l = S12.card + E2_nat := by
    rw [show l = Fintype.card _ from rfl, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have hsupp : ∀ q : Fin m, q ∉ S12 ∪ S2 → (listOf q).length = 0 := by
      intro q hq
      have h12 : q ∉ S12 := fun h => hq (Finset.mem_union_left _ h)
      have h2 : q ∉ S2 := fun h => hq (Finset.mem_union_right _ h)
      simp [listOf, h12, h2]
    rw [← Finset.sum_subset (Finset.subset_univ (S12 ∪ S2)) (fun q _ hq => hsupp q hq),
        Finset.sum_union hd_S2_S12.symm]
    congr 1
    · trans (∑ _q ∈ S12, 1)
      · refine Finset.sum_congr rfl fun q hq => by simp [listOf, hq]
      · simp
    · refine Finset.sum_congr rfl fun q hq => ?_
      have h12 : q ∉ S12 := Finset.disjoint_right.mp hd_S2_S12.symm hq
      simp [listOf, h12, hq]
  -- Apply `siteCode_moore_bound` to `ε` → `I10`!
  have hl_lt : (l : ℝ) < (sc.kept.card : ℝ) + (n : ℝ) / B := by
    have hli_q : ∀ q : Fin m, LinearIndependent (ZMod 2) (fun i : Fin (listOf q).length => (listOf q)[i.val]) := by
      intro q
      have hgen : ∀ L : List (ZMod 2 × ZMod 2), L = listOf q →
          LinearIndependent (ZMod 2) (fun i : Fin L.length => L[i.val]) := by
        intro L hL
        by_cases h12 : q ∈ S12
        · have hL' : L = [(hsel12 q h12).choose] := hL.trans (by simp [listOf, h12])
          subst hL'
          rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
          have hc0 : c 0 • (hsel12 q h12).choose = 0 := by simpa using hc
          rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (c 0) with h0 | h1
          · exact h0
          · rw [h1, one_smul] at hc0; exact absurd hc0 (hsel12 q h12).choose_spec.2.1
        · by_cases h2 : q ∈ S2
          · have hL' : L = (hsel2 q h2).choose := hL.trans (by simp [listOf, h12, h2])
            subst hL'; exact (hsel2 q h2).choose_spec.2.2
          · have hL' : L = [] := hL.trans (by simp [listOf, h12, h2])
            subst hL'
            rw [Fintype.linearIndependent_iff]; intro _ _ i; exact Fin.elim0 i
      exact hgen (listOf q) rfl
    have hprop_q : ∀ q : Fin m, ∀ p ∈ listOf q, p ∈ sc.U q ∧ p ≠ 0 ∧ sc.keptSyndWt q p = 2 ∧ sc.c q ≤ M2 := by
      intro q p hp
      by_cases h12 : q ∈ S12
      · simp only [listOf, h12, ↓reduceDIte, List.mem_singleton] at hp; subst hp
        exact ⟨(hsel12 q h12).choose_spec.1, (hsel12 q h12).choose_spec.2.1,
          (hsel12 q h12).choose_spec.2.2, (Finset.mem_filter.mp (Finset.mem_filter.mp h12).1).2.1⟩
      · by_cases h2 : q ∈ S2
        · simp only [listOf, h12, h2, ↓reduceDIte] at hp
          have hs := (hsel2 q h2).choose_spec.2.1 p hp
          exact ⟨hs.1, hs.2.1, hs.2.2, (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1⟩
        · simp [listOf, h12, h2] at hp
    refine siteCode_moore_bound hn hB_ge4 hM2_pos hd_M2 sc
      ((Finset.card_le_card hkept_sub).trans hkept0) ε ?_ ?_ ?_ ?_
    · rw [Fintype.linearIndependent_iff]; intro c hc idx
      obtain ⟨⟨q, i⟩, he⟩ : ∃ p, eL idx = p := ⟨eL idx, rfl⟩
      have hpt : ∑ j : Fin (listOf q).length, c (eL.symm ⟨q, j⟩) • (listOf q)[j.val] = 0 := by
        have hq1 := congrFun (congrArg Prod.fst hc) q
        have hq2 := congrFun (congrArg Prod.snd hc) q
        refine Prod.ext ?_ ?_
        · simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Prod.fst_zero, Pi.zero_apply] at hq1 ⊢
          have hsum_eq : ∑ j : Fin (listOf q).length, c (eL.symm ⟨q, j⟩) * (listOf q)[j.val].1 =
              ∑ idx : Fin l, c idx * (ε idx).1 q := by
            symm; rw [← eL.symm.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single q]
            · refine Finset.sum_congr rfl fun j _ => by
                have hε : ε (eL.symm ⟨q, j⟩) = singlePauli q (listOf q)[j.val] := by
                  dsimp only [ε]; rw [Equiv.apply_symm_apply]
                rw [hε]; simp [singlePauli]
            · intro q' _ hne; apply Finset.sum_eq_zero; intro j _
              have hε : ε (eL.symm ⟨q', j⟩) = singlePauli q' (listOf q')[j.val] := by
                dsimp only [ε]; rw [Equiv.apply_symm_apply]
              rw [hε]; simp [singlePauli, Pi.single_eq_of_ne (Ne.symm hne)]
            · intro h; exact absurd (Finset.mem_univ _) h
          exact hsum_eq.trans hq1
        · simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Prod.snd_zero, Pi.zero_apply] at hq2 ⊢
          have hsum_eq : ∑ j : Fin (listOf q).length, c (eL.symm ⟨q, j⟩) * (listOf q)[j.val].2 =
              ∑ idx : Fin l, c idx * (ε idx).2 q := by
            symm; rw [← eL.symm.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single q]
            · refine Finset.sum_congr rfl fun j _ => by
                have hε : ε (eL.symm ⟨q, j⟩) = singlePauli q (listOf q)[j.val] := by
                  dsimp only [ε]; rw [Equiv.apply_symm_apply]
                rw [hε]; simp [singlePauli]
            · intro q' _ hne; apply Finset.sum_eq_zero; intro j _
              have hε : ε (eL.symm ⟨q', j⟩) = singlePauli q' (listOf q')[j.val] := by
                dsimp only [ε]; rw [Equiv.apply_symm_apply]
              rw [hε]; simp [singlePauli, Pi.single_eq_of_ne (Ne.symm hne)]
            · intro h; exact absurd (Finset.mem_univ _) h
          exact hsum_eq.trans hq2
      have h0 := Fintype.linearIndependent_iff.mp (hli_q q) _ hpt i
      have hidx : eL.symm ⟨q, i⟩ = idx := eL.symm_apply_eq.mpr he.symm
      simpa [hidx] using h0
    · intro idx
      obtain ⟨⟨q, i⟩, he⟩ : ∃ p, eL idx = p := ⟨eL idx, rfl⟩
      have hε : ε idx = singlePauli q (listOf q)[i.val] := by dsimp only [ε]; rw [he]
      rw [hε]; intro q'
      by_cases hqq' : q' = q
      · rw [hqq']; simpa [singlePauli] using (hprop_q q _ (List.getElem_mem i.isLt)).1
      · simp only [singlePauli, Pi.single_eq_of_ne hqq']; exact (sc.U q').zero_mem
    · intro idx
      obtain ⟨⟨q, i⟩, he⟩ : ∃ p, eL idx = p := ⟨eL idx, rfl⟩
      have hε : ε idx = singlePauli q (listOf q)[i.val] := by dsimp only [ε]; rw [he]
      have hp := hprop_q q _ (List.getElem_mem i.isLt)
      rw [hε, pauliCost, pauliSupp_single_of_ne q hp.2.1, Finset.sum_singleton]; exact hp.2.2.2
    · intro idx
      obtain ⟨⟨q, i⟩, he⟩ : ∃ p, eL idx = p := ⟨eL idx, rfl⟩
      have hε : ε idx = singlePauli q (listOf q)[i.val] := by dsimp only [ε]; rw [he]
      rw [hε]; exact (hprop_q q _ (List.getElem_mem i.isLt)).2.2.1
  -- Incidence lower bounds on `S12` (`≥ 2`) and `S13` (`≥ 3`)
  have hinc_S12 : ∀ q ∈ S12, 2 ≤ sc.keptInc q := by
    intro q hq
    obtain ⟨p, _, _, hwt2⟩ := (Finset.mem_filter.mp hq).2.2
    rw [← hwt2]
    refine Finset.card_le_card fun a ha => ?_
    obtain ⟨haK, hne⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨haK, ?_⟩
    rw [symp_single] at hne; by_contra h0; push Not at h0; rw [h0.1, h0.2] at hne; simp at hne
  have hinc_S13 : ∀ q ∈ S13, 3 ≤ sc.keptInc q := by
    intro q hq
    have hd1 := (Finset.mem_filter.mp hq).2.1
    have hne_bot : sc.U q ≠ ⊥ := fun h => by rw [h, finrank_bot] at hd1; omega
    obtain ⟨p, hpU, hp0⟩ : ∃ p ∈ sc.U q, p ≠ 0 := by
      by_contra hnone; push Not at hnone; apply hne_bot; rw [Submodule.eq_bot_iff]; exact hnone
    have hge3 := (Finset.mem_filter.mp hq).2.2 p hpU hp0
    refine hge3.trans (Finset.card_le_card fun a ha => ?_)
    obtain ⟨haK, hne⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨haK, ?_⟩
    rw [symp_single] at hne; by_contra h0; push Not at h0; rw [h0.1, h0.2] at hne; simp at hne
  -- Produce `(p, x, y, u, Q, E2)`
  refine ⟨(sc.kept.card : ℝ), (S12.card : ℝ), (S13.card : ℝ), (S2.card : ℝ),
          (Q_nat : ℝ), (E2_nat : ℝ), Nat.cast_nonneg _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `I4`: `-s + t + p ≤ ε_slack`
    have h1 : sc.kept.card + t ≤ s := (Nat.add_le_add_right (Finset.card_le_card hkept_sub) t).trans hkept_st
    have h1R : (sc.kept.card : ℝ) + (t : ℝ) ≤ (s : ℝ) := by exact_mod_cast h1
    linarith
  · -- `I7`: `2k - s + a - x - y - 2u + p ≤ ε_slack`
    have hcomp_sub : LGᶜ ⊆ Heavy ∪ U1 := by
      intro q hq
      have hnot : ¬ (sc.c q ≤ M2 ∧ ¬ sc.IsUnitBad M2 q) := by simpa [LG] using Finset.mem_compl.mp hq
      by_cases h1 : M2 < sc.c q
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · push Not at h1
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by by_contra hnb; exact hnot ⟨h1, hnb⟩⟩)
    have hLG_dim : ∑ q ∈ LG, Module.finrank (ZMod 2) (sc.U q) = S12.card + S13.card + 2 * S2.card := by
      have hpart : ∀ q ∈ LG, Module.finrank (ZMod 2) (sc.U q) =
          (if q ∈ S12 then 1 else 0) + (if q ∈ S13 then 1 else 0) + (if q ∈ S2 then 2 else 0) := by
        intro q hq
        have hle2 : Module.finrank (ZMod 2) (sc.U q) ≤ 2 := by
          have := Submodule.finrank_le (sc.U q); simpa [Module.finrank_prod, Module.finrank_self] using this
        by_cases hd0 : Module.finrank (ZMod 2) (sc.U q) = 0
        · have h12 : q ∉ S12 := fun h => by have := (Finset.mem_filter.mp h).2.1; omega
          have h13 : q ∉ S13 := fun h => by have := (Finset.mem_filter.mp h).2.1; omega
          have h2 : q ∉ S2 := fun h => by have := (Finset.mem_filter.mp h).2; omega
          simp [hd0, h12, h13, h2]
        · by_cases hd1 : Module.finrank (ZMod 2) (sc.U q) = 1
          · have h2 : q ∉ S2 := fun h => by have := (Finset.mem_filter.mp h).2; omega
            by_cases h12 : ∃ p ∈ sc.U q, p ≠ 0 ∧ sc.keptSyndWt q p = 2
            · have hm12 : q ∈ S12 := Finset.mem_filter.mpr ⟨hq, hd1, h12⟩
              have hm13 : q ∉ S13 := Finset.disjoint_right.mp hd_S13_S12 hm12
              simp [hd1, hm12, hm13, h2]
            · have hm12 : q ∉ S12 := fun h => h12 (Finset.mem_filter.mp h).2.2
              have hm13 : q ∈ S13 := by
                refine Finset.mem_filter.mpr ⟨hq, hd1, fun p hpU hp0 => ?_⟩
                have hge2 := sc.keptSyndWt_ge_two_of_light_good hM2_lt_d
                  (Finset.mem_filter.mp hq).2.1 (Finset.mem_filter.mp hq).2.2 hpU hp0
                have hne2 : sc.keptSyndWt q p ≠ 2 := fun h => h12 ⟨p, hpU, hp0, h⟩
                omega
              simp [hd1, hm12, hm13, h2]
          · have hd2 : Module.finrank (ZMod 2) (sc.U q) = 2 := by omega
            have hm2 : q ∈ S2 := Finset.mem_filter.mpr ⟨hq, hd2⟩
            have hm12 : q ∉ S12 := Finset.disjoint_left.mp hd_S2_S12 hm2
            have hm13 : q ∉ S13 := Finset.disjoint_left.mp hd_S2_S13 hm2
            simp [hd2, hm12, hm13, hm2]
      rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have h1 : ∑ q ∈ LG, (if q ∈ S12 then 1 else 0) = S12.card := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext q; simp [S12]
      have h2 : ∑ q ∈ LG, (if q ∈ S13 then 1 else 0) = S13.card := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext q; simp [S13]
      have h3 : ∑ q ∈ LG, (if q ∈ S2 then 2 else 0) = 2 * S2.card := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
        congr 1; congr 1; ext q; simp [S2]
      rw [h1, h2, h3]
    have hcomp_dim : ∑ q ∈ LGᶜ, Module.finrank (ZMod 2) (sc.U q) ≤ 2 * (Heavy.card + U1.card) := by
      calc ∑ q ∈ LGᶜ, Module.finrank (ZMod 2) (sc.U q)
          ≤ ∑ _q ∈ LGᶜ, 2 := Finset.sum_le_sum fun q _ => by
              have := Submodule.finrank_le (sc.U q); simpa [Module.finrank_prod, Module.finrank_self] using this
        _ = 2 * LGᶜ.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ 2 * (Heavy.card + U1.card) :=
            Nat.mul_le_mul_left 2 ((Finset.card_le_card hcomp_sub).trans (Finset.card_union_le _ _))
    have htot : sc.totalDim ≤ S12.card + S13.card + 2 * S2.card + 2 * (Heavy.card + U1.card) := by
      have hsp := (Finset.sum_add_sum_compl LG (fun q => Module.finrank (ZMod 2) (sc.U q))).symm
      change sc.totalDim = _ at hsp
      omega
    have htotR : (sc.totalDim : ℝ) ≤ (S12.card : ℝ) + (S13.card : ℝ) + 2 * (S2.card : ℝ) +
        2 * ((Heavy.card : ℝ) + (U1.card : ℝ)) := by exact_mod_cast htot
    have hdim_r : (sc.totalDim : ℝ) + (sc0.kept.card : ℝ) = (sc0.totalDim : ℝ) + (sc.kept.card : ℝ) := by
      exact_mod_cast hdim_cons
    have h4w : 2 * (2 * (w : ℝ) * (n : ℝ) / (T : ℝ)) = 4 * (w : ℝ) * (n : ℝ) / (T : ℝ) := by ring
    linarith
  · -- `I8`: `2x + 3y + Q - w * p ≤ ε_slack`
    have h1 : 2 * S12.card + 3 * S13.card + Q_nat ≤ w * sc.kept.card := by
      have hdisj : Disjoint (S2 ∪ S13) S12 := Finset.disjoint_union_left.mpr ⟨hd_S2_S12, hd_S13_S12⟩
      have hsub : ∑ q ∈ (S2 ∪ S13) ∪ S12, sc.keptInc q ≤ w * sc.kept.card :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _).trans
          sc.sum_keptInc_le
      rw [Finset.sum_union hdisj, Finset.sum_union hd_S2_S13] at hsub
      have hS12 : 2 * S12.card ≤ ∑ q ∈ S12, sc.keptInc q := by
        calc 2 * S12.card = ∑ _q ∈ S12, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ q ∈ S12, sc.keptInc q := Finset.sum_le_sum hinc_S12
      have hS13 : 3 * S13.card ≤ ∑ q ∈ S13, sc.keptInc q := by
        calc 3 * S13.card = ∑ _q ∈ S13, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ q ∈ S13, sc.keptInc q := Finset.sum_le_sum hinc_S13
      omega
    have h1R : 2 * (S12.card : ℝ) + 3 * (S13.card : ℝ) + (Q_nat : ℝ) ≤ (w : ℝ) * (sc.kept.card : ℝ) := by
      exact_mod_cast h1
    linarith
  · -- `I9''`: `x + 3y + Q - (w - 1) * p ≤ ε_slack` via `RateCeilings.rank_strengthened_I9`!
    have hI9 := rank_strengthened_I9 sc.keptInc (r sc.kept) sc.keptInc S2 S13 S12
      hd_S2_S13 hd_S2_S12 hd_S13_S12
      sc.sum_keptInc_le
      (hr_sum sc.kept hkept_sub)
      (fun q => by simpa only [SiteCode.keptInc, hR_eq] using hr_le sc.kept hkept_sub q)
      (fun q hq => ⟨hr_dim2 sc.kept hkept_sub q (by
          have hle2 : Module.finrank (ZMod 2) (sc0.U q) ≤ 2 := by
            have := Submodule.finrank_le (sc0.U q); simpa [Module.finrank_prod, Module.finrank_self] using this
          have hmono := Submodule.finrank_mono (hU_sub q)
          have hd2 := (Finset.mem_filter.mp hq).2
          omega), le_rfl⟩)
      (fun q hq => by
        refine ⟨hr_wt3 sc.kept hkept_sub q ?_, hinc_S13 q hq⟩
        have hd1 := (Finset.mem_filter.mp hq).2.1
        have hne_bot : sc.U q ≠ ⊥ := fun h => by rw [h, finrank_bot] at hd1; omega
        obtain ⟨p, hpU, hp0⟩ : ∃ p ∈ sc.U q, p ≠ 0 := by
          by_contra hnone; push Not at hnone; apply hne_bot; rw [Submodule.eq_bot_iff]; exact hnone
        have hge3_sc : 3 ≤ sc.keptSyndWt q p := (Finset.mem_filter.mp hq).2.2 p hpU hp0
        have hge3_sc0 : 3 ≤ sc0.keptSyndWt q p := hge3_sc.trans (by
          refine Finset.card_le_card fun a ha => ?_
          obtain ⟨haK, hne⟩ := Finset.mem_filter.mp ha
          exact Finset.mem_filter.mpr ⟨hkept_sub haK, by simpa only [hR_eq] using hne⟩)
        exact ⟨p, hU_sub q hpU, hp0, hge3_sc0⟩)
      (fun q hq => ⟨hr_ne_bot sc.kept hkept_sub q (fun hbot => by
          have hle0 : Module.finrank (ZMod 2) (sc.U q) ≤ 0 := by
            have := Submodule.finrank_mono (hU_sub q); rwa [hbot, finrank_bot] at this
          have := (Finset.mem_filter.mp hq).2.1; omega), hinc_S12 q hq⟩)
    linarith
  · -- `I10`: `x + E2 - p ≤ ε_slack`
    have hlR : (l : ℝ) = (S12.card : ℝ) + (E2_nat : ℝ) := by exact_mod_cast hl_eq
    have hnB_nn : 0 ≤ (n : ℝ) / B := by positivity
    have h4w_nn : 0 ≤ 4 * (w : ℝ) * (n : ℝ) / (T : ℝ) := by positivity
    linarith
  · -- `I11`: `5u - Q - E2 ≤ ε_slack`
    have h5u : 5 * S2.card ≤ Q_nat + E2_nat := by
      calc 5 * S2.card = ∑ _q ∈ S2, 5 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ q ∈ S2, (sc.keptInc q + if h2 : q ∈ S2 then (hsel2 q h2).choose.length else 0) :=
            Finset.sum_le_sum fun q hq => by simp only [hq, dite_true]; exact (hsel2 q hq).choose_spec.1
        _ = Q_nat + E2_nat := Finset.sum_add_distrib
    have h5uR : 5 * (S2.card : ℝ) ≤ (Q_nat : ℝ) + (E2_nat : ℝ) := by exact_mod_cast h5u
    linarith
  · -- `I12`: `-A4.card - A5.card + x + y + u ≤ ε_slack`
    have hsub : (S12 ∪ S13) ∪ S2 ⊆ A4 ∪ A5 ∪ (A3 ∪ A4 ∪ A5)ᶜ := by
      intro q hq
      have hne_bot : sc0.U q ≠ ⊥ := by
        intro hbot
        have hdim0' : Module.finrank (ZMod 2) (sc.U q) = 0 := by
          have := Submodule.finrank_mono (hU_sub q); rw [hbot, finrank_bot] at this; omega
        rcases Finset.mem_union.mp hq with h1 | h2
        · rcases Finset.mem_union.mp h1 with h12 | h13
          · have := (Finset.mem_filter.mp h12).2.1; omega
          · have := (Finset.mem_filter.mp h13).2.1; omega
        · have := (Finset.mem_filter.mp h2).2; omega
      have hnotA3 : q ∉ A3 := fun h => hne_bot (hA3 q h)
      by_cases h4 : q ∈ A4
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h4)
      · by_cases h5 : q ∈ A5
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ h5)
        · exact Finset.mem_union_right _ (Finset.mem_compl.mpr (by simp [hnotA3, h4, h5]))
    have hcard_le : S12.card + S13.card + S2.card ≤ A4.card + A5.card + (A3 ∪ A4 ∪ A5)ᶜ.card := by
      have hdisj1 : Disjoint (S12 ∪ S13) S2 := Finset.disjoint_union_left.mpr ⟨hd_S2_S12.symm, hd_S2_S13.symm⟩
      calc S12.card + S13.card + S2.card
          = ((S12 ∪ S13) ∪ S2).card := by
            rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hd_S13_S12.symm]
        _ ≤ (A4 ∪ A5 ∪ (A3 ∪ A4 ∪ A5)ᶜ).card := Finset.card_le_card hsub
        _ ≤ (A4 ∪ A5).card + (A3 ∪ A4 ∪ A5)ᶜ.card := Finset.card_union_le _ _
        _ ≤ A4.card + A5.card + (A3 ∪ A4 ∪ A5)ᶜ.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    have hcardR : (S12.card : ℝ) + (S13.card : ℝ) + (S2.card : ℝ) ≤
        (A4.card : ℝ) + (A5.card : ℝ) + (((A3 ∪ A4 ∪ A5)ᶜ : Finset (Fin m)).card : ℝ) := by
      exact_mod_cast hcard_le
    linarith
  · -- `I13`: `-A5.card + y + u ≤ ε_slack`
    have hsub : S13 ∪ S2 ⊆ A5 ∪ (A3 ∪ A4 ∪ A5)ᶜ := by
      intro q hq
      have hnotA3 : q ∉ A3 := by
        intro h3
        have hdim0' : Module.finrank (ZMod 2) (sc.U q) = 0 := by
          have := Submodule.finrank_mono (hU_sub q); rw [hA3 q h3, finrank_bot] at this; omega
        rcases Finset.mem_union.mp hq with h13 | h2
        · have := (Finset.mem_filter.mp h13).2.1; omega
        · have := (Finset.mem_filter.mp h2).2; omega
      have hnotA4 : q ∉ A4 := by
        intro h4
        obtain ⟨hdim1, hwt2⟩ := hA4 q h4
        rcases Finset.mem_union.mp hq with h13 | h2
        · have hd1 := (Finset.mem_filter.mp h13).2.1
          have hne_bot : sc.U q ≠ ⊥ := fun h => by rw [h, finrank_bot] at hd1; omega
          obtain ⟨p, hpU, hp0⟩ : ∃ p ∈ sc.U q, p ≠ 0 := by
            by_contra hnone; push Not at hnone; apply hne_bot; rw [Submodule.eq_bot_iff]; exact hnone
          have hge3 := (Finset.mem_filter.mp h13).2.2 p hpU hp0
          have hle2 : sc.keptSyndWt q p ≤ 2 := (Finset.card_le_card fun a ha => by
            obtain ⟨haK, hne⟩ := Finset.mem_filter.mp ha
            exact Finset.mem_filter.mpr ⟨hkept_sub haK, by simpa only [hR_eq] using hne⟩).trans
              (hwt2 p (hU_sub q hpU))
          omega
        · have hd2 := (Finset.mem_filter.mp h2).2
          have := Submodule.finrank_mono (hU_sub q)
          omega
      by_cases h5 : q ∈ A5
      · exact Finset.mem_union_left _ h5
      · exact Finset.mem_union_right _ (Finset.mem_compl.mpr (by simp [hnotA3, hnotA4, h5]))
    have hcard_le : S13.card + S2.card ≤ A5.card + (A3 ∪ A4 ∪ A5)ᶜ.card := by
      calc S13.card + S2.card = (S13 ∪ S2).card := (Finset.card_union_of_disjoint hd_S2_S13.symm).symm
        _ ≤ (A5 ∪ (A3 ∪ A4 ∪ A5)ᶜ).card := Finset.card_le_card hsub
        _ ≤ A5.card + (A3 ∪ A4 ∪ A5)ᶜ.card := Finset.card_union_le _ _
    have hcardR : (S13.card : ℝ) + (S2.card : ℝ) ≤
        (A5.card : ℝ) + (((A3 ∪ A4 ∪ A5)ᶜ : Finset (Fin m)).card : ℝ) := by
      exact_mod_cast hcard_le
    linarith

end InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.NonCssRateCeilings
