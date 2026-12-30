import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.CitedInputs
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LogBounds
import InfoTheory.Known.ZeroError
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Theorem 7: Asymptotic Spectrum Duality and Universal Submultiplicative Barrier

Formalizes `thm:universal-barrier` from `paper/sperner-capacity-directed-graphs/main.tex`:
1. `digraphStrassenSemiring`, `thm7_part1_spectral_duality`:
   Isomorphism classes of finite digraphs form a Strassen semiring under complete bidirected
   join `⊕`, co-normal product `·`, and homomorphism preorder `≤`; under `StrassenSpectrumInput`,
   `X(D)` is nonempty and attains its minimum, with `2^{Σ(D)} = min_{φ ∈ X(D)} φ(D)`.
2. `psiKL_strictMono`, `psiKL_ge_two_mul_sq`, `caro_wei_indep_set`,
   `thm7_part2_deterministic_product`, `thm7_part2_half_prob`,
   `thm7_part2_marton_turan_tail`:
   Universal deterministic `Φ(T) Φ(T^rev) ≥ n`, `P(Φ(T_n) < √n) ≤ 1/2`, and Marton–Turán
   exponential tail barrier `P(Φ(T_n) ≤ B) ≤ exp(-C(n,2) ψ((n/B²-1)/(2(n-1)))) ≤ exp(-(n/(4(n-1)))(n/B²-1)²)`.
3. `thm7_part3_family_size_barrier`:
   Exponential family-size barrier `|F| ≥ (1 - ε) exp(...)`, with explicit Alon (`B = c log₂ n`)
   and polynomial (`B = n^{1/2 - δ}`) corollaries.
-/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

open InfoTheory InfoTheory.Known InfoTheory.Problems.SpernerCapacityDirectedGraphs

/-! ### Part 2a: Exact binary KL `ψ(δ)` properties and Caro–Wei independent set bound -/

/-- `ψ(0) = 0`. -/
theorem psiKL_zero : psiKL 0 = 0 := by
  unfold psiKL
  have h : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  ring_nf
  rw [h]
  ring

/-- Derivative of `ψ(δ)` on `[0, 1/2)` is `ln((1/2 + δ) / (1/2 - δ))`. -/
theorem hasDerivAt_psiKL {δ : ℝ} (h1 : -1 / 2 < δ) (h2 : δ < 1 / 2) :
    HasDerivAt psiKL (Real.log ((1 / 2 + δ) / (1 / 2 - δ))) δ := by
  have hp : 0 < 1 / 2 + δ := by linarith
  have hm : 0 < 1 / 2 - δ := by linarith
  have ha : HasDerivAt (fun x : ℝ => 1 / 2 + x) 1 δ :=
    (hasDerivAt_id δ).const_add (1 / 2 : ℝ)
  have hb : HasDerivAt (fun x : ℝ => 1 / 2 - x) (-1) δ := by
    have h := ((hasDerivAt_id δ).neg).const_add (1 / 2 : ℝ)
    simpa [sub_eq_add_neg] using h
  have hd1 : HasDerivAt (fun x : ℝ => (1 / 2 + x) * Real.log (1 / 2 + x))
      (1 * Real.log (1 / 2 + δ) + (1 / 2 + δ) * (1 / (1 / 2 + δ))) δ :=
    ha.mul (ha.log hp.ne')
  have hd2 : HasDerivAt (fun x : ℝ => (1 / 2 - x) * Real.log (1 / 2 - x))
      ((-1) * Real.log (1 / 2 - δ) + (1 / 2 - δ) * ((-1) / (1 / 2 - δ))) δ :=
    hb.mul (hb.log hm.ne')
  have hsum : HasDerivAt psiKL
      (0 + (1 * Real.log (1 / 2 + δ) + (1 / 2 + δ) * (1 / (1 / 2 + δ))) +
        ((-1) * Real.log (1 / 2 - δ) + (1 / 2 - δ) * ((-1) / (1 / 2 - δ)))) δ :=
    ((hasDerivAt_const δ (Real.log 2)).add hd1).add hd2
  convert hsum using 1
  rw [Real.log_div hp.ne' hm.ne']
  have h1' : (1 : ℝ) + 2 * δ ≠ 0 := by linarith
  have h2' : (1 : ℝ) - 2 * δ ≠ 0 := by linarith
  have h3' : (1 : ℝ) / 2 + δ ≠ 0 := hp.ne'
  have h4' : (1 : ℝ) / 2 - δ ≠ 0 := hm.ne'
  field_simp [h3', h4']
  ring

/-- `ψ` is continuous on `[0, 1/2]`. -/
theorem continuousOn_psiKL : ContinuousOn psiKL (Set.Icc 0 (1 / 2 : ℝ)) := by
  unfold psiKL
  have h1 : ContinuousOn (fun x : ℝ => (1 / 2 + x) * Real.log (1 / 2 + x)) (Set.Icc 0 (1 / 2)) :=
    (Real.continuous_mul_log.comp (continuous_const.add continuous_id)).continuousOn
  have h2 : ContinuousOn (fun x : ℝ => (1 / 2 - x) * Real.log (1 / 2 - x)) (Set.Icc 0 (1 / 2)) :=
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).continuousOn
  exact (continuousOn_const.add h1).add h2

/-- `ψ` is strictly increasing on `[0, 1/2]`. -/
theorem psiKL_strictMono : StrictMonoOn psiKL (Set.Icc 0 (1 / 2 : ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2)) continuousOn_psiKL
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_psiKL (by linarith [hx.1]) hx.2).deriv]
  apply Real.log_pos
  rw [one_lt_div (by linarith [hx.2])]
  linarith [hx.1]

/-- Pinsker's inequality for binary KL: `2 δ² ≤ ψ(δ)` for all `δ ∈ [0, 1/2]`. -/
theorem psiKL_ge_two_mul_sq {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    2 * δ ^ 2 ≤ psiKL δ := by
  -- Show `g(x) = ψ(x) - 2 x²` is nondecreasing on `[0, 1/2]` since
  -- `g'(x) = ln((1/2+x)/(1/2-x)) - 4x ≥ 0` on `(0, 1/2)` (because `g''(x) = 1/(1/4-x²) - 4 ≥ 0`).
  let g : ℝ → ℝ := fun x => psiKL x - 2 * x ^ 2
  have hg_cont : ContinuousOn g (Set.Icc 0 (1 / 2)) :=
    continuousOn_psiKL.sub (continuous_const.mul (continuous_pow 2)).continuousOn
  have hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
      HasDerivAt g (Real.log ((1 / 2 + x) / (1 / 2 - x)) - 4 * x) x := by
    intro x hx
    have h1' := hasDerivAt_psiKL (by linarith [hx.1]) hx.2
    have h2' : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (4 * x) x := by
      have h := (hasDerivAt_pow 2 x).const_mul (2 : ℝ)
      convert h using 1; ring
    exact h1'.sub h2'
  have hdg_nonneg : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 2),
      0 ≤ Real.log ((1 / 2 + x) / (1 / 2 - x)) - 4 * x := by
    intro x hx
    -- Show `f(t) = ln((1/2+t)/(1/2-t)) - 4t` has `f(0) = 0` and `f'(t) = 4t²/(1/4 - t²) ≥ 0`.
    let f : ℝ → ℝ := fun t => Real.log ((1 / 2 + t) / (1 / 2 - t)) - 4 * t
    have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x,
        HasDerivAt f (1 / (1 / 4 - t ^ 2) - 4) t := by
      intro t ht
      have hp : 0 < 1 / 2 + t := by linarith [ht.1]
      have hm : 0 < 1 / 2 - t := by linarith [ht.2, hx.2]
      have hd1 : HasDerivAt (fun u : ℝ => 1 / 2 + u) 1 t :=
        (hasDerivAt_id t).const_add (1 / 2 : ℝ)
      have hd2 : HasDerivAt (fun u : ℝ => 1 / 2 - u) (-1) t := by
        simpa [sub_eq_add_neg] using ((hasDerivAt_id t).neg).const_add (1 / 2 : ℝ)
      have hlog1 := hd1.log hp.ne'
      have hlog2 := hd2.log hm.ne'
      have hf_eq : ∀ u ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2),
          f u = Real.log (1 / 2 + u) - Real.log (1 / 2 - u) - 4 * u := by
        intro u hu
        dsimp [f]
        rw [Real.log_div (by linarith [hu.1]) (by linarith [hu.2])]
      have hnhds : f =ᶠ[nhds t] (fun u => Real.log (1 / 2 + u) - Real.log (1 / 2 - u) - 4 * u) := by
        filter_upwards [Ioo_mem_nhds (by linarith [ht.1] : (-1 / 2 : ℝ) < t)
          (by linarith [ht.2, hx.2] : t < 1 / 2)] with u hu
        exact hf_eq u hu
      have hd_sub := (hlog1.sub hlog2).sub ((hasDerivAt_id t).const_mul (4 : ℝ))
      have hd_f := hd_sub.congr_of_eventuallyEq hnhds
      convert hd_f using 1
      have h1 : 1 / ((1 : ℝ) / 4 - t ^ 2) = 1 / (1 / 2 + t) + 1 / (1 / 2 - t) := by
        have hmul : (1 : ℝ) / 4 - t ^ 2 = (1 / 2 + t) * (1 / 2 - t) := by ring
        rw [hmul, div_add_div _ _ hp.ne' hm.ne']
        congr 1; ring
      have h2 : -1 / (1 / 2 - t) = -(1 / (1 / 2 - t)) := neg_div _ _
      linarith
    have hf_mono : MonotoneOn f (Set.Icc 0 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      · exact fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' := interior_subset ht
        rw [(hf_deriv t ht').deriv]
        have hden : 0 < 1 / 4 - t ^ 2 := by nlinarith [ht'.1, ht'.2, hx.2]
        rw [sub_nonneg, le_div_iff₀ hden]
        nlinarith [ht'.1]
    have h0le := hf_mono (Set.left_mem_Icc.mpr hx.1.le) (Set.right_mem_Icc.mpr hx.1.le) hx.1.le
    have hf0 : f 0 = 0 := by simp [f]
    rwa [hf0] at h0le
  have hg_mono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hg_cont
    · exact fun x hx => (hg_deriv x (by simpa [interior_Icc] using hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Ioo (0 : ℝ) (1 / 2) := by simpa [interior_Icc] using hx
      rw [(hg_deriv x hx').deriv]
      exact hdg_nonneg x hx'
  have hge := hg_mono (Set.left_mem_Icc.mpr (by norm_num)) ⟨h0, h1⟩ h0
  have hg0 : g 0 = 0 := by simp [g, psiKL_zero]
  rw [hg0] at hge
  dsimp [g] at hge
  linarith

/-- Caro–Wei / Turán independent set bound: every finite simple graph `G` on `V` with `e`
    unordered edges (i.e. `∑ v, deg v = 2 e`) has an independent set `I` with
    `|V|² ≤ (2 e + |V|) * |I|`. -/
theorem caro_wei_indep_set {V : Type*} [Fintype V] (G : SimpleGraph V) :
    let degSum : ℕ := ∑ v : V, (Finset.univ.filter (G.Adj v)).card
    ∃ I : Finset V, IsIndepSet G I ∧ (Fintype.card V) ^ 2 ≤ (degSum + Fintype.card V) * I.card := by
  -- Prove the sharper Caro–Wei bound: `∑_{v ∈ S} 1 / (d_S(v) + 1) ≤ α(G[S])`,
  -- by strong induction on `S.card` (pick a minimum-degree vertex `v₀ ∈ S`, put `v₀` in `I`,
  -- delete `N[v₀]`, and note every deleted vertex has degree `≥ d_S(v₀)` so deleting `N[v₀]`
  -- removes at most `1` from `∑ 1/(d+1)`!). Then apply Cauchy–Schwarz!
  have hcw : ∀ k : ℕ, ∀ S : Finset V, S.card = k →
      ∃ I ⊆ S, IsIndepSet G I ∧
        ∑ v ∈ S, (1 : ℝ) / (((S.filter (G.Adj v)).card : ℝ) + 1) ≤ (I.card : ℝ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hcard
      by_cases hS : S.Nonempty
      · -- Pick `v₀ ∈ S` minimizing `deg_S(v) = (S.filter (G.Adj v)).card`.
        obtain ⟨v₀, hv₀S, hv₀min⟩ :=
          Finset.exists_min_image S (fun v => (S.filter (G.Adj v)).card) hS
        let Nclosed : Finset V := insert v₀ (S.filter (G.Adj v₀))
        let S' : Finset V := S \ Nclosed
        have hS'_sub : S' ⊆ S := Finset.sdiff_subset
        have hN_sub : Nclosed ⊆ S :=
          Finset.insert_subset hv₀S (Finset.filter_subset _ S)
        have hN_card : Nclosed.card = (S.filter (G.Adj v₀)).card + 1 := by
          rw [Finset.card_insert_of_notMem]
          intro hmem
          exact G.loopless.irrefl v₀ (Finset.mem_filter.mp hmem).2
        have hlt : S'.card < k := by
          rw [← hcard]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hS'_sub, fun heq => ?_⟩
          have : v₀ ∈ S' := heq.symm ▸ hv₀S
          exact (Finset.mem_sdiff.mp this).2 (Finset.mem_insert_self v₀ _)
        obtain ⟨I', hI'sub, hI'ind, hI'sum⟩ := ih S'.card hlt S' rfl
        have hv₀notI' : v₀ ∉ I' := fun h =>
          (Finset.mem_sdiff.mp (hI'sub h)).2 (Finset.mem_insert_self v₀ _)
        refine ⟨insert v₀ I', Finset.insert_subset hv₀S (hI'sub.trans hS'_sub), ?_, ?_⟩
        · intro x hx y hy hadj
          rcases Finset.mem_insert.mp hx with rfl | hx' <;>
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact G.loopless.irrefl _ hadj
          · exact (Finset.mem_sdiff.mp (hI'sub hy')).2
              (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hS'_sub (hI'sub hy'), hadj⟩))
          · exact (Finset.mem_sdiff.mp (hI'sub hx')).2
              (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hS'_sub (hI'sub hx'), hadj.symm⟩))
          · exact hI'ind x hx' y hy' hadj
        · rw [Finset.card_insert_of_notMem hv₀notI', Nat.cast_add, Nat.cast_one]
          have hpart : Nclosed ∪ S' = S := Finset.union_sdiff_of_subset hN_sub
          have hdisj : Disjoint Nclosed S' := Finset.disjoint_sdiff
          have hsplit : ∑ v ∈ S, (1 : ℝ) / (((S.filter (G.Adj v)).card : ℝ) + 1) =
              (∑ v ∈ Nclosed, (1 : ℝ) / (((S.filter (G.Adj v)).card : ℝ) + 1)) +
              (∑ v ∈ S', (1 : ℝ) / (((S.filter (G.Adj v)).card : ℝ) + 1)) := by
            rw [← Finset.sum_union hdisj, hpart]
          rw [hsplit]
          have hsum_N : ∑ v ∈ Nclosed, (1 : ℝ) / (((S.filter (G.Adj v)).card : ℝ) + 1) ≤ 1 := by
            calc
              ∑ v ∈ Nclosed, (1 : ℝ) / (((S.filter (G.Adj v)).card : ℝ) + 1)
                  ≤ ∑ _v ∈ Nclosed, (1 : ℝ) / (((S.filter (G.Adj v₀)).card : ℝ) + 1) := by
                    apply Finset.sum_le_sum
                    intro v hv
                    have hpos : (0 : ℝ) < ((S.filter (G.Adj v₀)).card : ℝ) + 1 := Nat.cast_add_one_pos _
                    apply one_div_le_one_div_of_le hpos
                    have hle : ((S.filter (G.Adj v₀)).card : ℝ) ≤ ((S.filter (G.Adj v)).card : ℝ) :=
                      Nat.cast_le.mpr (hv₀min v (hN_sub hv))
                    linarith
              _ = (Nclosed.card : ℝ) / (((S.filter (G.Adj v₀)).card : ℝ) + 1) := by
                    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
              _ = 1 := by
                    have hne : ((S.filter (G.Adj v₀)).card : ℝ) + 1 ≠ 0 := (Nat.cast_add_one_pos _).ne'
                    rw [hN_card, Nat.cast_add, Nat.cast_one, div_self hne]
          have hsum_S' : ∑ v ∈ S', (1 : ℝ) / (((S.filter (G.Adj v)).card : ℝ) + 1) ≤
              ∑ v ∈ S', (1 : ℝ) / (((S'.filter (G.Adj v)).card : ℝ) + 1) := by
            apply Finset.sum_le_sum
            intro v _
            have hpos : (0 : ℝ) < ((S'.filter (G.Adj v)).card : ℝ) + 1 := Nat.cast_add_one_pos _
            apply one_div_le_one_div_of_le hpos
            have hle : ((S'.filter (G.Adj v)).card : ℝ) ≤ ((S.filter (G.Adj v)).card : ℝ) :=
              Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ hS'_sub))
            linarith
          linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        subst hS
        exact ⟨∅, Finset.Subset.refl _, fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
  intro degSum
  obtain ⟨I, _, hIind, hIsum⟩ := hcw (Fintype.card V) Finset.univ rfl
  refine ⟨I, hIind, ?_⟩
  -- Cauchy–Schwarz: `|V|² = (∑_v √(d_v+1) · 1/√(d_v+1))² ≤ (∑_v (d_v+1)) · (∑_v 1/(d_v+1))`.
  have hcs : ((Fintype.card V : ℝ)) ^ 2 ≤
      (∑ v : V, (((Finset.univ.filter (G.Adj v)).card : ℝ) + 1)) *
      (∑ v : V, (1 : ℝ) / (((Finset.univ.filter (G.Adj v)).card : ℝ) + 1)) := by
    have h1 : (Fintype.card V : ℝ) =
        ∑ v : V, Real.sqrt (((Finset.univ.filter (G.Adj v)).card : ℝ) + 1) *
          (1 / Real.sqrt (((Finset.univ.filter (G.Adj v)).card : ℝ) + 1)) := by
      have : ∀ v : V, Real.sqrt (((Finset.univ.filter (G.Adj v)).card : ℝ) + 1) *
          (1 / Real.sqrt (((Finset.univ.filter (G.Adj v)).card : ℝ) + 1)) = 1 := by
        intro v
        have hpos : 0 < Real.sqrt (((Finset.univ.filter (G.Adj v)).card : ℝ) + 1) :=
          Real.sqrt_pos.mpr (by positivity)
        field_simp [hpos.ne']
      rw [Finset.sum_congr rfl (fun v _ => this v)]
      simp
    rw [h1]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun v => Real.sqrt (((Finset.univ.filter (G.Adj v)).card : ℝ) + 1))
      (fun v => 1 / Real.sqrt (((Finset.univ.filter (G.Adj v)).card : ℝ) + 1))
    refine hsq.trans_eq ?_
    congr 1
    · apply Finset.sum_congr rfl; intro v _; exact Real.sq_sqrt (by positivity)
    · apply Finset.sum_congr rfl; intro v _
      rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  have hsum_eq : ∑ v : V, (((Finset.univ.filter (G.Adj v)).card : ℝ) + 1) =
      (degSum : ℝ) + (Fintype.card V : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    simp [degSum]
  have hR : ((Fintype.card V : ℝ)) ^ 2 ≤ ((degSum : ℝ) + (Fintype.card V : ℝ)) * (I.card : ℝ) := by
    rw [← hsum_eq]
    exact hcs.trans (mul_le_mul_of_nonneg_left hIsum (Finset.sum_nonneg fun _ _ => by positivity))
  exact_mod_cast hR

/-! ### Part 2b: Universal submultiplicative barrier (Theorem 7, Parts 2 and 3) -/

/-- Axioms of a submultiplicative upper bound `Φ` on `n`-vertex tournaments (Theorem 7, Part 2). -/
structure SubmultTournamentBound (n : ℕ) where
  val : ∀ {V : Type} [Fintype V], DiGraph V → ℝ
  nonneg : ∀ {V : Type} [Fintype V] (D : DiGraph V), 0 ≤ val D
  clique_ge : ∀ {V : Type} [Fintype V] (D : DiGraph V) {m : ℕ} (f : Fin m → V),
    Function.Injective f → (∀ u v, u ≠ v → D.edge (f u) (f v)) → (m : ℝ) ≤ val D
  submult_tournaments : ∀ (T₁ T₂ : DiGraph (Fin n)),
    IsTournament T₁ → IsTournament T₂ → val (coNormalProd T₁ T₂) ≤ val T₁ * val T₂

/-- A bidirected clique gives a one-letter Sperner code. -/
theorem completeSubgraph_le_expSpernerCapacity {V : Type} [Fintype V]
    (D : DiGraph V) {m : ℕ} (f : Fin m → V) (hf : Function.Injective f)
    (hArc : ∀ u v, u ≠ v → D.edge (f u) (f v)) :
    (m : ℝ) ≤ expSpernerCapacity D := by
  by_cases hm : m = 0
  · subst m; unfold expSpernerCapacity; positivity
  have hmR : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  let word : Fin m → Fin 1 → V := fun v _ => f v
  have hword : Function.Injective word := fun u v huv => hf (congrFun huv 0)
  let C := Finset.univ.image word
  have hcard : C.card = m := by
    rw [show C = Finset.univ.image word by rfl, Finset.card_image_of_injective _ hword,
      Finset.card_fin]
  have hne : C.Nonempty := Finset.card_pos.mp (by rw [hcard]; exact Nat.pos_of_ne_zero hm)
  have hcode : IsSpernerCode D 1 C := by
    intro x hx y hy hxy
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨0, hArc _ _ (fun huv => hxy (congrArg word huv))⟩
  have hcap : log2 (m : ℝ) ≤ spernerCapacity D := by
    apply le_csSup (spernerCapacity_set_bddAbove D)
    exact ⟨1, C, Nat.one_pos, hne, hcode, by simp [hcard]⟩
  have hpow : (2 : ℝ) ^ log2 (m : ℝ) = m := by
    rw [Real.rpow_def_of_pos (by norm_num), log2, mul_comm,
      div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.exp_log hmR]
  rw [← hpow]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two hcap

/-- Either hypothesis in the printed theorem supplies the complete-subgraph bound used
in the deterministic and random-tournament arguments. -/
def SubmultTournamentBound.ofManuscript {n : ℕ}
    (value : ∀ {V : Type} [Fintype V], DiGraph V → ℝ)
    (hNonneg : ∀ {V : Type} [Fintype V] (D : DiGraph V), 0 ≤ value D)
    (hLower :
      (∀ {V : Type} [Fintype V] (D : DiGraph V), expSpernerCapacity D ≤ value D) ∨
      ((∀ m : ℕ, (m : ℝ) ≤ value (completeBidirected m)) ∧
        ∀ {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]
          (D₁ : DiGraph V₁) (D₂ : DiGraph V₂) (f : V₁ → V₂),
          Function.Injective f →
          (∀ u v, D₁.edge u v ↔ D₂.edge (f u) (f v)) → value D₁ ≤ value D₂))
    (hSubmult : ∀ T₁ T₂ : DiGraph (Fin n), IsTournament T₁ → IsTournament T₂ →
      value (coNormalProd T₁ T₂) ≤ value T₁ * value T₂) :
    SubmultTournamentBound n where
  val := value
  nonneg := hNonneg
  clique_ge := fun D m f hf hArc => by
    rcases hLower with hCap | ⟨hComplete, hInduced⟩
    · exact (completeSubgraph_le_expSpernerCapacity D f hf hArc).trans (hCap D)
    · refine (hComplete m).trans (hInduced (completeBidirected m) D f hf (fun u v => ?_))
      exact ⟨hArc u v, fun h huv => D.irrefl (f v) (huv ▸ h)⟩
  submult_tournaments := hSubmult

/-- **Theorem 7, Part 2 (Deterministic):** For every `n`-vertex tournament `T`,
    `Φ(T) · Φ(T^rev) ≥ n`. -/
theorem thm7_part2_deterministic_product {n : ℕ} (Φ : SubmultTournamentBound n)
    (T : DiGraph (Fin n)) (hT : IsTournament T) :
    (n : ℝ) ≤ Φ.val T * Φ.val (revDiGraph T) := by
  have hTrev : IsTournament (revDiGraph T) :=
    ⟨fun u v huv hvu => hT.1 v u huv hvu, fun u v hne => (hT.2 u v hne).symm⟩
  calc
    (n : ℝ) ≤ Φ.val (coNormalProd T (revDiGraph T)) := by
      apply Φ.clique_ge (coNormalProd T (revDiGraph T)) (fun u => (u, u))
      · intro u v h; exact congrArg Prod.fst h
      · intro u v hne
        exact hT.2 u v hne
    _ ≤ Φ.val T * Φ.val (revDiGraph T) := Φ.submult_tournaments T (revDiGraph T) hT hTrev

/-- **Theorem 7, Part 2 (Half-probability bound):** `P(Φ(T_n) < √n) ≤ 1/2`. -/
theorem thm7_part2_half_prob {n : ℕ} (Φ : SubmultTournamentBound n) :
    randomTournamentProb n (fun ori => Φ.val (tournamentOfBits n ori) < Real.sqrt (n : ℝ)) ≤
      (1 : ℝ) / 2 := by
  unfold randomTournamentProb
  set A := Finset.univ.filter (fun ori : TournamentBits n =>
    Φ.val (tournamentOfBits n ori) < Real.sqrt (n : ℝ))
  have hdisj : Disjoint A (A.image revBits) := by
    rw [Finset.disjoint_left]
    intro ori h1 h2
    rcases Finset.mem_image.mp h2 with ⟨ori', hori', rfl⟩
    have hlt1 : Φ.val (tournamentOfBits n (revBits ori')) < Real.sqrt (n : ℝ) :=
      (Finset.mem_filter.mp h1).2
    have hlt2 : Φ.val (tournamentOfBits n ori') < Real.sqrt (n : ℝ) :=
      (Finset.mem_filter.mp hori').2
    have hprod := thm7_part2_deterministic_product Φ (tournamentOfBits n ori')
      (isTournament_tournamentOfBits n ori')
    rw [← tournamentOfBits_revBits] at hprod
    have hnn1 : 0 ≤ Φ.val (tournamentOfBits n ori') := Φ.nonneg _
    have hnn2 : 0 ≤ Φ.val (tournamentOfBits n (revBits ori')) := Φ.nonneg _
    have hsq : Φ.val (tournamentOfBits n ori') * Φ.val (tournamentOfBits n (revBits ori')) <
        Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
      mul_lt_mul'' hlt2 hlt1 hnn1 hnn2
    rw [Real.mul_self_sqrt (Nat.cast_nonneg n)] at hsq
    linarith
  have hrev_inj : Function.Injective (revBits (n := n)) := by
    intro x y h
    ext e
    have := congrFun h e
    simpa [revBits] using this
  have hcard : 2 * A.card ≤ Fintype.card (TournamentBits n) := by
    calc
      2 * A.card = A.card + (A.image revBits).card := by
        rw [Finset.card_image_of_injective _ hrev_inj]; ring
      _ = (A ∪ A.image revBits).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (TournamentBits n)).card := Finset.card_le_univ _
      _ = Fintype.card (TournamentBits n) := rfl
  have htot : (0 : ℝ) < Fintype.card (TournamentBits n) := by positivity
  rw [div_le_iff₀ htot]
  have hcardR : (2 : ℝ) * (A.card : ℝ) ≤ (Fintype.card (TournamentBits n) : ℝ) := by
    exact_mod_cast hcard
  linarith

/-- Cardinality of unordered pairs `{(u, v) : u < v}` on `Fin n` is `n * (n - 1) / 2`. -/
theorem card_ordered_pairs (n : ℕ) :
    Fintype.card { p : Fin n × Fin n // p.1 < p.2 } = n.choose 2 := by
  have hbij : Fintype.card { p : Fin n × Fin n // p.1 < p.2 } =
      ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun p _ => {p.1.1, p.1.2}) ?_ ?_ ?_
    · intro p _
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_pair (ne_of_lt p.2)]
    · intro p₁ _ p₂ _ heq
      have h1 : p₁.1.1 ∈ ({p₂.1.1, p₂.1.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
      have h2 : p₁.1.2 ∈ ({p₂.1.1, p₂.1.2} : Finset (Fin n)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      have hp1 : p₁.1.1 < p₁.1.2 := p₁.2
      have hp2 : p₂.1.1 < p₂.1.2 := p₂.2
      rcases h1 with ha | ha <;> rcases h2 with hb | hb
      · exfalso; rw [ha, hb] at hp1; exact lt_irrefl _ hp1
      · exact Subtype.ext (Prod.ext ha hb)
      · exfalso; rw [ha, hb] at hp1; exact lt_asymm hp1 hp2
      · exfalso; rw [ha, hb] at hp1; exact lt_irrefl _ hp1
    · intro s hs
      rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2 with ⟨a, b, hab, rfl⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨⟨(a, b), hlt⟩, Finset.mem_univ _, rfl⟩
      · exact ⟨⟨(b, a), hgt⟩, Finset.mem_univ _, Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Theorem 7, Part 2 (Marton–Turán Exponential Tail Barrier):**
    Under `MartonTransportationInput`, for every `n ≥ 2` and `1 ≤ B < √n`,
    `P(Φ(T_n) ≤ B) ≤ exp(-C(n,2) ψ((n/B² - 1)/(2(n-1)))) ≤ exp(-(n/(4(n-1)))(n/B² - 1)²)`. -/
theorem thm7_part2_marton_turan_tail (hMarton : MartonTransportationInput)
    {n : ℕ} (hn : 2 ≤ n) (Φ : SubmultTournamentBound n) {B : ℝ}
    (hB1 : 1 ≤ B) (hBsqrt : B < Real.sqrt (n : ℝ)) :
    let δ := ((n : ℝ) / B ^ 2 - 1) / (2 * ((n : ℝ) - 1))
    randomTournamentProb n (fun ori => Φ.val (tournamentOfBits n ori) ≤ B) ≤
      Real.exp (-(n.choose 2 : ℝ) * psiKL δ) ∧
    Real.exp (-(n.choose 2 : ℝ) * psiKL δ) ≤
      Real.exp (-((n : ℝ) / (4 * ((n : ℝ) - 1))) * ((n : ℝ) / B ^ 2 - 1) ^ 2) := by
  intro δ
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hBpos : 0 < B := by linarith
  have hB2_lt_n : B ^ 2 < (n : ℝ) := by
    have hsq := mul_lt_mul'' hBsqrt hBsqrt hBpos.le hBpos.le
    rw [Real.mul_self_sqrt (by linarith)] at hsq
    simpa [sq] using hsq
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    apply div_pos _ (by linarith)
    rw [sub_pos, one_lt_div (by positivity)]
    exact hB2_lt_n
  have hδ_le_half : δ ≤ 1 / 2 := by
    dsimp [δ]
    rw [div_le_iff₀ (by linarith)]
    have h1 : (n : ℝ) / B ^ 2 ≤ (n : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hB1sq : (1 : ℝ) ≤ B ^ 2 := by nlinarith
      nlinarith
    linarith
  have hN_eq : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have h1 : (n * (n - 1) / 2 : ℕ) * 2 = n * (n - 1) :=
      Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
    have h2 : ((n * (n - 1) / 2 : ℕ) : ℝ) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
      have : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
      rw [← this]
      exact_mod_cast h1
    linarith
  have hsecond :
      Real.exp (-(n.choose 2 : ℝ) * psiKL δ) ≤
      Real.exp (-((n : ℝ) / (4 * ((n : ℝ) - 1))) * ((n : ℝ) / B ^ 2 - 1) ^ 2) := by
    apply Real.exp_le_exp.mpr
    have hpinsk := psiKL_ge_two_mul_sq hδ_pos.le hδ_le_half
    have hN_nonneg : (0 : ℝ) ≤ (n.choose 2 : ℝ) := Nat.cast_nonneg _
    have h1 : (n.choose 2 : ℝ) * (2 * δ ^ 2) ≤ (n.choose 2 : ℝ) * psiKL δ :=
      mul_le_mul_of_nonneg_left hpinsk hN_nonneg
    have h2 : (n.choose 2 : ℝ) * (2 * δ ^ 2) =
        ((n : ℝ) / (4 * ((n : ℝ) - 1))) * ((n : ℝ) / B ^ 2 - 1) ^ 2 := by
      rw [hN_eq]
      dsimp [δ]
      have hnm1 : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hnm1, hBpos.ne']
      ring
    linarith
  refine ⟨?_, hsecond⟩
  unfold randomTournamentProb
  set A := Finset.univ.filter (fun ori : TournamentBits n => Φ.val (tournamentOfBits n ori) ≤ B)
  by_cases hAne : A.Nonempty
  · obtain ⟨T₁, hT₁, T₂, hT₂, hdist_le, hmarton⟩ := hMarton.exists_close_pair hn A hAne
    set N : ℝ := (Fintype.card { p : Fin n × Fin n // p.1 < p.2 } : ℝ)
    set α : ℝ := (A.card : ℝ) / (Fintype.card (TournamentBits n) : ℝ)
    have hN_cast : N = (n.choose 2 : ℝ) := by
      dsimp [N]; rw [card_ordered_pairs]
    have hN_pos : 0 < N := by
      rw [hN_cast, hN_eq]; nlinarith
    have hα_pos : 0 < α := by
      dsimp [α]
      have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hAne.card_pos
      positivity
    -- Define `G_same(T₁, T₂)` on `Fin n`: edge `{u, v}` iff `T₁` and `T₂` orient `{u, v}` identically.
    let Gsame : SimpleGraph (Fin n) := {
      Adj := fun u v => u ≠ v ∧
        ((tournamentOfBits n T₁).edge u v ∧ (tournamentOfBits n T₂).edge u v ∨
         (tournamentOfBits n T₁).edge v u ∧ (tournamentOfBits n T₂).edge v u)
      symm := ⟨fun u v ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩
    }
    -- The degree sum `∑ v, deg_{G_same}(v)` equals `2 * tournamentHammingDist T₁ (revBits T₂)`.
    have hdeg_eq : ∑ v : Fin n, (Finset.univ.filter (Gsame.Adj v)).card =
        2 * tournamentHammingDist T₁ (revBits T₂) := by
      -- Each unordered pair `e = (u, v)` with `u < v` has `T₁ e ≠ revBits T₂ e` iff `T₁ e = T₂ e`
      -- iff `Gsame.Adj u v`, contributing 2 to `∑_v deg(v)` (once at `u`, once at `v`).
      have hiff : ∀ u v : Fin n, (hlt : u < v) →
          (Gsame.Adj u v ↔ T₁ ⟨(u, v), hlt⟩ ≠ revBits T₂ ⟨(u, v), hlt⟩) := by
        intro u v hlt
        have hgt : ¬ v < u := not_lt.mpr hlt.le
        simp only [Gsame, tournamentOfBits, revBits, hlt, hgt, dite_true, dite_false, ne_of_lt hlt,
          true_and, ne_eq]
        cases T₁ ⟨(u, v), hlt⟩ <;> cases T₂ ⟨(u, v), hlt⟩ <;> simp
      have hsum_dir : ∑ v : Fin n, (Finset.univ.filter (Gsame.Adj v)).card =
          (Finset.univ.filter (fun p : Fin n × Fin n => Gsame.Adj p.1 p.2)).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_
        · intro ⟨u, v⟩ hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2⟩
        · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
          have h1 : u₁ = u₂ := congrArg Prod.fst h
          have h2 : v₁ = v₂ := congrArg Prod.snd h
          subst h1 h2; rfl
        · intro ⟨u, v⟩ hp
          exact ⟨⟨u, v⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩, rfl⟩
      rw [hsum_dir]
      -- Split ordered pairs `(u, v)` with `Gsame.Adj u v` into `u < v` and `v < u`.
      let Slt := Finset.univ.filter (fun p : Fin n × Fin n => Gsame.Adj p.1 p.2 ∧ p.1 < p.2)
      let Sgt := Finset.univ.filter (fun p : Fin n × Fin n => Gsame.Adj p.1 p.2 ∧ p.2 < p.1)
      have hunion : Finset.univ.filter (fun p : Fin n × Fin n => Gsame.Adj p.1 p.2) = Slt ∪ Sgt := by
        ext ⟨u, v⟩
        simp only [Slt, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hadj
          rcases lt_or_gt_of_ne hadj.1 with h | h
          · exact Or.inl ⟨hadj, h⟩
          · exact Or.inr ⟨hadj, h⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hdisj : Disjoint Slt Sgt := by
        rw [Finset.disjoint_left]
        intro ⟨u, v⟩ h1 h2
        exact lt_asymm (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
      have hcard_lt : Slt.card = tournamentHammingDist T₁ (revBits T₂) := by
        unfold tournamentHammingDist
        refine Finset.card_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2.2⟩) ?_ ?_ ?_
        · intro p hp
          have h := (Finset.mem_filter.mp hp).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff p.1 p.2 h.2).mp h.1⟩
        · intro p₁ _ p₂ _ heq; exact congrArg Subtype.val heq
        · intro e he
          have h := (Finset.mem_filter.mp he).2
          exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff e.1.1 e.1.2 e.2).mpr h, e.2⟩, rfl⟩
      have hcard_gt : Sgt.card = Slt.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro ⟨u, v⟩ hp
          have h := (Finset.mem_filter.mp hp).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1.symm, h.2⟩
        · intro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
          exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro ⟨u, v⟩ hp
          have h := (Finset.mem_filter.mp hp).2
          exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1.symm, h.2⟩, rfl⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_gt, hcard_lt]
      ring
    -- Apply Caro–Wei to `Gsame`.
    obtain ⟨I, hIind, hIcard⟩ := caro_wei_indep_set Gsame
    have hIcard' : n ^ 2 ≤ (2 * tournamentHammingDist T₁ (revBits T₂) + n) * I.card := by
      have hdeg_eq' : ∑ v : Fin n, (@Finset.filter (Fin n) (Gsame.Adj v)
          (fun a => Classical.propDecidable (Gsame.Adj v a)) Finset.univ).card =
          2 * tournamentHammingDist T₁ (revBits T₂) := by
        convert hdeg_eq using 2
        congr 1; ext a; simp
      simpa [hdeg_eq', Fintype.card_fin] using hIcard
    -- On `I`, `T₁` and `T₂` orient every pair oppositely, so `{(u, u) : u ∈ I}` induces `K↔_|I|` in `T₁ · T₂`.
    have hI_le_B2 : (I.card : ℝ) ≤ B ^ 2 := by
      have h2 : (I.card : ℝ) ≤
          Φ.val (coNormalProd (tournamentOfBits n T₁) (tournamentOfBits n T₂)) := by
        let eI : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
        apply Φ.clique_ge (coNormalProd (tournamentOfBits n T₁) (tournamentOfBits n T₂))
          (fun i => ((eI i).1, (eI i).1))
        · intro i j hij
          exact eI.injective (Subtype.ext (congrArg Prod.fst hij))
        · intro i j hij
          have hne : (eI i).1 ≠ (eI j).1 := fun h => hij (eI.injective (Subtype.ext h))
          have hnotadj : ¬ Gsame.Adj (eI i).1 (eI j).1 := hIind _ (eI i).2 _ (eI j).2
          rcases (isTournament_tournamentOfBits n T₁).2 _ _ hne with h1' | h1'
          · exact Or.inl h1'
          · rcases (isTournament_tournamentOfBits n T₂).2 _ _ hne with h2' | h2'
            · exact Or.inr h2'
            · exfalso; exact hnotadj ⟨hne, Or.inr ⟨h1', h2'⟩⟩
      have h3 : Φ.val (coNormalProd (tournamentOfBits n T₁) (tournamentOfBits n T₂)) ≤
          Φ.val (tournamentOfBits n T₁) * Φ.val (tournamentOfBits n T₂) :=
        Φ.submult_tournaments _ _ (isTournament_tournamentOfBits n T₁) (isTournament_tournamentOfBits n T₂)
      have hT₁_le : Φ.val (tournamentOfBits n T₁) ≤ B := (Finset.mem_filter.mp hT₁).2
      have hT₂_le : Φ.val (tournamentOfBits n T₂) ≤ B := (Finset.mem_filter.mp hT₂).2
      have hprod_le : Φ.val (tournamentOfBits n T₁) * Φ.val (tournamentOfBits n T₂) ≤ B ^ 2 := by
        rw [sq]
        exact mul_le_mul hT₁_le hT₂_le (Φ.nonneg _) hBpos.le
      linarith
    -- Hence `e = tournamentHammingDist T₁ (revBits T₂) ≥ (n/2) (n/B² - 1)`.
    set e : ℝ := (tournamentHammingDist T₁ (revBits T₂) : ℝ)
    have he_ge : (n : ℝ) / 2 * ((n : ℝ) / B ^ 2 - 1) ≤ e := by
      have hIcardR : ((n : ℝ) ^ 2) ≤ (2 * e + (n : ℝ)) * (I.card : ℝ) := by
        dsimp only [e]; exact_mod_cast hIcard'
      have h1 : ((n : ℝ) ^ 2) ≤ (2 * e + (n : ℝ)) * B ^ 2 :=
        hIcardR.trans (mul_le_mul_of_nonneg_left hI_le_B2 (by positivity))
      have h2 : (n : ℝ) ^ 2 / B ^ 2 ≤ 2 * e + (n : ℝ) := by
        rw [div_le_iff₀ (by positivity)]; exact h1
      have h3 : (n : ℝ) * ((n : ℝ) / B ^ 2 - 1) ≤ 2 * e := by
        have : (n : ℝ) * ((n : ℝ) / B ^ 2 - 1) = (n : ℝ) ^ 2 / B ^ 2 - (n : ℝ) := by ring
        linarith
      linarith
    -- Therefore `δ ≤ e / (2 N) ≤ 1/2`, so `ψ(δ) ≤ ψ(e / (2 N)) ≤ ln(1/α) / N`.
    have hδ_le_e : δ ≤ e / (2 * N) := by
      rw [hN_cast, hN_eq]
      dsimp [δ]
      have h2N : 2 * ((n : ℝ) * ((n : ℝ) - 1) / 2) = (n : ℝ) * ((n : ℝ) - 1) := by ring
      rw [h2N]
      rw [div_le_div_iff₀ (by linarith) (by nlinarith)]
      nlinarith
    have he_div_le : e / (2 * N) ≤ 1 / 2 := by
      have hcard_le : tournamentHammingDist T₁ (revBits T₂) ≤
          Fintype.card { p : Fin n × Fin n // p.1 < p.2 } := Finset.card_le_univ _
      have he_le_N : e ≤ N := by dsimp only [e, N]; exact_mod_cast hcard_le
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hpsi_le : psiKL δ ≤ psiKL (e / (2 * N)) :=
      psiKL_strictMono.monotoneOn ⟨hδ_pos.le, hδ_le_half⟩ ⟨by positivity, he_div_le⟩ hδ_le_e
    have hlog_bound : N * psiKL δ ≤ Real.log (1 / α) := by
      have h1 : psiKL δ ≤ Real.log (1 / α) / N := hpsi_le.trans hmarton
      rwa [le_div_iff₀ hN_pos, mul_comm] at h1
    have hneg_bound : Real.log α ≤ -N * psiKL δ := by
      rw [one_div, Real.log_inv] at hlog_bound
      linarith
    have hexp := Real.exp_le_exp.mpr hneg_bound
    rw [Real.exp_log hα_pos, hN_cast] at hexp
    exact hexp
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne
    rw [hAne, Finset.card_empty, Nat.cast_zero, zero_div]
    exact (Real.exp_pos _).le

/-- **Theorem 7, Part 3 (Exponential Family-Size Barrier):**
    If a finite family `F` of submultiplicative bounds certifies `P(∃ Φ ∈ F, Φ(T_n) ≤ B) ≥ 1 - ε`,
    then `|F| ≥ (1 - ε) exp(C(n, 2) ψ(δ)) ≥ (1 - ε) exp((n/(4(n-1))) (n/B² - 1)²)`. -/
theorem thm7_part3_family_size_barrier (hMarton : MartonTransportationInput)
    {n : ℕ} (hn : 2 ≤ n) {ι : Type*} [Fintype ι] (F : ι → SubmultTournamentBound n)
    {B ε : ℝ} (hB1 : 1 ≤ B) (hBsqrt : B < Real.sqrt (n : ℝ)) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hcert : 1 - ε ≤ randomTournamentProb n
      (fun ori => ∃ i : ι, (F i).val (tournamentOfBits n ori) ≤ B)) :
    let δ := ((n : ℝ) / B ^ 2 - 1) / (2 * ((n : ℝ) - 1))
    (1 - ε) * Real.exp ((n.choose 2 : ℝ) * psiKL δ) ≤ (Fintype.card ι : ℝ) ∧
    (1 - ε) * Real.exp (((n : ℝ) / (4 * ((n : ℝ) - 1))) * ((n : ℝ) / B ^ 2 - 1) ^ 2) ≤
      (Fintype.card ι : ℝ) := by
  intro δ
  -- Union bound over `i : ι`.
  have hunion : randomTournamentProb n
      (fun ori => ∃ i : ι, (F i).val (tournamentOfBits n ori) ≤ B) ≤
      ∑ i : ι, randomTournamentProb n (fun ori => (F i).val (tournamentOfBits n ori) ≤ B) := by
    unfold randomTournamentProb
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hsub : Finset.univ.filter (fun ori : TournamentBits n =>
        ∃ i : ι, (F i).val (tournamentOfBits n ori) ≤ B) ⊆
        Finset.univ.biUnion (fun i : ι =>
          Finset.univ.filter (fun ori : TournamentBits n => (F i).val (tournamentOfBits n ori) ≤ B)) := by
      intro ori hori
      rcases (Finset.mem_filter.mp hori).2 with ⟨i, hi⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    have hcard_le : (Finset.univ.filter (fun ori : TournamentBits n =>
        ∃ i : ι, (F i).val (tournamentOfBits n ori) ≤ B)).card ≤
        ∑ i : ι, (Finset.univ.filter (fun ori : TournamentBits n =>
          (F i).val (tournamentOfBits n ori) ≤ B)).card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hcard_eq : (@Finset.filter _ (fun ori : TournamentBits n =>
        ∃ i : ι, (F i).val (tournamentOfBits n ori) ≤ B)
        (fun _ => Classical.propDecidable _) Finset.univ).card =
        (Finset.univ.filter (fun ori : TournamentBits n =>
          ∃ i : ι, (F i).val (tournamentOfBits n ori) ≤ B)).card := by
      congr 1; ext ori; simp
    have hsum_eq : ∑ i : ι, (@Finset.filter _ (fun ori : TournamentBits n =>
        (F i).val (tournamentOfBits n ori) ≤ B)
        (fun _ => Classical.propDecidable _) Finset.univ).card =
        ∑ i : ι, (Finset.univ.filter (fun ori : TournamentBits n =>
          (F i).val (tournamentOfBits n ori) ≤ B)).card := by
      apply Finset.sum_congr rfl; intro i _; congr 1
    rw [← Nat.cast_sum]
    apply Nat.cast_le.mpr
    rw [hcard_eq, hsum_eq]
    exact hcard_le
  have hsum_le : ∑ i : ι, randomTournamentProb n (fun ori => (F i).val (tournamentOfBits n ori) ≤ B) ≤
      (Fintype.card ι : ℝ) * Real.exp (-(n.choose 2 : ℝ) * psiKL δ) := by
    calc
      ∑ i : ι, randomTournamentProb n (fun ori => (F i).val (tournamentOfBits n ori) ≤ B)
          ≤ ∑ _i : ι, Real.exp (-(n.choose 2 : ℝ) * psiKL δ) :=
            Finset.sum_le_sum fun i _ => (thm7_part2_marton_turan_tail hMarton hn (F i) hB1 hBsqrt).1
      _ = (Fintype.card ι : ℝ) * Real.exp (-(n.choose 2 : ℝ) * psiKL δ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h1 : 1 - ε ≤ (Fintype.card ι : ℝ) * Real.exp (-(n.choose 2 : ℝ) * psiKL δ) :=
    hcert.trans (hunion.trans hsum_le)
  have hfirst : (1 - ε) * Real.exp ((n.choose 2 : ℝ) * psiKL δ) ≤ (Fintype.card ι : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((n.choose 2 : ℝ) * psiKL δ)).le
    rw [mul_assoc, ← Real.exp_add] at hmul
    have h0 : -(n.choose 2 : ℝ) * psiKL δ + (n.choose 2 : ℝ) * psiKL δ = 0 := by ring
    rw [h0, Real.exp_zero, mul_one] at hmul
    exact hmul
  refine ⟨hfirst, ?_⟩
  have hpinsk : ((n : ℝ) / (4 * ((n : ℝ) - 1))) * ((n : ℝ) / B ^ 2 - 1) ^ 2 ≤
      (n.choose 2 : ℝ) * psiKL δ := by
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hBpos : 0 < B := by linarith
    have hB2_lt_n : B ^ 2 < (n : ℝ) := by
      have hsq := mul_lt_mul'' hBsqrt hBsqrt hBpos.le hBpos.le
      rw [Real.mul_self_sqrt (by linarith)] at hsq
      simpa [sq] using hsq
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      apply div_pos _ (by linarith)
      rw [sub_pos, one_lt_div (by positivity)]
      exact hB2_lt_n
    have hδ_le_half : δ ≤ 1 / 2 := by
      dsimp [δ]
      rw [div_le_iff₀ (by linarith)]
      have h1' : (n : ℝ) / B ^ 2 ≤ (n : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hB1sq : (1 : ℝ) ≤ B ^ 2 := by nlinarith
        nlinarith
      linarith
    have hN_eq : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      rw [Nat.choose_two_right]
      have h1' : (n * (n - 1) / 2 : ℕ) * 2 = n * (n - 1) :=
        Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
      have h2' : ((n * (n - 1) / 2 : ℕ) : ℝ) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
        have : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
        rw [← this]
        exact_mod_cast h1'
      linarith
    have hp := psiKL_ge_two_mul_sq hδ_pos.le hδ_le_half
    have h2 : (n.choose 2 : ℝ) * (2 * δ ^ 2) =
        ((n : ℝ) / (4 * ((n : ℝ) - 1))) * ((n : ℝ) / B ^ 2 - 1) ^ 2 := by
      rw [hN_eq]; dsimp [δ]; have hnm1 : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hnm1, hBpos.ne']; ring
    rw [← h2]
    exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpinsk) (by linarith)).trans hfirst

/-! ### Part 1: Digraph Semiring and Asymptotic Spectrum Duality (Theorem 7, Part 1) -/

/-- Finite digraphs on `Fin n` (living in `Type 0`). -/
abbrev FinDiGraph := Σ n : ℕ, DiGraph (Fin n)

/-- Isomorphism equivalence relation on `FinDiGraph`. -/
def finDiGraphEquiv (D₁ D₂ : FinDiGraph) : Prop :=
  ∃ e : Fin D₁.1 ≃ Fin D₂.1, IsDiGraphIso D₁.2 D₂.2 e

theorem finDiGraphEquiv_equivalence : Equivalence finDiGraphEquiv where
  refl D := ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩
  symm := fun ⟨e, he⟩ => ⟨e.symm, fun u v => by simpa using (he (e.symm u) (e.symm v)).symm⟩
  trans := fun ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ => ⟨e₁.trans e₂, fun u v => (h₁ u v).trans (h₂ _ _)⟩

instance finDiGraphSetoid : Setoid FinDiGraph where
  r := finDiGraphEquiv
  iseqv := finDiGraphEquiv_equivalence

/-- Quotient `D` of isomorphism classes of finite irreflexive digraphs. -/
abbrev DigraphClass := Quotient finDiGraphSetoid

/-- Transport a digraph along an equivalence of vertex types. -/
def mapDiGraph {V₁ V₂ : Type*} (e : V₁ ≃ V₂) (D : DiGraph V₁) : DiGraph V₂ where
  edge u v := D.edge (e.symm u) (e.symm v)
  irrefl u := D.irrefl (e.symm u)

/-- Representative of `D₁ ⊕ D₂` on `Fin (n₁ + n₂)`. -/
def finDiGraphAdd (D₁ D₂ : FinDiGraph) : FinDiGraph :=
  ⟨D₁.1 + D₂.1, mapDiGraph finSumFinEquiv (bidirectedJoin D₁.2 D₂.2)⟩

/-- Representative of `D₁ · D₂` on `Fin (n₁ * n₂)`. -/
def finDiGraphMul (D₁ D₂ : FinDiGraph) : FinDiGraph :=
  ⟨D₁.1 * D₂.1, mapDiGraph finProdFinEquiv (coNormalProd D₁.2 D₂.2)⟩

/-- Representative of `0 = ∅` and `1 = K₁`. -/
def finDiGraphZero : FinDiGraph := ⟨0, completeBidirected 0⟩
def finDiGraphOne : FinDiGraph := ⟨1, completeBidirected 1⟩

/-- Transport an isomorphism through `mapDiGraph`. -/
theorem isDiGraphIso_mapDiGraph {V₁ V₂ W₁ W₂ : Type*}
    (e₁ : V₁ ≃ W₁) (e₂ : V₂ ≃ W₂) (D₁ : DiGraph V₁) (D₂ : DiGraph V₂)
    (f : V₁ ≃ V₂) (hf : IsDiGraphIso D₁ D₂ f) :
    IsDiGraphIso (mapDiGraph e₁ D₁) (mapDiGraph e₂ D₂) (e₁.symm.trans (f.trans e₂)) := by
  intro u v
  simp only [mapDiGraph, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact hf (e₁.symm u) (e₁.symm v)

/-- Helper: `finDiGraphEquiv` is preserved by `finDiGraphAdd` and `finDiGraphMul`. -/
theorem finDiGraphAdd_congr {a₁ a₂ b₁ b₂ : FinDiGraph}
    (ha : finDiGraphEquiv a₁ a₂) (hb : finDiGraphEquiv b₁ b₂) :
    finDiGraphEquiv (finDiGraphAdd a₁ b₁) (finDiGraphAdd a₂ b₂) := by
  rcases ha with ⟨ea, hea⟩
  rcases hb with ⟨eb, heb⟩
  refine ⟨_, isDiGraphIso_mapDiGraph finSumFinEquiv finSumFinEquiv _ _ (Equiv.sumCongr ea eb) ?_⟩
  intro u v
  cases u <;> cases v <;> simp [bidirectedJoin]
  · exact hea _ _
  · exact heb _ _

theorem finDiGraphMul_congr {a₁ a₂ b₁ b₂ : FinDiGraph}
    (ha : finDiGraphEquiv a₁ a₂) (hb : finDiGraphEquiv b₁ b₂) :
    finDiGraphEquiv (finDiGraphMul a₁ b₁) (finDiGraphMul a₂ b₂) := by
  rcases ha with ⟨ea, hea⟩
  rcases hb with ⟨eb, heb⟩
  refine ⟨_, isDiGraphIso_mapDiGraph finProdFinEquiv finProdFinEquiv _ _ (Equiv.prodCongr ea eb) ?_⟩
  intro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
  exact or_congr (hea u₁ v₁) (heb u₂ v₂)

instance : Zero DigraphClass := ⟨⟦finDiGraphZero⟧⟩
instance : One DigraphClass := ⟨⟦finDiGraphOne⟧⟩
instance : Add DigraphClass :=
  ⟨Quotient.lift₂ (fun a b => ⟦finDiGraphAdd a b⟧) (fun _ _ _ _ ha hb =>
    Quotient.sound (finDiGraphAdd_congr ha hb))⟩
instance : Mul DigraphClass :=
  ⟨Quotient.lift₂ (fun a b => ⟦finDiGraphMul a b⟧) (fun _ _ _ _ ha hb =>
    Quotient.sound (finDiGraphMul_congr ha hb))⟩

/-- Commutative semiring instance on `DigraphClass`. -/
instance digraphClassCommSemiring : CommSemiring DigraphClass where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  add_assoc := by
    intro a b c
    refine Quotient.inductionOn₃ a b c fun a b c => Quotient.sound ?_
    refine ⟨_, isDiGraphIso_mapDiGraph finSumFinEquiv finSumFinEquiv _ _
      ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)).trans
        ((Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv))) ?_⟩
    intro u v
    cases u with
    | inl u1 =>
      cases v with
      | inl v1 =>
        simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl,
          bidirectedJoin, finDiGraphAdd, mapDiGraph]
        cases finSumFinEquiv.symm u1 <;> cases finSumFinEquiv.symm v1 <;>
          simp [Equiv.sumAssoc, Equiv.sumCongr, bidirectedJoin]
      | inr v2 =>
        simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl,
          Sum.map_inr, bidirectedJoin, finDiGraphAdd, mapDiGraph]
        cases finSumFinEquiv.symm u1 <;> simp [Equiv.sumAssoc, Equiv.sumCongr, bidirectedJoin]
    | inr u2 =>
      cases v with
      | inl v1 =>
        simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.refl_apply, Sum.map_inl,
          Sum.map_inr, bidirectedJoin, finDiGraphAdd, mapDiGraph]
        cases finSumFinEquiv.symm v1 <;> simp [Equiv.sumAssoc, Equiv.sumCongr, bidirectedJoin]
      | inr v2 =>
        simp [Equiv.sumAssoc, Equiv.sumCongr, bidirectedJoin, finDiGraphAdd, mapDiGraph]
  zero_add := by
    intro a
    refine Quotient.inductionOn a fun a => Quotient.sound ?_
    refine ⟨_, isDiGraphIso_mapDiGraph finSumFinEquiv (Equiv.refl _) _ _
      (Equiv.emptySum (Fin 0) (Fin a.1)) ?_⟩
    intro u v
    cases u with
    | inl u0 => exact u0.elim0
    | inr u1 =>
      cases v with
      | inl v0 => exact v0.elim0
      | inr v1 => simp [bidirectedJoin]
  add_zero := by
    intro a
    refine Quotient.inductionOn a fun a => Quotient.sound ?_
    refine ⟨_, isDiGraphIso_mapDiGraph finSumFinEquiv (Equiv.refl _) _ _
      (Equiv.sumEmpty (Fin a.1) (Fin 0)) ?_⟩
    intro u v
    cases u with
    | inl u1 =>
      cases v with
      | inl v1 => simp [bidirectedJoin]
      | inr v0 => exact v0.elim0
    | inr u0 => exact u0.elim0
  add_comm := by
    intro a b
    refine Quotient.inductionOn₂ a b fun a b => Quotient.sound ?_
    refine ⟨_, isDiGraphIso_mapDiGraph finSumFinEquiv finSumFinEquiv _ _ (Equiv.sumComm _ _) ?_⟩
    intro u v
    cases u <;> cases v <;> simp [bidirectedJoin]
  nsmul := nsmulRec
  left_distrib := by
    intro a b c
    refine Quotient.inductionOn₃ a b c fun a b c => Quotient.sound ?_
    refine ⟨_, isDiGraphIso_mapDiGraph finProdFinEquiv finSumFinEquiv _ _
      ((Equiv.prodCongr (Equiv.refl _) finSumFinEquiv.symm).trans
        ((Equiv.prodSumDistrib _ _ _).trans (Equiv.sumCongr finProdFinEquiv finProdFinEquiv))) ?_⟩
    intro ⟨ua, ubc⟩ ⟨va, vbc⟩
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply,
      coNormalProd, finDiGraphAdd, finDiGraphMul, mapDiGraph]
    cases finSumFinEquiv.symm ubc <;> cases finSumFinEquiv.symm vbc <;>
      simp only [Equiv.prodSumDistrib_apply_left, Equiv.prodSumDistrib_apply_right,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, bidirectedJoin, coNormalProd,
        Equiv.symm_apply_apply] <;> tauto
  right_distrib := by
    intro a b c
    refine Quotient.inductionOn₃ a b c fun a b c => Quotient.sound ?_
    refine ⟨_, isDiGraphIso_mapDiGraph finProdFinEquiv finSumFinEquiv _ _
      ((Equiv.prodCongr finSumFinEquiv.symm (Equiv.refl _)).trans
        ((Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr finProdFinEquiv finProdFinEquiv))) ?_⟩
    intro ⟨uab, uc⟩ ⟨vab, vc⟩
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply,
      coNormalProd, finDiGraphAdd, finDiGraphMul, mapDiGraph]
    cases finSumFinEquiv.symm uab <;> cases finSumFinEquiv.symm vab <;>
      simp only [Equiv.sumProdDistrib_apply_left, Equiv.sumProdDistrib_apply_right,
        Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, bidirectedJoin, coNormalProd,
        Equiv.symm_apply_apply] <;> tauto
  zero_mul := by
    intro a
    refine Quotient.inductionOn a fun a => Quotient.sound ?_
    have h0 : 0 * a.1 = 0 := Nat.zero_mul a.1
    refine ⟨finCongr h0, fun u => Fin.elim0 (finCongr h0 u)⟩
  mul_zero := by
    intro a
    refine Quotient.inductionOn a fun a => Quotient.sound ?_
    have h0 : a.1 * 0 = 0 := Nat.mul_zero a.1
    refine ⟨finCongr h0, fun u => Fin.elim0 (finCongr h0 u)⟩
  mul_assoc := by
    intro a b c
    refine Quotient.inductionOn₃ a b c fun a b c => Quotient.sound ?_
    refine ⟨_, isDiGraphIso_mapDiGraph finProdFinEquiv finProdFinEquiv _ _
      ((Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _)).trans
        ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv))) ?_⟩
    intro ⟨uab, uc⟩ ⟨vab, vc⟩
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply,
      Equiv.prodAssoc_apply, coNormalProd, finDiGraphMul, mapDiGraph, Equiv.symm_apply_apply]
    tauto
  one_mul := by
    intro a
    refine Quotient.inductionOn a fun a => Quotient.sound ?_
    refine ⟨_, isDiGraphIso_mapDiGraph finProdFinEquiv (Equiv.refl _) _ _
      (Equiv.uniqueProd (Fin a.1) (Fin 1)) ?_⟩
    intro ⟨u1, u2⟩ ⟨v1, v2⟩
    have hsub : u1 = v1 := Subsingleton.elim u1 v1
    simp [finDiGraphOne, coNormalProd, completeBidirected, hsub]
  mul_one := by
    intro a
    refine Quotient.inductionOn a fun a => Quotient.sound ?_
    refine ⟨_, isDiGraphIso_mapDiGraph finProdFinEquiv (Equiv.refl _) _ _
      (Equiv.prodUnique (Fin a.1) (Fin 1)) ?_⟩
    intro ⟨u1, u2⟩ ⟨v1, v2⟩
    have hsub : u2 = v2 := Subsingleton.elim u2 v2
    simp [finDiGraphOne, coNormalProd, completeBidirected, hsub]
  mul_comm := by
    intro a b
    refine Quotient.inductionOn₂ a b fun a b => Quotient.sound ?_
    refine ⟨_, isDiGraphIso_mapDiGraph finProdFinEquiv finProdFinEquiv _ _ (Equiv.prodComm _ _) ?_⟩
    intro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
    simp only [Equiv.prodComm_apply, coNormalProd]
    tauto

/-- Digraph homomorphism preorder lifted to `DigraphClass`. -/
def digraphClassLe : DigraphClass → DigraphClass → Prop :=
  Quotient.lift₂ (fun a b => DiGraphLe a.2 b.2) (fun a₁ b₁ a₂ b₂ ⟨ea, hea⟩ ⟨eb, heb⟩ => by
    apply propext
    constructor <;> rintro ⟨φ, hφ⟩
    · refine ⟨fun x => eb (φ (ea.symm x)), fun u v huv => ?_⟩
      exact (heb _ _).mp (hφ _ _ ((hea _ _).mpr (by simpa using huv)))
    · refine ⟨fun x => eb.symm (φ (ea x)), fun u v huv => ?_⟩
      exact (heb _ _).mpr (by simpa using hφ _ _ ((hea _ _).mp huv)))

/-- `(m : DigraphClass)` is the isomorphism class of `completeBidirected m`. -/
theorem natCast_digraphClass (m : ℕ) :
    (m : DigraphClass) = ⟦⟨m, completeBidirected m⟩⟧ := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    rw [Nat.cast_succ, ihm]
    apply Quotient.sound
    refine ⟨Equiv.refl (Fin (m + 1)), fun u v => ?_⟩
    dsimp only [finDiGraphAdd, finDiGraphOne, mapDiGraph, Equiv.refl_apply, completeBidirected] at u v ⊢
    have heq : u = v ↔ finSumFinEquiv.symm u = finSumFinEquiv.symm v :=
      finSumFinEquiv.symm.injective.eq_iff.symm
    change (bidirectedJoin (completeBidirected m) (completeBidirected 1)).edge
      (finSumFinEquiv.symm u) (finSumFinEquiv.symm v) ↔ u ≠ v
    rw [ne_eq, heq]
    rcases finSumFinEquiv.symm u with u1 | u2 <;> rcases finSumFinEquiv.symm v with v1 | v2
    · simp [bidirectedJoin, completeBidirected]
    · simp [bidirectedJoin]
    · simp [bidirectedJoin]
    · have hsub : u2 = v2 := Subsingleton.elim u2 v2
      simp [bidirectedJoin, completeBidirected, hsub]

/-- `(DigraphClass, ⊕, ·, ≤)` is a Strassen semiring (Section V-A). -/
def digraphStrassenSemiring : StrassenSemiring DigraphClass where
  le := digraphClassLe
  le_refl := fun a => Quotient.inductionOn a fun D => ⟨id, fun _ _ h => h⟩
  le_trans := fun a b c => Quotient.inductionOn₃ a b c fun _ _ _ ⟨f, hf⟩ ⟨g, hg⟩ =>
    ⟨g ∘ f, fun u v h => hg _ _ (hf u v h)⟩
  add_le_add := fun a b c d => Quotient.inductionOn₂ a b (fun a' b' =>
    Quotient.inductionOn₂ c d fun c' d' ⟨f, hf⟩ ⟨g, hg⟩ =>
    ⟨fun x => finSumFinEquiv (Sum.map f g (finSumFinEquiv.symm x)), fun u v huv => by
      dsimp only [finDiGraphAdd, mapDiGraph] at u v huv ⊢
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      cases hu : finSumFinEquiv.symm u with
      | inl u1 =>
        cases hv : finSumFinEquiv.symm v with
        | inl v1 =>
          simp only [hu, hv, Sum.map_inl, bidirectedJoin] at huv ⊢
          exact hf u1 v1 huv
        | inr v2 => simp [hu, hv, Sum.map_inl, Sum.map_inr, bidirectedJoin]
      | inr u2 =>
        cases hv : finSumFinEquiv.symm v with
        | inl v1 => simp [hu, hv, Sum.map_inl, Sum.map_inr, bidirectedJoin]
        | inr v2 =>
          simp only [hu, hv, Sum.map_inr, bidirectedJoin] at huv ⊢
          exact hg u2 v2 huv⟩)
  mul_le_mul := fun a b c d => Quotient.inductionOn₂ a b (fun a' b' =>
    Quotient.inductionOn₂ c d fun c' d' ⟨f, hf⟩ ⟨g, hg⟩ =>
    ⟨fun x => finProdFinEquiv (Prod.map f g (finProdFinEquiv.symm x)), fun u v huv => by
      dsimp only [finDiGraphMul, mapDiGraph, coNormalProd] at u v huv ⊢
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact huv.imp (hf _ _) (hg _ _)⟩)
  natCast_le_iff := fun m n => by
    rw [natCast_digraphClass m, natCast_digraphClass n]
    change DiGraphLe (completeBidirected m) (completeBidirected n) ↔ m ≤ n
    constructor
    · rintro ⟨φ, hφ⟩
      have hinj : Function.Injective φ := by
        intro u v heq
        by_contra hne
        exact (completeBidirected n).irrefl (φ v) (heq ▸ hφ u v hne)
      simpa using Fintype.card_le_of_injective φ hinj
    · intro hmn
      refine ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 hmn⟩, fun u v hne heq => hne (Fin.ext ?_)⟩
      exact congrArg (fun x : Fin n => x.1) heq
  archimedean := fun a => Quotient.inductionOn a fun D =>
    ⟨D.1, by
      rw [natCast_digraphClass D.1]
      exact ⟨id, fun u v huv heq => D.2.irrefl v (by dsimp at heq; rwa [heq] at huv)⟩⟩
  nonzero_ge_one := fun a ha => Quotient.inductionOn a (fun D hD => by
    have hpos : 0 < D.1 := by
      by_contra h0
      have hd0 : D.1 = 0 := by omega
      apply hD
      apply Quotient.sound
      exact ⟨finCongr hd0, fun u => Fin.elim0 (finCongr hd0 u)⟩
    refine ⟨fun _ => ⟨0, hpos⟩, fun u v hne => ?_⟩
    have : u = v := Fin.ext (by have := u.2; have := v.2; change u.1 < 1 at *; change v.1 < 1 at *; omega)
    exact absurd this hne) ha

/-- Power of a digraph class corresponds to its co-normal power `coNormalPow D k`. -/
theorem pow_digraphClass_equiv (D : FinDiGraph) (k : ℕ) :
    (⟦D⟧ : DigraphClass) ^ k = ⟦⟨D.1 ^ k, mapDiGraph (Fintype.equivFin (Fin k → Fin D.1) |>.trans
      (finCongr (by simp))) (coNormalPow D.2 k)⟩⟧ := by
  induction k with
  | zero =>
    rw [pow_zero]
    apply Quotient.sound
    refine ⟨finCongr (by simp [finDiGraphOne]), fun u v => ?_⟩
    dsimp only [finDiGraphOne] at u v ⊢
    have huv : u = v := Subsingleton.elim u v
    subst huv
    simp [completeBidirected, mapDiGraph, coNormalPow]
  | succ k ihk =>
    rw [pow_succ, ihk]
    apply Quotient.sound
    -- `D^k · D ≃ D^{k+1}` via `Fin.snoc` / `Fin.init`!
    let ePow (m : ℕ) : (Fin m → Fin D.1) ≃ Fin (D.1 ^ m) :=
      (Fintype.equivFin (Fin m → Fin D.1)).trans (finCongr (by simp))
    let eSplit : (Fin k → Fin D.1) × Fin D.1 ≃ (Fin (k + 1) → Fin D.1) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun f => (Fin.init f, f (Fin.last k))
        left_inv := fun ⟨g, x⟩ => by
          apply Prod.ext
          · ext i; simp [Fin.init, Fin.snoc_castSucc]
          · simp [Fin.snoc_last]
        right_inv := fun f => Fin.snoc_init_self f }
    refine ⟨_, isDiGraphIso_mapDiGraph finProdFinEquiv (ePow (k + 1)) _ _
      ((Equiv.prodCongr (ePow k).symm (Equiv.refl _)).trans eSplit) ?_⟩
    intro ⟨u1, u2⟩ ⟨v1, v2⟩
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply,
      coNormalProd, coNormalPow, mapDiGraph, eSplit, Equiv.coe_fn_mk]
    constructor
    · rintro (⟨i, hi⟩ | hlast)
      · exact ⟨i.castSucc, by simpa [ePow, Fin.snoc_castSucc] using hi⟩
      · exact ⟨Fin.last k, by simpa [Fin.snoc_last] using hlast⟩
    · rintro ⟨j, hj⟩
      refine Fin.lastCases ?_ (fun i => ?_) j hj
      · intro hlast; exact Or.inr (by simpa [Fin.snoc_last] using hlast)
      · intro hi; exact Or.inl ⟨i, by simpa [ePow, Fin.snoc_castSucc] using hi⟩

/-- `m ≤ ⟦D⟧^k` in `DigraphClass` iff there exists a `D`-Sperner code of size `m` and length `k`. -/
theorem natCast_le_pow_iff_spernerCode (D : FinDiGraph) (m k : ℕ) :
    digraphStrassenSemiring.le (m : DigraphClass) ((⟦D⟧ : DigraphClass) ^ k) ↔
      ∃ C : Finset (Fin k → Fin D.1), IsSpernerCode D.2 k C ∧ C.card = m := by
  rw [natCast_digraphClass m, pow_digraphClass_equiv D k]
  let ePow : (Fin k → Fin D.1) ≃ Fin (D.1 ^ k) :=
    (Fintype.equivFin (Fin k → Fin D.1)).trans (finCongr (by simp))
  change DiGraphLe (completeBidirected m) (mapDiGraph ePow (coNormalPow D.2 k)) ↔ _
  constructor
  · rintro ⟨φ, hφ⟩
    let f : Fin m → (Fin k → Fin D.1) := fun i => ePow.symm (φ i)
    have hfinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have h := hφ i j hne
      simp only [mapDiGraph, coNormalPow] at h
      rcases h with ⟨t, ht⟩
      have hsame : ePow.symm (φ i) t = ePow.symm (φ j) t := congrFun hij t
      exact D.2.irrefl _ (hsame ▸ ht)
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      have hne : i ≠ j := fun h => hxy (congrArg f h)
      exact hφ i j hne
    · rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
  · rintro ⟨C, hC, hcard⟩
    let eC : Fin m ≃ C := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
    refine ⟨fun i => ePow (eC i).1, fun i j hij => ?_⟩
    simp only [mapDiGraph, Equiv.symm_apply_apply, coNormalPow]
    exact hC (eC i).1 (eC i).2 (eC j).1 (eC j).2 (fun h => hij (eC.injective (Subtype.ext h)))

/-- **Theorem 7, Part 1 (Asymptotic Spectrum Duality):**
    Under `StrassenSpectrumInput`, for every nonempty finite digraph `D` on `Fin n` (`n ≥ 1`),
    `X(D)` is nonempty and attains its minimum at `⟦D⟧`, with
    `2^{Σ(D)} = min_{φ ∈ X(D)} φ(⟦D⟧)`. -/
theorem thm7_part1_spectral_duality (hStrassen : StrassenSpectrumInput)
    {n : ℕ} (hn : 1 ≤ n) (D : DiGraph (Fin n)) :
    Nonempty (SpectralPoint digraphStrassenSemiring) ∧
    ∃ φ₀ : SpectralPoint digraphStrassenSemiring,
      (∀ φ : SpectralPoint digraphStrassenSemiring, φ₀.toFun ⟦⟨n, D⟩⟧ ≤ φ.toFun ⟦⟨n, D⟩⟧) ∧
      expSpernerCapacity D = φ₀.toFun ⟦⟨n, D⟩⟧ := by
  refine ⟨hStrassen.nonempty digraphStrassenSemiring, ?_⟩
  obtain ⟨φ₀, hφ₀_min⟩ := hStrassen.attains_min digraphStrassenSemiring ⟦⟨n, D⟩⟧
  refine ⟨φ₀, hφ₀_min, ?_⟩
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- Every `φ ∈ X(D)` maps `(m : DigraphClass)` to `(m : ℝ)` and `a^k` to `(φ a)^k`.
  have hmap_nat : ∀ (φ : SpectralPoint digraphStrassenSemiring) (m : ℕ),
      φ.toFun (m : DigraphClass) = (m : ℝ) := by
    intro φ m
    induction m with
    | zero => simpa using φ.map_zero
    | succ m ih => rw [Nat.cast_succ, φ.map_add, ih, φ.map_one, Nat.cast_succ]
  have hmap_pow : ∀ (φ : SpectralPoint digraphStrassenSemiring) (a : DigraphClass) (k : ℕ),
      φ.toFun (a ^ k) = (φ.toFun a) ^ k := by
    intro φ a k
    induction k with
    | zero => simpa using φ.map_one
    | succ k ih => rw [pow_succ, φ.map_mul, ih, pow_succ]
  -- Step 1: `2^{Σ(D)} ≤ φ₀(⟦D⟧)`.
  have hle : expSpernerCapacity D ≤ φ₀.toFun ⟦⟨n, D⟩⟧ := by
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hφ₀_pos : 1 ≤ φ₀.toFun ⟦⟨n, D⟩⟧ := by
      have h1 : digraphStrassenSemiring.le 1 ⟦⟨n, D⟩⟧ :=
        digraphStrassenSemiring.nonzero_ge_one ⟦⟨n, D⟩⟧ (fun h0 => by
          obtain ⟨e, _⟩ := Quotient.exact h0
          exact Fin.elim0 (e ⟨0, hn⟩))
      simpa [φ₀.map_one] using φ₀.mono _ _ h1
    have hcap_le : spernerCapacity D ≤ log2 (φ₀.toFun ⟦⟨n, D⟩⟧) := by
      refine csSup_le ⟨0, 1, {fun _ => ⟨0, hn⟩}, one_pos, by simp, ?_, by simp [log2]⟩ ?_
      · intro x hx y hy hxy
        simp only [Finset.mem_singleton] at hx hy
        exact absurd (hx.trans hy.symm) hxy
      · rintro r ⟨k, C, hk, hCne, hC, rfl⟩
        have hle_k : digraphStrassenSemiring.le (C.card : DigraphClass) ((⟦⟨n, D⟩⟧ : DigraphClass) ^ k) :=
          (natCast_le_pow_iff_spernerCode ⟨n, D⟩ C.card k).mpr ⟨C, hC, rfl⟩
        have hφ_k : (C.card : ℝ) ≤ (φ₀.toFun ⟦⟨n, D⟩⟧) ^ k := by
          have := φ₀.mono _ _ hle_k
          rwa [hmap_nat, hmap_pow] at this
        have hCpos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hCne.card_pos
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        have hlog := Real.log_le_log hCpos hφ_k
        rw [Real.log_pow] at hlog
        unfold log2
        rw [div_le_iff₀ hkpos, mul_comm _ (k : ℝ), ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hlog (Real.log_pos one_lt_two).le
    unfold expSpernerCapacity
    have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hcap_le
    have hrhs : (2 : ℝ) ^ log2 (φ₀.toFun ⟦⟨n, D⟩⟧) = φ₀.toFun ⟦⟨n, D⟩⟧ := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), log2,
        mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.exp_log (by linarith)]
    exact h.trans_eq hrhs
  -- Step 2: `φ₀(⟦D⟧) ≤ 2^{Σ(D)}`.
  have hge : φ₀.toFun ⟦⟨n, D⟩⟧ ≤ expSpernerCapacity D := by
    by_cases hedge : ∃ u v : Fin n, D.edge u v
    · -- `D` has an arc `u → v`, so `2 ≤ ⟦D⟧^2` (via `{(u, v), (v, u)}`).
      obtain ⟨u, v, huv⟩ := hedge
      have hne : u ≠ v := fun h => D.irrefl u (h ▸ huv)
      have htwo_le : digraphStrassenSemiring.le (2 : DigraphClass) ((⟦⟨n, D⟩⟧ : DigraphClass) ^ 2) := by
        have h2cast : (2 : DigraphClass) = ((2 : ℕ) : DigraphClass) := by norm_num
        rw [h2cast, natCast_le_pow_iff_spernerCode ⟨n, D⟩ 2 2]
        let w₁ : Fin 2 → Fin n := ![u, v]
        let w₂ : Fin 2 → Fin n := ![v, u]
        have hw : w₁ ≠ w₂ := fun h => hne (by simpa [w₁, w₂] using congrFun h 0)
        refine ⟨{w₁, w₂}, ?_, Finset.card_pair hw⟩
        intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact absurd rfl hxy
        · exact ⟨0, by simpa [w₁, w₂] using huv⟩
        · exact ⟨1, by simpa [w₁, w₂] using huv⟩
        · exact absurd rfl hxy
      -- Suppose for contradiction `expSpernerCapacity D < φ₀(⟦D⟧)`.
      -- Pick rationals `a^{1/b}` strictly between `expSpernerCapacity D` and `φ₀(⟦D⟧)`.
      by_contra hlt
      push_neg at hlt
      have hExp_pos : 0 < expSpernerCapacity D := Real.rpow_pos_of_pos (by norm_num) _
      -- Choose `b : ℕ` large enough that `∃ a : ℕ, (expSpernerCapacity D)^b < a < (φ₀(⟦D⟧))^b`.
      have hratio : 1 < φ₀.toFun ⟦⟨n, D⟩⟧ / expSpernerCapacity D :=
        (one_lt_div hExp_pos).mpr hlt
      have hex_b : ∃ b : ℕ, 1 ≤ b ∧
          (expSpernerCapacity D) ^ b + 1 < (φ₀.toFun ⟦⟨n, D⟩⟧) ^ b := by
        have htend : Filter.Tendsto (fun b : ℕ => (φ₀.toFun ⟦⟨n, D⟩⟧ / expSpernerCapacity D) ^ b)
            Filter.atTop Filter.atTop := tendsto_pow_atTop_atTop_of_one_lt hratio
        obtain ⟨b, hb⟩ := (htend.eventually_gt_atTop (1 + 1 / expSpernerCapacity D)).exists_forall_of_atTop
        -- Actually even simpler: `(φ₀/E)^b > 2` and `E ≥ 1` (since `Σ(D) ≥ 0`) implies `φ₀^b > 2 E^b ≥ E^b + 1`!
        have hE1 : 1 ≤ expSpernerCapacity D := by
          unfold expSpernerCapacity
          exact Real.one_le_rpow (by norm_num) (spernerCapacity_nonneg D)
        obtain ⟨b0, hb0⟩ := (htend.eventually_gt_atTop (2 : ℝ)).exists_forall_of_atTop
        refine ⟨max b0 1, le_max_right _ _, ?_⟩
        have h2 := hb0 (max b0 1) (le_max_left _ _)
        rw [div_pow, lt_div_iff₀ (pow_pos hExp_pos _)] at h2
        have hEb : 1 ≤ (expSpernerCapacity D) ^ (max b0 1) := one_le_pow₀ hE1
        linarith
      obtain ⟨b, hb1, hab_gap⟩ := hex_b
      set a : ℕ := Nat.floor ((expSpernerCapacity D) ^ b) + 1
      have ha_gt : (expSpernerCapacity D) ^ b < (a : ℝ) := by
        dsimp [a]; push_cast; exact Nat.lt_floor_add_one _
      have ha_lt : (a : ℝ) < (φ₀.toFun ⟦⟨n, D⟩⟧) ^ b := by
        have hfl : (Nat.floor ((expSpernerCapacity D) ^ b) : ℝ) ≤ (expSpernerCapacity D) ^ b :=
          Nat.floor_le (pow_nonneg hExp_pos.le b)
        dsimp [a]; push_cast; linarith
      have ha_pos : 1 ≤ a := by dsimp [a]; omega
      -- Then `φ(a) ≤ φ(⟦D⟧^b)` for all `φ ∈ X(D)`, so by Strassen duality `a ≲ ⟦D⟧^b`!
      have hasymp : StrassenAsympLe digraphStrassenSemiring (a : DigraphClass) ((⟦⟨n, D⟩⟧ : DigraphClass) ^ b) := by
        rw [hStrassen.duality]
        intro φ
        rw [hmap_nat, hmap_pow]
        have hmin := hφ₀_min φ
        have hφ₀_nn : 0 ≤ φ₀.toFun ⟦⟨n, D⟩⟧ := φ₀.nonneg _
        exact ha_lt.le.trans (pow_le_pow_left₀ hφ₀_nn hmin b)
      obtain ⟨x, hx_le, hx_tend⟩ := hasymp
      -- For every `k ≥ 1`, let `t_k = Nat.clog 2 (max (x k) 1)` so `x k ≤ 2^{t_k} ≤ D^{2 t_k}`,
      -- giving `a^k ≤ D^{b k + 2 t_k}`, hence `a^k ≤ W_{b k + 2 t_k}(D) ≤ E^{b k + 2 t_k}`,
      -- so `a ≤ E^{b + 2 t_k / k} → E^b`, contradicting `E^b < a`!
      have hbound_k : ∀ k : ℕ, 1 ≤ k →
          (a : ℝ) ^ k ≤ (expSpernerCapacity D) ^ (b * k + 2 * Nat.clog 2 (max (x k) 1)) := by
        intro k hk1
        set tk := Nat.clog 2 (max (x k) 1)
        have hxk_le_2tk : x k ≤ 2 ^ tk :=
          (le_max_left (x k) 1).trans (Nat.le_pow_clog (by norm_num) _)
        have hle_prod : digraphStrassenSemiring.le ((a ^ k : ℕ) : DigraphClass)
            ((⟦⟨n, D⟩⟧ : DigraphClass) ^ (b * k + 2 * tk)) := by
          have h1 : digraphStrassenSemiring.le ((a : DigraphClass) ^ k)
              ((x k : DigraphClass) * ((⟦⟨n, D⟩⟧ : DigraphClass) ^ b) ^ k) := hx_le k hk1
          have h2 : digraphStrassenSemiring.le (x k : DigraphClass) ((2 : DigraphClass) ^ tk) := by
            have h2pow : ((2 : DigraphClass) ^ tk) = (((2 ^ tk : ℕ) : DigraphClass)) := by push_cast; rfl
            rw [h2pow]
            exact (digraphStrassenSemiring.natCast_le_iff _ _).mpr hxk_le_2tk
          have h3 : digraphStrassenSemiring.le ((2 : DigraphClass) ^ tk)
              (((⟦⟨n, D⟩⟧ : DigraphClass) ^ 2) ^ tk) := by
            clear h1 h2
            induction tk with
            | zero => simpa using digraphStrassenSemiring.le_refl 1
            | succ t iht =>
              rw [pow_succ, pow_succ]
              exact digraphStrassenSemiring.mul_le_mul _ _ _ _ iht htwo_le
          have h4 := digraphStrassenSemiring.mul_le_mul _ _ _ _
            (digraphStrassenSemiring.le_trans _ _ _ h2 h3)
            (digraphStrassenSemiring.le_refl (((⟦⟨n, D⟩⟧ : DigraphClass) ^ b) ^ k))
          have h5 := digraphStrassenSemiring.le_trans _ _ _ h1 h4
          rw [Nat.cast_pow]
          convert h5 using 1
          rw [← pow_mul, ← pow_mul, ← pow_add, add_comm]
        obtain ⟨C, hC, hCcard⟩ := (natCast_le_pow_iff_spernerCode ⟨n, D⟩ (a ^ k) (b * k + 2 * tk)).mp hle_prod
        have hlen_pos : 0 < b * k + 2 * tk := by nlinarith
        have hCne : C.Nonempty := Finset.card_pos.mp (by rw [hCcard]; exact pow_pos (by omega) k)
        have hmem : log2 (C.card : ℝ) / ((b * k + 2 * tk : ℕ) : ℝ) ≤ spernerCapacity D :=
          le_csSup (spernerCapacity_set_bddAbove D) ⟨b * k + 2 * tk, C, hlen_pos, hCne, hC, rfl⟩
        have hlog2 : log2 ((a : ℝ) ^ k) ≤ ((b * k + 2 * tk : ℕ) : ℝ) * spernerCapacity D := by
          rw [hCcard, Nat.cast_pow] at hmem
          rwa [div_le_iff₀ (by exact_mod_cast hlen_pos), mul_comm] at hmem
        have h2pow := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hlog2
        have hlhs : (2 : ℝ) ^ log2 ((a : ℝ) ^ k) = (a : ℝ) ^ k := by
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), log2, mul_comm (Real.log 2),
            div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.exp_log (pow_pos (by exact_mod_cast ha_pos) k)]
        have hrhs : (2 : ℝ) ^ (((b * k + 2 * tk : ℕ) : ℝ) * spernerCapacity D) =
            (expSpernerCapacity D) ^ (b * k + 2 * tk) := by
          unfold expSpernerCapacity
          rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
        rwa [hlhs, hrhs] at h2pow
      -- Since `x_k^{1/k} → 1`, `tk / k → 0`, so `(a : ℝ) ≤ (expSpernerCapacity D) ^ b`, contradiction!
      have htk_div : Filter.Tendsto (fun k : ℕ => (Nat.clog 2 (max (x k) 1) : ℝ) / (k : ℝ))
          Filter.atTop (nhds 0) := by
        -- For large `k`, `x k ≤ 2^{ε k}`, so `tk ≤ ε k + 1`.
        rw [Metric.tendsto_atTop]
        intro ε hε
        have h2eps : 1 < (2 : ℝ) ^ (ε / 2) := Real.one_lt_rpow one_lt_two (by linarith)
        obtain ⟨K1, hK1⟩ := (Metric.tendsto_atTop.mp hx_tend (2 ^ (ε / 2) - 1) (by linarith))
        refine ⟨max K1 (Nat.ceil (2 / ε) + 1), fun k hk => ?_⟩
        have hkK1 : K1 ≤ k := le_trans (le_max_left _ _) hk
        have hk_big : Nat.ceil (2 / ε) + 1 ≤ k := le_trans (le_max_right _ _) hk
        have hk_pos : (0 : ℝ) < (k : ℝ) := by
          have : 1 ≤ k := by omega
          exact_mod_cast this
        have hx_lt : (x k : ℝ) ^ ((1 : ℝ) / (k : ℝ)) < (2 : ℝ) ^ (ε / 2) := by
          have hdist := hK1 k hkK1
          rw [Real.dist_eq] at hdist
          linarith [(abs_lt.mp hdist).2]
        have hxk_le : (max (x k) 1 : ℝ) ≤ (2 : ℝ) ^ (ε / 2 * (k : ℝ)) := by
          apply max_le
          · have h := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hx_lt.le hk_pos.le
            rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hk_pos.ne', Real.rpow_one,
              ← Real.rpow_mul (by norm_num)] at h
            exact h
          · exact Real.one_le_rpow (by norm_num) (by positivity)
        have htk_le : (Nat.clog 2 (max (x k) 1) : ℝ) ≤ ε / 2 * (k : ℝ) + 1 := by
          set m0 := Nat.ceil (ε / 2 * (k : ℝ))
          have hle_m0 : Nat.clog 2 (max (x k) 1) ≤ m0 := by
            rw [Nat.clog_le_iff_le_pow (by norm_num)]
            have h1 : (max (x k) 1 : ℝ) ≤ (2 : ℝ) ^ m0 :=
              hxk_le.trans (by
                rw [← Real.rpow_natCast]
                exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _))
            exact_mod_cast h1
          have hm0_lt : (m0 : ℝ) < ε / 2 * (k : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
          exact le_trans (by exact_mod_cast hle_m0) hm0_lt.le
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hk_pos]
        have hk_gt : 2 / ε < (k : ℝ) := by
          have h1 : (Nat.ceil (2 / ε) : ℝ) < (k : ℝ) := by exact_mod_cast (show Nat.ceil (2 / ε) < k by omega)
          exact lt_of_le_of_lt (Nat.le_ceil _) h1
        have h1_lt : 1 < ε / 2 * (k : ℝ) := by
          have := (div_lt_iff₀ hε).mp hk_gt
          linarith
        linarith
      have ha_le : (a : ℝ) ≤ (expSpernerCapacity D) ^ b := by
        have htend_rhs : Filter.Tendsto
            (fun k : ℕ => (expSpernerCapacity D) ^ ((b : ℝ) + 2 * ((Nat.clog 2 (max (x k) 1) : ℝ) / (k : ℝ))))
            Filter.atTop (nhds ((expSpernerCapacity D) ^ b)) := by
          have h1 : Filter.Tendsto (fun k : ℕ => (b : ℝ) + 2 * ((Nat.clog 2 (max (x k) 1) : ℝ) / (k : ℝ)))
              Filter.atTop (nhds (b : ℝ)) := by
            simpa using tendsto_const_nhds.add (htk_div.const_mul 2)
          have h2 := (Real.continuousAt_const_rpow hExp_pos.ne').tendsto.comp h1
          simpa [Function.comp_def, Real.rpow_natCast] using h2
        apply ge_of_tendsto htend_rhs
        filter_upwards [Filter.eventually_ge_atTop 1] with k hk
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        have hbk := hbound_k k hk
        have hrpow := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg a) k) hbk (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
        rw [← Real.rpow_natCast (a : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg a),
          mul_one_div_cancel hkpos.ne', Real.rpow_one] at hrpow
        rw [← Real.rpow_natCast (expSpernerCapacity D), ← Real.rpow_mul hExp_pos.le] at hrpow
        convert hrpow using 2
        push_cast
        field_simp [hkpos.ne']
      linarith
    · -- `D` has no edges, so `⟦D⟧ ≤ 1`, hence `φ₀(⟦D⟧) ≤ 1 ≤ 2^{Σ(D)}`.
      push_neg at hedge
      have hle1 : digraphStrassenSemiring.le ⟦⟨n, D⟩⟧ 1 :=
        ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun u v huv => (hedge u v huv).elim⟩
      have hφ1 : φ₀.toFun ⟦⟨n, D⟩⟧ ≤ 1 := by
        simpa [φ₀.map_one] using φ₀.mono _ _ hle1
      have hE1 : 1 ≤ expSpernerCapacity D := by
        unfold expSpernerCapacity
        exact Real.one_le_rpow (by norm_num) (spernerCapacity_nonneg D)
      linarith
  exact le_antisymm hle hge

/-! ### Compact Hausdorff topology on `SpectralPoint R` and power regularization `Φ̃` -/

/-- Pointwise convergence topology on the asymptotic spectrum `X(R)` induced from `S → ℝ`. -/
instance instTopologicalSpaceSpectralPoint {S : Type*} [CommSemiring S] (R : StrassenSemiring S) :
    TopologicalSpace (SpectralPoint R) :=
  TopologicalSpace.induced SpectralPoint.toFun inferInstance

theorem spectralPoint_toFun_injective {S : Type*} [CommSemiring S] (R : StrassenSemiring S) :
    Function.Injective (SpectralPoint.toFun (R := R)) := by
  intro φ₁ φ₂ h
  cases φ₁; cases φ₂; congr

/-- `X(R)` is Hausdorff (`T2Space`) in the pointwise convergence topology. -/
instance instT2SpaceSpectralPoint {S : Type*} [CommSemiring S] (R : StrassenSemiring S) :
    T2Space (SpectralPoint R) :=
  T2Space.of_injective_continuous (spectralPoint_toFun_injective R) continuous_induced_dom

/-- `X(R)` is compact (`CompactSpace`) by Tychonoff's theorem, as a closed subset of the
    compact product `∏ a : S, [0, n_a]` where `a ≤ n_a` by the Archimedean axiom. -/
instance instCompactSpaceSpectralPoint {S : Type*} [CommSemiring S] (R : StrassenSemiring S) :
    CompactSpace (SpectralPoint R) := by
  rw [← isCompact_univ_iff]
  have hInd : Topology.IsInducing (SpectralPoint.toFun (R := R)) := ⟨rfl⟩
  rw [hInd.isCompact_iff, Set.image_univ]
  let bound : S → ℕ := fun a => Classical.choose (R.archimedean a)
  have hbound : ∀ a : S, R.le a (bound a : S) := fun a => Classical.choose_spec (R.archimedean a)
  let Box : Set (S → ℝ) := Set.univ.pi (fun a : S => Set.Icc (0 : ℝ) (bound a : ℝ))
  have hBox_compact : IsCompact Box := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hSub : Set.range (SpectralPoint.toFun (R := R)) ⊆ Box := by
    rintro _ ⟨φ, rfl⟩ a _
    refine ⟨φ.nonneg a, ?_⟩
    have hmap_nat : ∀ m : ℕ, φ.toFun (m : S) = (m : ℝ) := by
      intro m
      induction m with
      | zero => simpa using φ.map_zero
      | succ m ih => rw [Nat.cast_succ, φ.map_add, ih, φ.map_one, Nat.cast_succ]
    have hle := φ.mono a (bound a : S) (hbound a)
    rwa [hmap_nat] at hle
  have hRange_eq : Set.range (SpectralPoint.toFun (R := R)) =
      (⋂ a : S, { f : S → ℝ | 0 ≤ f a }) ∩
      { f : S → ℝ | f 0 = 0 } ∩
      { f : S → ℝ | f 1 = 1 } ∩
      (⋂ a : S, ⋂ b : S, { f : S → ℝ | f (a + b) = f a + f b }) ∩
      (⋂ a : S, ⋂ b : S, { f : S → ℝ | f (a * b) = f a * f b }) ∩
      (⋂ a : S, ⋂ b : S, ⋂ (_ : R.le a b), { f : S → ℝ | f a ≤ f b }) := by
    ext f
    simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨φ, rfl⟩
      exact ⟨⟨⟨⟨⟨φ.nonneg, φ.map_zero⟩, φ.map_one⟩, φ.map_add⟩, φ.map_mul⟩, φ.mono⟩
    · rintro ⟨⟨⟨⟨⟨hnn, h0⟩, h1⟩, hadd⟩, hmul⟩, hmono⟩
      exact ⟨⟨f, hnn, h0, h1, hadd, hmul, hmono⟩, rfl⟩
  have hClosed : IsClosed (Set.range (SpectralPoint.toFun (R := R))) := by
    rw [hRange_eq]
    refine (((((isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)).inter
      (isClosed_eq (continuous_apply 0) continuous_const)).inter
      (isClosed_eq (continuous_apply 1) continuous_const)).inter
      (isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_eq (continuous_apply (a + b)) ((continuous_apply a).add (continuous_apply b)))).inter
      (isClosed_iInter fun a => isClosed_iInter fun b =>
        isClosed_eq (continuous_apply (a * b)) ((continuous_apply a).mul (continuous_apply b)))).inter
      (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply a) (continuous_apply b))
  exact hBox_compact.of_isClosed_subset hClosed hSub

/-- **Theorem 7, Part 1 (Compact Hausdorff Spectrum):**
    `X(D)` is compact and Hausdorff in the pointwise convergence topology. -/
theorem thm7_part1_compact_hausdorff :
    CompactSpace (SpectralPoint digraphStrassenSemiring) ∧
    T2Space (SpectralPoint digraphStrassenSemiring) :=
  ⟨inferInstance, inferInstance⟩

/-- A nonnegative, isomorphism-invariant, submultiplicative graph functional
that bounds the size of every complete bidirected subgraph. -/
structure IsoSubmultDiGraphBound where
  val : ∀ {V : Type} [Fintype V], DiGraph V → ℝ
  nonneg : ∀ {V : Type} [Fintype V] (D : DiGraph V), 0 ≤ val D
  clique_ge : ∀ {V : Type} [Fintype V] (D : DiGraph V) {m : ℕ} (f : Fin m → V),
    Function.Injective f → (∀ u v, u ≠ v → D.edge (f u) (f v)) → (m : ℝ) ≤ val D
  iso_mono : ∀ {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]
    (D₁ : DiGraph V₁) (D₂ : DiGraph V₂) (e : V₁ ≃ V₂),
    IsDiGraphIso D₁ D₂ e → val D₁ ≤ val D₂
  submult : ∀ {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]
    (D₁ : DiGraph V₁) (D₂ : DiGraph V₂),
    val (coNormalProd D₁ D₂) ≤ val D₁ * val D₂

/-- Splitting a word into two coordinate blocks is an isomorphism of its
co-normal power with the product of the two shorter powers. -/
private theorem coNormalPow_split_iso {V : Type} (D : DiGraph V) (a b : ℕ) :
    ∃ e : (Fin (a + b) → V) ≃ ((Fin a → V) × (Fin b → V)),
      IsDiGraphIso (coNormalPow D (a + b)) (coNormalProd (coNormalPow D a) (coNormalPow D b)) e := by
  let split := finSumFinEquiv (m := a) (n := b)
  let e := (Equiv.arrowCongr split.symm (Equiv.refl V)).trans
    (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) V)
  refine ⟨e, fun x y => ?_⟩
  change (∃ i : Fin (a + b), D.edge (x i) (y i)) ↔
    (∃ i : Fin a, D.edge (x (split (Sum.inl i))) (y (split (Sum.inl i)))) ∨
    (∃ i : Fin b, D.edge (x (split (Sum.inr i))) (y (split (Sum.inr i))))
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, rfl⟩ := split.surjective i
    cases j with
    | inl j => exact Or.inl ⟨j, hi⟩
    | inr j => exact Or.inr ⟨j, hi⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨split (Sum.inl i), hi⟩
    · exact ⟨split (Sum.inr i), hi⟩

/-- Power regularization `Φ̃(D) := inf_{k ≥ 1} Φ(D^k)^{1/k}`. -/
def powerReg (Φ : IsoSubmultDiGraphBound) {V : Type} [Fintype V] (D : DiGraph V) : ℝ :=
  sInf { r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ r = (Φ.val (coNormalPow D k)) ^ ((1 : ℝ) / (k : ℝ)) }

private theorem coNormalPow_submult_pow (Φ : IsoSubmultDiGraphBound)
    {V : Type} [Fintype V] (D : DiGraph V) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    Φ.val (coNormalPow D (a * b)) ≤ (Φ.val (coNormalPow D a)) ^ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hb0 : b = 0
    · subst hb0
      rw [show a * (0 + 1) = a by ring, Nat.zero_add, pow_one]
    · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
      have hsplit : Φ.val (coNormalPow D (a * (b + 1))) ≤
          Φ.val (coNormalProd (coNormalPow D (a * b)) (coNormalPow D a)) := by
        rw [Nat.mul_succ]
        obtain ⟨e, he⟩ := coNormalPow_split_iso D (a * b) a
        exact Φ.iso_mono _ _ e he
      calc Φ.val (coNormalPow D (a * (b + 1)))
          ≤ Φ.val (coNormalProd (coNormalPow D (a * b)) (coNormalPow D a)) := hsplit
        _ ≤ Φ.val (coNormalPow D (a * b)) * Φ.val (coNormalPow D a) := Φ.submult _ _
        _ ≤ (Φ.val (coNormalPow D a)) ^ b * Φ.val (coNormalPow D a) :=
            mul_le_mul_of_nonneg_right (ih hb1) (Φ.nonneg _)
        _ = (Φ.val (coNormalPow D a)) ^ (b + 1) := by rw [pow_succ]

/-- **Theorem 7, Part 2 (Power-Regularization Closure):**
    For any isomorphism-invariant submultiplicative functional `Φ` on all digraphs
    that bounds each complete bidirected subgraph, its power regularization `Φ̃(D) = inf_{k ≥ 1} Φ(D^k)^{1/k}` satisfies all
    hypotheses of `SubmultTournamentBound n`, so Theorem 7 Part 2 applies directly to `Φ̃`. -/
def powerRegToSubmultTournamentBound (Φ : IsoSubmultDiGraphBound) (n : ℕ) :
    SubmultTournamentBound n where
  val := fun D => powerReg Φ D
  nonneg := fun D => by
    unfold powerReg
    apply Real.sInf_nonneg
    rintro r ⟨k, _, rfl⟩
    exact Real.rpow_nonneg (Φ.nonneg _) _
  clique_ge := fun D m f hf hArc => by
    unfold powerReg
    have hne : { r : ℝ | ∃ k : ℕ, 1 ≤ k ∧
        r = (Φ.val (coNormalPow D k)) ^ ((1 : ℝ) / (k : ℝ)) }.Nonempty :=
      ⟨_, 1, le_rfl, rfl⟩
    refine le_csInf hne ?_
    rintro r ⟨k, hk, rfl⟩
    have hcard : Fintype.card (Fin k → Fin m) = m ^ k := by simp
    let e : Fin (m ^ k) ≃ (Fin k → Fin m) := (Fintype.equivFinOfCardEq hcard).symm
    let g : Fin (m ^ k) → Fin k → _ := fun u i => f (e u i)
    have hg : Function.Injective g :=
      fun _ _ heq => e.injective (funext fun i => hf (congrFun heq i))
    have hArcPow : ∀ u v, u ≠ v → (coNormalPow D k).edge (g u) (g v) := by
      intro u v huv
      have hcoord : ∃ i : Fin k, e u i ≠ e v i := by
        by_contra! hall
        exact huv (e.injective (funext hall))
      obtain ⟨i, hi⟩ := hcoord
      exact ⟨i, hArc _ _ hi⟩
    have hmk : ((m : ℝ) ^ k) ≤ Φ.val (coNormalPow D k) := by
      exact_mod_cast Φ.clique_ge (coNormalPow D k) g hg hArcPow
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hrpow := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m) k) hmk
      (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    rw [← Real.rpow_natCast (m : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg m),
      mul_one_div_cancel hkpos.ne', Real.rpow_one] at hrpow
    exact hrpow
  submult_tournaments := fun T₁ T₂ _ _ => by
    -- Show `powerReg Φ (T₁ · T₂) ≤ Φ(T₁^{k₁})^{1/k₁} * Φ(T₂^{k₂})^{1/k₂}` for all `k₁, k₂ ≥ 1`.
    have hpair : ∀ k₁ k₂ : ℕ, 1 ≤ k₁ → 1 ≤ k₂ →
        powerReg Φ (coNormalProd T₁ T₂) ≤
          (Φ.val (coNormalPow T₁ k₁)) ^ ((1 : ℝ) / (k₁ : ℝ)) *
          (Φ.val (coNormalPow T₂ k₂)) ^ ((1 : ℝ) / (k₂ : ℝ)) := by
      intro k₁ k₂ hk₁ hk₂
      set k := k₁ * k₂
      have hk : 1 ≤ k := Nat.mul_pos hk₁ hk₂
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hk₁pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast hk₁
      have hk₂pos : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast hk₂
      have hprod_le : Φ.val (coNormalPow (coNormalProd T₁ T₂) k) ≤
          Φ.val (coNormalPow T₁ k) * Φ.val (coNormalPow T₂ k) := by
        have hiso : Φ.val (coNormalPow (coNormalProd T₁ T₂) k) ≤
            Φ.val (coNormalProd (coNormalPow T₁ k) (coNormalPow T₂ k)) := by
          let e := Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => Fin n) (fun _ => Fin n)
          apply Φ.iso_mono _ _ e
          intro x y
          change (∃ i : Fin k, T₁.edge (x i).1 (y i).1 ∨ T₂.edge (x i).2 (y i).2) ↔
            (∃ i : Fin k, T₁.edge (x i).1 (y i).1) ∨ (∃ i : Fin k, T₂.edge (x i).2 (y i).2)
          exact exists_or
        exact hiso.trans (Φ.submult _ _)
      have hT1 : Φ.val (coNormalPow T₁ k) ≤ (Φ.val (coNormalPow T₁ k₁)) ^ k₂ :=
        coNormalPow_submult_pow Φ T₁ k₁ k₂ hk₁ hk₂
      have hT2 : Φ.val (coNormalPow T₂ k) ≤ (Φ.val (coNormalPow T₂ k₂)) ^ k₁ := by
        have hcomm : k = k₂ * k₁ := Nat.mul_comm k₁ k₂
        rw [hcomm]
        exact coNormalPow_submult_pow Φ T₂ k₂ k₁ hk₂ hk₁
      have hcomb : Φ.val (coNormalPow (coNormalProd T₁ T₂) k) ≤
          (Φ.val (coNormalPow T₁ k₁)) ^ k₂ * (Φ.val (coNormalPow T₂ k₂)) ^ k₁ :=
        hprod_le.trans (mul_le_mul hT1 hT2 (Φ.nonneg _) (pow_nonneg (Φ.nonneg _) _))
      have hrpow := Real.rpow_le_rpow (Φ.nonneg _) hcomb (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
      rw [Real.mul_rpow (pow_nonneg (Φ.nonneg _) _) (pow_nonneg (Φ.nonneg _) _),
        ← Real.rpow_natCast (Φ.val (coNormalPow T₁ k₁)) k₂,
        ← Real.rpow_natCast (Φ.val (coNormalPow T₂ k₂)) k₁,
        ← Real.rpow_mul (Φ.nonneg _), ← Real.rpow_mul (Φ.nonneg _)] at hrpow
      have he1 : (k₂ : ℝ) * (1 / (k : ℝ)) = 1 / (k₁ : ℝ) := by
        dsimp [k]; push_cast; field_simp [hk₁pos.ne', hk₂pos.ne']
      have he2 : (k₁ : ℝ) * (1 / (k : ℝ)) = 1 / (k₂ : ℝ) := by
        dsimp [k]; push_cast; field_simp [hk₁pos.ne', hk₂pos.ne']
      rw [he1, he2] at hrpow
      have hbdd : BddBelow { r : ℝ | ∃ m : ℕ, 1 ≤ m ∧
          r = (Φ.val (coNormalPow (coNormalProd T₁ T₂) m)) ^ ((1 : ℝ) / (m : ℝ)) } :=
        ⟨0, by rintro r ⟨m, _, rfl⟩; exact Real.rpow_nonneg (Φ.nonneg _) _⟩
      exact (csInf_le hbdd ⟨k, hk, rfl⟩).trans hrpow
    -- Take infimum over `k₁`, then over `k₂`.
    have hS1_ne : { r : ℝ | ∃ k₁ : ℕ, 1 ≤ k₁ ∧
        r = (Φ.val (coNormalPow T₁ k₁)) ^ ((1 : ℝ) / (k₁ : ℝ)) }.Nonempty := ⟨_, 1, le_rfl, rfl⟩
    have hS2_ne : { r : ℝ | ∃ k₂ : ℕ, 1 ≤ k₂ ∧
        r = (Φ.val (coNormalPow T₂ k₂)) ^ ((1 : ℝ) / (k₂ : ℝ)) }.Nonempty := ⟨_, 1, le_rfl, rfl⟩
    have hS1_nn : 0 ≤ powerReg Φ T₁ := by
      unfold powerReg; apply Real.sInf_nonneg; rintro r ⟨k, _, rfl⟩; exact Real.rpow_nonneg (Φ.nonneg _) _
    have hstep1 : ∀ k₂ : ℕ, 1 ≤ k₂ →
        powerReg Φ (coNormalProd T₁ T₂) ≤
          powerReg Φ T₁ * (Φ.val (coNormalPow T₂ k₂)) ^ ((1 : ℝ) / (k₂ : ℝ)) := by
      intro k₂ hk₂
      set c := (Φ.val (coNormalPow T₂ k₂)) ^ ((1 : ℝ) / (k₂ : ℝ))
      by_cases hc : c = 0
      · have h0 := hpair 1 k₂ le_rfl hk₂
        change powerReg Φ (coNormalProd T₁ T₂) ≤
          (Φ.val (coNormalPow T₁ 1)) ^ ((1 : ℝ) / ((1 : ℕ) : ℝ)) * c at h0
        rw [hc, mul_zero] at h0 ⊢; exact h0
      · have hcpos : 0 < c := lt_of_le_of_ne (Real.rpow_nonneg (Φ.nonneg _) _) (Ne.symm hc)
        rw [← div_le_iff₀ hcpos]
        conv_rhs => unfold powerReg
        refine le_csInf hS1_ne ?_
        rintro r ⟨k₁, hk₁, rfl⟩
        rw [div_le_iff₀ hcpos]
        exact hpair k₁ k₂ hk₁ hk₂
    by_cases h1 : powerReg Φ T₁ = 0
    · have h0 := hstep1 1 le_rfl
      rw [h1, zero_mul] at h0 ⊢; exact h0
    · have h1pos : 0 < powerReg Φ T₁ := lt_of_le_of_ne hS1_nn (Ne.symm h1)
      rw [mul_comm, ← div_le_iff₀ h1pos]
      conv_rhs => unfold powerReg
      refine le_csInf hS2_ne ?_
      rintro r ⟨k₂, hk₂, rfl⟩
      rw [div_le_iff₀ h1pos, mul_comm]
      exact hstep1 k₂ hk₂

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
