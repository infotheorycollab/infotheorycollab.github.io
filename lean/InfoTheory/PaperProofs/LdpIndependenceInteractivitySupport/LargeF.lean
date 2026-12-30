import InfoTheory.PaperProofs.LdpIndependenceInteractivitySupport.Marginals
import InfoTheory.PaperProofs.LdpIndependenceInteractivitySupport.FiniteCompression
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Large-`F` Variational Characterization and SI Converse (Lemma 3, Full)

Formalizes the empirical-law rounded-net Chernoff construction of Appendix A, completing Lemma 3:
Whenever `α ≥ 1/6` and `F = k(1 - α) ≥ 100 √k` (which forces `k ≥ 14400`):
1. `1 / (36 k F) ≤ R(k, α) ≤ 660 / (k F)`;
2. Every SI `ε`-LDP protocol (`ε ∈ (0, 1]`) solving independence testing at distance `α`
   satisfies `4 k F / (297 (e - 1)² ε²) ≤ n`.
-/

namespace InfoTheory.PaperProofs.LdpIndependenceInteractivity

open scoped BigOperators
open InfoTheory

/-! ### Stars-and-Bars Cardinality Bound for the Rounded Net -/

/-- Number of nonnegative integer `k`-tuples summing to at most `2 k` is at most `2^(3 k)`. -/
private lemma card_rounded_simplex_le (k : ℕ) :
    ((Finset.univ : Finset (Fin k → Fin (2 * k + 1))).filter
      (fun c => ∑ i : Fin k, (c i).1 ≤ 2 * k)).card ≤ 2 ^ (3 * k) := by
  classical
  -- Inject into Finset (Fin (3 * k)) via prefix sums: i ↦ i + ∑_{j ≤ i} c_j
  let enc (c : Fin k → Fin (2 * k + 1)) : Finset (Fin (3 * k)) :=
    Finset.univ.filter (fun x : Fin (3 * k) =>
      ∃ i : Fin k, x.1 = i.1 + ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 ≤ i.1), (c j).1)
  have henc_inj : Set.InjOn enc
      { c : Fin k → Fin (2 * k + 1) | ∑ i : Fin k, (c i).1 ≤ 2 * k } := by
    intro c₁ hc₁ c₂ hc₂ heq
    -- Recover the sorted elements of enc c: for each i, f_c(i) = i + ∑_{j ≤ i} c_j is strictly increasing
    let f (c : Fin k → Fin (2 * k + 1)) (i : Fin k) : ℕ :=
      i.1 + ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 ≤ i.1), (c j).1
    have hf_strict (c : Fin k → Fin (2 * k + 1)) : StrictMono (f c) := by
      intro i₁ i₂ hlt
      have hsub : Finset.univ.filter (fun j : Fin k => j.1 ≤ i₁.1) ⊆
          Finset.univ.filter (fun j : Fin k => j.1 ≤ i₂.1) := fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.trans hlt.le⟩
      have hsum_le : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 ≤ i₁.1), (c j).1 ≤
          ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 ≤ i₂.1), (c j).1 :=
        Finset.sum_le_sum_of_subset hsub
      have : i₁.1 < i₂.1 := hlt
      dsimp [f]; omega
    have hf_lt (c : Fin k → Fin (2 * k + 1)) (hc : ∑ i : Fin k, (c i).1 ≤ 2 * k) (i : Fin k) :
        f c i < 3 * k := by
      have hsum_le : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 ≤ i.1), (c j).1 ≤
          ∑ j : Fin k, (c j).1 := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have : i.1 < k := i.2
      dsimp [f]; omega
    -- Show f c₁ i = f c₂ i for all i by strong induction on i.1
    have hf_eq : ∀ n : ℕ, ∀ (hn : n < k), f c₁ ⟨n, hn⟩ = f c₂ ⟨n, hn⟩ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        have hmem1 : (⟨f c₁ ⟨n, hn⟩, hf_lt c₁ hc₁ ⟨n, hn⟩⟩ : Fin (3 * k)) ∈ enc c₂ := by
          rw [← heq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨n, hn⟩, rfl⟩⟩
        have hmem2 : (⟨f c₂ ⟨n, hn⟩, hf_lt c₂ hc₂ ⟨n, hn⟩⟩ : Fin (3 * k)) ∈ enc c₁ := by
          rw [heq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨n, hn⟩, rfl⟩⟩
        obtain ⟨j₂, hj₂⟩ := (Finset.mem_filter.mp hmem1).2
        obtain ⟨j₁, hj₁⟩ := (Finset.mem_filter.mp hmem2).2
        have hge2 : n ≤ j₂.1 := by
          by_contra hlt; push Not at hlt
          have := ih j₂.1 hlt j₂.2
          simp only [Fin.eta] at this
          have hst := hf_strict c₁ (show j₂ < ⟨n, hn⟩ from hlt)
          change f c₁ ⟨n, hn⟩ = f c₂ j₂ at hj₂
          omega
        have hge1 : n ≤ j₁.1 := by
          by_contra hlt; push Not at hlt
          have := ih j₁.1 hlt j₁.2
          simp only [Fin.eta] at this
          have hst := hf_strict c₂ (show j₁ < ⟨n, hn⟩ from hlt)
          change f c₂ ⟨n, hn⟩ = f c₁ j₁ at hj₁
          omega
        have hle1 : f c₂ ⟨n, hn⟩ ≤ f c₁ ⟨n, hn⟩ := by
          change f c₁ ⟨n, hn⟩ = f c₂ j₂ at hj₂
          rw [hj₂]; exact (hf_strict c₂).monotone (show (⟨n, hn⟩ : Fin k) ≤ j₂ from hge2)
        have hle2 : f c₁ ⟨n, hn⟩ ≤ f c₂ ⟨n, hn⟩ := by
          change f c₂ ⟨n, hn⟩ = f c₁ j₁ at hj₁
          rw [hj₁]; exact (hf_strict c₁).monotone (show (⟨n, hn⟩ : Fin k) ≤ j₁ from hge1)
        omega
    -- Deduce c₁ i = c₂ i for all i
    funext i
    apply Fin.ext
    have hi := hf_eq i.1 i.2
    by_cases hi0 : i.1 = 0
    · have hfilt : Finset.univ.filter (fun j : Fin k => j.1 ≤ i.1) = {i} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; omega
      simp only [f, hfilt, Finset.sum_singleton] at hi
      omega
    · have hprev := hf_eq (i.1 - 1) (by omega)
      have hfilt : Finset.univ.filter (fun j : Fin k => j.1 ≤ i.1) =
          insert i (Finset.univ.filter (fun j : Fin k => j.1 ≤ i.1 - 1)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : i ∉ Finset.univ.filter (fun j : Fin k => j.1 ≤ i.1 - 1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      simp only [f, hfilt, Finset.sum_insert hnot] at hi
      dsimp [f] at hprev
      omega
  have hcard_le : ((Finset.univ : Finset (Fin k → Fin (2 * k + 1))).filter
      (fun c => ∑ i : Fin k, (c i).1 ≤ 2 * k)).card ≤
      (Finset.univ : Finset (Finset (Fin (3 * k)))).card := by
    refine Finset.card_le_card_of_injOn enc (fun _ _ => Finset.mem_univ _) ?_
    intro c₁ hc₁ c₂ hc₂ h
    exact henc_inj (Finset.mem_filter.mp hc₁).2 (Finset.mem_filter.mp hc₂).2 h
  simpa [Fintype.card_finset, Fintype.card_fin] using hcard_le

/-! ### Empirical Distribution of `M` Uniform Cells on `Fin k × Fin k` -/

/-- Empirical distribution of `M` draws `ω : Fin M → Fin k × Fin k`. -/
noncomputable def empDist {k M : ℕ} (hM : 0 < M) (ω : Fin M → Fin k × Fin k) :
    ProbDist (Fin k × Fin k) where
  pmf := fun x => ((Finset.univ.filter (fun m : Fin M => ω m = x)).card : ℝ) / (M : ℝ)
  nonneg := fun _ => by positivity
  sum_one := by
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    rw [← Finset.sum_div]
    have hcard : ∑ x : Fin k × Fin k, (Finset.univ.filter (fun m : Fin M => ω m = x)).card = M := by
      have h1 := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin M)))
        (t := (Finset.univ : Finset (Fin k × Fin k))) (g := ω) (f := fun _ => (1 : ℕ))
        (fun _ _ => Finset.mem_univ _)
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    have hcast : ∑ x : Fin k × Fin k, ((Finset.univ.filter (fun m : Fin M => ω m = x)).card : ℝ) = (M : ℝ) := by
      exact_mod_cast hcard
    rw [hcast, div_self hM0]

/-- Inner product of `empDist` with any function `f` is the empirical average `(1/M) ∑_m f(ω m)`. -/
lemma empDist_expect {k M : ℕ} (hM : 0 < M) (ω : Fin M → Fin k × Fin k) (f : Fin k × Fin k → ℝ) :
    ∑ x : Fin k × Fin k, (empDist hM ω).pmf x * f x = (1 / (M : ℝ)) * ∑ m : Fin M, f (ω m) := by
  have h1 : ∑ m : Fin M, f (ω m) =
      ∑ x : Fin k × Fin k, ((Finset.univ.filter (fun m : Fin M => ω m = x)).card : ℝ) * f x := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin M)))
      (t := (Finset.univ : Finset (Fin k × Fin k))) (g := ω) (f := fun m => f (ω m))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.mp hm).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by simp only [empDist]; ring

/-- Elementary subadditivity of `min`: `min (∑_m u_m) v ≤ ∑_m min u_m v` for `u_m, v ≥ 0`. -/
private lemma min_sum_le_sum_min {ι : Type*} (s : Finset ι) (u : ι → ℝ) (v : ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hv : 0 ≤ v) :
    min (∑ i ∈ s, u i) v ≤ ∑ i ∈ s, min (u i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [min_eq_left hv]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hua : 0 ≤ u a := hu a (Finset.mem_insert_self a s)
    have hus : ∀ i ∈ s, 0 ≤ u i := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hih := ih hus
    have hstep : min (u a + ∑ i ∈ s, u i) v ≤ min (u a) v + min (∑ i ∈ s, u i) v := by
      rcases le_total (u a) v with h1 | h1
      · rw [min_eq_left h1]
        rcases le_total (∑ i ∈ s, u i) v with h2 | h2
        · rw [min_eq_left h2]; exact min_le_left _ _
        · rw [min_eq_right h2]; exact (min_le_right _ _).trans (by linarith)
      · rw [min_eq_right h1]
        exact (min_le_right _ _).trans (by linarith [le_min (Finset.sum_nonneg hus) hv])
    linarith

/-- Convexity bound for `exp` on `[0, 1]`: `exp y ≤ 1 + (e - 1) y`. -/
private lemma exp_le_one_add_e_sub_one_mul {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    Real.exp y ≤ 1 + (Real.exp 1 - 1) * y := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (show 0 ≤ 1 - y by linarith) hy0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
  linarith

/-- Variance of empirical average of `M` i.i.d. draws from `N` on `α`:
    `E_{ω ~ N^M} [((1/M) ∑ f(ω m) - E_N[f])²] = Var_N(f) / M`. -/
private lemma emp_avg_variance {α : Type*} [Fintype α] {M : ℕ} (hM : 0 < M)
    (N : ProbDist α) (f : α → ℝ) :
    let μ : ℝ := ∑ x : α, N.pmf x * f x
    ∑ ω : Fin M → α, (∏ m : Fin M, N.pmf (ω m)) * ((1 / (M : ℝ)) * (∑ m : Fin M, f (ω m)) - μ) ^ 2 =
      (1 / (M : ℝ)) * ∑ x : α, N.pmf x * (f x - μ) ^ 2 := by
  intro μ
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hmean0 : ∑ x : α, N.pmf x * (f x - μ) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, N.sum_one, one_mul]
    exact sub_self μ
  have hrew (ω : Fin M → α) :
      ((1 / (M : ℝ)) * (∑ m : Fin M, f (ω m)) - μ) ^ 2 =
        (1 / (M : ℝ) ^ 2) * ∑ m₁ : Fin M, ∑ m₂ : Fin M, (f (ω m₁) - μ) * (f (ω m₂) - μ) := by
    have h1 : (1 / (M : ℝ)) * (∑ m : Fin M, f (ω m)) - μ =
        (1 / (M : ℝ)) * ∑ m : Fin M, (f (ω m) - μ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; field_simp [hMR.ne']
    rw [h1, mul_pow, sq (∑ m : Fin M, (f (ω m) - μ)), Finset.sum_mul]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun m₁ _ => Finset.mul_sum ..
  have hrew2 : ∑ ω : Fin M → α, (∏ m : Fin M, N.pmf (ω m)) *
        ((1 / (M : ℝ)) * (∑ m : Fin M, f (ω m)) - μ) ^ 2 =
      (1 / (M : ℝ) ^ 2) * ∑ ω : Fin M → α, (∏ m : Fin M, N.pmf (ω m)) *
        ∑ m₁ : Fin M, ∑ m₂ : Fin M, (f (ω m₁) - μ) * (f (ω m₂) - μ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => by rw [hrew ω]; ring
  rw [hrew2]
  have hswap : ∑ ω : Fin M → α, (∏ m : Fin M, N.pmf (ω m)) *
        ∑ m₁ : Fin M, ∑ m₂ : Fin M, (f (ω m₁) - μ) * (f (ω m₂) - μ) =
      ∑ m₁ : Fin M, ∑ m₂ : Fin M,
        ∑ ω : Fin M → α, (∏ m : Fin M, N.pmf (ω m)) * ((f (ω m₁) - μ) * (f (ω m₂) - μ)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_comm
  rw [hswap]
  have hpair (m₁ m₂ : Fin M) :
      ∑ ω : Fin M → α, (∏ m : Fin M, N.pmf (ω m)) * ((f (ω m₁) - μ) * (f (ω m₂) - μ)) =
        if m₁ = m₂ then ∑ x : α, N.pmf x * (f x - μ) ^ 2 else 0 := by
    -- Rewrite using Fintype.prod_sum!
    by_cases heq : m₁ = m₂
    · subst heq
      rw [if_pos rfl]
      have hprod (ω : Fin M → α) :
          (∏ m : Fin M, N.pmf (ω m)) * ((f (ω m₁) - μ) * (f (ω m₁) - μ)) =
            ∏ m : Fin M, (if m = m₁ then N.pmf (ω m) * (f (ω m) - μ) ^ 2 else N.pmf (ω m)) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun m => N.pmf (ω m)) (Finset.mem_univ m₁)]
        rw [← Finset.mul_prod_erase Finset.univ
          (fun m => if m = m₁ then N.pmf (ω m) * (f (ω m) - μ) ^ 2 else N.pmf (ω m))
          (Finset.mem_univ m₁)]
        simp only [↓reduceIte]
        have hrest : ∏ m ∈ Finset.univ.erase m₁,
            (if m = m₁ then N.pmf (ω m) * (f (ω m) - μ) ^ 2 else N.pmf (ω m)) =
            ∏ m ∈ Finset.univ.erase m₁, N.pmf (ω m) :=
          Finset.prod_congr rfl fun m hm => by simp [(Finset.mem_erase.mp hm).1]
        rw [hrest]; ring
      simp_rw [hprod]
      rw [← Fintype.prod_sum (fun m x => if m = m₁ then N.pmf x * (f x - μ) ^ 2 else N.pmf x),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₁)]
      simp only [↓reduceIte]
      have hrest : ∏ m ∈ Finset.univ.erase m₁, ∑ x : α,
          (if m = m₁ then N.pmf x * (f x - μ) ^ 2 else N.pmf x) = 1 :=
        Finset.prod_eq_one fun m hm => by simp [(Finset.mem_erase.mp hm).1, N.sum_one]
      rw [hrest, mul_one]
    · rw [if_neg heq]
      have hprod (ω : Fin M → α) :
          (∏ m : Fin M, N.pmf (ω m)) * ((f (ω m₁) - μ) * (f (ω m₂) - μ)) =
            ∏ m : Fin M,
              (if m = m₁ then N.pmf (ω m) * (f (ω m) - μ)
               else if m = m₂ then N.pmf (ω m) * (f (ω m) - μ)
               else N.pmf (ω m)) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun m => N.pmf (ω m)) (Finset.mem_univ m₁),
            ← Finset.mul_prod_erase (Finset.univ.erase m₁) (fun m => N.pmf (ω m))
              (Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ m₂⟩)]
        let g : Fin M → ℝ := fun m =>
          if m = m₁ then N.pmf (ω m) * (f (ω m) - μ)
          else if m = m₂ then N.pmf (ω m) * (f (ω m) - μ)
          else N.pmf (ω m)
        change _ = ∏ m : Fin M, g m
        rw [← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ m₁),
            ← Finset.mul_prod_erase (Finset.univ.erase m₁) g
              (Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ m₂⟩)]
        simp only [g, ↓reduceIte, Ne.symm heq]
        have hrest : ∏ m ∈ (Finset.univ.erase m₁).erase m₂,
            (if m = m₁ then N.pmf (ω m) * (f (ω m) - μ)
             else if m = m₂ then N.pmf (ω m) * (f (ω m) - μ)
             else N.pmf (ω m)) =
            ∏ m ∈ (Finset.univ.erase m₁).erase m₂, N.pmf (ω m) :=
          Finset.prod_congr rfl fun m hm => by
            have hm2 := (Finset.mem_erase.mp hm).1
            have hm1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
            simp [hm1, hm2]
        rw [hrest]; ring
      simp_rw [hprod]
      rw [← Fintype.prod_sum (fun m x =>
            if m = m₁ then N.pmf x * (f x - μ)
            else if m = m₂ then N.pmf x * (f x - μ)
            else N.pmf x),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m₁)]
      simp only [↓reduceIte, hmean0, zero_mul]
  simp_rw [hpair]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hMR.ne']

set_option maxHeartbeats 1200000 in
/-- **Lemma 3 (Full Large-`F` Variational Characterization & SI Converse)**:
    Whenever `α ∈ [1/6, 1)` and `F = k(1 - α) ≥ 100 √k` (which forces `k ≥ 14400`):
    1. `R(k, α) ≤ 660 / (k F)`;
    2. For every `ε ∈ (0, 1]` and every SI `ε`-LDP protocol with `n` users solving
       independence testing at distance `α`, `4 k F / (297 (e - 1)² ε²) ≤ n`. -/
theorem large_F_upper_and_converse {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα6 : 1 / 6 ≤ α) (hα1 : α < 1)
    (hF100 : 100 * Real.sqrt k ≤ FParam k α) :
    14400 ≤ k ∧
    variationalK k α ≤ 660 / ((k : ℝ) * FParam k α) ∧
    ∀ {n : ℕ} {ε : ℝ} (_hε0 : 0 < ε) (_hε1 : ε ≤ 1)
      {U Z : Type} [Fintype U] [Fintype Z]
      (proto : PublicCoinSIProtocol k n ε U Z),
      SolvesIndependenceTesting proto α →
      4 * (k : ℝ) * FParam k α / (297 * (Real.exp 1 - 1) ^ 2 * ε ^ 2) ≤ (n : ℝ) := by
  classical
  have hkpos : 0 < k := by omega
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
  have hs_pos : 0 < Real.sqrt k := Real.sqrt_pos.mpr hkR
  have hsk : (Real.sqrt k) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
  set F := FParam k α
  have hF_le : F ≤ (5 / 6 : ℝ) * (k : ℝ) := by dsimp [F, FParam]; nlinarith
  have hs120 : (120 : ℝ) ≤ Real.sqrt k := by nlinarith [hsk, hF100, hF_le]
  have hk14400 : 14400 ≤ k := by
    have : (14400 : ℝ) ≤ (k : ℝ) := by nlinarith [hsk, hs120]
    exact_mod_cast this
  have hF_pos : 0 < F := by linarith
  let M : ℕ := ⌊(k : ℝ) * F / 32⌋₊
  have hkF_big : (172800000 : ℝ) ≤ (k : ℝ) * F := by
    have hk14 : (14400 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk14400
    have hF12 : (12000 : ℝ) ≤ F := by linarith
    nlinarith
  have hM_le : (M : ℝ) ≤ (k : ℝ) * F / 32 := Nat.floor_le (by positivity)
  have hM_gt : (k : ℝ) * F / 33 < (M : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((k : ℝ) * F / 32)
    have : (k : ℝ) * F / 33 + 1 < (k : ℝ) * F / 32 := by linarith
    linarith
  have hM_pos : 0 < M := by
    have : (0 : ℝ) < (M : ℝ) := lt_trans (by positivity) hM_gt
    exact Nat.cast_pos.mp this
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  -- Uniform distribution N = u_k ⊗ u_k on Fin k × Fin k
  have : Nonempty (Fin k) := ⟨⟨0, hkpos⟩⟩
  let u : ProbDist (Fin k) := ProbDist.uniform
  let N : ProbDist (Fin k × Fin k) := u.prod u
  have hN_pmf (x : Fin k × Fin k) : N.pmf x = 1 / (k : ℝ) ^ 2 := by
    simp only [N, u, ProbDist.prod, ProbDist.uniform, Fintype.card_fin]; ring
  let Ω := Fin M → Fin k × Fin k
  let cardΩ : ℝ := ((k : ℝ) ^ 2) ^ M
  have hcardΩ_eq : (Fintype.card Ω : ℝ) = cardΩ := by
    simp only [Ω, Fintype.card_pi, Fintype.card_prod, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ, Nat.cast_pow, Nat.cast_mul, cardΩ, sq]
  have hcardΩ_pos : 0 < cardΩ := by positivity
  -- Rounded net Net₁ = {c : Fin k → Fin (2k+1) | ∑ c_i ≤ 2k}
  let Net₁ : Finset (Fin k → Fin (2 * k + 1)) :=
    Finset.univ.filter (fun c => ∑ i : Fin k, (c i).1 ≤ 2 * k)
  let Net : Finset ((Fin k → Fin (2 * k + 1)) × (Fin k → Fin (2 * k + 1))) := Net₁ ×ˢ Net₁
  have hNet_card : (Net.card : ℝ) ≤ ((2 : ℝ) ^ (3 * k)) ^ 2 := by
    have h1 : Net₁.card ≤ 2 ^ (3 * k) := card_rounded_simplex_le k
    have h2 : Net.card = Net₁.card * Net₁.card := Finset.card_product Net₁ Net₁
    have h3 : (Net₁.card : ℝ) ≤ (2 : ℝ) ^ (3 * k) := by exact_mod_cast h1
    rw [h2, Nat.cast_mul, sq]
    exact mul_le_mul h3 h3 (Nat.cast_nonneg _) (by positivity)
  -- Step 1: Good event G = {ω ∈ Ω | AlternativeK k α (empDist hM_pos ω)} has |G| ≥ |Ω| / 2
  let G : Finset Ω := Finset.univ.filter (fun ω : Ω => AlternativeK k α (empDist hM_pos ω))
  have hG_card : cardΩ / 2 ≤ (G.card : ℝ) := by
    -- For each (ca, cb) ∈ Net, define Y_m(ω) = min(1, M * (ca(ω_m.1)/k) * (cb(ω_m.2)/k))
    let badPair (ab : (Fin k → Fin (2 * k + 1)) × (Fin k → Fin (2 * k + 1))) : Finset Ω :=
      Finset.univ.filter (fun ω : Ω =>
        F / (k : ℝ) < (1 / (M : ℝ)) * ∑ m : Fin M,
          min 1 ((M : ℝ) * ((ab.1 (ω m).1).1 : ℝ) / (k : ℝ) * (((ab.2 (ω m).2).1 : ℝ) / (k : ℝ))))
    -- Every ω ∉ G belongs to badPair ab for some ab ∈ Net
    have hbad_cover : Finset.univ \ G ⊆ Net.biUnion badPair := by
      intro ω hω
      have hnotAlt : ¬ AlternativeK k α (empDist hM_pos ω) := by
        have := (Finset.mem_sdiff.mp hω).2
        simpa [G] using this
      have hLgt : F < scaledOverlap (empDist hM_pos ω) := by
        by_contra hle; push Not at hle
        exact hnotAlt ((scaledOverlap_le_FParam_iff hkpos (empDist hM_pos ω) α).mp hle)
      -- So there exist a, b : ProbDist (Fin k) with F / k < prodOverlap (empDist hM_pos ω) a b
      have hex_ab : ∃ a b : ProbDist (Fin k), F / (k : ℝ) < prodOverlap (empDist hM_pos ω) a b := by
        by_contra hall; push Not at hall
        have hle_L : scaledOverlap (empDist hM_pos ω) ≤ F := by
          rw [scaledOverlap_eq_k_mul_sSup hkpos]
          have hne : { r : ℝ | ∃ a b : ProbDist (Fin k), r = prodOverlap (empDist hM_pos ω) a b }.Nonempty :=
            ⟨_, u, u, rfl⟩
          have hs : sSup { r : ℝ | ∃ a b : ProbDist (Fin k), r = prodOverlap (empDist hM_pos ω) a b } ≤ F / (k : ℝ) := by
            refine csSup_le hne ?_
            rintro _ ⟨a, b, rfl⟩; exact hall a b
          have := mul_le_mul_of_nonneg_left hs hkR.le
          rwa [mul_div_cancel₀ _ hkR.ne'] at this
        linarith
      obtain ⟨a, b, hab⟩ := hex_ab
      -- Round up a, b to ca, cb ∈ Net₁
      have hceil_lt (p : ProbDist (Fin k)) (i : Fin k) : Nat.ceil ((k : ℝ) * p.pmf i) < 2 * k + 1 := by
        have hp1 : p.pmf i ≤ 1 := by
          calc p.pmf i ≤ ∑ j : Fin k, p.pmf j :=
                Finset.single_le_sum (fun j _ => p.nonneg j) (Finset.mem_univ i)
            _ = 1 := p.sum_one
        have hle : Nat.ceil ((k : ℝ) * p.pmf i) ≤ k := Nat.ceil_le.mpr (by nlinarith)
        omega
      let ca : Fin k → Fin (2 * k + 1) := fun i => ⟨Nat.ceil ((k : ℝ) * a.pmf i), hceil_lt a i⟩
      let cb : Fin k → Fin (2 * k + 1) := fun j => ⟨Nat.ceil ((k : ℝ) * b.pmf j), hceil_lt b j⟩
      have hsum_ceil (p : ProbDist (Fin k)) :
          ∑ i : Fin k, Nat.ceil ((k : ℝ) * p.pmf i) ≤ 2 * k := by
        have hR : (∑ i : Fin k, (Nat.ceil ((k : ℝ) * p.pmf i) : ℝ)) ≤ 2 * (k : ℝ) := by
          calc ∑ i : Fin k, (Nat.ceil ((k : ℝ) * p.pmf i) : ℝ)
              ≤ ∑ i : Fin k, ((k : ℝ) * p.pmf i + 1) := Finset.sum_le_sum fun i _ =>
                (Nat.ceil_lt_add_one (mul_nonneg hkR.le (p.nonneg i))).le
            _ = (k : ℝ) * (∑ i : Fin k, p.pmf i) + (k : ℝ) := by
                rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul, mul_one]
            _ = 2 * (k : ℝ) := by rw [p.sum_one]; ring
        have hnat : ((∑ i : Fin k, Nat.ceil ((k : ℝ) * p.pmf i) : ℕ) : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
          simpa [Nat.cast_sum] using hR
        exact Nat.cast_le.mp hnat
      have hca_mem : ca ∈ Net₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum_ceil a⟩
      have hcb_mem : cb ∈ Net₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsum_ceil b⟩
      refine Finset.mem_biUnion.mpr ⟨(ca, cb), Finset.mem_product.mpr ⟨hca_mem, hcb_mem⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      -- Show prodOverlap (empDist ω) a b ≤ (1/M) ∑_m min(1, M * a'_{ω_m.1} * b'_{ω_m.2})
      have hov_le : prodOverlap (empDist hM_pos ω) a b ≤
          (1 / (M : ℝ)) * ∑ m : Fin M,
            min 1 ((M : ℝ) * ((ca (ω m).1).1 : ℝ) / (k : ℝ) * (((cb (ω m).2).1 : ℝ) / (k : ℝ))) := by
        have ha_le (i : Fin k) : a.pmf i ≤ ((ca i).1 : ℝ) / (k : ℝ) := by
          rw [le_div_iff₀ hkR, mul_comm]; exact Nat.le_ceil ((k : ℝ) * a.pmf i)
        have hb_le (j : Fin k) : b.pmf j ≤ ((cb j).1 : ℝ) / (k : ℝ) := by
          rw [le_div_iff₀ hkR, mul_comm]; exact Nat.le_ceil ((k : ℝ) * b.pmf j)
        have h1 : prodOverlap (empDist hM_pos ω) a b ≤
            ∑ x : Fin k × Fin k, min ((empDist hM_pos ω).pmf x)
              (((ca x.1).1 : ℝ) / (k : ℝ) * (((cb x.2).1 : ℝ) / (k : ℝ))) := by
          unfold prodOverlap
          refine Finset.sum_le_sum fun x _ => min_le_min_left _ ?_
          exact mul_le_mul (ha_le x.1) (hb_le x.2) (b.nonneg x.2) (by positivity)
        have h2 : ∑ x : Fin k × Fin k, min ((empDist hM_pos ω).pmf x)
              (((ca x.1).1 : ℝ) / (k : ℝ) * (((cb x.2).1 : ℝ) / (k : ℝ))) ≤
            (1 / (M : ℝ)) * ∑ m : Fin M,
              min 1 ((M : ℝ) * ((ca (ω m).1).1 : ℝ) / (k : ℝ) * (((cb (ω m).2).1 : ℝ) / (k : ℝ))) := by
          rw [Finset.mul_sum]
          have hfib : ∑ m : Fin M, (1 / (M : ℝ)) *
                min 1 ((M : ℝ) * ((ca (ω m).1).1 : ℝ) / (k : ℝ) * (((cb (ω m).2).1 : ℝ) / (k : ℝ))) =
              ∑ x : Fin k × Fin k, ∑ m ∈ Finset.univ.filter (fun m : Fin M => ω m = x),
                min (1 / (M : ℝ)) (((ca x.1).1 : ℝ) / (k : ℝ) * (((cb x.2).1 : ℝ) / (k : ℝ))) := by
            rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin M)))
              (t := (Finset.univ : Finset (Fin k × Fin k))) (g := ω) (fun _ _ => Finset.mem_univ _)]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun m hm => ?_
            rw [(Finset.mem_filter.mp hm).2, mul_min_of_nonneg _ _ (by positivity)]
            congr 1
            · ring
            · field_simp [hMR.ne']
          rw [hfib]
          refine Finset.sum_le_sum fun x _ => ?_
          have hemp_eq : (empDist hM_pos ω).pmf x =
              ∑ _m ∈ Finset.univ.filter (fun m : Fin M => ω m = x), (1 / (M : ℝ)) := by
            simp only [empDist, Finset.sum_const, nsmul_eq_mul]; ring
          rw [hemp_eq]
          exact min_sum_le_sum_min _ _ _ (fun _ _ => by positivity) (by positivity)
        exact h1.trans h2
      linarith
    -- Chernoff bound on each badPair ab for ab ∈ Net
    have hbad_pair_le (ab : (Fin k → Fin (2 * k + 1)) × (Fin k → Fin (2 * k + 1))) (hab : ab ∈ Net) :
        ((badPair ab).card : ℝ) ≤ cardΩ * Real.exp (-(M : ℝ) * F / (2 * (k : ℝ))) := by
      have hca_sum : ∑ i : Fin k, ((ab.1 i).1 : ℝ) ≤ 2 * (k : ℝ) := by
        have := (Finset.mem_filter.mp (Finset.mem_product.mp hab).1).2
        exact_mod_cast (by simpa [Nat.cast_sum] using this)
      have hcb_sum : ∑ j : Fin k, ((ab.2 j).1 : ℝ) ≤ 2 * (k : ℝ) := by
        have := (Finset.mem_filter.mp (Finset.mem_product.mp hab).2).2
        exact_mod_cast (by simpa [Nat.cast_sum] using this)
      let Y (x : Fin k × Fin k) : ℝ :=
        min 1 ((M : ℝ) * ((ab.1 x.1).1 : ℝ) / (k : ℝ) * (((ab.2 x.2).1 : ℝ) / (k : ℝ)))
      have hY_bd (x : Fin k × Fin k) : 0 ≤ Y x ∧ Y x ≤ 1 :=
        ⟨le_min (by norm_num) (by positivity), min_le_left _ _⟩
      -- E_N[Y] ≤ 4 M / k² ≤ F / (8 k)
      have hEY : ∑ x : Fin k × Fin k, N.pmf x * Y x ≤ F / (8 * (k : ℝ)) := by
        calc ∑ x : Fin k × Fin k, N.pmf x * Y x
            ≤ ∑ x : Fin k × Fin k, (1 / (k : ℝ) ^ 2) *
                ((M : ℝ) * ((ab.1 x.1).1 : ℝ) / (k : ℝ) * (((ab.2 x.2).1 : ℝ) / (k : ℝ))) := by
              refine Finset.sum_le_sum fun x _ => ?_
              rw [hN_pmf x]
              exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ = ((M : ℝ) / (k : ℝ) ^ 4) *
                (∑ i : Fin k, ((ab.1 i).1 : ℝ)) * (∑ j : Fin k, ((ab.2 j).1 : ℝ)) := by
              rw [Fintype.sum_prod_type]
              symm
              rw [Finset.mul_sum (s := Finset.univ) (a := (M : ℝ) / (k : ℝ) ^ 4), Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
          _ ≤ ((M : ℝ) / (k : ℝ) ^ 4) * (2 * (k : ℝ)) * (2 * (k : ℝ)) := by
              have h1 : 0 ≤ (M : ℝ) / (k : ℝ) ^ 4 := by positivity
              have h2 : 0 ≤ ∑ i : Fin k, ((ab.1 i).1 : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
              have h3 : 0 ≤ ∑ j : Fin k, ((ab.2 j).1 : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
              nlinarith [mul_le_mul hca_sum hcb_sum h3 (by positivity)]
          _ = 4 * (M : ℝ) / (k : ℝ) ^ 2 := by field_simp [hkR.ne']; ring
          _ ≤ F / (8 * (k : ℝ)) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [hM_le]
      -- E_N[exp Y] ≤ exp((e - 1) F / (8 k))
      have hEexp : ∑ x : Fin k × Fin k, N.pmf x * Real.exp (Y x) ≤
          Real.exp ((Real.exp 1 - 1) * F / (8 * (k : ℝ))) := by
        have h1 : ∑ x : Fin k × Fin k, N.pmf x * Real.exp (Y x) ≤
            1 + (Real.exp 1 - 1) * ∑ x : Fin k × Fin k, N.pmf x * Y x := by
          calc ∑ x : Fin k × Fin k, N.pmf x * Real.exp (Y x)
              ≤ ∑ x : Fin k × Fin k, N.pmf x * (1 + (Real.exp 1 - 1) * Y x) :=
                Finset.sum_le_sum fun x _ =>
                  mul_le_mul_of_nonneg_left (exp_le_one_add_e_sub_one_mul (hY_bd x).1 (hY_bd x).2) (N.nonneg x)
            _ = (∑ x, N.pmf x) + (Real.exp 1 - 1) * ∑ x, N.pmf x * Y x := by
                simp_rw [mul_add, Finset.sum_add_distrib, mul_one, ← mul_assoc, mul_comm (N.pmf _) (Real.exp 1 - 1),
                  mul_assoc, ← Finset.mul_sum]
            _ = 1 + (Real.exp 1 - 1) * ∑ x, N.pmf x * Y x := by rw [N.sum_one]
        have he1 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)]
        have h2 : 1 + (Real.exp 1 - 1) * ∑ x, N.pmf x * Y x ≤
            1 + (Real.exp 1 - 1) * F / (8 * (k : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hEY he1
          linarith [show (Real.exp 1 - 1) * (F / (8 * (k : ℝ))) = (Real.exp 1 - 1) * F / (8 * (k : ℝ)) by ring]
        exact (h1.trans h2).trans (by linarith [Real.add_one_le_exp ((Real.exp 1 - 1) * F / (8 * (k : ℝ)))])
      -- Markov on exp(∑_m Y(ω m))
      have hmarkov : ((badPair ab).card : ℝ) * Real.exp ((M : ℝ) * F / (k : ℝ)) ≤
          cardΩ * (Real.exp ((Real.exp 1 - 1) * F / (8 * (k : ℝ)))) ^ M := by
        have hmgf : ∑ ω : Ω, Real.exp (∑ m : Fin M, Y (ω m)) =
            cardΩ * (∑ x : Fin k × Fin k, N.pmf x * Real.exp (Y x)) ^ M := by
          have hprod (ω : Ω) : Real.exp (∑ m : Fin M, Y (ω m)) = ∏ m : Fin M, Real.exp (Y (ω m)) :=
            Real.exp_sum Finset.univ (fun m => Y (ω m))
          simp_rw [hprod]
          rw [← Fintype.prod_sum (fun (_ : Fin M) (x : Fin k × Fin k) => Real.exp (Y x)),
            Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hNmul : ∑ x : Fin k × Fin k, Real.exp (Y x) =
              (k : ℝ) ^ 2 * ∑ x : Fin k × Fin k, N.pmf x * Real.exp (Y x) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => by rw [hN_pmf x]; field_simp [hkR.ne']
          rw [hNmul, mul_pow]
        have hle1 : ((badPair ab).card : ℝ) * Real.exp ((M : ℝ) * F / (k : ℝ)) ≤
            ∑ ω ∈ badPair ab, Real.exp (∑ m : Fin M, Y (ω m)) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun ω hω => ?_
          have hgt := (Finset.mem_filter.mp hω).2
          have hsum_ge : (M : ℝ) * F / (k : ℝ) ≤ ∑ m : Fin M, Y (ω m) := by
            have h1 : (M : ℝ) * (F / (k : ℝ)) < (M : ℝ) * ((1 / (M : ℝ)) * ∑ m : Fin M, Y (ω m)) :=
              mul_lt_mul_of_pos_left hgt hMR
            have h2 : (M : ℝ) * ((1 / (M : ℝ)) * ∑ m : Fin M, Y (ω m)) = ∑ m : Fin M, Y (ω m) := by
              field_simp [hMR.ne']
            have h3 : (M : ℝ) * (F / (k : ℝ)) = (M : ℝ) * F / (k : ℝ) := by ring
            linarith only [h1, h2, h3]
          exact Real.exp_le_exp.mpr hsum_ge
        have hle2 : ∑ ω ∈ badPair ab, Real.exp (∑ m : Fin M, Y (ω m)) ≤
            ∑ ω : Ω, Real.exp (∑ m : Fin M, Y (ω m)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => (Real.exp_pos _).le)
        have hle3 : cardΩ * (∑ x : Fin k × Fin k, N.pmf x * Real.exp (Y x)) ^ M ≤
            cardΩ * (Real.exp ((Real.exp 1 - 1) * F / (8 * (k : ℝ)))) ^ M :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (Finset.sum_nonneg fun x _ => mul_nonneg (N.nonneg x) (Real.exp_pos _).le) hEexp M) hcardΩ_pos.le
        linarith
      -- Divide by exp(M F / k) and simplify exponent
      have hexp_pos : 0 < Real.exp ((M : ℝ) * F / (k : ℝ)) := Real.exp_pos _
      rw [← mul_le_mul_iff_left₀ hexp_pos]
      refine hmarkov.trans ?_
      rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hcardΩ_pos.le
      have he3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hcoeff : (Real.exp 1 - 1) / 8 ≤ 1 / 2 := by linarith
      have : (M : ℝ) * ((Real.exp 1 - 1) * F / (8 * (k : ℝ))) =
          ((Real.exp 1 - 1) / 8) * ((M : ℝ) * F / (k : ℝ)) := by ring
      have h2 : -(M : ℝ) * F / (2 * (k : ℝ)) + (M : ℝ) * F / (k : ℝ) =
          (1 / 2 : ℝ) * ((M : ℝ) * F / (k : ℝ)) := by ring
      rw [this, h2]
      exact mul_le_mul_of_nonneg_right hcoeff (by positivity)
    -- Union bound over Net: |Ω \ G| ≤ 2^(6k) * cardΩ * exp(-151 k) ≤ cardΩ / 2
    have hcomp_le : ((Finset.univ \ G).card : ℝ) ≤ cardΩ / 2 := by
      have h1 : ((Finset.univ \ G).card : ℝ) ≤ ∑ ab ∈ Net, ((badPair ab).card : ℝ) := by
        have hnat : (Finset.univ \ G).card ≤ ∑ ab ∈ Net, (badPair ab).card :=
          (Finset.card_le_card hbad_cover).trans Finset.card_biUnion_le
        exact_mod_cast (by simpa [Nat.cast_sum] using hnat)
      have h2 : ∑ ab ∈ Net, ((badPair ab).card : ℝ) ≤
          (Net.card : ℝ) * (cardΩ * Real.exp (-(M : ℝ) * F / (2 * (k : ℝ)))) := by
        calc ∑ ab ∈ Net, ((badPair ab).card : ℝ)
            ≤ ∑ _ab ∈ Net, (cardΩ * Real.exp (-(M : ℝ) * F / (2 * (k : ℝ)))) :=
              Finset.sum_le_sum fun ab hab => hbad_pair_le ab hab
          _ = (Net.card : ℝ) * (cardΩ * Real.exp (-(M : ℝ) * F / (2 * (k : ℝ)))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      -- Bound (2^(3k))^2 * exp(-M F / (2k)) ≤ 1/2
      have hprod_half : ((2 : ℝ) ^ (3 * k)) ^ 2 * Real.exp (-(M : ℝ) * F / (2 * (k : ℝ))) ≤ 1 / 2 := by
        -- M F / (2 k) > F² / 66 ≥ 10000 k / 66 > 151 k
        have hMF : 151 * (k : ℝ) ≤ (M : ℝ) * F / (2 * (k : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have hF2 : 10000 * (k : ℝ) ≤ F ^ 2 := by
            have := pow_le_pow_left₀ (by positivity) hF100 2
            nlinarith [hsk]
          have hMF1 : (k : ℝ) * F ^ 2 / 33 < (M : ℝ) * F := by
            have := mul_lt_mul_of_pos_right hM_gt hF_pos
            linarith [show (k : ℝ) * F / 33 * F = (k : ℝ) * F ^ 2 / 33 by ring]
          nlinarith
        -- 2^(6k) = (2^6)^k = 64^k, and exp(151 k) = (exp 151)^k; we have 64 ≤ exp 5, so 2 * 64^k ≤ exp(151 k)
        have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hpow_le : ((2 : ℝ) ^ (3 * k)) ^ 2 ≤ Real.exp (6 * (k : ℝ)) := by
          have h1 : ((2 : ℝ) ^ (3 * k)) ^ 2 = (2 : ℝ) ^ (6 * k) := by rw [← pow_mul]; ring_nf
          rw [h1, show 6 * (k : ℝ) = ((6 * k : ℕ) : ℝ) * 1 by push_cast; ring, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by norm_num) h2_le_e (6 * k)
        have hexp_le : Real.exp (-(M : ℝ) * F / (2 * (k : ℝ))) ≤ Real.exp (-151 * (k : ℝ)) := by
          apply Real.exp_le_exp.mpr
          have hneg : -(M : ℝ) * F / (2 * (k : ℝ)) = -((M : ℝ) * F / (2 * (k : ℝ))) := by ring
          linarith only [hMF, hneg]
        calc ((2 : ℝ) ^ (3 * k)) ^ 2 * Real.exp (-(M : ℝ) * F / (2 * (k : ℝ)))
            ≤ Real.exp (6 * (k : ℝ)) * Real.exp (-151 * (k : ℝ)) :=
              mul_le_mul hpow_le hexp_le (Real.exp_pos _).le (Real.exp_pos _).le
          _ = Real.exp (-145 * (k : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ 1 / 2 := by
              rw [Real.exp_neg, inv_eq_one_div]
              exact one_div_le_one_div_of_le (by norm_num) h2_le_e
      calc ((Finset.univ \ G).card : ℝ)
          ≤ (Net.card : ℝ) * (cardΩ * Real.exp (-(M : ℝ) * F / (2 * (k : ℝ)))) := h1.trans h2
        _ ≤ ((2 : ℝ) ^ (3 * k)) ^ 2 * (cardΩ * Real.exp (-(M : ℝ) * F / (2 * (k : ℝ)))) :=
            mul_le_mul_of_nonneg_right hNet_card (by positivity)
        _ = cardΩ * (((2 : ℝ) ^ (3 * k)) ^ 2 * Real.exp (-(M : ℝ) * F / (2 * (k : ℝ)))) := by ring
        _ ≤ cardΩ * (1 / 2) := mul_le_mul_of_nonneg_left hprod_half hcardΩ_pos.le
        _ = cardΩ / 2 := by ring
    have htot : (G.card : ℝ) + ((Finset.univ \ G).card : ℝ) = cardΩ := by
      have hnat : G.card + (Finset.univ \ G).card = Fintype.card Ω := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
        exact Nat.add_sub_cancel' (Finset.card_le_univ G)
      rw [← hcardΩ_eq]; exact_mod_cast hnat
    linarith
  have hG_pos : (0 : ℝ) < (G.card : ℝ) := lt_of_lt_of_le (by positivity) hG_card
  have hG_ne : G.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hG_pos)
  -- Helper: uniform expectation over Ω equals ∑_ω (∏_m N.pmf (ω m)) * ...
  have hN_prod (ω : Ω) : (∏ m : Fin M, N.pmf (ω m)) = 1 / cardΩ := by
    simp only [hN_pmf, Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div_pow, cardΩ]
  -- Step 2a: E_Ω[‖P̂ - N‖_F²] ≤ 1/M, E_Ω[‖p̂ - u‖₂²] ≤ 1/M, E_Ω[‖q̂ - u‖₂²] ≤ 1/M
  have hE_P : (1 / cardΩ) * ∑ ω : Ω, ∑ x : Fin k × Fin k, ((empDist hM_pos ω).pmf x - N.pmf x) ^ 2 ≤
      1 / (M : ℝ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm (x : Fin k × Fin k) :
        (1 / cardΩ) * ∑ ω : Ω, ((empDist hM_pos ω).pmf x - N.pmf x) ^ 2 ≤ N.pmf x / (M : ℝ) := by
      let ind : Fin k × Fin k → ℝ := fun y => if y = x then 1 else 0
      have hμ : ∑ y : Fin k × Fin k, N.pmf y * ind y = N.pmf x := by
        rw [Finset.sum_eq_single x]
        · simp [ind]
        · intro y _ hne; simp [ind, hne]
        · intro h; exact absurd (Finset.mem_univ x) h
      have hemp (ω : Ω) : (empDist hM_pos ω).pmf x = (1 / (M : ℝ)) * ∑ m : Fin M, ind (ω m) := by
        have h1 := empDist_expect hM_pos ω ind
        rw [Finset.sum_eq_single x] at h1
        · simpa [ind] using h1
        · intro y _ hne; simp [ind, hne]
        · intro h; exact absurd (Finset.mem_univ x) h
      have hvar := emp_avg_variance hM_pos N ind
      simp only [hμ, hN_prod, ← Finset.mul_sum] at hvar
      simp_rw [hemp]
      rw [hvar]
      have hvar_le : ∑ y : Fin k × Fin k, N.pmf y * (ind y - N.pmf x) ^ 2 ≤ N.pmf x := by
        have hexp : ∑ y : Fin k × Fin k, N.pmf y * (ind y - N.pmf x) ^ 2 =
            N.pmf x - (N.pmf x) ^ 2 := by
          have hsq (y : Fin k × Fin k) : N.pmf y * (ind y - N.pmf x) ^ 2 =
              N.pmf y * ind y - 2 * N.pmf x * (N.pmf y * ind y) + (N.pmf x) ^ 2 * N.pmf y := by
            dsimp [ind]; split_ifs <;> ring
          simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            hμ, N.sum_one, mul_one]; ring
        rw [hexp]; nlinarith [sq_nonneg (N.pmf x)]
      calc (1 / (M : ℝ)) * ∑ y : Fin k × Fin k, N.pmf y * (ind y - N.pmf x) ^ 2
          ≤ (1 / (M : ℝ)) * N.pmf x := mul_le_mul_of_nonneg_left hvar_le (by positivity)
        _ = N.pmf x / (M : ℝ) := by ring
    calc ∑ x : Fin k × Fin k, (1 / cardΩ) * ∑ ω : Ω, ((empDist hM_pos ω).pmf x - N.pmf x) ^ 2
        ≤ ∑ x : Fin k × Fin k, N.pmf x / (M : ℝ) := Finset.sum_le_sum fun x _ => hterm x
      _ = (∑ x : Fin k × Fin k, N.pmf x) / (M : ℝ) := (Finset.sum_div ..).symm
      _ = 1 / (M : ℝ) := by rw [N.sum_one]
  have hE_p : (1 / cardΩ) * ∑ ω : Ω, ∑ i : Fin k, ((empDist hM_pos ω).fst.pmf i - u.pmf i) ^ 2 ≤
      1 / (M : ℝ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm (i : Fin k) :
        (1 / cardΩ) * ∑ ω : Ω, ((empDist hM_pos ω).fst.pmf i - u.pmf i) ^ 2 ≤ u.pmf i / (M : ℝ) := by
      let ind : Fin k × Fin k → ℝ := fun y => if y.1 = i then 1 else 0
      have hμ : ∑ y : Fin k × Fin k, N.pmf y * ind y = u.pmf i := by
        rw [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single i]
        · simp [ind, N, ProbDist.prod, ← Finset.mul_sum, u.sum_one]
        · intro i' _ hne; simp [ind, hne]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hemp (ω : Ω) : (empDist hM_pos ω).fst.pmf i = (1 / (M : ℝ)) * ∑ m : Fin M, ind (ω m) := by
        have h1 := empDist_expect hM_pos ω ind
        rw [Fintype.sum_prod_type, Finset.sum_eq_single i] at h1
        · simpa [ind, ProbDist.fst] using h1
        · intro i' _ hne; simp [ind, hne]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hvar := emp_avg_variance hM_pos N ind
      simp only [hμ, hN_prod, ← Finset.mul_sum] at hvar
      simp_rw [hemp]
      rw [hvar]
      have hvar_le : ∑ y : Fin k × Fin k, N.pmf y * (ind y - u.pmf i) ^ 2 ≤ u.pmf i := by
        have hexp : ∑ y : Fin k × Fin k, N.pmf y * (ind y - u.pmf i) ^ 2 =
            u.pmf i - (u.pmf i) ^ 2 := by
          have hsq (y : Fin k × Fin k) : N.pmf y * (ind y - u.pmf i) ^ 2 =
              N.pmf y * ind y - 2 * u.pmf i * (N.pmf y * ind y) + (u.pmf i) ^ 2 * N.pmf y := by
            dsimp [ind]; split_ifs <;> ring
          simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            hμ, N.sum_one, mul_one]; ring
        rw [hexp]; linarith only [sq_nonneg (u.pmf i)]
      calc (1 / (M : ℝ)) * ∑ y : Fin k × Fin k, N.pmf y * (ind y - u.pmf i) ^ 2
          ≤ (1 / (M : ℝ)) * u.pmf i := mul_le_mul_of_nonneg_left hvar_le (by positivity)
        _ = u.pmf i / (M : ℝ) := by ring
    calc ∑ i : Fin k, (1 / cardΩ) * ∑ ω : Ω, ((empDist hM_pos ω).fst.pmf i - u.pmf i) ^ 2
        ≤ ∑ i : Fin k, u.pmf i / (M : ℝ) := Finset.sum_le_sum fun i _ => hterm i
      _ = (∑ i : Fin k, u.pmf i) / (M : ℝ) := (Finset.sum_div ..).symm
      _ = 1 / (M : ℝ) := by rw [u.sum_one]
  have hE_q : (1 / cardΩ) * ∑ ω : Ω, ∑ j : Fin k, ((empDist hM_pos ω).snd.pmf j - u.pmf j) ^ 2 ≤
      1 / (M : ℝ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm (j : Fin k) :
        (1 / cardΩ) * ∑ ω : Ω, ((empDist hM_pos ω).snd.pmf j - u.pmf j) ^ 2 ≤ u.pmf j / (M : ℝ) := by
      let ind : Fin k × Fin k → ℝ := fun y => if y.2 = j then 1 else 0
      have hμ : ∑ y : Fin k × Fin k, N.pmf y * ind y = u.pmf j := by
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single j]
        · simp [ind, N, ProbDist.prod, ← Finset.sum_mul, u.sum_one]
        · intro j' _ hne; simp [ind, hne]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hemp (ω : Ω) : (empDist hM_pos ω).snd.pmf j = (1 / (M : ℝ)) * ∑ m : Fin M, ind (ω m) := by
        have h1 := empDist_expect hM_pos ω ind
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single j] at h1
        · simpa [ind, ProbDist.snd] using h1
        · intro j' _ hne; simp [ind, hne]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hvar := emp_avg_variance hM_pos N ind
      simp only [hμ, hN_prod, ← Finset.mul_sum] at hvar
      simp_rw [hemp]
      rw [hvar]
      have hvar_le : ∑ y : Fin k × Fin k, N.pmf y * (ind y - u.pmf j) ^ 2 ≤ u.pmf j := by
        have hexp : ∑ y : Fin k × Fin k, N.pmf y * (ind y - u.pmf j) ^ 2 =
            u.pmf j - (u.pmf j) ^ 2 := by
          have hsq (y : Fin k × Fin k) : N.pmf y * (ind y - u.pmf j) ^ 2 =
              N.pmf y * ind y - 2 * u.pmf j * (N.pmf y * ind y) + (u.pmf j) ^ 2 * N.pmf y := by
            dsimp [ind]; split_ifs <;> ring
          simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            hμ, N.sum_one, mul_one]; ring
        rw [hexp]; linarith only [sq_nonneg (u.pmf j)]
      calc (1 / (M : ℝ)) * ∑ y : Fin k × Fin k, N.pmf y * (ind y - u.pmf j) ^ 2
          ≤ (1 / (M : ℝ)) * u.pmf j := mul_le_mul_of_nonneg_left hvar_le (by positivity)
        _ = u.pmf j / (M : ℝ) := by ring
    calc ∑ j : Fin k, (1 / cardΩ) * ∑ ω : Ω, ((empDist hM_pos ω).snd.pmf j - u.pmf j) ^ 2
        ≤ ∑ j : Fin k, u.pmf j / (M : ℝ) := Finset.sum_le_sum fun j _ => hterm j
      _ = (∑ j : Fin k, u.pmf j) / (M : ℝ) := (Finset.sum_div ..).symm
      _ = 1 / (M : ℝ) := by rw [u.sum_one]
  -- Pointwise Frobenius bound: frobeniusSqK P̂ ≤ 2 ‖P̂ - N‖_F² + 4 ‖p̂ - u‖₂² + 4 ‖q̂ - u‖₂²
  have hfrob_pt (ω : Ω) :
      frobeniusSqK (empDist hM_pos ω) ≤
        2 * (∑ x : Fin k × Fin k, ((empDist hM_pos ω).pmf x - N.pmf x) ^ 2) +
        4 * (∑ i : Fin k, ((empDist hM_pos ω).fst.pmf i - u.pmf i) ^ 2) +
        4 * (∑ j : Fin k, ((empDist hM_pos ω).snd.pmf j - u.pmf j) ^ 2) := by
    let P := empDist hM_pos ω
    have hq2 : ∑ j : Fin k, (P.snd.pmf j) ^ 2 ≤ 1 := by
      calc ∑ j : Fin k, (P.snd.pmf j) ^ 2 ≤ ∑ j : Fin k, P.snd.pmf j :=
            Finset.sum_le_sum fun j _ => by
              have hle : P.snd.pmf j ≤ 1 := by
                calc P.snd.pmf j ≤ ∑ j' : Fin k, P.snd.pmf j' :=
                      Finset.single_le_sum (fun j' _ => P.snd.nonneg j') (Finset.mem_univ j)
                  _ = 1 := P.snd.sum_one
              nlinarith [P.snd.nonneg j]
        _ = 1 := P.snd.sum_one
    have hu2 : ∑ i : Fin k, (u.pmf i) ^ 2 ≤ 1 := by
      calc ∑ i : Fin k, (u.pmf i) ^ 2 ≤ ∑ i : Fin k, u.pmf i :=
            Finset.sum_le_sum fun i _ => by
              have hle : u.pmf i ≤ 1 := by
                calc u.pmf i ≤ ∑ i' : Fin k, u.pmf i' :=
                      Finset.single_le_sum (fun i' _ => u.nonneg i') (Finset.mem_univ i)
                  _ = 1 := u.sum_one
              nlinarith [u.nonneg i]
        _ = 1 := u.sum_one
    have h1 : frobeniusSqK P ≤
        2 * (∑ x : Fin k × Fin k, (P.pmf x - N.pmf x) ^ 2) +
        2 * ∑ x : Fin k × Fin k, ((P.fst.prod P.snd).pmf x - N.pmf x) ^ 2 := by
      unfold frobeniusSqK covMatrix
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => by nlinarith [sq_nonneg ((P.pmf x - N.pmf x) + ((P.fst.prod P.snd).pmf x - N.pmf x))]
    have h2 : ∑ x : Fin k × Fin k, ((P.fst.prod P.snd).pmf x - N.pmf x) ^ 2 ≤
        2 * (∑ i : Fin k, (P.fst.pmf i - u.pmf i) ^ 2) +
        2 * (∑ j : Fin k, (P.snd.pmf j - u.pmf j) ^ 2) := by
      rw [Fintype.sum_prod_type]
      calc ∑ i : Fin k, ∑ j : Fin k, (P.fst.pmf i * P.snd.pmf j - u.pmf i * u.pmf j) ^ 2
          ≤ ∑ i : Fin k, ∑ j : Fin k,
              (2 * ((P.fst.pmf i - u.pmf i) ^ 2 * (P.snd.pmf j) ^ 2) +
               2 * ((u.pmf i) ^ 2 * (P.snd.pmf j - u.pmf j) ^ 2)) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have hid : P.fst.pmf i * P.snd.pmf j - u.pmf i * u.pmf j =
                (P.fst.pmf i - u.pmf i) * P.snd.pmf j + u.pmf i * (P.snd.pmf j - u.pmf j) := by ring
            rw [hid]; nlinarith [sq_nonneg ((P.fst.pmf i - u.pmf i) * P.snd.pmf j - u.pmf i * (P.snd.pmf j - u.pmf j))]
        _ = 2 * (∑ i : Fin k, (P.fst.pmf i - u.pmf i) ^ 2) * (∑ j : Fin k, (P.snd.pmf j) ^ 2) +
            2 * (∑ i : Fin k, (u.pmf i) ^ 2) * (∑ j : Fin k, (P.snd.pmf j - u.pmf j) ^ 2) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring
        _ ≤ 2 * (∑ i : Fin k, (P.fst.pmf i - u.pmf i) ^ 2) * 1 +
            2 * 1 * (∑ j : Fin k, (P.snd.pmf j - u.pmf j) ^ 2) := by
            have hn1 : 0 ≤ ∑ i : Fin k, (P.fst.pmf i - u.pmf i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
            have hn2 : 0 ≤ ∑ j : Fin k, (P.snd.pmf j - u.pmf j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
            nlinarith
        _ = _ := by ring
    linarith
  have hE_frob : (1 / cardΩ) * ∑ ω : Ω, frobeniusSqK (empDist hM_pos ω) ≤ 10 / (M : ℝ) := by
    have hsum := Finset.sum_le_sum fun ω (_ : ω ∈ Finset.univ) => hfrob_pt ω
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / cardΩ)
    have hlin : (1 / cardΩ) * (2 * ∑ ω : Ω, ∑ x : Fin k × Fin k, ((empDist hM_pos ω).pmf x - N.pmf x) ^ 2 +
        4 * ∑ ω : Ω, ∑ i : Fin k, ((empDist hM_pos ω).fst.pmf i - u.pmf i) ^ 2 +
        4 * ∑ ω : Ω, ∑ j : Fin k, ((empDist hM_pos ω).snd.pmf j - u.pmf j) ^ 2) =
      2 * ((1 / cardΩ) * ∑ ω : Ω, ∑ x : Fin k × Fin k, ((empDist hM_pos ω).pmf x - N.pmf x) ^ 2) +
      4 * ((1 / cardΩ) * ∑ ω : Ω, ∑ i : Fin k, ((empDist hM_pos ω).fst.pmf i - u.pmf i) ^ 2) +
      4 * ((1 / cardΩ) * ∑ ω : Ω, ∑ j : Fin k, ((empDist hM_pos ω).snd.pmf j - u.pmf j) ^ 2) := by ring
    have h10 : 2 * (1 / (M : ℝ)) + 4 * (1 / (M : ℝ)) + 4 * (1 / (M : ℝ)) = 10 / (M : ℝ) := by ring
    linarith only [hmul, hlin, hE_P, hE_p, hE_q, h10]
  -- Conditioning on G (|G| ≥ cardΩ / 2): avg over G is ≤ 20 / M < 660 / (k F), hence R(k, α) ≤ 660 / (k F)
  have hR_ub : variationalK k α ≤ 660 / ((k : ℝ) * F) := by
    have hsumG : ∑ ω ∈ G, frobeniusSqK (empDist hM_pos ω) ≤ cardΩ * (10 / (M : ℝ)) := by
      have hsub : ∑ ω ∈ G, frobeniusSqK (empDist hM_pos ω) ≤ ∑ ω : Ω, frobeniusSqK (empDist hM_pos ω) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G) (fun ω _ _ => frobeniusSqK_nonneg _)
      have h1 := (mul_le_mul_iff_right₀ hcardΩ_pos).mpr hE_frob
      have h2 : cardΩ * ((1 / cardΩ) * ∑ ω : Ω, frobeniusSqK (empDist hM_pos ω)) =
          ∑ ω : Ω, frobeniusSqK (empDist hM_pos ω) := by field_simp [hcardΩ_pos.ne']
      linarith
    -- There exists ω ∈ G with frobeniusSqK (empDist ω) ≤ 20 / M
    have hex : ∃ ω ∈ G, frobeniusSqK (empDist hM_pos ω) ≤ 20 / (M : ℝ) := by
      by_contra hall; push Not at hall
      have hgt : (G.card : ℝ) * (20 / (M : ℝ)) < ∑ ω ∈ G, frobeniusSqK (empDist hM_pos ω) := by
        calc (G.card : ℝ) * (20 / (M : ℝ))
            = ∑ _ω ∈ G, (20 / (M : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ < ∑ ω ∈ G, frobeniusSqK (empDist hM_pos ω) := Finset.sum_lt_sum_of_nonempty hG_ne hall
      have hG20 : cardΩ * (10 / (M : ℝ)) ≤ (G.card : ℝ) * (20 / (M : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_right hG_card (show (0 : ℝ) ≤ 20 / (M : ℝ) by positivity)
        have h2 : cardΩ / 2 * (20 / (M : ℝ)) = cardΩ * (10 / (M : ℝ)) := by ring
        linarith only [h1, h2]
      linarith
    obtain ⟨ω, hωG, hω_le⟩ := hex
    have hω_alt : AlternativeK k α (empDist hM_pos ω) := (Finset.mem_filter.mp hωG).2
    have hR_le : variationalK k α ≤ frobeniusSqK (empDist hM_pos ω) := by
      unfold variationalK
      refine csInf_le ⟨0, ?_⟩ ⟨empDist hM_pos ω, hω_alt, rfl⟩
      rintro _ ⟨Q, _, rfl⟩; exact frobeniusSqK_nonneg Q
    have h20 : 20 / (M : ℝ) ≤ 660 / ((k : ℝ) * F) := by
      rw [div_le_div_iff₀ hMR (by positivity)]
      linarith [hM_gt]
    exact hR_le.trans (hω_le.trans h20)
  -- Step 2b: SI converse via Lemma 1 averaged over G
  refine ⟨hk14400, hR_ub, ?_⟩
  intro n ε hε0 hε1 U Z _ _ proto hsol
  -- For any f ∈ [0, 1]^{k × k}, E_G[⟨P̂ - N, f⟩²] ≤ 1 / (2 M)
  have hinner_G (f : Fin k × Fin k → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
      (1 / (G.card : ℝ)) * ∑ ω ∈ G, (∑ x : Fin k × Fin k, ((empDist hM_pos ω).pmf x - N.pmf x) * f x) ^ 2 ≤
        1 / (2 * (M : ℝ)) := by
    let μ : ℝ := ∑ x : Fin k × Fin k, N.pmf x * f x
    have hμ_bd : 0 ≤ μ ∧ μ ≤ 1 := by
      constructor
      · exact Finset.sum_nonneg fun x _ => mul_nonneg (N.nonneg x) (hf x).1
      · calc μ ≤ ∑ x, N.pmf x * 1 := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf x).2 (N.nonneg x)
          _ = 1 := by simp [N.sum_one]
    have hdiff_eq (ω : Ω) :
        ∑ x : Fin k × Fin k, ((empDist hM_pos ω).pmf x - N.pmf x) * f x =
          (1 / (M : ℝ)) * (∑ m : Fin M, f (ω m)) - μ := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, empDist_expect]; rfl
    have hvar_all := emp_avg_variance hM_pos N f
    simp only [hN_prod, ← Finset.mul_sum] at hvar_all
    have hvar_le : ∑ x : Fin k × Fin k, N.pmf x * (f x - μ) ^ 2 ≤ 1 / 4 := by
      -- Var(f) ≤ 1/4 for f ∈ [0, 1] since E[(f - μ)²] = E[(f - 1/2)²] - (μ - 1/2)² ≤ 1/4
      have h1 : ∑ x : Fin k × Fin k, N.pmf x * (f x - μ) ^ 2 ≤
          ∑ x : Fin k × Fin k, N.pmf x * (f x - 1 / 2) ^ 2 := by
        have hid (x : Fin k × Fin k) :
            N.pmf x * (f x - 1 / 2) ^ 2 - N.pmf x * (f x - μ) ^ 2 =
              2 * (μ - 1 / 2) * (N.pmf x * f x - μ * N.pmf x) + (μ - 1 / 2) ^ 2 * N.pmf x := by ring
        have hsum_diff : (∑ x, N.pmf x * (f x - 1 / 2) ^ 2) - (∑ x, N.pmf x * (f x - μ) ^ 2) =
            (μ - 1 / 2) ^ 2 := by
          rw [← Finset.sum_sub_distrib]
          simp_rw [hid, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
            ← Finset.mul_sum, N.sum_one, mul_one]
          change 2 * (μ - 1 / 2) * (μ - μ) + (μ - 1 / 2) ^ 2 = (μ - 1 / 2) ^ 2; ring
        nlinarith [sq_nonneg (μ - 1 / 2)]
      have h2 : ∑ x : Fin k × Fin k, N.pmf x * (f x - 1 / 2) ^ 2 ≤ 1 / 4 := by
        calc ∑ x, N.pmf x * (f x - 1 / 2) ^ 2
            ≤ ∑ x, N.pmf x * (1 / 4) := Finset.sum_le_sum fun x _ =>
              mul_le_mul_of_nonneg_left (by nlinarith [(hf x).1, (hf x).2]) (N.nonneg x)
          _ = 1 / 4 := by rw [← Finset.sum_mul, N.sum_one, one_mul]
      exact h1.trans h2
    have hsum_all : (1 / cardΩ) * ∑ ω : Ω, (∑ x : Fin k × Fin k, ((empDist hM_pos ω).pmf x - N.pmf x) * f x) ^ 2 ≤
        1 / (4 * (M : ℝ)) := by
      simp_rw [hdiff_eq]
      rw [hvar_all]
      calc (1 / (M : ℝ)) * _ ≤ (1 / (M : ℝ)) * (1 / 4) := mul_le_mul_of_nonneg_left hvar_le (by positivity)
        _ = 1 / (4 * (M : ℝ)) := by ring
    have hsub : ∑ ω ∈ G, (∑ x : Fin k × Fin k, ((empDist hM_pos ω).pmf x - N.pmf x) * f x) ^ 2 ≤
        ∑ ω : Ω, (∑ x : Fin k × Fin k, ((empDist hM_pos ω).pmf x - N.pmf x) * f x) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G) (fun _ _ _ => sq_nonneg _)
    have htot_le : ∑ ω ∈ G, (∑ x : Fin k × Fin k, ((empDist hM_pos ω).pmf x - N.pmf x) * f x) ^ 2 ≤
        cardΩ / (4 * (M : ℝ)) := by
      have h1 := (mul_le_mul_iff_right₀ hcardΩ_pos).mpr hsum_all
      have h2 : cardΩ * ((1 / cardΩ) * ∑ ω : Ω, (∑ x : Fin k × Fin k, ((empDist hM_pos ω).pmf x - N.pmf x) * f x) ^ 2) =
          ∑ ω : Ω, (∑ x : Fin k × Fin k, ((empDist hM_pos ω).pmf x - N.pmf x) * f x) ^ 2 := by
        field_simp [hcardΩ_pos.ne']
      linarith [show cardΩ * (1 / (4 * (M : ℝ))) = cardΩ / (4 * (M : ℝ)) by ring]
    rw [one_div_mul_eq_div, div_le_iff₀ hG_pos]
    have : cardΩ / (4 * (M : ℝ)) ≤ 1 / (2 * (M : ℝ)) * (G.card : ℝ) := by
      have := mul_le_mul_of_nonneg_left hG_card (show (0 : ℝ) ≤ 1 / (2 * (M : ℝ)) by positivity)
      linarith [show 1 / (2 * (M : ℝ)) * (cardΩ / 2) = cardΩ / (4 * (M : ℝ)) by ring]
    exact htot_le.trans this
  -- Average Lemma 1 over ω ∈ G with deterministic null N = u ⊗ u
  have havg_kl : (2 / 9 : ℝ) ≤ (Real.exp ε - 1) ^ 2 * ((n : ℝ) * (1 / (2 * (M : ℝ)))) := by
    have hsum_G : (G.card : ℝ) * (2 / 9 : ℝ) ≤
        ∑ ω ∈ G, (Real.exp ε - 1) ^ 2 *
          ∑ t : Fin n, ∑ uh : U × (Fin t.1 → Z),
            (prefixDist proto N t.1 t.2.le).pmf uh *
              ∑ z : Z, channelMinWeight hkpos (proto.channel t uh.1 uh.2) z *
                (∑ x : Fin k × Fin k, ((empDist hM_pos ω).pmf x - N.pmf x) *
                  normQuery hkpos ε (proto.channel t uh.1 uh.2) z x) ^ 2 := by
      calc (G.card : ℝ) * (2 / 9 : ℝ)
          = ∑ _ω ∈ G, (2 / 9 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun ω hω =>
            reverse_kl_chain_rule hkpos hε0 proto hsol u u (empDist hM_pos ω) (Finset.mem_filter.mp hω).2
    have hmul := mul_le_mul_of_nonneg_left hsum_G (show (0 : ℝ) ≤ 1 / (G.card : ℝ) by positivity)
    have hlhs : 1 / (G.card : ℝ) * ((G.card : ℝ) * (2 / 9 : ℝ)) = 2 / 9 := by field_simp [hG_pos.ne']
    rw [hlhs] at hmul
    refine hmul.trans ?_
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (G.card : ℝ)), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [Finset.sum_comm, Finset.mul_sum]
    calc ∑ t : Fin n, (1 / (G.card : ℝ)) * ∑ ω ∈ G, ∑ uh : U × (Fin t.1 → Z),
            (prefixDist proto N t.1 t.2.le).pmf uh *
              ∑ z : Z, channelMinWeight hkpos (proto.channel t uh.1 uh.2) z *
                (∑ x : Fin k × Fin k, ((empDist hM_pos ω).pmf x - N.pmf x) *
                  normQuery hkpos ε (proto.channel t uh.1 uh.2) z x) ^ 2
        ≤ ∑ t : Fin n, (1 / (2 * (M : ℝ))) := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          calc ∑ uh : U × (Fin t.1 → Z), (1 / (G.card : ℝ)) * ∑ ω ∈ G,
                  (prefixDist proto N t.1 t.2.le).pmf uh *
                    ∑ z : Z, channelMinWeight hkpos (proto.channel t uh.1 uh.2) z *
                      (∑ x : Fin k × Fin k, ((empDist hM_pos ω).pmf x - N.pmf x) *
                        normQuery hkpos ε (proto.channel t uh.1 uh.2) z x) ^ 2
              ≤ ∑ uh : U × (Fin t.1 → Z), (prefixDist proto N t.1 t.2.le).pmf uh * (1 / (2 * (M : ℝ))) := by
                refine Finset.sum_le_sum fun uh _ => ?_
                rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (G.card : ℝ)), mul_assoc]
                refine mul_le_mul_of_nonneg_left ?_ ((prefixDist proto N t.1 t.2.le).nonneg uh)
                rw [Finset.sum_comm, Finset.mul_sum]
                calc ∑ z : Z, (1 / (G.card : ℝ)) * ∑ ω ∈ G,
                        channelMinWeight hkpos (proto.channel t uh.1 uh.2) z *
                          (∑ x : Fin k × Fin k, ((empDist hM_pos ω).pmf x - N.pmf x) *
                            normQuery hkpos ε (proto.channel t uh.1 uh.2) z x) ^ 2
                    ≤ ∑ z : Z, channelMinWeight hkpos (proto.channel t uh.1 uh.2) z * (1 / (2 * (M : ℝ))) := by
                      refine Finset.sum_le_sum fun z _ => ?_
                      rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 / (G.card : ℝ)), mul_assoc]
                      refine mul_le_mul_of_nonneg_left ?_ (channelMinWeight_nonneg hkpos _ z)
                      exact hinner_G _ (fun x => normQuery_mem_Icc hkpos hε0 _ (proto.isLDP t uh.1 uh.2) z x)
                  _ = (∑ z : Z, channelMinWeight hkpos (proto.channel t uh.1 uh.2) z) * (1 / (2 * (M : ℝ))) :=
                      (Finset.sum_mul ..).symm
                  _ ≤ 1 * (1 / (2 * (M : ℝ))) :=
                      mul_le_mul_of_nonneg_right (sum_channelMinWeight_le_one hkpos _) (by positivity)
                  _ = 1 / (2 * (M : ℝ)) := one_mul _
            _ = (∑ uh, (prefixDist proto N t.1 t.2.le).pmf uh) * (1 / (2 * (M : ℝ))) := (Finset.sum_mul ..).symm
            _ = 1 / (2 * (M : ℝ)) := by rw [(prefixDist proto N t.1 t.2.le).sum_one, one_mul]
      _ = (n : ℝ) * (1 / (2 * (M : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Deduce 4 k F / (297 (e - 1)² ε²) ≤ n
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε0)
  have he_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)
  have hexp_le : (Real.exp ε - 1) ^ 2 ≤ (Real.exp 1 - 1) ^ 2 * ε ^ 2 := by
    have := pow_le_pow_left₀ hexp_pos.le (exp_sub_one_le_e_sub_one_mul hε0.le hε1) 2
    linarith [show ((Real.exp 1 - 1) * ε) ^ 2 = (Real.exp 1 - 1) ^ 2 * ε ^ 2 by ring]
  have h4M : 4 * (M : ℝ) / (9 * (Real.exp 1 - 1) ^ 2 * ε ^ 2) ≤ (n : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (2 / 9 : ℝ) ≤ (Real.exp 1 - 1) ^ 2 * ε ^ 2 * ((n : ℝ) / (2 * (M : ℝ))) := by
      have hnn : 0 ≤ (n : ℝ) * (1 / (2 * (M : ℝ))) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hexp_le hnn
      have hrew : (Real.exp 1 - 1) ^ 2 * ε ^ 2 * ((n : ℝ) * (1 / (2 * (M : ℝ)))) =
          (Real.exp 1 - 1) ^ 2 * ε ^ 2 * ((n : ℝ) / (2 * (M : ℝ))) := by ring
      linarith only [havg_kl, hmul, hrew]
    have h2 := (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < 18 * (M : ℝ))).mpr h1
    field_simp [hMR.ne'] at h2
    linarith
  have hstep : 4 * (k : ℝ) * F / (297 * (Real.exp 1 - 1) ^ 2 * ε ^ 2) ≤
      4 * (M : ℝ) / (9 * (Real.exp 1 - 1) ^ 2 * ε ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpos_c : 0 < (Real.exp 1 - 1) ^ 2 * ε ^ 2 := by positivity
    nlinarith [hM_gt]
  exact hstep.trans h4M

/-- **Lemma 3 (General Alphabet Form)**: Large-`F` variational upper bound and SI converse
    for any general public-coin SI `ε`-LDP protocol (arbitrary `U`, countable `Z`), obtained
    via Remark 1 (`finite_alphabet_compression`). -/
theorem large_F_upper_and_converse_general {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα6 : 1 / 6 ≤ α) (hα1 : α < 1)
    (hF100 : 100 * Real.sqrt k ≤ FParam k α) :
    14400 ≤ k ∧
    variationalK k α ≤ 660 / ((k : ℝ) * FParam k α) ∧
    ∀ {n : ℕ} {ε : ℝ} (_hε0 : 0 < ε) (_hε1 : ε ≤ 1)
      {U Z : Type} [MeasurableSpace U] [Countable Z]
      (proto : GeneralPublicCoinSIProtocol k n ε U Z),
      GeneralSolvesIndependenceTesting proto α →
      4 * (k : ℝ) * FParam k α / (297 * (Real.exp 1 - 1) ^ 2 * ε ^ 2) ≤ (n : ℝ) := by
  obtain ⟨hk14400, hR_ub, hconv⟩ := large_F_upper_and_converse hk hα6 hα1 hF100
  refine ⟨hk14400, hR_ub, ?_⟩
  intro n ε hε0 hε1 U Z _ _ proto hsol
  obtain ⟨mU, _, proto', heq⟩ := finite_alphabet_compression (by omega : 0 < k) hε0.le proto
  have hsol' : SolvesIndependenceTesting proto' α :=
    ⟨fun a b => by rw [heq]; exact hsol.1 a b, fun Q hQ => by rw [heq]; exact hsol.2 Q hQ⟩
  exact hconv hε0 hε1 proto' hsol'

end InfoTheory.PaperProofs.LdpIndependenceInteractivity
