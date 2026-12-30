import InfoTheory.PaperProofs.LdpIndependenceInteractivitySupport.Collision
import InfoTheory.PaperProofs.LdpIndependenceInteractivitySupport.SubsquareConverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Four-Swap Multivariate Leibniz Martingale Bound (Lemma 6) and SI Converse (Proposition 2)

Formalizes:
- **Lemma 6** (`multivariate_leibniz_martingale_bound` & `four_swap_contrast_bound`):
  For any public realization `u`, commuting disjoint swaps `S ⊆ Fin 4`, `θ ∈ [0, 1]^4`,
  and `ε ∈ (0, 1]`, the normalized mixed derivative martingale `M_A(r)` satisfies
  `E_θ[M_A(r)²] ≤ C_{|A|} H^{|A|} ∏_{b ∈ A} Δ_b²` with `H = 1 + n ε²`, and the
  four-swap contrast integral satisfies `|I| ≤ C_sw ∏_{b ∈ S} (√H Δ_b)`.
- **Proposition 2** (`four_swap_si_converse`):
  There exist universal constants `K₁ ≥ 10^6` and `c₃ > 0` such that for every `k ≥ K₁`,
  every feasible `α` with `F ≤ 100 √k` and `g ≤ k^{1/3}`, and every `ε ∈ (0, 1]`,
  `c₃ / (ε² R(k, α)) ≤ n` for every SI `ε`-LDP protocol solving independence testing at distance `α`.

We use the exact sign-linearized iterated 1D Mean Value Theorem (`exists_hasDerivAt_eq_slope`),
so no multivariate Lebesgue integration is needed.
-/

namespace InfoTheory.PaperProofs.LdpIndependenceInteractivity

open scoped BigOperators
open InfoTheory

/-! ### Part 1: Iterated 1D Mean Value Theorem on Hypercubes `{0, 1}^S` -/

/-- Alternating sum of `Φ : (Fin 4 → ℝ) → ℝ` over vertices `θ ∈ {0, 1}^S` (with coordinates
    outside `S` fixed to `0`). -/
noncomputable def altCubeSum (S : Finset (Fin 4)) (Φ : (Fin 4 → ℝ) → ℝ) : ℝ :=
  ∑ B ∈ S.powerset, ((-1 : ℝ) ^ B.card) * Φ (fun i => if i ∈ B then 1 else 0)

/-- Iterated 1D Mean Value Theorem on `[0, 1]^S`:
    If `dΦ : Finset (Fin 4) → (Fin 4 → ℝ) → ℝ` satisfies `dΦ ∅ = Φ` and for every `A ⊆ S` and
    `b ∈ S \ A`, `t ↦ dΦ A (Function.update θ b t)` has derivative `dΦ (insert b A) (Function.update θ b t)`
    on `[0, 1]`, then there exists `θ* : Fin 4 → ℝ` with `∀ i, θ* i ∈ [0, 1]` such that
    `|altCubeSum S Φ| = |dΦ S θ*|`. -/
lemma exists_mvt_altCubeSum (S : Finset (Fin 4)) (dΦ : Finset (Fin 4) → (Fin 4 → ℝ) → ℝ)
    (hderiv : ∀ A ⊆ S, ∀ b ∈ S, b ∉ A → ∀ (θ : Fin 4 → ℝ), (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s => dΦ A (Function.update θ b s)) (dΦ (insert b A) (Function.update θ b t)) t) :
    ∃ θ : Fin 4 → ℝ, (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) ∧
      |altCubeSum S (dΦ ∅)| = |dΦ S θ| := by
  classical
  -- Prove a stronger statement by induction on S: for any base point θ₀ ∈ [0, 1]^4
  -- (modifying only coordinates in S) and any starting derivative set A₀ disjoint from S,
  -- ∃ θ ∈ [0, 1]^4 agreeing with θ₀ outside S such that
  -- ∑ B ∈ S.powerset, (-1)^B.card * dΦ A₀ (fun i => if i ∈ B then 1 else if i ∈ S then 0 else θ₀ i)
  --   = (-1)^S.card * dΦ (S ∪ A₀) θ.
  suffices h : ∀ (T A₀ : Finset (Fin 4)), Disjoint T A₀ → T ∪ A₀ ⊆ S →
      ∀ (θ₀ : Fin 4 → ℝ), (∀ i, 0 ≤ θ₀ i ∧ θ₀ i ≤ 1) →
      ∃ θ : Fin 4 → ℝ, (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) ∧
        (∑ B ∈ T.powerset, ((-1 : ℝ) ^ B.card) *
            dΦ A₀ (fun i => if i ∈ B then 1 else if i ∈ T then 0 else θ₀ i)) =
          ((-1 : ℝ) ^ T.card) * dΦ (T ∪ A₀) θ by
    obtain ⟨θ, hθ, heq⟩ := h S ∅ (Finset.disjoint_empty_right S) (by simp) (fun _ => 0)
      (fun _ => ⟨le_rfl, zero_le_one⟩)
    refine ⟨θ, hθ, ?_⟩
    have hsum : altCubeSum S (dΦ ∅) =
        ∑ B ∈ S.powerset, ((-1 : ℝ) ^ B.card) *
          dΦ ∅ (fun i => if i ∈ B then 1 else if i ∈ S then 0 else 0) := by
      unfold altCubeSum
      refine Finset.sum_congr rfl fun B _ => ?_
      congr 2; funext i; split_ifs <;> rfl
    rw [hsum, heq, Finset.union_empty, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro A₀ _ _ θ₀ hθ₀
    exact ⟨θ₀, hθ₀, by simp⟩
  | @insert b T hbT ih =>
    intro A₀ hdisj hsub θ₀ hθ₀
    have hbA₀ : b ∉ A₀ := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self b T)
    have hdisj' : Disjoint T (insert b A₀) := by
      rw [Finset.disjoint_right]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxA
      · exact hbT
      · exact fun hxT => Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem hxT) hxA
    have hsub' : T ∪ insert b A₀ ⊆ S := by
      intro x hx; apply hsub
      simp only [Finset.mem_union, Finset.mem_insert] at hx ⊢; tauto
    -- Split (insert b T).powerset into subsets not containing b and subsets containing b
    have hsplit : ∑ B ∈ (insert b T).powerset, ((-1 : ℝ) ^ B.card) *
          dΦ A₀ (fun i => if i ∈ B then 1 else if i ∈ insert b T then 0 else θ₀ i) =
        -(∑ B ∈ T.powerset, ((-1 : ℝ) ^ B.card) *
            (dΦ A₀ (Function.update (fun i => if i ∈ B then 1 else if i ∈ T then 0 else θ₀ i) b 1) -
             dΦ A₀ (Function.update (fun i => if i ∈ B then 1 else if i ∈ T then 0 else θ₀ i) b 0))) := by
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image]
        · rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun B hB => ?_
          have hbB : b ∉ B := fun h => hbT (Finset.mem_powerset.mp hB h)
          rw [Finset.card_insert_of_notMem hbB, pow_succ]
          have hf0 : (fun i => if i ∈ B then 1 else if i ∈ insert b T then 0 else θ₀ i) =
              Function.update (fun i => if i ∈ B then 1 else if i ∈ T then 0 else θ₀ i) b 0 := by
            funext i
            by_cases hi : i = b
            · subst hi; simp [hbB]
            · simp [Function.update_of_ne hi, hi]
          have hf1 : (fun i => if i ∈ insert b B then 1 else if i ∈ insert b T then 0 else θ₀ i) =
              Function.update (fun i => if i ∈ B then 1 else if i ∈ T then 0 else θ₀ i) b 1 := by
            funext i
            by_cases hi : i = b
            · subst hi; simp
            · simp [Function.update_of_ne hi, hi]
          rw [hf0, hf1]; ring
        · intro B₁ hB₁ B₂ hB₂ heq
          have hb1 : b ∉ B₁ := fun h => hbT (Finset.mem_powerset.mp hB₁ h)
          have hb2 : b ∉ B₂ := fun h => hbT (Finset.mem_powerset.mp hB₂ h)
          have := congrArg (fun X => X.erase b) heq
          simpa [Finset.erase_insert hb1, Finset.erase_insert hb2] using this
      · rw [Finset.disjoint_left]
        intro B hB hB'
        obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hB'
        exact hbT (Finset.mem_powerset.mp hB (Finset.mem_insert_self b C))
    -- Apply 1D MVT to g(t) := ∑ B ∈ T.powerset, (-1)^B.card * dΦ A₀ (update (θ_B) b t)
    let g : ℝ → ℝ := fun t =>
      ∑ B ∈ T.powerset, ((-1 : ℝ) ^ B.card) *
        dΦ A₀ (Function.update (fun i => if i ∈ B then 1 else if i ∈ T then 0 else θ₀ i) b t)
    let g' : ℝ → ℝ := fun t =>
      ∑ B ∈ T.powerset, ((-1 : ℝ) ^ B.card) *
        dΦ (insert b A₀) (Function.update (fun i => if i ∈ B then 1 else if i ∈ T then 0 else θ₀ i) b t)
    have hA₀_sub : A₀ ⊆ S := Finset.subset_union_right.trans hsub
    have hbS : b ∈ S := hsub (Finset.mem_union_left A₀ (Finset.mem_insert_self b T))
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
      intro t ht
      refine HasDerivAt.fun_sum fun B _ => ?_
      have hθB : ∀ i, 0 ≤ (if i ∈ B then (1 : ℝ) else if i ∈ T then 0 else θ₀ i) ∧
          (if i ∈ B then (1 : ℝ) else if i ∈ T then 0 else θ₀ i) ≤ 1 := fun i => by
        split_ifs
        · exact ⟨zero_le_one, le_rfl⟩
        · exact ⟨le_rfl, zero_le_one⟩
        · exact hθ₀ i
      exact (hderiv A₀ hA₀_sub b hbS hbA₀ _ hθB t ht).const_mul _
    have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
      fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
    have hg_diff : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' t) t :=
      fun t ht => hg_deriv t (Set.Ioo_subset_Icc_self ht)
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' (by norm_num : (0 : ℝ) < 1) hg_cont hg_diff
    simp only [sub_zero, div_one] at hc_eq
    have hdiff_eq : g 1 - g 0 =
        ∑ B ∈ T.powerset, ((-1 : ℝ) ^ B.card) *
          (dΦ A₀ (Function.update (fun i => if i ∈ B then 1 else if i ∈ T then 0 else θ₀ i) b 1) -
           dΦ A₀ (Function.update (fun i => if i ∈ B then 1 else if i ∈ T then 0 else θ₀ i) b 0)) := by
      dsimp [g]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun B _ => by ring
    let θ₁ : Fin 4 → ℝ := Function.update θ₀ b c
    have hθ₁ : ∀ i, 0 ≤ θ₁ i ∧ θ₁ i ≤ 1 := fun i => by
      dsimp [θ₁]; by_cases hi : i = b
      · subst hi; simp [hc_mem.1.le, hc_mem.2.le]
      · rw [Function.update_of_ne hi]; exact hθ₀ i
    obtain ⟨θ, hθ, hih⟩ := ih (insert b A₀) hdisj' hsub' θ₁ hθ₁
    refine ⟨θ, hθ, ?_⟩
    have hg'_eq : g' c =
        ∑ B ∈ T.powerset, ((-1 : ℝ) ^ B.card) *
          dΦ (insert b A₀) (fun i => if i ∈ B then 1 else if i ∈ T then 0 else θ₁ i) := by
      dsimp [g']
      refine Finset.sum_congr rfl fun B hB => ?_
      congr 2; funext i
      by_cases hi : i = b
      · subst hi
        have hiB : i ∉ B := fun h => hbT (Finset.mem_powerset.mp hB h)
        simp [θ₁, hiB, hbT]
      · simp [θ₁, Function.update_of_ne hi]
    rw [hsplit, ← hdiff_eq, ← hc_eq, hg'_eq, hih, Finset.card_insert_of_notMem hbT, pow_succ]
    have hunion_eq : T ∪ insert b A₀ = insert b T ∪ A₀ := by
      ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    rw [hunion_eq]; ring

/-! ### Part 2: Four-Swap Interpolation Family and Martingale Bound (Lemma 6) -/

/-- A commuting 4-swap specification on `Fin k × Fin k`:
    swap 0 = `(i₁, a₁)` on rows, swap 1 = `(i₂, a₂)` on rows,
    swap 2 = `(j₁, b₁)` on cols, swap 3 = `(j₂, b₂)` on cols,
    with active subset `S ⊆ Fin 4`. -/
structure SwapConfig (k : ℕ) where
  p : ProbDist (Fin k)
  q : ProbDist (Fin k)
  S : Finset (Fin 4)
  i₁ : Fin k
  a₁ : Fin k
  i₂ : Fin k
  a₂ : Fin k
  j₁ : Fin k
  b₁ : Fin k
  j₂ : Fin k
  b₂ : Fin k
  row_disj : (0 : Fin 4) ∈ S → (1 : Fin 4) ∈ S → i₁ ≠ i₂ ∧ i₁ ≠ a₂ ∧ a₁ ≠ i₂ ∧ a₁ ≠ a₂
  col_disj : (2 : Fin 4) ∈ S → (3 : Fin 4) ∈ S → j₁ ≠ j₂ ∧ j₁ ≠ b₂ ∧ b₁ ≠ j₂ ∧ b₁ ≠ b₂

/-- Marginal difference vector `δ_b` for each swap `b : Fin 4`. -/
def SwapConfig.rowDelta {k : ℕ} (cfg : SwapConfig k) (b : Fin 2) (x : Fin k) : ℝ :=
  if b = 0 then
    if (0 : Fin 4) ∈ cfg.S then
      if cfg.i₁ = cfg.a₁ then 0
      else if x = cfg.i₁ then cfg.p.pmf cfg.a₁ - cfg.p.pmf cfg.i₁
      else if x = cfg.a₁ then cfg.p.pmf cfg.i₁ - cfg.p.pmf cfg.a₁
      else 0
    else 0
  else
    if (1 : Fin 4) ∈ cfg.S then
      if cfg.i₂ = cfg.a₂ then 0
      else if x = cfg.i₂ then cfg.p.pmf cfg.a₂ - cfg.p.pmf cfg.i₂
      else if x = cfg.a₂ then cfg.p.pmf cfg.i₂ - cfg.p.pmf cfg.a₂
      else 0
    else 0

def SwapConfig.colDelta {k : ℕ} (cfg : SwapConfig k) (b : Fin 2) (y : Fin k) : ℝ :=
  if b = 0 then
    if (2 : Fin 4) ∈ cfg.S then
      if cfg.j₁ = cfg.b₁ then 0
      else if y = cfg.j₁ then cfg.q.pmf cfg.b₁ - cfg.q.pmf cfg.j₁
      else if y = cfg.b₁ then cfg.q.pmf cfg.j₁ - cfg.q.pmf cfg.b₁
      else 0
    else 0
  else
    if (3 : Fin 4) ∈ cfg.S then
      if cfg.j₂ = cfg.b₂ then 0
      else if y = cfg.j₂ then cfg.q.pmf cfg.b₂ - cfg.q.pmf cfg.j₂
      else if y = cfg.b₂ then cfg.q.pmf cfg.j₂ - cfg.q.pmf cfg.b₂
      else 0
    else 0

/-- Swapped marginal gap `Δ_b` for `b : Fin 4`. -/
def SwapConfig.gap {k : ℕ} (cfg : SwapConfig k) (b : Fin 4) : ℝ :=
  match b.1 with
  | 0 => |cfg.p.pmf cfg.i₁ - cfg.p.pmf cfg.a₁|
  | 1 => |cfg.p.pmf cfg.i₂ - cfg.p.pmf cfg.a₂|
  | 2 => |cfg.q.pmf cfg.j₁ - cfg.q.pmf cfg.b₁|
  | _ => |cfg.q.pmf cfg.j₂ - cfg.q.pmf cfg.b₂|

lemma SwapConfig.gap_nonneg {k : ℕ} (cfg : SwapConfig k) (b : Fin 4) : 0 ≤ cfg.gap b := by
  unfold gap; split <;> exact abs_nonneg _

lemma SwapConfig.sum_rowDelta {k : ℕ} (cfg : SwapConfig k) (b : Fin 2) :
    ∑ x : Fin k, cfg.rowDelta b x = 0 := by
  unfold rowDelta
  split_ifs with hb h0 h1 h2 h3
  all_goals try simp
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ cfg.i₁),
        ← Finset.add_sum_erase (Finset.univ.erase cfg.i₁) _
          (Finset.mem_erase.mpr ⟨Ne.symm h1, Finset.mem_univ cfg.a₁⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase cfg.i₁).erase cfg.a₁,
        (if x = cfg.i₁ then cfg.p.pmf cfg.a₁ - cfg.p.pmf cfg.i₁
         else if x = cfg.a₁ then cfg.p.pmf cfg.i₁ - cfg.p.pmf cfg.a₁ else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        have hxa := (Finset.mem_erase.mp hx).1
        have hxi := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [hxi, hxa]
    rw [hrest]; simp [Ne.symm h1]
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ cfg.i₂),
        ← Finset.add_sum_erase (Finset.univ.erase cfg.i₂) _
          (Finset.mem_erase.mpr ⟨Ne.symm h3, Finset.mem_univ cfg.a₂⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase cfg.i₂).erase cfg.a₂,
        (if x = cfg.i₂ then cfg.p.pmf cfg.a₂ - cfg.p.pmf cfg.i₂
         else if x = cfg.a₂ then cfg.p.pmf cfg.i₂ - cfg.p.pmf cfg.a₂ else 0) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        have hxa := (Finset.mem_erase.mp hx).1
        have hxi := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [hxi, hxa]
    rw [hrest]; simp [Ne.symm h3]

lemma SwapConfig.sum_colDelta {k : ℕ} (cfg : SwapConfig k) (b : Fin 2) :
    ∑ y : Fin k, cfg.colDelta b y = 0 := by
  unfold colDelta
  split_ifs with hb h0 h1 h2 h3
  all_goals try simp
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ cfg.j₁),
        ← Finset.add_sum_erase (Finset.univ.erase cfg.j₁) _
          (Finset.mem_erase.mpr ⟨Ne.symm h1, Finset.mem_univ cfg.b₁⟩)]
    have hrest : ∑ y ∈ (Finset.univ.erase cfg.j₁).erase cfg.b₁,
        (if y = cfg.j₁ then cfg.q.pmf cfg.b₁ - cfg.q.pmf cfg.j₁
         else if y = cfg.b₁ then cfg.q.pmf cfg.j₁ - cfg.q.pmf cfg.b₁ else 0) = 0 :=
      Finset.sum_eq_zero fun y hy => by
        have hyb := (Finset.mem_erase.mp hy).1
        have hyj := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
        simp [hyj, hyb]
    rw [hrest]; simp [Ne.symm h1]
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ cfg.j₂),
        ← Finset.add_sum_erase (Finset.univ.erase cfg.j₂) _
          (Finset.mem_erase.mpr ⟨Ne.symm h3, Finset.mem_univ cfg.b₂⟩)]
    have hrest : ∑ y ∈ (Finset.univ.erase cfg.j₂).erase cfg.b₂,
        (if y = cfg.j₂ then cfg.q.pmf cfg.b₂ - cfg.q.pmf cfg.j₂
         else if y = cfg.b₂ then cfg.q.pmf cfg.j₂ - cfg.q.pmf cfg.b₂ else 0) = 0 :=
      Finset.sum_eq_zero fun y hy => by
        have hyb := (Finset.mem_erase.mp hy).1
        have hyj := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
        simp [hyj, hyb]
    rw [hrest]; simp [Ne.symm h3]

lemma SwapConfig.sum_abs_rowDelta_le {k : ℕ} (cfg : SwapConfig k) (b : Fin 2) :
    ∑ x : Fin k, |cfg.rowDelta b x| ≤ 2 * cfg.gap (if b = 0 then 0 else 1) := by
  fin_cases b
  · simp only [Fin.zero_eta, ↓reduceIte, rowDelta, gap]
    by_cases h0 : (0 : Fin 4) ∈ cfg.S
    · simp only [h0, ↓reduceIte]
      by_cases h1 : cfg.i₁ = cfg.a₁
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ cfg.i₁),
            ← Finset.add_sum_erase (Finset.univ.erase cfg.i₁) _
              (Finset.mem_erase.mpr ⟨Ne.symm h1, Finset.mem_univ cfg.a₁⟩)]
        have hrest : ∑ x ∈ (Finset.univ.erase cfg.i₁).erase cfg.a₁,
            |if x = cfg.i₁ then cfg.p.pmf cfg.a₁ - cfg.p.pmf cfg.i₁
             else if x = cfg.a₁ then cfg.p.pmf cfg.i₁ - cfg.p.pmf cfg.a₁ else 0| = 0 :=
          Finset.sum_eq_zero fun x hx => by
            have hxa := (Finset.mem_erase.mp hx).1
            have hxi := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            simp [hxi, hxa]
        rw [hrest]; simp [Ne.symm h1, abs_sub_comm]; linarith
    · simp [h0]
  · simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, rowDelta, gap]
    by_cases h0 : (1 : Fin 4) ∈ cfg.S
    · simp only [h0, ↓reduceIte]
      by_cases h1 : cfg.i₂ = cfg.a₂
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ cfg.i₂),
            ← Finset.add_sum_erase (Finset.univ.erase cfg.i₂) _
              (Finset.mem_erase.mpr ⟨Ne.symm h1, Finset.mem_univ cfg.a₂⟩)]
        have hrest : ∑ x ∈ (Finset.univ.erase cfg.i₂).erase cfg.a₂,
            |if x = cfg.i₂ then cfg.p.pmf cfg.a₂ - cfg.p.pmf cfg.i₂
             else if x = cfg.a₂ then cfg.p.pmf cfg.i₂ - cfg.p.pmf cfg.a₂ else 0| = 0 :=
          Finset.sum_eq_zero fun x hx => by
            have hxa := (Finset.mem_erase.mp hx).1
            have hxi := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            simp [hxi, hxa]
        rw [hrest]; simp [Ne.symm h1, abs_sub_comm]; linarith
    · simp [h0]

lemma SwapConfig.sum_abs_colDelta_le {k : ℕ} (cfg : SwapConfig k) (b : Fin 2) :
    ∑ y : Fin k, |cfg.colDelta b y| ≤ 2 * cfg.gap (if b = 0 then 2 else 3) := by
  fin_cases b
  · simp only [Fin.zero_eta, ↓reduceIte, colDelta, gap]
    by_cases h0 : (2 : Fin 4) ∈ cfg.S
    · simp only [h0, ↓reduceIte]
      by_cases h1 : cfg.j₁ = cfg.b₁
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ cfg.j₁),
            ← Finset.add_sum_erase (Finset.univ.erase cfg.j₁) _
              (Finset.mem_erase.mpr ⟨Ne.symm h1, Finset.mem_univ cfg.b₁⟩)]
        have hrest : ∑ y ∈ (Finset.univ.erase cfg.j₁).erase cfg.b₁,
            |if y = cfg.j₁ then cfg.q.pmf cfg.b₁ - cfg.q.pmf cfg.j₁
             else if y = cfg.b₁ then cfg.q.pmf cfg.j₁ - cfg.q.pmf cfg.b₁ else 0| = 0 :=
          Finset.sum_eq_zero fun y hy => by
            have hyb := (Finset.mem_erase.mp hy).1
            have hyj := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
            simp [hyj, hyb]
        rw [hrest]; simp [Ne.symm h1, abs_sub_comm]; linarith
    · simp [h0]
  · simp only [Fin.mk_one, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, colDelta, gap]
    by_cases h0 : (3 : Fin 4) ∈ cfg.S
    · simp only [h0, ↓reduceIte]
      by_cases h1 : cfg.j₂ = cfg.b₂
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ cfg.j₂),
            ← Finset.add_sum_erase (Finset.univ.erase cfg.j₂) _
              (Finset.mem_erase.mpr ⟨Ne.symm h1, Finset.mem_univ cfg.b₂⟩)]
        have hrest : ∑ y ∈ (Finset.univ.erase cfg.j₂).erase cfg.b₂,
            |if y = cfg.j₂ then cfg.q.pmf cfg.b₂ - cfg.q.pmf cfg.j₂
             else if y = cfg.b₂ then cfg.q.pmf cfg.j₂ - cfg.q.pmf cfg.b₂ else 0| = 0 :=
          Finset.sum_eq_zero fun y hy => by
            have hyb := (Finset.mem_erase.mp hy).1
            have hyj := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
            simp [hyj, hyb]
        rw [hrest]; simp [Ne.symm h1, abs_sub_comm]; linarith
    · simp [h0]

/-- Interpolated row marginal `p_θ(x)` for `θ : Fin 4 → ℝ`. -/
def SwapConfig.pTheta {k : ℕ} (cfg : SwapConfig k) (θ : Fin 4 → ℝ) (x : Fin k) : ℝ :=
  cfg.p.pmf x + θ 0 * cfg.rowDelta 0 x + θ 1 * cfg.rowDelta 1 x

/-- Interpolated column marginal `q_θ(y)` for `θ : Fin 4 → ℝ`. -/
def SwapConfig.qTheta {k : ℕ} (cfg : SwapConfig k) (θ : Fin 4 → ℝ) (y : Fin k) : ℝ :=
  cfg.q.pmf y + θ 2 * cfg.colDelta 0 y + θ 3 * cfg.colDelta 1 y

lemma SwapConfig.pTheta_nonneg {k : ℕ} (cfg : SwapConfig k) {θ : Fin 4 → ℝ}
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (x : Fin k) : 0 ≤ cfg.pTheta θ x := by
  unfold pTheta rowDelta
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  by_cases h0 : (0 : Fin 4) ∈ cfg.S <;> by_cases h1 : (1 : Fin 4) ∈ cfg.S
  · have hd := cfg.row_disj h0 h1
    simp only [h0, h1, ↓reduceIte]
    by_cases hxi : x = cfg.i₁
    · subst hxi; simp only [↓reduceIte, hd.1, hd.2.1]; split_ifs <;> nlinarith [cfg.p.nonneg cfg.i₁, cfg.p.nonneg cfg.a₁, hθ 0]
    · by_cases hxa : x = cfg.a₁
      · subst hxa; simp only [hxi, ↓reduceIte, hd.2.2.1, hd.2.2.2]; split_ifs <;> nlinarith [cfg.p.nonneg cfg.i₁, cfg.p.nonneg cfg.a₁, hθ 0]
      · simp only [hxi, hxa, ↓reduceIte, ite_self, mul_zero, add_zero]
        by_cases hxi' : x = cfg.i₂
        · subst hxi'; simp only [↓reduceIte]; split_ifs <;> nlinarith [cfg.p.nonneg cfg.i₂, cfg.p.nonneg cfg.a₂, hθ 1]
        · by_cases hxa' : x = cfg.a₂
          · subst hxa'; simp only [hxi', ↓reduceIte]; split_ifs <;> nlinarith [cfg.p.nonneg cfg.i₂, cfg.p.nonneg cfg.a₂, hθ 1]
          · simp only [hxi', hxa', ↓reduceIte, ite_self, mul_zero, add_zero]; exact cfg.p.nonneg x
  · simp only [h0, h1, ↓reduceIte, mul_zero, add_zero]
    by_cases hxi : x = cfg.i₁
    · subst hxi; simp only [↓reduceIte]; split_ifs <;> nlinarith [cfg.p.nonneg cfg.i₁, cfg.p.nonneg cfg.a₁, hθ 0]
    · by_cases hxa : x = cfg.a₁
      · subst hxa; simp only [hxi, ↓reduceIte]; split_ifs <;> nlinarith [cfg.p.nonneg cfg.i₁, cfg.p.nonneg cfg.a₁, hθ 0]
      · simp only [hxi, hxa, ↓reduceIte, ite_self, mul_zero, add_zero]; exact cfg.p.nonneg x
  · simp only [h0, h1, ↓reduceIte, mul_zero, add_zero]
    by_cases hxi' : x = cfg.i₂
    · subst hxi'; simp only [↓reduceIte]; split_ifs <;> nlinarith [cfg.p.nonneg cfg.i₂, cfg.p.nonneg cfg.a₂, hθ 1]
    · by_cases hxa' : x = cfg.a₂
      · subst hxa'; simp only [hxi', ↓reduceIte]; split_ifs <;> nlinarith [cfg.p.nonneg cfg.i₂, cfg.p.nonneg cfg.a₂, hθ 1]
      · simp only [hxi', hxa', ↓reduceIte, ite_self, mul_zero, add_zero]; exact cfg.p.nonneg x
  · simp only [h0, h1, ↓reduceIte, mul_zero, add_zero]; exact cfg.p.nonneg x

lemma SwapConfig.qTheta_nonneg {k : ℕ} (cfg : SwapConfig k) {θ : Fin 4 → ℝ}
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (y : Fin k) : 0 ≤ cfg.qTheta θ y := by
  unfold qTheta colDelta
  simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  by_cases h2 : (2 : Fin 4) ∈ cfg.S <;> by_cases h3 : (3 : Fin 4) ∈ cfg.S
  · have hd := cfg.col_disj h2 h3
    simp only [h2, h3, ↓reduceIte]
    by_cases hyj : y = cfg.j₁
    · subst hyj; simp only [↓reduceIte, hd.1, hd.2.1]; split_ifs <;> nlinarith [cfg.q.nonneg cfg.j₁, cfg.q.nonneg cfg.b₁, hθ 2]
    · by_cases hyb : y = cfg.b₁
      · subst hyb; simp only [hyj, ↓reduceIte, hd.2.2.1, hd.2.2.2]; split_ifs <;> nlinarith [cfg.q.nonneg cfg.j₁, cfg.q.nonneg cfg.b₁, hθ 2]
      · simp only [hyj, hyb, ↓reduceIte, ite_self, mul_zero, add_zero]
        by_cases hyj' : y = cfg.j₂
        · subst hyj'; simp only [↓reduceIte]; split_ifs <;> nlinarith [cfg.q.nonneg cfg.j₂, cfg.q.nonneg cfg.b₂, hθ 3]
        · by_cases hyb' : y = cfg.b₂
          · subst hyb'; simp only [hyj', ↓reduceIte]; split_ifs <;> nlinarith [cfg.q.nonneg cfg.j₂, cfg.q.nonneg cfg.b₂, hθ 3]
          · simp only [hyj', hyb', ↓reduceIte, ite_self, mul_zero, add_zero]; exact cfg.q.nonneg y
  · simp only [h2, h3, ↓reduceIte, mul_zero, add_zero]
    by_cases hyj : y = cfg.j₁
    · subst hyj; simp only [↓reduceIte]; split_ifs <;> nlinarith [cfg.q.nonneg cfg.j₁, cfg.q.nonneg cfg.b₁, hθ 2]
    · by_cases hyb : y = cfg.b₁
      · subst hyb; simp only [hyj, ↓reduceIte]; split_ifs <;> nlinarith [cfg.q.nonneg cfg.j₁, cfg.q.nonneg cfg.b₁, hθ 2]
      · simp only [hyj, hyb, ↓reduceIte, ite_self, mul_zero, add_zero]; exact cfg.q.nonneg y
  · simp only [h2, h3, ↓reduceIte, mul_zero, add_zero]
    by_cases hyj' : y = cfg.j₂
    · subst hyj'; simp only [↓reduceIte]; split_ifs <;> nlinarith [cfg.q.nonneg cfg.j₂, cfg.q.nonneg cfg.b₂, hθ 3]
    · by_cases hyb' : y = cfg.b₂
      · subst hyb'; simp only [hyj', ↓reduceIte]; split_ifs <;> nlinarith [cfg.q.nonneg cfg.j₂, cfg.q.nonneg cfg.b₂, hθ 3]
      · simp only [hyj', hyb', ↓reduceIte, ite_self, mul_zero, add_zero]; exact cfg.q.nonneg y
  · simp only [h2, h3, ↓reduceIte, mul_zero, add_zero]; exact cfg.q.nonneg y

lemma SwapConfig.sum_pTheta {k : ℕ} (cfg : SwapConfig k) (θ : Fin 4 → ℝ) :
    ∑ x : Fin k, cfg.pTheta θ x = 1 := by
  unfold pTheta
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, cfg.sum_rowDelta, mul_zero, add_zero, cfg.p.sum_one]

lemma SwapConfig.sum_qTheta {k : ℕ} (cfg : SwapConfig k) (θ : Fin 4 → ℝ) :
    ∑ y : Fin k, cfg.qTheta θ y = 1 := by
  unfold qTheta
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, cfg.sum_colDelta, mul_zero, add_zero, cfg.q.sum_one]

/-- Interpolated product distribution `N_θ = p_θ ⊗ q_θ` for `θ ∈ [0, 1]^4`. -/
def SwapConfig.distTheta {k : ℕ} (cfg : SwapConfig k) (θ : Fin 4 → ℝ)
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) : ProbDist (Fin k × Fin k) where
  pmf := fun xy => cfg.pTheta θ xy.1 * cfg.qTheta θ xy.2
  nonneg := fun xy => mul_nonneg (cfg.pTheta_nonneg hθ xy.1) (cfg.qTheta_nonneg hθ xy.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, cfg.sum_qTheta, mul_one, cfg.sum_pTheta]

/-- Mixed partial derivative `∂_A N_θ(x, y)` of the interpolated product distribution.
    Vanishes whenever `{0, 1} ⊆ A` or `{2, 3} ⊆ A`. -/
def SwapConfig.dN {k : ℕ} (cfg : SwapConfig k) (A : Finset (Fin 4)) (θ : Fin 4 → ℝ)
    (xy : Fin k × Fin k) : ℝ :=
  let rowFactor : ℝ :=
    if (0 : Fin 4) ∈ A ∧ (1 : Fin 4) ∈ A then 0
    else if (0 : Fin 4) ∈ A then cfg.rowDelta 0 xy.1
    else if (1 : Fin 4) ∈ A then cfg.rowDelta 1 xy.1
    else cfg.pTheta θ xy.1
  let colFactor : ℝ :=
    if (2 : Fin 4) ∈ A ∧ (3 : Fin 4) ∈ A then 0
    else if (2 : Fin 4) ∈ A then cfg.colDelta 0 xy.2
    else if (3 : Fin 4) ∈ A then cfg.colDelta 1 xy.2
    else cfg.qTheta θ xy.2
  rowFactor * colFactor

/-- Valid derivative subsets `B ⊆ Fin 4`: nonempty with `|B ∩ {0, 1}| ≤ 1` and `|B ∩ {2, 3}| ≤ 1`. -/
def IsValidDiffSubset (B : Finset (Fin 4)) : Prop :=
  B.Nonempty ∧ ¬ ((0 : Fin 4) ∈ B ∧ (1 : Fin 4) ∈ B) ∧ ¬ ((2 : Fin 4) ∈ B ∧ (3 : Fin 4) ∈ B)

instance : DecidablePred IsValidDiffSubset := fun B => by
  unfold IsValidDiffSubset; infer_instance

lemma SwapConfig.dN_eq_zero_of_not_valid {k : ℕ} (cfg : SwapConfig k) {B : Finset (Fin 4)}
    (hBne : B.Nonempty) (hnv : ¬ IsValidDiffSubset B) (θ : Fin 4 → ℝ) (xy : Fin k × Fin k) :
    cfg.dN B θ xy = 0 := by
  unfold IsValidDiffSubset at hnv
  have hbad : ((0 : Fin 4) ∈ B ∧ (1 : Fin 4) ∈ B) ∨ ((2 : Fin 4) ∈ B ∧ (3 : Fin 4) ∈ B) := by tauto
  unfold dN
  rcases hbad with h01 | h23
  · simp [h01]
  · simp [h23]

lemma SwapConfig.sum_dN_eq_zero {k : ℕ} (cfg : SwapConfig k) {B : Finset (Fin 4)}
    (hBne : B.Nonempty) (θ : Fin 4 → ℝ) :
    ∑ xy : Fin k × Fin k, cfg.dN B θ xy = 0 := by
  unfold dN; dsimp only
  rw [Fintype.sum_prod_type]; dsimp only
  have hfac : ∀ (r : Fin k → ℝ) (c : Fin k → ℝ),
      ∑ x : Fin k, ∑ y : Fin k, r x * c y = (∑ x : Fin k, r x) * (∑ y : Fin k, c y) := fun r c => by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hfac]
  by_cases h01 : (0 : Fin 4) ∈ B ∧ (1 : Fin 4) ∈ B
  · simp [h01]
  by_cases h23 : (2 : Fin 4) ∈ B ∧ (3 : Fin 4) ∈ B
  · simp [h23]
  by_cases h0 : (0 : Fin 4) ∈ B
  · simp [h01, h0, cfg.sum_rowDelta]
  by_cases h1 : (1 : Fin 4) ∈ B
  · simp [h01, h0, h1, cfg.sum_rowDelta]
  by_cases h2 : (2 : Fin 4) ∈ B
  · simp [h23, h2, cfg.sum_colDelta]
  by_cases h3 : (3 : Fin 4) ∈ B
  · simp [h23, h2, h3, cfg.sum_colDelta]
  exfalso
  obtain ⟨b, hb⟩ := hBne
  fin_cases b <;> contradiction

lemma SwapConfig.l1_dN_le {k : ℕ} (cfg : SwapConfig k) {B : Finset (Fin 4)}
    (hB : IsValidDiffSubset B) {θ : Fin 4 → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) :
    ∑ xy : Fin k × Fin k, |cfg.dN B θ xy| ≤ (2 : ℝ) ^ B.card * ∏ b ∈ B, cfg.gap b := by
  unfold dN; dsimp only
  rw [Fintype.sum_prod_type]; dsimp only
  have hfac : ∀ (r : Fin k → ℝ) (c : Fin k → ℝ),
      ∑ x : Fin k, ∑ y : Fin k, |r x * c y| = (∑ x : Fin k, |r x|) * (∑ y : Fin k, |c y|) := fun r c => by
    simp_rw [abs_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hfac]
  have hp_l1 : ∑ x : Fin k, |cfg.pTheta θ x| = 1 := by
    rw [Finset.sum_congr rfl fun x _ => abs_of_nonneg (cfg.pTheta_nonneg hθ x), cfg.sum_pTheta]
  have hq_l1 : ∑ y : Fin k, |cfg.qTheta θ y| = 1 := by
    rw [Finset.sum_congr rfl fun y _ => abs_of_nonneg (cfg.qTheta_nonneg hθ y), cfg.sum_qTheta]
  have h01 : ¬ ((0 : Fin 4) ∈ B ∧ (1 : Fin 4) ∈ B) := hB.2.1
  have h23 : ¬ ((2 : Fin 4) ∈ B ∧ (3 : Fin 4) ∈ B) := hB.2.2
  simp only [h01, h23, ↓reduceIte]
  -- Case split on which elements of {0,1} and {2,3} belong to B (at most 8 valid subsets)
  by_cases h0 : (0 : Fin 4) ∈ B <;> by_cases h1 : (1 : Fin 4) ∈ B <;>
    by_cases h2 : (2 : Fin 4) ∈ B <;> by_cases h3 : (3 : Fin 4) ∈ B
  all_goals try (exfalso; tauto)
  all_goals simp only [h0, h1, h2, h3, ↓reduceIte, hp_l1, hq_l1, one_mul, mul_one]
  · -- {0, 2}
    have hBeq : B = {0, 2} := by ext b; fin_cases b <;> simp [h0, h1, h2, h3]
    rw [hBeq]; simp only [Finset.card_pair (by decide : (0 : Fin 4) ≠ 2),
      Finset.prod_pair (by decide : (0 : Fin 4) ≠ 2)]
    have ha := cfg.sum_abs_rowDelta_le 0; have hb := cfg.sum_abs_colDelta_le 0
    simp only [↓reduceIte] at ha hb
    nlinarith [mul_le_mul ha hb (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by linarith [cfg.gap_nonneg 0])]
  · -- {0, 3}
    have hBeq : B = {0, 3} := by ext b; fin_cases b <;> simp [h0, h1, h2, h3]
    rw [hBeq]; simp only [Finset.card_pair (by decide : (0 : Fin 4) ≠ 3),
      Finset.prod_pair (by decide : (0 : Fin 4) ≠ 3)]
    have ha := cfg.sum_abs_rowDelta_le 0; have hb := cfg.sum_abs_colDelta_le 1
    simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at ha hb
    nlinarith [mul_le_mul ha hb (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by linarith [cfg.gap_nonneg 0])]
  · -- {0}
    have hBeq : B = {0} := by ext b; fin_cases b <;> simp [h0, h1, h2, h3]
    rw [hBeq]; simp only [Finset.card_singleton, pow_one, Finset.prod_singleton]
    simpa using cfg.sum_abs_rowDelta_le 0
  · -- {1, 2}
    have hBeq : B = {1, 2} := by ext b; fin_cases b <;> simp [h0, h1, h2, h3]
    rw [hBeq]; simp only [Finset.card_pair (by decide : (1 : Fin 4) ≠ 2),
      Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2)]
    have ha := cfg.sum_abs_rowDelta_le 1; have hb := cfg.sum_abs_colDelta_le 0
    simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at ha hb
    nlinarith [mul_le_mul ha hb (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by linarith [cfg.gap_nonneg 1])]
  · -- {1, 3}
    have hBeq : B = {1, 3} := by ext b; fin_cases b <;> simp [h0, h1, h2, h3]
    rw [hBeq]; simp only [Finset.card_pair (by decide : (1 : Fin 4) ≠ 3),
      Finset.prod_pair (by decide : (1 : Fin 4) ≠ 3)]
    have ha := cfg.sum_abs_rowDelta_le 1; have hb := cfg.sum_abs_colDelta_le 1
    simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at ha hb
    nlinarith [mul_le_mul ha hb (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by linarith [cfg.gap_nonneg 1])]
  · -- {1}
    have hBeq : B = {1} := by ext b; fin_cases b <;> simp [h0, h1, h2, h3]
    rw [hBeq]; simp only [Finset.card_singleton, pow_one, Finset.prod_singleton]
    simpa using cfg.sum_abs_rowDelta_le 1
  · -- {2}
    have hBeq : B = {2} := by ext b; fin_cases b <;> simp [h0, h1, h2, h3]
    rw [hBeq]; simp only [Finset.card_singleton, pow_one, Finset.prod_singleton]
    simpa using cfg.sum_abs_colDelta_le 0
  · -- {3}
    have hBeq : B = {3} := by ext b; fin_cases b <;> simp [h0, h1, h2, h3]
    rw [hBeq]; simp only [Finset.card_singleton, pow_one, Finset.prod_singleton]
    simpa using cfg.sum_abs_colDelta_le 1
  · -- ∅ impossible
    exfalso; obtain ⟨b, hb⟩ := hB.1; fin_cases b <;> contradiction

lemma SwapConfig.hasDerivAt_dN {k : ℕ} (cfg : SwapConfig k) (A : Finset (Fin 4))
    (b : Fin 4) (hb : b ∉ A) (θ : Fin 4 → ℝ) (xy : Fin k × Fin k) (t : ℝ) :
    HasDerivAt (fun s => cfg.dN A (Function.update θ b s) xy)
      (cfg.dN (insert b A) (Function.update θ b t) xy) t := by
  fin_cases b
  · -- b = 0
    change HasDerivAt (fun s => cfg.dN A (Function.update θ 0 s) xy)
      (cfg.dN (insert 0 A) (Function.update θ 0 t) xy) t
    unfold dN pTheta qTheta
    have h0A : (0 : Fin 4) ∉ A := hb
    have h01 : ¬ ((0 : Fin 4) ∈ A ∧ (1 : Fin 4) ∈ A) := fun h => h0A h.1
    simp only [h0A, h01, ↓reduceIte, Finset.mem_insert, true_or, true_and,
      show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide,
      false_or, Function.update_self,
      Function.update_of_ne (show (1 : Fin 4) ≠ 0 by decide),
      Function.update_of_ne (show (2 : Fin 4) ≠ 0 by decide),
      Function.update_of_ne (show (3 : Fin 4) ≠ 0 by decide)]
    by_cases h1 : (1 : Fin 4) ∈ A
    · simp only [h1, ↓reduceIte, zero_mul]
      exact hasDerivAt_const t _
    · simp only [h1, ↓reduceIte]
      have hd1 : HasDerivAt (fun s => cfg.p.pmf xy.1 + s * cfg.rowDelta 0 xy.1 + θ 1 * cfg.rowDelta 1 xy.1)
          (cfg.rowDelta 0 xy.1) t := by
        have h1' : HasDerivAt (fun s : ℝ => s * cfg.rowDelta 0 xy.1) (1 * cfg.rowDelta 0 xy.1) t :=
          (hasDerivAt_id t).mul_const (cfg.rowDelta 0 xy.1)
        have h2' : HasDerivAt (fun s : ℝ => cfg.p.pmf xy.1 + s * cfg.rowDelta 0 xy.1) (cfg.rowDelta 0 xy.1) t := by
          simpa using h1'.const_add (cfg.p.pmf xy.1)
        exact h2'.add_const (θ 1 * cfg.rowDelta 1 xy.1)
      exact hd1.mul_const _
  · -- b = 1
    change HasDerivAt (fun s => cfg.dN A (Function.update θ 1 s) xy)
      (cfg.dN (insert 1 A) (Function.update θ 1 t) xy) t
    unfold dN pTheta qTheta
    have h1A : (1 : Fin 4) ∉ A := hb
    have h01 : ¬ ((0 : Fin 4) ∈ A ∧ (1 : Fin 4) ∈ A) := fun h => h1A h.2
    simp only [h1A, h01, ↓reduceIte, Finset.mem_insert, true_or, and_true,
      show (0 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 1 by decide,
      false_or, Function.update_self,
      Function.update_of_ne (show (0 : Fin 4) ≠ 1 by decide),
      Function.update_of_ne (show (2 : Fin 4) ≠ 1 by decide),
      Function.update_of_ne (show (3 : Fin 4) ≠ 1 by decide)]
    by_cases h0 : (0 : Fin 4) ∈ A
    · simp only [h0, ↓reduceIte, zero_mul]
      exact hasDerivAt_const t _
    · simp only [h0, ↓reduceIte]
      have hd1 : HasDerivAt (fun s => cfg.p.pmf xy.1 + θ 0 * cfg.rowDelta 0 xy.1 + s * cfg.rowDelta 1 xy.1)
          (cfg.rowDelta 1 xy.1) t := by
        have h1' : HasDerivAt (fun s : ℝ => s * cfg.rowDelta 1 xy.1) (1 * cfg.rowDelta 1 xy.1) t :=
          (hasDerivAt_id t).mul_const (cfg.rowDelta 1 xy.1)
        simpa using h1'.const_add (cfg.p.pmf xy.1 + θ 0 * cfg.rowDelta 0 xy.1)
      exact hd1.mul_const _
  · -- b = 2
    change HasDerivAt (fun s => cfg.dN A (Function.update θ 2 s) xy)
      (cfg.dN (insert 2 A) (Function.update θ 2 t) xy) t
    unfold dN pTheta qTheta
    have h2A : (2 : Fin 4) ∉ A := hb
    have h23 : ¬ ((2 : Fin 4) ∈ A ∧ (3 : Fin 4) ∈ A) := fun h => h2A h.1
    simp only [h2A, h23, ↓reduceIte, Finset.mem_insert, true_or, true_and,
      show (0 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 2 by decide, show (3 : Fin 4) ≠ 2 by decide,
      false_or, Function.update_self,
      Function.update_of_ne (show (0 : Fin 4) ≠ 2 by decide),
      Function.update_of_ne (show (1 : Fin 4) ≠ 2 by decide),
      Function.update_of_ne (show (3 : Fin 4) ≠ 2 by decide)]
    by_cases h3 : (3 : Fin 4) ∈ A
    · simp only [h3, ↓reduceIte, mul_zero]
      exact hasDerivAt_const t _
    · simp only [h3, ↓reduceIte]
      have hd1 : HasDerivAt (fun s => cfg.q.pmf xy.2 + s * cfg.colDelta 0 xy.2 + θ 3 * cfg.colDelta 1 xy.2)
          (cfg.colDelta 0 xy.2) t := by
        have h1' : HasDerivAt (fun s : ℝ => s * cfg.colDelta 0 xy.2) (1 * cfg.colDelta 0 xy.2) t :=
          (hasDerivAt_id t).mul_const (cfg.colDelta 0 xy.2)
        have h2' : HasDerivAt (fun s : ℝ => cfg.q.pmf xy.2 + s * cfg.colDelta 0 xy.2) (cfg.colDelta 0 xy.2) t := by
          simpa using h1'.const_add (cfg.q.pmf xy.2)
        exact h2'.add_const (θ 3 * cfg.colDelta 1 xy.2)
      exact hd1.const_mul _
  · -- b = 3
    change HasDerivAt (fun s => cfg.dN A (Function.update θ 3 s) xy)
      (cfg.dN (insert 3 A) (Function.update θ 3 t) xy) t
    unfold dN pTheta qTheta
    have h3A : (3 : Fin 4) ∉ A := hb
    have h23 : ¬ ((2 : Fin 4) ∈ A ∧ (3 : Fin 4) ∈ A) := fun h => h3A h.2
    simp only [h3A, h23, ↓reduceIte, Finset.mem_insert, true_or, and_true,
      show (0 : Fin 4) ≠ 3 by decide, show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide,
      false_or, Function.update_self,
      Function.update_of_ne (show (0 : Fin 4) ≠ 3 by decide),
      Function.update_of_ne (show (1 : Fin 4) ≠ 3 by decide),
      Function.update_of_ne (show (2 : Fin 4) ≠ 3 by decide)]
    by_cases h2 : (2 : Fin 4) ∈ A
    · simp only [h2, ↓reduceIte, mul_zero]
      exact hasDerivAt_const t _
    · simp only [h2, ↓reduceIte]
      have hd1 : HasDerivAt (fun s => cfg.q.pmf xy.2 + θ 2 * cfg.colDelta 0 xy.2 + s * cfg.colDelta 1 xy.2)
          (cfg.colDelta 1 xy.2) t := by
        have h1' : HasDerivAt (fun s : ℝ => s * cfg.colDelta 1 xy.2) (1 * cfg.colDelta 1 xy.2) t :=
          (hasDerivAt_id t).mul_const (cfg.colDelta 1 xy.2)
        simpa using h1'.const_add (cfg.q.pmf xy.2 + θ 2 * cfg.colDelta 0 xy.2)
      exact hd1.const_mul _

/-! ### Recursive Leibniz Derivatives of `prefixProb` and Martingale `L²` Bound -/

/-- One-step derivative `∂_B p_r(z_r | z_{<r}; θ)`. -/
def dStep {k n : ℕ} {ε : ℝ} {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z) (cfg : SwapConfig k) (u : U)
    (t : Fin n) (hist : Fin t.1 → Z) (B : Finset (Fin 4)) (θ : Fin 4 → ℝ) (z : Z) : ℝ :=
  ∑ xy : Fin k × Fin k, cfg.dN B θ xy * (proto.channel t u hist).trans xy z

/-- Recursive mixed derivative `∂_A P_θ(z_{1:r})` defined directly via the Leibniz product rule. -/
def dPrefixProb {k n : ℕ} {ε : ℝ} {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z) (cfg : SwapConfig k) (u : U) :
    ∀ (r : ℕ) (_hr : r ≤ n) (A : Finset (Fin 4)) (θ : Fin 4 → ℝ), (Fin r → Z) → ℝ
  | 0, _, A, _, _ => if A = ∅ then 1 else 0
  | r + 1, hr, A, θ, z =>
      let hist : Fin r → Z := fun i => z ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      let z_last : Z := z ⟨r, Nat.lt_succ_self r⟩
      ∑ B ∈ A.powerset,
        dPrefixProb proto cfg u r (Nat.le_of_succ_le hr) (A \ B) θ hist *
          dStep proto cfg u ⟨r, hr⟩ hist B θ z_last

lemma dPrefixProb_empty {k n : ℕ} {ε : ℝ} {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z) (cfg : SwapConfig k) (u : U)
    (θ : Fin 4 → ℝ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) :
    ∀ (r : ℕ) (hr : r ≤ n) (z : Fin r → Z),
      dPrefixProb proto cfg u r hr ∅ θ z = prefixProb proto (cfg.distTheta θ hθ) u r hr z
  | 0, _, _ => by simp [dPrefixProb, prefixProb]
  | r + 1, hr, z => by
      simp only [dPrefixProb, Finset.powerset_empty, Finset.sum_singleton, Finset.empty_sdiff,
        prefixProb]
      rw [dPrefixProb_empty proto cfg u θ hθ r (Nat.le_of_succ_le hr)]
      congr 1

lemma hasDerivAt_dPrefixProb {k n : ℕ} {ε : ℝ} {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z) (cfg : SwapConfig k) (u : U) :
    ∀ (r : ℕ) (hr : r ≤ n) (A : Finset (Fin 4)) (b : Fin 4), b ∉ A →
      ∀ (θ : Fin 4 → ℝ) (z : Fin r → Z) (t : ℝ),
        HasDerivAt (fun s => dPrefixProb proto cfg u r hr A (Function.update θ b s) z)
          (dPrefixProb proto cfg u r hr (insert b A) (Function.update θ b t) z) t
  | 0, _, A, b, _, _, _, t => by
      simp only [dPrefixProb, Finset.insert_ne_empty, ↓reduceIte]
      exact hasDerivAt_const t _
  | r + 1, hr, A, b, hbA, θ, z, t => by
      let hist : Fin r → Z := fun i => z ⟨i.1, Nat.lt_succ_of_lt i.2⟩
      let z_last : Z := z ⟨r, Nat.lt_succ_self r⟩
      have hterm : ∀ B ∈ A.powerset,
          HasDerivAt
            (fun s => dPrefixProb proto cfg u r (Nat.le_of_succ_le hr) (A \ B) (Function.update θ b s) hist *
              dStep proto cfg u ⟨r, hr⟩ hist B (Function.update θ b s) z_last)
            (dPrefixProb proto cfg u r (Nat.le_of_succ_le hr) (insert b (A \ B)) (Function.update θ b t) hist *
              dStep proto cfg u ⟨r, hr⟩ hist B (Function.update θ b t) z_last +
             dPrefixProb proto cfg u r (Nat.le_of_succ_le hr) (A \ B) (Function.update θ b t) hist *
              dStep proto cfg u ⟨r, hr⟩ hist (insert b B) (Function.update θ b t) z_last) t := by
        intro B hB
        have hbB : b ∉ B := fun h => hbA (Finset.mem_powerset.mp hB h)
        have hbAB : b ∉ A \ B := fun h => hbA (Finset.mem_sdiff.mp h).1
        have hd1 := hasDerivAt_dPrefixProb proto cfg u r (Nat.le_of_succ_le hr) (A \ B) b hbAB θ hist t
        have hd2 : HasDerivAt (fun s => dStep proto cfg u ⟨r, hr⟩ hist B (Function.update θ b s) z_last)
            (dStep proto cfg u ⟨r, hr⟩ hist (insert b B) (Function.update θ b t) z_last) t := by
          unfold dStep
          exact HasDerivAt.fun_sum fun xy _ => (cfg.hasDerivAt_dN B b hbB θ xy t).mul_const _
        exact hd1.mul hd2
      have hsum := HasDerivAt.fun_sum hterm
      -- Rewrite the RHS sum over A.powerset as the sum over (insert b A).powerset
      have hrhs : (∑ B ∈ A.powerset,
            (dPrefixProb proto cfg u r (Nat.le_of_succ_le hr) (insert b (A \ B)) (Function.update θ b t) hist *
              dStep proto cfg u ⟨r, hr⟩ hist B (Function.update θ b t) z_last +
             dPrefixProb proto cfg u r (Nat.le_of_succ_le hr) (A \ B) (Function.update θ b t) hist *
              dStep proto cfg u ⟨r, hr⟩ hist (insert b B) (Function.update θ b t) z_last)) =
          dPrefixProb proto cfg u (r + 1) hr (insert b A) (Function.update θ b t) z := by
        simp only [dPrefixProb, Finset.powerset_insert]
        rw [Finset.sum_add_distrib, Finset.sum_union]
        · congr 1
          · refine Finset.sum_congr rfl fun B hB => ?_
            have hbB : b ∉ B := fun h => hbA (Finset.mem_powerset.mp hB h)
            have heq : insert b (A \ B) = insert b A \ B := by
              ext x; simp only [Finset.mem_insert, Finset.mem_sdiff]
              constructor
              · rintro (rfl | ⟨hxA, hxB⟩)
                · exact ⟨Or.inl rfl, hbB⟩
                · exact ⟨Or.inr hxA, hxB⟩
              · rintro ⟨rfl | hxA, hxB⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hxA, hxB⟩
            rw [heq]
          · rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun B hB => ?_
              have hbB : b ∉ B := fun h => hbA (Finset.mem_powerset.mp hB h)
              have heq : A \ B = insert b A \ insert b B := by
                ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
                constructor
                · rintro ⟨hxA, hxB⟩
                  exact ⟨Or.inr hxA, fun h => hbA (h ▸ hxA), hxB⟩
                · rintro ⟨rfl | hxA, hne, hxB⟩
                  · exact absurd rfl hne
                  · exact ⟨hxA, hxB⟩
              rw [heq]
            · intro B₁ hB₁ B₂ hB₂ heq
              have hb1 : b ∉ B₁ := fun h => hbA (Finset.mem_powerset.mp hB₁ h)
              have hb2 : b ∉ B₂ := fun h => hbA (Finset.mem_powerset.mp hB₂ h)
              have := congrArg (fun X => X.erase b) heq
              simpa [Finset.erase_insert hb1, Finset.erase_insert hb2] using this
        · rw [Finset.disjoint_left]
          intro B hB hB'
          obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hB'
          exact hbA (Finset.mem_powerset.mp hB (Finset.mem_insert_self b C))
      rw [← hrhs]
      exact hsum

/-- Pointwise `ε`-LDP ratio bound on `dStep`: for `ε ∈ (0, 1]` and valid nonempty `B`,
    `|dStep B z| ≤ 2 (e - 1) ε (∏_{b ∈ B} Δ_b) * stepOutputDist(z)`. -/
lemma abs_dStep_le {k n : ℕ} (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z) (cfg : SwapConfig k) (u : U)
    (t : Fin n) (hist : Fin t.1 → Z) {B : Finset (Fin 4)} (hB : IsValidDiffSubset B)
    {θ : Fin 4 → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) (z : Z) :
    |dStep proto cfg u t hist B θ z| ≤
      2 * (Real.exp 1 - 1) * ε * (∏ b ∈ B, cfg.gap b) *
        (stepOutputDist proto (cfg.distTheta θ hθ) t u hist).pmf z := by
  let Q := proto.channel t u hist
  have hldp : IsEpsLDP ε Q := proto.isLDP t u hist
  let bz : ℝ := channelMinWeight hk Q z
  have hbz_nn : 0 ≤ bz := channelMinWeight_nonneg hk Q z
  have hbz_le : ∀ xy, bz ≤ Q.trans xy z := channelMinWeight_le hk Q z
  have hQ_le : ∀ xy, Q.trans xy z ≤ Real.exp ε * bz := fun xy => by
    have : Nonempty (Fin k × Fin k) := ⟨(⟨0, hk⟩, ⟨0, hk⟩)⟩
    obtain ⟨xy₀, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun x => Q.trans x z) Finset.univ_nonempty
    have hbz_eq : bz = Q.trans xy₀ z :=
      le_antisymm (Finset.inf'_le _ (Finset.mem_univ xy₀)) (Finset.le_inf' _ _ fun x _ => hmin x (Finset.mem_univ x))
    rw [hbz_eq]; exact hldp xy xy₀ z
  have hstep_ge : bz ≤ (stepOutputDist proto (cfg.distTheta θ hθ) t u hist).pmf z := by
    unfold stepOutputDist; dsimp only
    calc bz = ∑ xy, (cfg.distTheta θ hθ).pmf xy * bz := by
          rw [← Finset.sum_mul, (cfg.distTheta θ hθ).sum_one, one_mul]
      _ ≤ ∑ xy, (cfg.distTheta θ hθ).pmf xy * Q.trans xy z :=
          Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left (hbz_le xy) ((cfg.distTheta θ hθ).nonneg xy)
  -- Center Q around c = (1 + (e^ε - 1)/2) * bz so |Q - c| ≤ ((e^ε - 1)/2) * bz
  let c : ℝ := (1 + (Real.exp ε - 1) / 2) * bz
  have hshift : dStep proto cfg u t hist B θ z =
      ∑ xy : Fin k × Fin k, cfg.dN B θ xy * (Q.trans xy z - c) := by
    unfold dStep; dsimp only [Q]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, cfg.sum_dN_eq_zero hB.1 θ, zero_mul, sub_zero]
  have habs_psi (xy : Fin k × Fin k) : |Q.trans xy z - c| ≤ ((Real.exp ε - 1) / 2) * bz := by
    rw [abs_le]
    have h1 := hbz_le xy
    have h2 := hQ_le xy
    dsimp [c]; constructor <;> linarith
  have hexp_le : Real.exp ε - 1 ≤ (Real.exp 1 - 1) * ε := exp_sub_one_le_e_sub_one_mul hε0.le hε1
  have hcard_le2 : B.card ≤ 2 := by
    have hsub : B ⊆ ({0, 1, 2, 3} : Finset (Fin 4)) := fun x _ => by fin_cases x <;> simp
    have h01 := hB.2.1
    have h23 := hB.2.2
    have hc1 : (B ∩ {0, 1}).card ≤ 1 := by
      by_cases h0 : (0 : Fin 4) ∈ B
      · have h1 : (1 : Fin 4) ∉ B := fun h => h01 ⟨h0, h⟩
        have heq : B ∩ {0, 1} = {0} := by ext x; fin_cases x <;> simp [h0, h1]
        rw [heq, Finset.card_singleton]
      · by_cases h1 : (1 : Fin 4) ∈ B
        · have heq : B ∩ {0, 1} = {1} := by ext x; fin_cases x <;> simp [h0, h1]
          rw [heq, Finset.card_singleton]
        · have heq : B ∩ {0, 1} = ∅ := by ext x; fin_cases x <;> simp [h0, h1]
          rw [heq, Finset.card_empty]; omega
    have hc2 : (B ∩ {2, 3}).card ≤ 1 := by
      by_cases h2 : (2 : Fin 4) ∈ B
      · have h3 : (3 : Fin 4) ∉ B := fun h => h23 ⟨h2, h⟩
        have heq : B ∩ {2, 3} = {2} := by ext x; fin_cases x <;> simp [h2, h3]
        rw [heq, Finset.card_singleton]
      · by_cases h3 : (3 : Fin 4) ∈ B
        · have heq : B ∩ {2, 3} = {3} := by ext x; fin_cases x <;> simp [h2, h3]
          rw [heq, Finset.card_singleton]
        · have heq : B ∩ {2, 3} = ∅ := by ext x; fin_cases x <;> simp [h2, h3]
          rw [heq, Finset.card_empty]; omega
    have hunion : B = (B ∩ {0, 1}) ∪ (B ∩ {2, 3}) := by
      ext x; fin_cases x <;> simp
    rw [hunion]
    exact (Finset.card_union_le _ _).trans (by omega)
  have h2pow : (2 : ℝ) ^ B.card ≤ 4 := by
    calc (2 : ℝ) ^ B.card ≤ (2 : ℝ) ^ 2 := pow_le_pow_right₀ (by norm_num) hcard_le2
      _ = 4 := by norm_num
  have hprod_nn : 0 ≤ ∏ b ∈ B, cfg.gap b := Finset.prod_nonneg fun b _ => cfg.gap_nonneg b
  have hexp_nn : 0 ≤ Real.exp ε - 1 := by linarith [Real.one_le_exp hε0.le]
  calc |dStep proto cfg u t hist B θ z|
      = |∑ xy, cfg.dN B θ xy * (Q.trans xy z - c)| := by rw [hshift]
    _ ≤ ∑ xy, |cfg.dN B θ xy * (Q.trans xy z - c)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ xy, |cfg.dN B θ xy| * (((Real.exp ε - 1) / 2) * bz) := by
        refine Finset.sum_le_sum fun xy _ => ?_
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (habs_psi xy) (abs_nonneg _)
    _ = (∑ xy, |cfg.dN B θ xy|) * (((Real.exp ε - 1) / 2) * bz) := (Finset.sum_mul ..).symm
    _ ≤ ((2 : ℝ) ^ B.card * ∏ b ∈ B, cfg.gap b) * (((Real.exp ε - 1) / 2) * bz) :=
        mul_le_mul_of_nonneg_right (cfg.l1_dN_le hB hθ) (by positivity)
    _ ≤ (4 * ∏ b ∈ B, cfg.gap b) * (((Real.exp 1 - 1) * ε / 2) * (stepOutputDist proto (cfg.distTheta θ hθ) t u hist).pmf z) := by
        have h1 : (2 : ℝ) ^ B.card * ∏ b ∈ B, cfg.gap b ≤ 4 * ∏ b ∈ B, cfg.gap b :=
          mul_le_mul_of_nonneg_right h2pow hprod_nn
        have h2 : ((Real.exp ε - 1) / 2) * bz ≤
            ((Real.exp 1 - 1) * ε / 2) * (stepOutputDist proto (cfg.distTheta θ hθ) t u hist).pmf z :=
          mul_le_mul (by linarith) hstep_ge hbz_nn (by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1), hε0])
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = 2 * (Real.exp 1 - 1) * ε * (∏ b ∈ B, cfg.gap b) *
          (stepOutputDist proto (cfg.distTheta θ hθ) t u hist).pmf z := by ring

/-- Support-preservation: if `prefixProb = 0`, then `dPrefixProb = 0` for all `A`. -/
lemma dPrefixProb_eq_zero_of_prefixProb_eq_zero {k n : ℕ} (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z) (cfg : SwapConfig k) (u : U)
    {θ : Fin 4 → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) :
    ∀ (r : ℕ) (hr : r ≤ n) (A : Finset (Fin 4)) (z : Fin r → Z),
      prefixProb proto (cfg.distTheta θ hθ) u r hr z = 0 →
      dPrefixProb proto cfg u r hr A θ z = 0
  | 0, _, _, _, h0 => by simp [prefixProb] at h0
  | r + 1, hr, A, z, h0 => by
      simp only [prefixProb, mul_eq_zero] at h0
      simp only [dPrefixProb]
      refine Finset.sum_eq_zero fun B _ => ?_
      rcases h0 with hprev | hstep
      · rw [dPrefixProb_eq_zero_of_prefixProb_eq_zero hk hε0 hε1 proto cfg u hθ r (Nat.le_of_succ_le hr) _ _ hprev,
          zero_mul]
      · by_cases hBe : B = ∅
        · subst hBe
          have heq : dStep proto cfg u ⟨r, hr⟩ (fun i => z ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ∅ θ
              (z ⟨r, Nat.lt_succ_self r⟩) =
              (stepOutputDist proto (cfg.distTheta θ hθ) ⟨r, hr⟩ u
                (fun i => z ⟨i.1, Nat.lt_succ_of_lt i.2⟩)).pmf (z ⟨r, Nat.lt_succ_self r⟩) := by
            unfold dStep stepOutputDist SwapConfig.distTheta SwapConfig.dN; simp
          rw [heq, hstep, mul_zero]
        · have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hBe
          by_cases hval : IsValidDiffSubset B
          · have habs := abs_dStep_le hk hε0 hε1 proto cfg u ⟨r, hr⟩
              (fun i => z ⟨i.1, Nat.lt_succ_of_lt i.2⟩) hval hθ (z ⟨r, Nat.lt_succ_self r⟩)
            rw [hstep, mul_zero] at habs
            have hd0 : dStep proto cfg u ⟨r, hr⟩ (fun i => z ⟨i.1, Nat.lt_succ_of_lt i.2⟩) B θ
                (z ⟨r, Nat.lt_succ_self r⟩) = 0 := abs_nonpos_iff.mp habs
            rw [hd0, mul_zero]
          · have hd0 : dStep proto cfg u ⟨r, hr⟩ (fun i => z ⟨i.1, Nat.lt_succ_of_lt i.2⟩) B θ
                (z ⟨r, Nat.lt_succ_self r⟩) = 0 :=
              Finset.sum_eq_zero fun xy _ => by rw [cfg.dN_eq_zero_of_not_valid hBne hval θ xy, zero_mul]
            rw [hd0, mul_zero]

/-- Normalized mixed derivative `M_A(r, z) = dPrefixProb / prefixProb` (set to `0` off support). -/
noncomputable def martM {k n : ℕ} {ε : ℝ} {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z) (cfg : SwapConfig k) (u : U)
    (θ : Fin 4 → ℝ) (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1)
    (r : ℕ) (hr : r ≤ n) (A : Finset (Fin 4)) (z : Fin r → Z) : ℝ :=
  dPrefixProb proto cfg u r hr A θ z / prefixProb proto (cfg.distTheta θ hθ) u r hr z

/-- Explicit universal martingale constants `C_m` for `m = 0, 1, 2, 3, 4`:
    `C_0 = 1`, `C_{m+1} = 1000 * C_m` (huge headroom over `32 (e - 1)² * 8 ≈ 757`). -/
def martConst : ℕ → ℝ
  | 0 => 1
  | m + 1 => 1000 * martConst m

lemma martConst_pos (m : ℕ) : 0 < martConst m := by
  induction m with
  | zero => norm_num [martConst]
  | succ m ih => dsimp [martConst]; positivity

lemma martConst_mono {a b : ℕ} (h : a ≤ b) : martConst a ≤ martConst b := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih => dsimp [martConst]; linarith [martConst_pos m]

/-- **Lemma 6, Part 1 (Multivariate Leibniz Martingale `L²` Bound)**:
    For every `k ≥ 1`, `ε ∈ (0, 1]`, `u`, commuting 4-swap config `cfg`, `θ ∈ [0, 1]^4`,
    `A ⊆ Fin 4`, and `0 ≤ r ≤ n`:
    `E_θ[M_A(r)²] ≤ C_{|A|} (1 + n ε²)^{|A|} ∏_{b ∈ A} Δ_b²`. -/
theorem multivariate_leibniz_martingale_bound {k n : ℕ} (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z) (cfg : SwapConfig k) (u : U)
    {θ : Fin 4 → ℝ} (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) :
    ∀ (m : ℕ) (A : Finset (Fin 4)), A.card = m →
      ∀ (r : ℕ) (hr : r ≤ n),
        ∑ z : Fin r → Z, prefixProb proto (cfg.distTheta θ hθ) u r hr z *
            (martM proto cfg u θ hθ r hr A z) ^ 2 ≤
          martConst m * (1 + (n : ℝ) * ε ^ 2) ^ m * ∏ b ∈ A, (cfg.gap b) ^ 2 := by
  classical
  set N := cfg.distTheta θ hθ
  set H : ℝ := 1 + (n : ℝ) * ε ^ 2
  have hH1 : 1 ≤ H := by dsimp [H]; nlinarith [sq_nonneg ε]
  have hH_pos : 0 < H := by linarith
  -- Strong induction on m = A.card
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro A hAm r hr
    by_cases hm0 : m = 0
    · subst hm0
      have hAe : A = ∅ := Finset.card_eq_zero.mp hAm
      subst hAe
      have hterm (z : Fin r → Z) :
          prefixProb proto N u r hr z * (martM proto cfg u θ hθ r hr ∅ z) ^ 2 =
            prefixProb proto N u r hr z := by
        unfold martM
        rw [dPrefixProb_empty proto cfg u θ hθ r hr z]
        by_cases h0 : prefixProb proto N u r hr z = 0
        · simp [h0]
        · rw [div_self h0, one_pow, mul_one]
      simp_rw [hterm, prefixProb_sum_one]
      simp [martConst]
    · -- m ≥ 1: Prove by induction on r that E[M_A(r)²] ≤ r * (increment bound)
      have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
      -- Valid nonempty subsets of A
      let V : Finset (Finset (Fin 4)) := A.powerset.filter IsValidDiffSubset
      have hV_card : V.card ≤ 8 := by
        have hsub : V ⊆ (Finset.univ : Finset (Finset (Fin 4))).filter IsValidDiffSubset :=
          Finset.filter_subset_filter _ (Finset.subset_univ _)
        have h8 : ((Finset.univ : Finset (Finset (Fin 4))).filter IsValidDiffSubset).card = 8 := by decide
        exact (Finset.card_le_card hsub).trans_eq h8
      -- One-step martingale orthogonality + Cauchy–Schwarz recursion on r
      have hstep_rec : ∀ (s : ℕ) (hs : s + 1 ≤ n),
          ∑ z : Fin (s + 1) → Z, prefixProb proto N u (s + 1) hs z *
              (martM proto cfg u θ hθ (s + 1) hs A z) ^ 2 ≤
            (∑ h : Fin s → Z, prefixProb proto N u s (Nat.le_of_succ_le hs) h *
              (martM proto cfg u θ hθ s (Nat.le_of_succ_le hs) A h) ^ 2) +
            32 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 *
              ∑ B ∈ V, (∏ b ∈ B, (cfg.gap b) ^ 2) *
                ∑ h : Fin s → Z, prefixProb proto N u s (Nat.le_of_succ_le hs) h *
                  (martM proto cfg u θ hθ s (Nat.le_of_succ_le hs) (A \ B) h) ^ 2 := by
        intro s hs
        let hs' := Nat.le_of_succ_le hs
        -- Decompose Fin (s + 1) → Z as (Fin s → Z) × Z
        let eZ : ((Fin s → Z) × Z) ≃ (Fin (s + 1) → Z) :=
          { toFun := fun hz i => if h : i.1 < s then hz.1 ⟨i.1, h⟩ else hz.2
            invFun := fun z => (fun i => z ⟨i.1, Nat.lt_succ_of_lt i.2⟩, z ⟨s, Nat.lt_succ_self s⟩)
            left_inv := fun ⟨h, z⟩ => by
              ext i
              · simp [i.2]
              · simp
            right_inv := fun z => by
              funext i
              by_cases hi : i.1 < s
              · simp [hi]
              · have hieq : i = ⟨s, Nat.lt_succ_self s⟩ := by
                  apply Fin.ext; simp only [Fin.val_mk]; have := i.2; omega
                subst hieq; simp }
        rw [← Equiv.sum_comp eZ, Fintype.sum_prod_type]
        -- For each fixed history h : Fin s → Z, bound ∑_{z_last} P(h, z_last) * M_A(h, z_last)²
        have hper_h (h : Fin s → Z) :
            ∑ zl : Z, prefixProb proto N u (s + 1) hs (eZ (h, zl)) *
                (martM proto cfg u θ hθ (s + 1) hs A (eZ (h, zl))) ^ 2 ≤
              prefixProb proto N u s hs' h * (martM proto cfg u θ hθ s hs' A h) ^ 2 +
              32 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 *
                ∑ B ∈ V, (∏ b ∈ B, (cfg.gap b) ^ 2) *
                  (prefixProb proto N u s hs' h * (martM proto cfg u θ hθ s hs' (A \ B) h) ^ 2) := by
          let ph := prefixProb proto N u s hs' h
          let qz (zl : Z) := (stepOutputDist proto N ⟨s, hs⟩ u h).pmf zl
          have hpref_split (zl : Z) : prefixProb proto N u (s + 1) hs (eZ (h, zl)) = ph * qz zl := by
            simp only [prefixProb, eZ, Equiv.coe_fn_mk, ph, qz]
            have hhist : (fun i : Fin s => if h' : i.1 < s then h ⟨i.1, h'⟩ else zl) = h := by
              funext i; simp [i.2]
            simp [hhist]
          by_cases hph0 : ph = 0
          · have h0 : ∑ zl : Z, prefixProb proto N u (s + 1) hs (eZ (h, zl)) *
                (martM proto cfg u θ hθ (s + 1) hs A (eZ (h, zl))) ^ 2 = 0 :=
              Finset.sum_eq_zero fun zl _ => by rw [hpref_split zl, hph0, zero_mul, zero_mul]
            change _ ≤ ph * _ + _
            rw [h0, hph0, zero_mul, zero_add]
            exact mul_nonneg (by positivity) (Finset.sum_nonneg fun B _ =>
              mul_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _) (by
                change 0 ≤ ph * _
                rw [hph0, zero_mul]))
          · have hph_pos : 0 < ph := lt_of_le_of_ne (prefixProb_nonneg ..) (Ne.symm hph0)
            -- Increment Δ(zl) = ∑_{B ∈ V} M_{A \ B}(h) * (dStep B zl / qz zl)
            let inc (zl : Z) : ℝ :=
              ∑ B ∈ V, martM proto cfg u θ hθ s hs' (A \ B) h *
                (dStep proto cfg u ⟨s, hs⟩ h B θ zl / qz zl)
            have hM_split (zl : Z) (hq : qz zl ≠ 0) :
                martM proto cfg u θ hθ (s + 1) hs A (eZ (h, zl)) =
                  martM proto cfg u θ hθ s hs' A h + inc zl := by
              unfold martM
              rw [hpref_split zl]
              simp only [dPrefixProb]
              have hhist : (fun i : Fin s => eZ (h, zl) ⟨i.1, Nat.lt_succ_of_lt i.2⟩) = h := by
                funext i; simp [eZ, i.2]
              have hlast : eZ (h, zl) ⟨s, Nat.lt_succ_self s⟩ = zl := by simp [eZ]
              rw [hhist, hlast]
              rw [← Finset.add_sum_erase A.powerset _ (Finset.empty_mem_powerset A)]
              rw [Finset.sdiff_empty]
              have hdstep0 : dStep proto cfg u ⟨s, hs⟩ h ∅ θ zl = qz zl := by
                dsimp only [dStep, qz, stepOutputDist, N, SwapConfig.distTheta, SwapConfig.dN]
                simp only [Finset.notMem_empty, and_self, ↓reduceIte]
              have hrest : ∑ B ∈ A.powerset.erase ∅,
                    dPrefixProb proto cfg u s hs' (A \ B) θ h * dStep proto cfg u ⟨s, hs⟩ h B θ zl =
                  ∑ B ∈ V, dPrefixProb proto cfg u s hs' (A \ B) θ h * dStep proto cfg u ⟨s, hs⟩ h B θ zl := by
                symm
                refine Finset.sum_subset ?_ ?_
                · intro B hB
                  have hBm := Finset.mem_filter.mp hB
                  exact Finset.mem_erase.mpr ⟨hBm.2.1.ne_empty, hBm.1⟩
                · intro B hB hnotV
                  have hBe := (Finset.mem_erase.mp hB).1
                  have hBp := (Finset.mem_erase.mp hB).2
                  have hnv : ¬ IsValidDiffSubset B := fun hv => hnotV (Finset.mem_filter.mpr ⟨hBp, hv⟩)
                  have hd0 : dStep proto cfg u ⟨s, hs⟩ h B θ zl = 0 :=
                    Finset.sum_eq_zero fun xy _ => by
                      rw [cfg.dN_eq_zero_of_not_valid (Finset.nonempty_iff_ne_empty.mpr hBe) hnv θ xy, zero_mul]
                  rw [hd0, mul_zero]
              rw [hdstep0, hrest, add_div, Finset.sum_div]
              congr 1
              · change dPrefixProb proto cfg u s hs' A θ h * qz zl / (ph * qz zl) =
                  dPrefixProb proto cfg u s hs' A θ h / ph
                field_simp [hph0, hq]
              · dsimp [inc, martM]
                refine Finset.sum_congr rfl fun B _ => ?_
                change dPrefixProb proto cfg u s hs' (A \ B) θ h * dStep proto cfg u ⟨s, hs⟩ h B θ zl / (ph * qz zl) =
                  dPrefixProb proto cfg u s hs' (A \ B) θ h / ph * (dStep proto cfg u ⟨s, hs⟩ h B θ zl / qz zl)
                field_simp [hph0, hq]
            -- Zero conditional mean: ∑_{zl} qz zl * inc zl = 0
            have hmean0 : ∑ zl : Z, qz zl * inc zl = 0 := by
              have hrew : ∑ zl : Z, qz zl * inc zl =
                  ∑ B ∈ V, martM proto cfg u θ hθ s hs' (A \ B) h *
                    ∑ zl : Z, dStep proto cfg u ⟨s, hs⟩ h B θ zl := by
                dsimp [inc]
                simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun B hB => ?_
                refine Finset.sum_congr rfl fun zl _ => ?_
                by_cases hq : qz zl = 0
                · have hval := (Finset.mem_filter.mp hB).2
                  have habs := abs_dStep_le hk hε0 hε1 proto cfg u ⟨s, hs⟩ h hval hθ zl
                  change |dStep proto cfg u ⟨s, hs⟩ h B θ zl| ≤ _ * qz zl at habs
                  rw [hq, mul_zero] at habs
                  have hd0 := abs_nonpos_iff.mp habs
                  rw [hq, hd0]; ring
                · field_simp [hq]
              rw [hrew]
              refine Finset.sum_eq_zero fun B hB => ?_
              have hsum_dStep : ∑ zl : Z, dStep proto cfg u ⟨s, hs⟩ h B θ zl = 0 := by
                unfold dStep
                rw [Finset.sum_comm]
                simp_rw [← Finset.mul_sum, (proto.channel ⟨s, hs⟩ u h).sum_one, mul_one]
                exact cfg.sum_dN_eq_zero (Finset.mem_filter.mp hB).2.1 θ
              rw [hsum_dStep, mul_zero]
            -- Expand E[M(s+1)² | h] = M(s)² + E[inc² | h]
            have horth : ∑ zl : Z, prefixProb proto N u (s + 1) hs (eZ (h, zl)) *
                  (martM proto cfg u θ hθ (s + 1) hs A (eZ (h, zl))) ^ 2 =
                ph * (martM proto cfg u θ hθ s hs' A h) ^ 2 + ph * ∑ zl : Z, qz zl * (inc zl) ^ 2 := by
              have hterm_eq (zl : Z) :
                  prefixProb proto N u (s + 1) hs (eZ (h, zl)) *
                      (martM proto cfg u θ hθ (s + 1) hs A (eZ (h, zl))) ^ 2 =
                    ph * (qz zl * (martM proto cfg u θ hθ s hs' A h) ^ 2 +
                      2 * martM proto cfg u θ hθ s hs' A h * (qz zl * inc zl) + qz zl * (inc zl) ^ 2) := by
                rw [hpref_split zl]
                by_cases hq : qz zl = 0
                · simp [hq]
                · rw [hM_split zl hq]; ring
              simp_rw [hterm_eq, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
                ← Finset.mul_sum, hmean0, mul_zero, add_zero]
              have hsum_qz : ∑ zl : Z, qz zl = 1 := (stepOutputDist proto N ⟨s, hs⟩ u h).sum_one
              rw [hsum_qz, one_mul]; ring
            dsimp only [ph] at horth
            rw [horth]
            refine add_le_add le_rfl ?_
            -- Pointwise Cauchy-Schwarz on (inc zl)² with |V| ≤ 8 and abs_dStep_le
            have hinc_sq (zl : Z) :
                qz zl * (inc zl) ^ 2 ≤
                  32 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 * qz zl *
                    ∑ B ∈ V, (∏ b ∈ B, (cfg.gap b) ^ 2) * (martM proto cfg u θ hθ s hs' (A \ B) h) ^ 2 := by
              have hqz_nn : 0 ≤ qz zl := (stepOutputDist proto N ⟨s, hs⟩ u h).nonneg zl
              by_cases hq : qz zl = 0
              · simp [hq]
              · have hqz_pos : 0 < qz zl := lt_of_le_of_ne hqz_nn (Ne.symm hq)
                have hcs := Finset.sum_mul_sq_le_sq_mul_sq V (fun _ => (1 : ℝ))
                  (fun B => martM proto cfg u θ hθ s hs' (A \ B) h * (dStep proto cfg u ⟨s, hs⟩ h B θ zl / qz zl))
                simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
                have hV8 : (V.card : ℝ) ≤ 8 := by exact_mod_cast hV_card
                have hterm_sq (B : Finset (Fin 4)) (hB : B ∈ V) :
                    (martM proto cfg u θ hθ s hs' (A \ B) h * (dStep proto cfg u ⟨s, hs⟩ h B θ zl / qz zl)) ^ 2 ≤
                      4 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 * (∏ b ∈ B, (cfg.gap b) ^ 2) *
                        (martM proto cfg u θ hθ s hs' (A \ B) h) ^ 2 := by
                  have habs := abs_dStep_le hk hε0 hε1 proto cfg u ⟨s, hs⟩ h (Finset.mem_filter.mp hB).2 hθ zl
                  change |dStep proto cfg u ⟨s, hs⟩ h B θ zl| ≤ _ * qz zl at habs
                  have hdiv : |dStep proto cfg u ⟨s, hs⟩ h B θ zl / qz zl| ≤
                      2 * (Real.exp 1 - 1) * ε * ∏ b ∈ B, cfg.gap b := by
                    rw [abs_div, abs_of_pos hqz_pos, div_le_iff₀ hqz_pos]; exact habs
                  have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiv 2
                  rw [sq_abs, mul_pow, mul_pow, mul_pow, ← Finset.prod_pow] at hsq
                  have hrew : (2 : ℝ) ^ 2 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 * (∏ b ∈ B, (cfg.gap b) ^ 2) =
                      4 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 * ∏ b ∈ B, (cfg.gap b) ^ 2 := by ring
                  rw [hrew] at hsq
                  rw [mul_pow]
                  calc (martM proto cfg u θ hθ s hs' (A \ B) h) ^ 2 *
                        (dStep proto cfg u ⟨s, hs⟩ h B θ zl / qz zl) ^ 2
                      ≤ (martM proto cfg u θ hθ s hs' (A \ B) h) ^ 2 *
                        (4 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 * ∏ b ∈ B, (cfg.gap b) ^ 2) :=
                        mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
                    _ = _ := by ring
                have hsum_sq : (inc zl) ^ 2 ≤
                    32 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 *
                      ∑ B ∈ V, (∏ b ∈ B, (cfg.gap b) ^ 2) * (martM proto cfg u θ hθ s hs' (A \ B) h) ^ 2 := by
                  calc (inc zl) ^ 2
                      ≤ (V.card : ℝ) * ∑ B ∈ V, (martM proto cfg u θ hθ s hs' (A \ B) h *
                          (dStep proto cfg u ⟨s, hs⟩ h B θ zl / qz zl)) ^ 2 := hcs
                    _ ≤ 8 * ∑ B ∈ V, (4 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 * (∏ b ∈ B, (cfg.gap b) ^ 2) *
                          (martM proto cfg u θ hθ s hs' (A \ B) h) ^ 2) :=
                        mul_le_mul hV8 (Finset.sum_le_sum hterm_sq)
                          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
                    _ = 32 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 *
                          ∑ B ∈ V, (∏ b ∈ B, (cfg.gap b) ^ 2) * (martM proto cfg u θ hθ s hs' (A \ B) h) ^ 2 := by
                        rw [Finset.mul_sum, Finset.mul_sum]
                        refine Finset.sum_congr rfl fun B _ => by ring
                have hmul := mul_le_mul_of_nonneg_left hsum_sq hqz_nn
                linarith [show qz zl * (32 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 *
                    ∑ B ∈ V, (∏ b ∈ B, (cfg.gap b) ^ 2) * (martM proto cfg u θ hθ s hs' (A \ B) h) ^ 2) =
                  32 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 * qz zl *
                    ∑ B ∈ V, (∏ b ∈ B, (cfg.gap b) ^ 2) * (martM proto cfg u θ hθ s hs' (A \ B) h) ^ 2 by ring]
            calc prefixProb proto N u s hs' h * ∑ zl : Z, qz zl * (inc zl) ^ 2
                ≤ prefixProb proto N u s hs' h * ∑ zl : Z, 32 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 * qz zl *
                    ∑ B ∈ V, (∏ b ∈ B, (cfg.gap b) ^ 2) * (martM proto cfg u θ hθ s hs' (A \ B) h) ^ 2 :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun zl _ => hinc_sq zl) hph_pos.le
              _ = 32 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 *
                    ∑ B ∈ V, (∏ b ∈ B, (cfg.gap b) ^ 2) * (prefixProb proto N u s hs' h * (martM proto cfg u θ hθ s hs' (A \ B) h) ^ 2) := by
                  have hsum_qz : ∑ zl : Z, qz zl = 1 := (stepOutputDist proto N ⟨s, hs⟩ u h).sum_one
                  have hfact : ∑ zl : Z, 32 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 * qz zl *
                        ∑ B ∈ V, (∏ b ∈ B, (cfg.gap b) ^ 2) * (martM proto cfg u θ hθ s hs' (A \ B) h) ^ 2 =
                      32 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 *
                        ∑ B ∈ V, (∏ b ∈ B, (cfg.gap b) ^ 2) * (martM proto cfg u θ hθ s hs' (A \ B) h) ^ 2 := by
                    rw [← Finset.sum_mul, ← Finset.mul_sum, hsum_qz, mul_one]
                  rw [hfact, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun B _ => by ring
        -- Sum hper_h over h : Fin s → Z
        calc ∑ h : Fin s → Z, ∑ zl : Z, prefixProb proto N u (s + 1) hs (eZ (h, zl)) *
              (martM proto cfg u θ hθ (s + 1) hs A (eZ (h, zl))) ^ 2
            ≤ ∑ h : Fin s → Z, (prefixProb proto N u s hs' h * (martM proto cfg u θ hθ s hs' A h) ^ 2 +
                32 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 *
                  ∑ B ∈ V, (∏ b ∈ B, (cfg.gap b) ^ 2) *
                    (prefixProb proto N u s hs' h * (martM proto cfg u θ hθ s hs' (A \ B) h) ^ 2)) :=
              Finset.sum_le_sum fun h _ => hper_h h
          _ = (∑ h : Fin s → Z, prefixProb proto N u s hs' h * (martM proto cfg u θ hθ s hs' A h) ^ 2) +
                32 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 *
                  ∑ B ∈ V, (∏ b ∈ B, (cfg.gap b) ^ 2) *
                    ∑ h : Fin s → Z, prefixProb proto N u s hs' h *
                      (martM proto cfg u θ hθ s hs' (A \ B) h) ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              congr 2
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun B _ => (Finset.mul_sum ..).symm
      -- Bound each step increment by 32 (e-1)² ε² * 8 * martConst (m - 1) * H^(m - 1) * ∏_{b ∈ A} Δ_b²
      have hinc_bound : ∀ (s : ℕ) (hs : s + 1 ≤ n),
          32 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 *
            ∑ B ∈ V, (∏ b ∈ B, (cfg.gap b) ^ 2) *
              ∑ h : Fin s → Z, prefixProb proto N u s (Nat.le_of_succ_le hs) h *
                (martM proto cfg u θ hθ s (Nat.le_of_succ_le hs) (A \ B) h) ^ 2 ≤
          32 * (Real.exp 1 - 1) ^ 2 * 8 * martConst (m - 1) * ε ^ 2 * H ^ (m - 1) *
            ∏ b ∈ A, (cfg.gap b) ^ 2 := by
        intro s hs
        have hterm (B : Finset (Fin 4)) (hB : B ∈ V) :
            (∏ b ∈ B, (cfg.gap b) ^ 2) *
              ∑ h : Fin s → Z, prefixProb proto N u s (Nat.le_of_succ_le hs) h *
                (martM proto cfg u θ hθ s (Nat.le_of_succ_le hs) (A \ B) h) ^ 2 ≤
            martConst (m - 1) * H ^ (m - 1) * ∏ b ∈ A, (cfg.gap b) ^ 2 := by
          have hBsub : B ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
          have hBne : B.Nonempty := (Finset.mem_filter.mp hB).2.1
          have hcard_lt : (A \ B).card < m := by
            rw [Finset.card_sdiff_of_subset hBsub, hAm]
            have := hBne.card_pos; omega
          have hih := ih (A \ B).card hcard_lt (A \ B) rfl s (Nat.le_of_succ_le hs)
          have hC_le : martConst (A \ B).card ≤ martConst (m - 1) := martConst_mono (by omega)
          have hH_le : H ^ (A \ B).card ≤ H ^ (m - 1) := pow_le_pow_right₀ hH1 (by omega)
          have hprod_eq : (∏ b ∈ B, (cfg.gap b) ^ 2) * (∏ b ∈ A \ B, (cfg.gap b) ^ 2) =
              ∏ b ∈ A, (cfg.gap b) ^ 2 := by
            rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hBsub]
          have hprod_nn : 0 ≤ ∏ b ∈ B, (cfg.gap b) ^ 2 := Finset.prod_nonneg fun _ _ => sq_nonneg _
          calc (∏ b ∈ B, (cfg.gap b) ^ 2) * _
              ≤ (∏ b ∈ B, (cfg.gap b) ^ 2) *
                  (martConst (A \ B).card * H ^ (A \ B).card * ∏ b ∈ A \ B, (cfg.gap b) ^ 2) :=
                mul_le_mul_of_nonneg_left hih hprod_nn
            _ = martConst (A \ B).card * H ^ (A \ B).card * ∏ b ∈ A, (cfg.gap b) ^ 2 := by
                rw [← hprod_eq]; ring
            _ ≤ martConst (m - 1) * H ^ (m - 1) * ∏ b ∈ A, (cfg.gap b) ^ 2 := by
                have h1 := mul_le_mul hC_le hH_le (by positivity) (martConst_pos _).le
                exact mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun _ _ => sq_nonneg _)
        have hV8 : (V.card : ℝ) ≤ 8 := by exact_mod_cast hV_card
        have hsum_V : ∑ B ∈ V, (∏ b ∈ B, (cfg.gap b) ^ 2) *
              ∑ h : Fin s → Z, prefixProb proto N u s (Nat.le_of_succ_le hs) h *
                (martM proto cfg u θ hθ s (Nat.le_of_succ_le hs) (A \ B) h) ^ 2 ≤
            8 * (martConst (m - 1) * H ^ (m - 1) * ∏ b ∈ A, (cfg.gap b) ^ 2) := by
          calc _ ≤ ∑ _B ∈ V, (martConst (m - 1) * H ^ (m - 1) * ∏ b ∈ A, (cfg.gap b) ^ 2) :=
                Finset.sum_le_sum hterm
            _ = (V.card : ℝ) * (martConst (m - 1) * H ^ (m - 1) * ∏ b ∈ A, (cfg.gap b) ^ 2) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 8 * (martConst (m - 1) * H ^ (m - 1) * ∏ b ∈ A, (cfg.gap b) ^ 2) :=
                mul_le_mul_of_nonneg_right hV8 (mul_nonneg (mul_nonneg (martConst_pos _).le (by positivity))
                  (Finset.prod_nonneg fun _ _ => sq_nonneg _))
        have hmul := mul_le_mul_of_nonneg_left hsum_V (by positivity : (0 : ℝ) ≤ 32 * (Real.exp 1 - 1) ^ 2 * ε ^ 2)
        linarith [show 32 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 *
            (8 * (martConst (m - 1) * H ^ (m - 1) * ∏ b ∈ A, (cfg.gap b) ^ 2)) =
          32 * (Real.exp 1 - 1) ^ 2 * 8 * martConst (m - 1) * ε ^ 2 * H ^ (m - 1) *
            ∏ b ∈ A, (cfg.gap b) ^ 2 by ring]
      -- Induct on r to get E[M_A(r)²] ≤ r * (increment bound)
      have hr_bound : ∀ (s : ℕ) (hs : s ≤ n),
          ∑ z : Fin s → Z, prefixProb proto N u s hs z * (martM proto cfg u θ hθ s hs A z) ^ 2 ≤
            (s : ℝ) * (32 * (Real.exp 1 - 1) ^ 2 * 8 * martConst (m - 1) * ε ^ 2 * H ^ (m - 1) *
              ∏ b ∈ A, (cfg.gap b) ^ 2) := by
        intro s
        induction s with
        | zero =>
          intro hs
          have h0 : ∑ z : Fin 0 → Z, prefixProb proto N u 0 hs z * (martM proto cfg u θ hθ 0 hs A z) ^ 2 = 0 :=
            Finset.sum_eq_zero fun z _ => by simp [martM, dPrefixProb, hAne.ne_empty]
          rw [h0, Nat.cast_zero, zero_mul]
        | succ s ihs =>
          intro hs
          have h1 := (hstep_rec s hs).trans (add_le_add (ihs (Nat.le_of_succ_le hs)) (hinc_bound s hs))
          rw [Nat.cast_add, Nat.cast_one]; linarith
      -- Combine: r * ε² ≤ n * ε² ≤ H, and 32 * (e - 1)² * 8 ≤ 1000 since e < 3 ⇒ (e - 1)² < 4 ⇒ 32*4*8 = 1024?
      -- Wait: e < 2.7182818286 ⇒ (e - 1)² < 1.72² = 2.9584 ⇒ 32 * 8 * 2.9584 = 757.35 < 1000!
      have he_le : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have he1_nn : 0 ≤ Real.exp 1 - 1 := by linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)]
      have h32 : 32 * (Real.exp 1 - 1) ^ 2 * 8 ≤ 1000 := by
        have hsq : (Real.exp 1 - 1) ^ 2 ≤ 1.72 ^ 2 := pow_le_pow_left₀ he1_nn (by linarith) 2
        nlinarith only [hsq]
      have hrε : (r : ℝ) * ε ^ 2 ≤ H := by
        have hrn : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hr
        dsimp [H]; nlinarith [sq_nonneg ε]
      have hm_eq : martConst m = 1000 * martConst (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, martConst]
      have hHm_eq : H ^ m = H * H ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      refine (hr_bound r hr).trans ?_
      rw [hm_eq, hHm_eq]
      have hprod_nn : 0 ≤ ∏ b ∈ A, (cfg.gap b) ^ 2 := Finset.prod_nonneg fun _ _ => sq_nonneg _
      have h1 : (r : ℝ) * (32 * (Real.exp 1 - 1) ^ 2 * 8 * martConst (m - 1) * ε ^ 2 * H ^ (m - 1) *
            ∏ b ∈ A, (cfg.gap b) ^ 2) =
          (32 * (Real.exp 1 - 1) ^ 2 * 8) * ((r : ℝ) * ε ^ 2) *
            (martConst (m - 1) * H ^ (m - 1) * ∏ b ∈ A, (cfg.gap b) ^ 2) := by ring
      have h2 : 1000 * martConst (m - 1) * (H * H ^ (m - 1)) * ∏ b ∈ A, (cfg.gap b) ^ 2 =
          1000 * H * (martConst (m - 1) * H ^ (m - 1) * ∏ b ∈ A, (cfg.gap b) ^ 2) := by ring
      rw [h1, h2]
      have hcoef : (32 * (Real.exp 1 - 1) ^ 2 * 8) * ((r : ℝ) * ε ^ 2) ≤ 1000 * H :=
        mul_le_mul h32 hrε (by positivity) (by norm_num)
      exact mul_le_mul_of_nonneg_right hcoef (mul_nonneg (mul_nonneg (martConst_pos _).le (by positivity)) hprod_nn)

/-- **Lemma 6, Part 2 (L¹ History-Difference Bound via Sign-Linearized Iterated MVT)**:
    For any `u`, commuting 4-swap config `cfg`, `r ≤ n`, and `ε ∈ (0, 1]`:
    `∑_{z : Fin r → Z} |∑_{B ∈ S.powerset} (-1)^|B| prefixProb(N_{1_B}, z)| ≤
      √(C_{|S|}) * H^{|S|/2} * ∏_{b ∈ S} Δ_b`. -/
theorem four_swap_history_l1_bound {k n : ℕ} (hk : 0 < k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z) (cfg : SwapConfig k) (u : U)
    (r : ℕ) (hr : r ≤ n) :
    ∑ z : Fin r → Z, |altCubeSum cfg.S (fun θ => dPrefixProb proto cfg u r hr ∅ θ z)| ≤
      Real.sqrt (martConst cfg.S.card) *
        (Real.sqrt (1 + (n : ℝ) * ε ^ 2)) ^ cfg.S.card *
        ∏ b ∈ cfg.S, cfg.gap b := by
  classical
  -- Sign-linearize: sgn z = +1 if altCubeSum ≥ 0 else -1
  let sgn (z : Fin r → Z) : ℝ :=
    if 0 ≤ altCubeSum cfg.S (fun θ => dPrefixProb proto cfg u r hr ∅ θ z) then 1 else -1
  let dΦ (A : Finset (Fin 4)) (θ : Fin 4 → ℝ) : ℝ :=
    ∑ z : Fin r → Z, sgn z * dPrefixProb proto cfg u r hr A θ z
  have hsum_abs : ∑ z : Fin r → Z, |altCubeSum cfg.S (fun θ => dPrefixProb proto cfg u r hr ∅ θ z)| =
      |altCubeSum cfg.S (dΦ ∅)| := by
    have h1 : ∑ z : Fin r → Z, |altCubeSum cfg.S (fun θ => dPrefixProb proto cfg u r hr ∅ θ z)| =
        altCubeSum cfg.S (dΦ ∅) := by
      unfold altCubeSum dΦ
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hfactor : ∑ B ∈ cfg.S.powerset, (-1 : ℝ) ^ B.card * (sgn z * dPrefixProb proto cfg u r hr ∅
            (fun i => if i ∈ B then 1 else 0) z) =
          sgn z * altCubeSum cfg.S (fun θ => dPrefixProb proto cfg u r hr ∅ θ z) := by
        unfold altCubeSum; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => by ring
      rw [hfactor]
      change |altCubeSum cfg.S (fun θ => dPrefixProb proto cfg u r hr ∅ θ z)| = _
      dsimp [sgn]; split_ifs with hnn
      · rw [one_mul, abs_of_nonneg hnn]
      · rw [neg_one_mul, abs_of_neg (not_le.mp hnn)]
    rw [h1, abs_of_nonneg (h1 ▸ Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  rw [hsum_abs]
  -- Apply iterated 1D MVT to dΦ
  have hderiv : ∀ A ⊆ cfg.S, ∀ b ∈ cfg.S, b ∉ A → ∀ (θ : Fin 4 → ℝ), (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun s => dΦ A (Function.update θ b s)) (dΦ (insert b A) (Function.update θ b t)) t := by
    intro A _ b _ hbA θ _ t _
    unfold dΦ
    exact HasDerivAt.fun_sum fun z _ =>
      (hasDerivAt_dPrefixProb proto cfg u r hr A b hbA θ z t).const_mul (sgn z)
  obtain ⟨θ, hθ, hmvt⟩ := exists_mvt_altCubeSum cfg.S dΦ hderiv
  rw [hmvt]
  -- |dΦ S θ| ≤ ∑_z |dPrefixProb S θ z| = E_θ[|M_S(r)|] ≤ √(E_θ[M_S(r)²])
  have hl1_le : |dΦ cfg.S θ| ≤ ∑ z : Fin r → Z, |dPrefixProb proto cfg u r hr cfg.S θ z| := by
    calc |dΦ cfg.S θ|
        ≤ ∑ z : Fin r → Z, |sgn z * dPrefixProb proto cfg u r hr cfg.S θ z| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ z : Fin r → Z, |dPrefixProb proto cfg u r hr cfg.S θ z| := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [abs_mul]; dsimp [sgn]; split_ifs <;> simp
  set N := cfg.distTheta θ hθ
  have hcs : (∑ z : Fin r → Z, |dPrefixProb proto cfg u r hr cfg.S θ z|) ^ 2 ≤
      ∑ z : Fin r → Z, prefixProb proto N u r hr z * (martM proto cfg u θ hθ r hr cfg.S z) ^ 2 := by
    have hrew : ∑ z : Fin r → Z, |dPrefixProb proto cfg u r hr cfg.S θ z| =
        ∑ z : Fin r → Z, Real.sqrt (prefixProb proto N u r hr z) *
          (Real.sqrt (prefixProb proto N u r hr z) * |martM proto cfg u θ hθ r hr cfg.S z|) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases h0 : prefixProb proto N u r hr z = 0
      · rw [dPrefixProb_eq_zero_of_prefixProb_eq_zero hk hε0 hε1 proto cfg u hθ r hr cfg.S z h0, h0]
        simp
      · have hpos : 0 < prefixProb proto N u r hr z := lt_of_le_of_ne (prefixProb_nonneg ..) (Ne.symm h0)
        unfold martM
        rw [← mul_assoc, Real.mul_self_sqrt hpos.le, abs_div, abs_of_pos hpos, mul_div_cancel₀ _ h0]
    rw [hrew]
    have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r → Z))
      (fun z => Real.sqrt (prefixProb proto N u r hr z))
      (fun z => Real.sqrt (prefixProb proto N u r hr z) * |martM proto cfg u θ hθ r hr cfg.S z|)
    have h1 : ∑ z : Fin r → Z, (Real.sqrt (prefixProb proto N u r hr z)) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (prefixProb_nonneg ..)]; exact prefixProb_sum_one ..
    have h2 : ∑ z : Fin r → Z,
          (Real.sqrt (prefixProb proto N u r hr z) * |martM proto cfg u θ hθ r hr cfg.S z|) ^ 2 =
        ∑ z : Fin r → Z, prefixProb proto N u r hr z * (martM proto cfg u θ hθ r hr cfg.S z) ^ 2 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [mul_pow, Real.sq_sqrt (prefixProb_nonneg ..), sq_abs]
    rw [h1, one_mul, h2] at hcs1
    exact hcs1
  have hmart := multivariate_leibniz_martingale_bound hk hε0 hε1 proto cfg u hθ cfg.S.card cfg.S rfl r hr
  have hsq_le : (∑ z : Fin r → Z, |dPrefixProb proto cfg u r hr cfg.S θ z|) ^ 2 ≤
      (Real.sqrt (martConst cfg.S.card) *
        (Real.sqrt (1 + (n : ℝ) * ε ^ 2)) ^ cfg.S.card *
        ∏ b ∈ cfg.S, cfg.gap b) ^ 2 := by
    refine hcs.trans (hmart.trans_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt (martConst_pos _).le, ← pow_mul, mul_comm cfg.S.card 2,
      pow_mul, Real.sq_sqrt (by positivity), Finset.prod_pow]
  have hrhs_nn : 0 ≤ Real.sqrt (martConst cfg.S.card) *
      (Real.sqrt (1 + (n : ℝ) * ε ^ 2)) ^ cfg.S.card * ∏ b ∈ cfg.S, cfg.gap b :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _))
      (Finset.prod_nonneg fun b _ => cfg.gap_nonneg b)
  exact hl1_le.trans (le_of_sq_le_sq hsq_le hrhs_nn)

/-! ### Part 3: Proposition 2 (SI Converse on `F ≤ 100 s`, `g ≤ k^{1/3}`) -/

/-- Permuted 1D marginal `(p_π)_i = p_{π⁻¹ i}`. -/
def permMarginal {k : ℕ} (p : ProbDist (Fin k)) (π : Equiv.Perm (Fin k)) : ProbDist (Fin k) where
  pmf := fun i => p.pmf (π.symm i)
  nonneg := fun i => p.nonneg (π.symm i)
  sum_one := (Equiv.sum_comp π.symm p.pmf).trans p.sum_one

/-- Four-swap contrast `Δ_{π, σ}(f; i, a; j, b) = f(π i, σ j) - f(π a, σ j) - f(π i, σ b) + f(π a, σ b)`. -/
def contrast4 {k : ℕ} (f : Fin k × Fin k → ℝ) (π σ : Equiv.Perm (Fin k))
    (i a j b : Fin k) : ℝ :=
  f (π i, σ j) - f (π a, σ j) - f (π i, σ b) + f (π a, σ b)

lemma abs_contrast4_le_two {k : ℕ} {f : Fin k × Fin k → ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (π σ : Equiv.Perm (Fin k)) (i a j b : Fin k) :
    |contrast4 f π σ i a j b| ≤ 2 := by
  unfold contrast4
  have h1 := hf (π i, σ j); have h2 := hf (π a, σ j)
  have h3 := hf (π i, σ b); have h4 := hf (π a, σ b)
  rw [abs_le]; constructor <;> linarith

/-- Doubly-centered contrast identity: for any `P`, `π`, `σ`, `f`:
    `⟨D_{π, σ}, f⟩ = (1 / k²) ∑_{i, j, a, b} D_{i, j} * Δ_{π, σ}(f; i, a; j, b)`. -/
lemma inner_covMatrix_perm_eq_contrast {k : ℕ} (hk : 0 < k)
    (P : ProbDist (Fin k × Fin k)) (π σ : Equiv.Perm (Fin k)) (f : Fin k × Fin k → ℝ) :
    ∑ x : Fin k × Fin k, covMatrix (permJointDist P π.symm σ.symm) x * f x =
      (1 / (k : ℝ) ^ 2) * ∑ i : Fin k, ∑ j : Fin k, covMatrix P (i, j) *
        ∑ a : Fin k, ∑ b : Fin k, contrast4 f π σ i a j b := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hD_row (i : Fin k) : ∑ j : Fin k, covMatrix P (i, j) = 0 := by
    unfold covMatrix
    simp_rw [Finset.sum_sub_distrib, ProbDist.prod, ← Finset.mul_sum, P.snd.sum_one, mul_one]
    exact sub_self _
  have hD_col (j : Fin k) : ∑ i : Fin k, covMatrix P (i, j) = 0 := by
    unfold covMatrix
    simp_rw [Finset.sum_sub_distrib, ProbDist.prod, ← Finset.sum_mul, P.fst.sum_one, one_mul]
    exact sub_self _
  -- LHS = ∑_{i, j} D_{ij} * f(π i, σ j)
  have hlhs : ∑ x : Fin k × Fin k, covMatrix (permJointDist P π.symm σ.symm) x * f x =
      ∑ i : Fin k, ∑ j : Fin k, covMatrix P (i, j) * f (π i, σ j) := by
    rw [Fintype.sum_prod_type, ← Equiv.sum_comp π]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    unfold covMatrix ProbDist.prod
    have hfst : (permJointDist P π.symm σ.symm).fst.pmf (π i) = P.fst.pmf i := by
      unfold ProbDist.fst permJointDist; dsimp only
      rw [← Equiv.sum_comp σ]; simp
    have hsnd : (permJointDist P π.symm σ.symm).snd.pmf (σ j) = P.snd.pmf j := by
      unfold ProbDist.snd permJointDist; dsimp only
      rw [← Equiv.sum_comp π]; simp
    have hpmf : (permJointDist P π.symm σ.symm).pmf (π i, σ j) = P.pmf (i, j) := by
      simp [permJointDist]
    dsimp only
    rw [hpmf, hfst, hsnd]
  -- Expand contrast4 on RHS: the three terms involving a or b vanish by hD_row and hD_col!
  have hrhs : ∑ i : Fin k, ∑ j : Fin k, covMatrix P (i, j) *
        ∑ a : Fin k, ∑ b : Fin k, contrast4 f π σ i a j b =
      (k : ℝ) ^ 2 * ∑ i : Fin k, ∑ j : Fin k, covMatrix P (i, j) * f (π i, σ j) := by
    have hexp (i j : Fin k) :
        ∑ a : Fin k, ∑ b : Fin k, contrast4 f π σ i a j b =
          (k : ℝ) ^ 2 * f (π i, σ j) - (k : ℝ) * (∑ a : Fin k, f (π a, σ j)) -
            (k : ℝ) * (∑ b : Fin k, f (π i, σ b)) + ∑ a : Fin k, ∑ b : Fin k, f (π a, σ b) := by
      unfold contrast4
      simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    simp_rw [hexp, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hz1 : ∑ i : Fin k, ∑ j : Fin k, covMatrix P (i, j) * ((k : ℝ) * ∑ a, f (π a, σ j)) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => by rw [← Finset.sum_mul, hD_col j, zero_mul]
    have hz2 : ∑ i : Fin k, ∑ j : Fin k, covMatrix P (i, j) * ((k : ℝ) * ∑ b, f (π i, σ b)) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [← Finset.sum_mul, hD_row i, zero_mul]
    have hz3 : ∑ i : Fin k, ∑ j : Fin k, covMatrix P (i, j) * ∑ a, ∑ b, f (π a, σ b) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [← Finset.sum_mul, hD_row i, zero_mul]
    rw [hz1, hz2, hz3, sub_zero, sub_zero, add_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hlhs, hrhs]; field_simp [hkR.ne']

set_option maxHeartbeats 4800000 in
/-- **Proposition 2 (SI Converse on `F ≤ 100 s`, `g ≤ k^{1/3}`)**:
    There exist universal constants `K₁ ≥ 10^6` and `c₃ > 0` such that for every `k ≥ K₁`,
    every feasible `α` with `F(k, α) ≤ 100 √k` and `g(k, α) ≤ k^{1/3}`, and every `ε ∈ (0, 1]`,
    every SI `ε`-LDP protocol solving independence testing at distance `α` satisfies
    `c₃ / (ε² R(k, α)) ≤ n`. -/
theorem four_swap_si_converse :
    ∃ (K₁ : ℕ) (c₃ : ℝ),
      1000000 ≤ K₁ ∧ 0 < c₃ ∧
      ∀ {k n : ℕ} {α ε : ℝ}, K₁ ≤ k → hParam k ≤ FParam k α → FParam k α ≤ 100 * Real.sqrt k →
        gParam k α ≤ (k : ℝ) ^ ((1 : ℝ) / 3) → 0 < ε → ε ≤ 1 →
        ∀ {U Z : Type} [Fintype U] [Fintype Z]
          (proto : PublicCoinSIProtocol k n ε U Z),
          SolvesIndependenceTesting proto α →
          c₃ / (ε ^ 2 * variationalK k α) ≤ (n : ℝ) := by
  obtain ⟨K₁, c₂, c_coll, hK₁_106, hc₂_pos, _, hcoll⟩ := layer_cake_collision_and_greedy_pairing
  -- Universal constant C_sw = 4 * √(martConst 4) = 4 * 10^6
  let C_sw : ℝ := 4 * 10 ^ 6
  let C_tot : ℝ := C_sw * ((10 ^ 30 : ℝ) * (4 / c₂ ^ 3) + (10 ^ 30 : ℝ) * (2 / c₂ ^ 2) +
      (10 ^ 30 : ℝ) * (1 + 1 / c₂))
  have hCtot_pos : 0 < C_tot := by dsimp [C_tot, C_sw]; positivity
  let c₃ : ℝ := min 1 (2 / (9 * (Real.exp 1 - 1) ^ 2 * C_tot))
  have he1_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)
  have hc₃_pos : 0 < c₃ := lt_min one_pos (by positivity)
  refine ⟨K₁, c₃, hK₁_106, hc₃_pos, ?_⟩
  intro k n α ε hk hF_lo hF_hi hg_cube hε0 hε1 U Z _ _ proto hsol
  have hk106 : 1000000 ≤ k := le_trans hK₁_106 hk
  have hkpos : 0 < k := by omega
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
  set R : ℝ := variationalK k α
  set F : ℝ := FParam k α
  set g : ℝ := gParam k α
  have hR_lb : c₂ / ((k : ℝ) * g) ≤ R := (hcoll hk hF_lo hF_hi).1
  have hg1 : 1 ≤ g := by dsimp [g, gParam]; linarith [le_max_right (F - Real.sqrt k) 0]
  have hg_pos : 0 < g := by linarith
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR_lb
  -- g³ ≤ k from g ≤ k^(1/3)
  have hg3_le_k : g ^ 3 ≤ (k : ℝ) := by
    have h1 := pow_le_pow_left₀ hg_pos.le hg_cube 3
    have h2 : ((k : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = (k : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hkR.le]; norm_num
    linarith only [h1, h2]
  -- If n ε² ≥ 1 / R, done immediately since c₃ ≤ 1
  by_cases hTbig : 1 / R ≤ (n : ℝ) * ε ^ 2
  · rw [div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ (n : ℝ) * (ε ^ 2 * R) := by
      have := (div_le_iff₀ hR_pos).mp hTbig; linarith
    have hc3_le1 : c₃ ≤ 1 := min_le_left _ _
    linarith only [h1, hc3_le1]
  push Not at hTbig
  set H : ℝ := 1 + (n : ℝ) * ε ^ 2
  have hH_ge1 : 1 ≤ H := by dsimp [H]; nlinarith [sq_nonneg ε]
  have hH_pos : 0 < H := by linarith
  -- H ≤ 2 / R ≤ (2 / c₂) * k * g (since R ≤ 1/k < 1 ⇒ 1 < 1/R)
  have hα0 : 0 < α := by
    by_contra hle; push Not at hle
    have hF_ge_k : (k : ℝ) ≤ F := by
      dsimp [F, FParam]; nlinarith
    have hs_ge_1000 : (1000 : ℝ) ≤ Real.sqrt (k : ℝ) := by
      have : (1000 : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast (show 1000 ^ 2 ≤ k by omega)
      nlinarith [Real.sq_sqrt hkR.le, Real.sqrt_nonneg (k : ℝ)]
    have h100s_lt_k : 100 * Real.sqrt (k : ℝ) < (k : ℝ) := by
      nlinarith [Real.sq_sqrt hkR.le, Real.sqrt_nonneg (k : ℝ)]
    linarith only [hF_hi, hF_ge_k, h100s_lt_k]
  have hR_env := variational_attainment_and_envelope (by omega : 2 ≤ k) hα0 hF_lo
  obtain ⟨P, hP_alt, hP_frob⟩ := hR_env.1
  have hR_lt1 : R < 1 := by
    have h1k : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ k by omega)) hkR.le
    linarith [hR_env.2.2.1, hR_env.2.2.2, h1k]
  have hH_le_2R : H ≤ 2 / R := by
    have h1R : 1 ≤ 1 / R := (one_le_div hR_pos).mpr hR_lt1.le
    have h2R : 1 / R + 1 / R = 2 / R := by ring
    dsimp [H]; linarith only [hTbig, h1R, h2R]
  have hH_le_kg : H ≤ (2 / c₂) * (k : ℝ) * g := by
    have h1 : 2 / R ≤ 2 / (c₂ / ((k : ℝ) * g)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hR_lb
    have h2 : 2 / (c₂ / ((k : ℝ) * g)) = (2 / c₂) * (k : ℝ) * g := by
      field_simp [hc₂_pos.ne', hkR.ne', hg_pos.ne']
    linarith only [hH_le_2R, h1, h2]
  -- Marginal moment bounds from Lemma 4
  have hmp := marginal_moment_bounds hk106 hF_lo hF_hi P hP_alt
  have hmq := marginal_moment_bounds_snd hk106 hF_lo hF_hi P hP_alt
  -- Define U_ij = |D_ij|, v_i = p_i + 1/k, w'_j = q_j + 1/k
  let Umat (i j : Fin k) : ℝ := |covMatrix P (i, j)|
  let v (i : Fin k) : ℝ := P.fst.pmf i + 1 / (k : ℝ)
  let w' (j : Fin k) : ℝ := P.snd.pmf j + 1 / (k : ℝ)
  have hU_nn (i j : Fin k) : 0 ≤ Umat i j := abs_nonneg _
  have hv_nn (i : Fin k) : 0 ≤ v i := add_nonneg (P.fst.nonneg i) (by positivity)
  have hw'_nn (j : Fin k) : 0 ≤ w' j := add_nonneg (P.snd.nonneg j) (by positivity)
  have hU_row (i : Fin k) : ∑ j : Fin k, Umat i j ≤ 2 * P.fst.pmf i := by
    calc ∑ j : Fin k, |P.pmf (i, j) - P.fst.pmf i * P.snd.pmf j|
        ≤ ∑ j : Fin k, (P.pmf (i, j) + P.fst.pmf i * P.snd.pmf j) :=
          Finset.sum_le_sum fun j _ => (abs_sub _ _).trans_eq (by
            rw [abs_of_nonneg (P.nonneg _), abs_of_nonneg (mul_nonneg (P.fst.nonneg _) (P.snd.nonneg _))])
      _ = P.fst.pmf i + P.fst.pmf i * 1 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, P.snd.sum_one]; rfl
      _ = 2 * P.fst.pmf i := by ring
  have hU_col (j : Fin k) : ∑ i : Fin k, Umat i j ≤ 2 * P.snd.pmf j := by
    calc ∑ i : Fin k, |P.pmf (i, j) - P.fst.pmf i * P.snd.pmf j|
        ≤ ∑ i : Fin k, (P.pmf (i, j) + P.fst.pmf i * P.snd.pmf j) :=
          Finset.sum_le_sum fun i _ => (abs_sub _ _).trans_eq (by
            rw [abs_of_nonneg (P.nonneg _), abs_of_nonneg (mul_nonneg (P.fst.nonneg _) (P.snd.nonneg _))])
      _ = P.snd.pmf j + 1 * P.snd.pmf j := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, P.fst.sum_one]; rfl
      _ = 2 * P.snd.pmf j := by ring
  have hsum_gap_p (i : Fin k) : (1 / (k : ℝ)) * ∑ a : Fin k, |P.fst.pmf i - P.fst.pmf a| ≤ v i := by
    have h1 : ∑ a : Fin k, |P.fst.pmf i - P.fst.pmf a| ≤ (k : ℝ) * P.fst.pmf i + 1 := by
      calc ∑ a : Fin k, |P.fst.pmf i - P.fst.pmf a|
          ≤ ∑ a : Fin k, (P.fst.pmf i + P.fst.pmf a) :=
            Finset.sum_le_sum fun a _ => (abs_sub _ _).trans_eq (by
              rw [abs_of_nonneg (P.fst.nonneg _), abs_of_nonneg (P.fst.nonneg _)])
        _ = (k : ℝ) * P.fst.pmf i + 1 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, P.fst.sum_one]
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    have hrew : (1 / (k : ℝ)) * ((k : ℝ) * P.fst.pmf i + 1) = v i := by
      dsimp [v]; field_simp [hkR.ne']
    linarith only [hmul, hrew]
  have hsum_gap_q (j : Fin k) : (1 / (k : ℝ)) * ∑ b : Fin k, |P.snd.pmf j - P.snd.pmf b| ≤ w' j := by
    have h1 : ∑ b : Fin k, |P.snd.pmf j - P.snd.pmf b| ≤ (k : ℝ) * P.snd.pmf j + 1 := by
      calc ∑ b : Fin k, |P.snd.pmf j - P.snd.pmf b|
          ≤ ∑ b : Fin k, (P.snd.pmf j + P.snd.pmf b) :=
            Finset.sum_le_sum fun b _ => (abs_sub _ _).trans_eq (by
              rw [abs_of_nonneg (P.snd.nonneg _), abs_of_nonneg (P.snd.nonneg _)])
        _ = (k : ℝ) * P.snd.pmf j + 1 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, P.snd.sum_one]
    have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
    have hrew : (1 / (k : ℝ)) * ((k : ℝ) * P.snd.pmf j + 1) = w' j := by
      dsimp [w']; field_simp [hkR.ne']
    linarith only [hmul, hrew]
  -- Moments of v and w' (using g³ ≤ k)
  have hv_sq : ∑ i : Fin k, (v i) ^ 2 ≤ 1200000002 / (k : ℝ) := by
    have hpt (i : Fin k) : (v i) ^ 2 ≤ 2 * (P.fst.pmf i) ^ 2 + 2 / (k : ℝ) ^ 2 := by
      dsimp [v]
      have h1 : (1 / (k : ℝ)) ^ 2 = 1 / (k : ℝ) ^ 2 := one_div_pow _ 2
      have h2 : (P.fst.pmf i + 1 / (k : ℝ)) ^ 2 ≤ 2 * (P.fst.pmf i) ^ 2 + 2 * (1 / (k : ℝ)) ^ 2 := by
        nlinarith [sq_nonneg (P.fst.pmf i - 1 / (k : ℝ))]
      rw [h1] at h2; linarith [show 2 * (1 / (k : ℝ) ^ 2) = 2 / (k : ℝ) ^ 2 by ring]
    calc ∑ i : Fin k, (v i) ^ 2
        ≤ ∑ i : Fin k, (2 * (P.fst.pmf i) ^ 2 + 2 / (k : ℝ) ^ 2) := Finset.sum_le_sum fun i _ => hpt i
      _ = 2 * (∑ i : Fin k, (P.fst.pmf i) ^ 2) + 2 / (k : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; field_simp [hkR.ne']
      _ ≤ 2 * (600000000 / (k : ℝ)) + 2 / (k : ℝ) := by linarith only [hmp.2.1]
      _ = 1200000002 / (k : ℝ) := by ring
  have hw'_sq : ∑ j : Fin k, (w' j) ^ 2 ≤ 1200000002 / (k : ℝ) := by
    have hpt (j : Fin k) : (w' j) ^ 2 ≤ 2 * (P.snd.pmf j) ^ 2 + 2 / (k : ℝ) ^ 2 := by
      dsimp [w']
      have h1 : (1 / (k : ℝ)) ^ 2 = 1 / (k : ℝ) ^ 2 := one_div_pow _ 2
      have h2 : (P.snd.pmf j + 1 / (k : ℝ)) ^ 2 ≤ 2 * (P.snd.pmf j) ^ 2 + 2 * (1 / (k : ℝ)) ^ 2 := by
        nlinarith [sq_nonneg (P.snd.pmf j - 1 / (k : ℝ))]
      rw [h1] at h2; linarith [show 2 * (1 / (k : ℝ) ^ 2) = 2 / (k : ℝ) ^ 2 by ring]
    calc ∑ j : Fin k, (w' j) ^ 2
        ≤ ∑ j : Fin k, (2 * (P.snd.pmf j) ^ 2 + 2 / (k : ℝ) ^ 2) := Finset.sum_le_sum fun j _ => hpt j
      _ = 2 * (∑ j : Fin k, (P.snd.pmf j) ^ 2) + 2 / (k : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; field_simp [hkR.ne']
      _ ≤ 2 * (600000000 / (k : ℝ)) + 2 / (k : ℝ) := by linarith only [hmq.2.1]
      _ = 1200000002 / (k : ℝ) := by ring
  have hv_cube : ∑ i : Fin k, (v i) ^ 3 ≤ 120000000000004 / (k : ℝ) ^ 2 := by
    have hpt (i : Fin k) : (v i) ^ 3 ≤ 4 * (P.fst.pmf i) ^ 3 + 4 / (k : ℝ) ^ 3 := by
      dsimp [v]
      have ha := P.fst.nonneg i
      have hb : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
      have h1 : (P.fst.pmf i + 1 / (k : ℝ)) ^ 3 ≤ 4 * ((P.fst.pmf i) ^ 3 + (1 / (k : ℝ)) ^ 3) := by
        nlinarith [sq_nonneg (P.fst.pmf i - 1 / (k : ℝ)), ha, hb]
      rw [one_div_pow] at h1
      linarith [show 4 * ((P.fst.pmf i) ^ 3 + 1 / (k : ℝ) ^ 3) = 4 * (P.fst.pmf i) ^ 3 + 4 / (k : ℝ) ^ 3 by ring]
    have hmp3 : ∑ i : Fin k, (P.fst.pmf i) ^ 3 ≤ 30000000000000 / (k : ℝ) ^ 2 := by
      refine hmp.2.2.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hg3_le_k, hkR]
    calc ∑ i : Fin k, (v i) ^ 3
        ≤ ∑ i : Fin k, (4 * (P.fst.pmf i) ^ 3 + 4 / (k : ℝ) ^ 3) := Finset.sum_le_sum fun i _ => hpt i
      _ = 4 * (∑ i : Fin k, (P.fst.pmf i) ^ 3) + 4 / (k : ℝ) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; field_simp [hkR.ne']
      _ ≤ 4 * (30000000000000 / (k : ℝ) ^ 2) + 4 / (k : ℝ) ^ 2 := by linarith only [hmp3]
      _ = 120000000000004 / (k : ℝ) ^ 2 := by ring
  have hw'_cube : ∑ j : Fin k, (w' j) ^ 3 ≤ 120000000000004 / (k : ℝ) ^ 2 := by
    have hpt (j : Fin k) : (w' j) ^ 3 ≤ 4 * (P.snd.pmf j) ^ 3 + 4 / (k : ℝ) ^ 3 := by
      dsimp [w']
      have ha := P.snd.nonneg j
      have hb : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
      have h1 : (P.snd.pmf j + 1 / (k : ℝ)) ^ 3 ≤ 4 * ((P.snd.pmf j) ^ 3 + (1 / (k : ℝ)) ^ 3) := by
        nlinarith [sq_nonneg (P.snd.pmf j - 1 / (k : ℝ)), ha, hb]
      rw [one_div_pow] at h1
      linarith [show 4 * ((P.snd.pmf j) ^ 3 + 1 / (k : ℝ) ^ 3) = 4 * (P.snd.pmf j) ^ 3 + 4 / (k : ℝ) ^ 3 by ring]
    have hmq3 : ∑ j : Fin k, (P.snd.pmf j) ^ 3 ≤ 30000000000000 / (k : ℝ) ^ 2 := by
      refine hmq.2.2.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hg3_le_k, hkR]
    calc ∑ j : Fin k, (w' j) ^ 3
        ≤ ∑ j : Fin k, (4 * (P.snd.pmf j) ^ 3 + 4 / (k : ℝ) ^ 3) := Finset.sum_le_sum fun j _ => hpt j
      _ = 4 * (∑ j : Fin k, (P.snd.pmf j) ^ 3) + 4 / (k : ℝ) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; field_simp [hkR.ne']
      _ ≤ 4 * (30000000000000 / (k : ℝ) ^ 2) + 4 / (k : ℝ) ^ 2 := by linarith only [hmq3]
      _ = 120000000000004 / (k : ℝ) ^ 2 := by ring
  -- Now apply Lemma 1 averaged over (π, σ) ∈ S_k × S_k with matched null p_π ⊗ q_σ
  have hfac_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  -- For fixed (u, t : Fin n), bound the averaged step-t inner expectation ℰ_t(u) ≤ C_tot * R!
  have hE_step (t : Fin n) (u : U) :
      (1 / ((Nat.factorial k : ℝ) ^ 2)) *
        ∑ π : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
          ∑ hist : Fin t.1 → Z,
            prefixProb proto ((permMarginal P.fst π).prod (permMarginal P.snd σ)) u t.1 t.2.le hist *
              ∑ z : Z, channelMinWeight hkpos (proto.channel t u hist) z *
                (∑ x : Fin k × Fin k, covMatrix (permJointDist P π.symm σ.symm) x *
                  normQuery hkpos ε (proto.channel t u hist) z x) ^ 2 ≤
        C_sw * ((10 ^ 30 : ℝ) * H ^ 2 / (k : ℝ) ^ 4 +
                (10 ^ 30 : ℝ) * H * g / (k : ℝ) ^ 3 +
                (10 ^ 30 : ℝ) * (R + 1 / (k : ℝ) ^ 2)) := by
    -- Define I(i, a, i', a'; j, b, j', b') for the averaged contrast product
    let f_hz (hist : Fin t.1 → Z) (z : Z) : Fin k × Fin k → ℝ :=
      normQuery hkpos ε (proto.channel t u hist) z
    have hf_bd (hist : Fin t.1 → Z) (z : Z) (x : Fin k × Fin k) :
        0 ≤ f_hz hist z x ∧ f_hz hist z x ≤ 1 :=
      normQuery_mem_Icc hkpos hε0 (proto.channel t u hist) (proto.isLDP t u hist) z x
    let Ival (i a i' a' j b j' b' : Fin k) : ℝ :=
      (1 / ((Nat.factorial k : ℝ) ^ 2)) *
        ∑ π : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
          ∑ hist : Fin t.1 → Z,
            prefixProb proto ((permMarginal P.fst π).prod (permMarginal P.snd σ)) u t.1 t.2.le hist *
              ∑ z : Z, channelMinWeight hkpos (proto.channel t u hist) z *
                (contrast4 (f_hz hist z) π σ i a j b * contrast4 (f_hz hist z) π σ i' a' j' b')
    -- Double-contrast expansion: LHS = (1/k⁴) ∑_{i,j,i',j'} D_ij D_i'j' ∑_{a,b,a',b'} Ival(...)
    have hexpand :
        (1 / ((Nat.factorial k : ℝ) ^ 2)) *
          ∑ π : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
            ∑ hist : Fin t.1 → Z,
              prefixProb proto ((permMarginal P.fst π).prod (permMarginal P.snd σ)) u t.1 t.2.le hist *
                ∑ z : Z, channelMinWeight hkpos (proto.channel t u hist) z *
                  (∑ x : Fin k × Fin k, covMatrix (permJointDist P π.symm σ.symm) x * f_hz hist z x) ^ 2 =
        (1 / (k : ℝ) ^ 4) *
          ∑ i : Fin k, ∑ j : Fin k, ∑ i' : Fin k, ∑ j' : Fin k,
            covMatrix P (i, j) * covMatrix P (i', j') *
              ∑ a : Fin k, ∑ a' : Fin k, ∑ b : Fin k, ∑ b' : Fin k, Ival i a i' a' j b j' b' := by
      -- Substitute inner_covMatrix_perm_eq_contrast and swap finite sums
      have hsq_eq (π σ : Equiv.Perm (Fin k)) (hist : Fin t.1 → Z) (z : Z) :
          (∑ x : Fin k × Fin k, covMatrix (permJointDist P π.symm σ.symm) x * f_hz hist z x) ^ 2 =
            (1 / (k : ℝ) ^ 4) *
              ∑ i : Fin k, ∑ j : Fin k, ∑ i' : Fin k, ∑ j' : Fin k,
                covMatrix P (i, j) * covMatrix P (i', j') *
                  ∑ a : Fin k, ∑ a' : Fin k, ∑ b : Fin k, ∑ b' : Fin k,
                    (contrast4 (f_hz hist z) π σ i a j b * contrast4 (f_hz hist z) π σ i' a' j' b') := by
        rw [inner_covMatrix_perm_eq_contrast hkpos P π σ (f_hz hist z), mul_pow,
          show (1 / (k : ℝ) ^ 2) ^ 2 = 1 / (k : ℝ) ^ 4 by ring]
        congr 1
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        have hinner : (covMatrix P (i, j) * ∑ a, ∑ b, contrast4 (f_hz hist z) π σ i a j b) *
              (covMatrix P (i', j') * ∑ a', ∑ b', contrast4 (f_hz hist z) π σ i' a' j' b') =
            covMatrix P (i, j) * covMatrix P (i', j') *
              ∑ a, ∑ a', ∑ b, ∑ b',
                (contrast4 (f_hz hist z) π σ i a j b * contrast4 (f_hz hist z) π σ i' a' j' b') := by
          have h1 : (∑ a : Fin k, ∑ b : Fin k, contrast4 (f_hz hist z) π σ i a j b) *
                (∑ a' : Fin k, ∑ b' : Fin k, contrast4 (f_hz hist z) π σ i' a' j' b') =
              ∑ a, ∑ a', ∑ b, ∑ b',
                (contrast4 (f_hz hist z) π σ i a j b * contrast4 (f_hz hist z) π σ i' a' j' b') := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
          rw [← h1]; ring
        exact hinner
      simp_rw [hsq_eq]
      -- Pull out 1/k⁴ and commute all 8 index sums past π, σ, hist, z
      have hmove : ∀ {α : Type} [Fintype α] (G : α → Fin k → Fin k → Fin k → Fin k →
          Fin k → Fin k → Fin k → Fin k → ℝ),
          (∑ x : α, ∑ i, ∑ j, ∑ i', ∑ j', ∑ a, ∑ a', ∑ b, ∑ b', G x i j i' j' a a' b b') =
          ∑ i, ∑ j, ∑ i', ∑ j', ∑ a, ∑ a', ∑ b, ∑ b', ∑ x : α, G x i j i' j' a a' b b' := by
        intro α _ G
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
      -- Expand both sides to the exact same 12-fold sum
      have hlhs_12 :
          (1 / ((Nat.factorial k : ℝ) ^ 2)) *
            ∑ π : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
              ∑ hist : Fin t.1 → Z,
                prefixProb proto ((permMarginal P.fst π).prod (permMarginal P.snd σ)) u t.1 t.2.le hist *
                  ∑ z : Z, channelMinWeight hkpos (proto.channel t u hist) z *
                    ((1 / (k : ℝ) ^ 4) *
                      ∑ i : Fin k, ∑ j : Fin k, ∑ i' : Fin k, ∑ j' : Fin k,
                        covMatrix P (i, j) * covMatrix P (i', j') *
                          ∑ a : Fin k, ∑ a' : Fin k, ∑ b : Fin k, ∑ b' : Fin k,
                            (contrast4 (f_hz hist z) π σ i a j b * contrast4 (f_hz hist z) π σ i' a' j' b')) =
          (1 / (k : ℝ) ^ 4) *
            ∑ i : Fin k, ∑ j : Fin k, ∑ i' : Fin k, ∑ j' : Fin k,
              ∑ a : Fin k, ∑ a' : Fin k, ∑ b : Fin k, ∑ b' : Fin k,
                ∑ π : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
                  ∑ hist : Fin t.1 → Z, ∑ z : Z,
                    (1 / ((Nat.factorial k : ℝ) ^ 2)) *
                      (covMatrix P (i, j) * covMatrix P (i', j') *
                        (prefixProb proto ((permMarginal P.fst π).prod (permMarginal P.snd σ)) u t.1 t.2.le hist *
                          channelMinWeight hkpos (proto.channel t u hist) z *
                          (contrast4 (f_hz hist z) π σ i a j b * contrast4 (f_hz hist z) π σ i' a' j' b'))) := by
        have hstep0 :
            (1 / ((Nat.factorial k : ℝ) ^ 2)) *
              ∑ π : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
                ∑ hist : Fin t.1 → Z,
                  prefixProb proto ((permMarginal P.fst π).prod (permMarginal P.snd σ)) u t.1 t.2.le hist *
                    ∑ z : Z, channelMinWeight hkpos (proto.channel t u hist) z *
                      ((1 / (k : ℝ) ^ 4) *
                        ∑ i : Fin k, ∑ j : Fin k, ∑ i' : Fin k, ∑ j' : Fin k,
                          covMatrix P (i, j) * covMatrix P (i', j') *
                            ∑ a : Fin k, ∑ a' : Fin k, ∑ b : Fin k, ∑ b' : Fin k,
                              (contrast4 (f_hz hist z) π σ i a j b * contrast4 (f_hz hist z) π σ i' a' j' b')) =
            (1 / (k : ℝ) ^ 4) *
              ∑ π : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
                ∑ hist : Fin t.1 → Z, ∑ z : Z,
                  ∑ i : Fin k, ∑ j : Fin k, ∑ i' : Fin k, ∑ j' : Fin k,
                    ∑ a : Fin k, ∑ a' : Fin k, ∑ b : Fin k, ∑ b' : Fin k,
                      (1 / ((Nat.factorial k : ℝ) ^ 2)) *
                        (covMatrix P (i, j) * covMatrix P (i', j') *
                          (prefixProb proto ((permMarginal P.fst π).prod (permMarginal P.snd σ)) u t.1 t.2.le hist *
                            channelMinWeight hkpos (proto.channel t u hist) z *
                            (contrast4 (f_hz hist z) π σ i a j b * contrast4 (f_hz hist z) π σ i' a' j' b'))) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun π _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun hist _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i' _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j' _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b' _ => by ring
        have hmove8 : ∀ {α : Type} [Fintype α]
            (F : α → Fin k → Fin k → Fin k → Fin k → Fin k → Fin k → Fin k → Fin k → ℝ),
            ∑ x : α, ∑ i : Fin k, ∑ j : Fin k, ∑ i' : Fin k, ∑ j' : Fin k,
              ∑ a : Fin k, ∑ a' : Fin k, ∑ b : Fin k, ∑ b' : Fin k, F x i j i' j' a a' b b' =
            ∑ i : Fin k, ∑ j : Fin k, ∑ i' : Fin k, ∑ j' : Fin k,
              ∑ a : Fin k, ∑ a' : Fin k, ∑ b : Fin k, ∑ b' : Fin k, ∑ x : α, F x i j i' j' a a' b b' := by
          intro α _ F
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i' _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j' _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a' _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
        rw [hstep0]; congr 1
        calc _ = ∑ π : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k), ∑ hist : Fin t.1 → Z,
              ∑ i : Fin k, ∑ j : Fin k, ∑ i' : Fin k, ∑ j' : Fin k,
                ∑ a : Fin k, ∑ a' : Fin k, ∑ b : Fin k, ∑ b' : Fin k, ∑ z : Z, _ :=
              Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun σ _ =>
                Finset.sum_congr rfl fun hist _ => hmove8 _
          _ = ∑ π : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
              ∑ i : Fin k, ∑ j : Fin k, ∑ i' : Fin k, ∑ j' : Fin k,
                ∑ a : Fin k, ∑ a' : Fin k, ∑ b : Fin k, ∑ b' : Fin k, ∑ hist : Fin t.1 → Z, ∑ z : Z, _ :=
              Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun σ _ => hmove8 _
          _ = ∑ π : Equiv.Perm (Fin k),
              ∑ i : Fin k, ∑ j : Fin k, ∑ i' : Fin k, ∑ j' : Fin k,
                ∑ a : Fin k, ∑ a' : Fin k, ∑ b : Fin k, ∑ b' : Fin k, ∑ σ : Equiv.Perm (Fin k), ∑ hist : Fin t.1 → Z, ∑ z : Z, _ :=
              Finset.sum_congr rfl fun π _ => hmove8 _
          _ = _ := hmove8 _
      rw [hlhs_12]; congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b' _ => ?_
      dsimp [Ival]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun π _ => Finset.sum_congr rfl fun σ _ =>
        Finset.sum_congr rfl fun hist _ => Finset.sum_congr rfl fun z _ => by ring
    -- Key estimate (eq:swap-estimate): bound |Ival i a i' a' j b j' b'| by case of row/col collision!
    have hI_triv (i a i' a' j b j' b' : Fin k) : |Ival i a i' a' j b j' b'| ≤ 4 := by
      dsimp [Ival]
      rw [abs_mul, abs_of_pos (by positivity)]
      have h1 : |∑ π : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
            ∑ hist : Fin t.1 → Z,
              prefixProb proto ((permMarginal P.fst π).prod (permMarginal P.snd σ)) u t.1 t.2.le hist *
                ∑ z : Z, channelMinWeight hkpos (proto.channel t u hist) z *
                  (contrast4 (f_hz hist z) π σ i a j b * contrast4 (f_hz hist z) π σ i' a' j' b')| ≤
          ((Nat.factorial k : ℝ) ^ 2) * 4 := by
        calc _ ≤ ∑ π : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
              ∑ hist : Fin t.1 → Z,
                prefixProb proto ((permMarginal P.fst π).prod (permMarginal P.snd σ)) u t.1 t.2.le hist *
                  ∑ z : Z, channelMinWeight hkpos (proto.channel t u hist) z * 4 := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => ?_)
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun hist _ => ?_)
              rw [abs_mul, abs_of_nonneg (prefixProb_nonneg ..)]
              refine mul_le_mul_of_nonneg_left ?_ (prefixProb_nonneg ..)
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
              rw [abs_mul, abs_of_nonneg (channelMinWeight_nonneg hkpos _ z)]
              refine mul_le_mul_of_nonneg_left ?_ (channelMinWeight_nonneg hkpos _ z)
              rw [abs_mul]
              have hc1 := abs_contrast4_le_two (hf_bd hist z) π σ i a j b
              have hc2 := abs_contrast4_le_two (hf_bd hist z) π σ i' a' j' b'
              nlinarith [abs_nonneg (contrast4 (f_hz hist z) π σ i a j b),
                abs_nonneg (contrast4 (f_hz hist z) π σ i' a' j' b')]
          _ ≤ ∑ π : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
                ∑ hist : Fin t.1 → Z,
                  prefixProb proto ((permMarginal P.fst π).prod (permMarginal P.snd σ)) u t.1 t.2.le hist * 4 := by
              refine Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun σ _ =>
                Finset.sum_le_sum fun hist _ => mul_le_mul_of_nonneg_left ?_ (prefixProb_nonneg ..)
              rw [← Finset.sum_mul]
              exact (mul_le_mul_of_nonneg_right (sum_channelMinWeight_le_one hkpos _) (by norm_num)).trans_eq (one_mul _)
          _ = ((Nat.factorial k : ℝ) ^ 2) * 4 := by
              simp only [← Finset.sum_mul, prefixProb_sum_one, one_mul,
                Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]; ring
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 1 / ((Nat.factorial k : ℝ) ^ 2))
      have hrew : (1 / ((Nat.factorial k : ℝ) ^ 2)) * (((Nat.factorial k : ℝ) ^ 2) * 4) = 4 := by
        field_simp [hfac_pos.ne']
      linarith only [hmul, hrew]
    -- Helper: active-swap averaging bound on |Ival| using four_swap_history_l1_bound!
    have hI_swap (i a i' a' j b j' b' : Fin k) (S : Finset (Fin 4))
        (hS_row : ((0 : Fin 4) ∈ S ↔ (1 : Fin 4) ∈ S) ∧
          ((0 : Fin 4) ∈ S → i ≠ i' ∧ i ≠ a' ∧ a ≠ i' ∧ a ≠ a'))
        (hS_col : ((2 : Fin 4) ∈ S ↔ (3 : Fin 4) ∈ S) ∧
          ((2 : Fin 4) ∈ S → j ≠ j' ∧ j ≠ b' ∧ b ≠ j' ∧ b ≠ b')) :
        |Ival i a i' a' j b j' b'| ≤
          C_sw * (Real.sqrt H) ^ S.card *
            (if (0 : Fin 4) ∈ S then |P.fst.pmf i - P.fst.pmf a| * |P.fst.pmf i' - P.fst.pmf a'| else 1) *
            (if (2 : Fin 4) ∈ S then |P.snd.pmf j - P.snd.pmf b| * |P.snd.pmf j' - P.snd.pmf b'| else 1) := by
      -- For each (π, σ), define the 4-swap config at (π, σ) acting on right of π, σ
      -- Averaging over B ∈ S.powerset via right-multiplication by commuting transpositions
      -- flips the sign of Φ by (-1)^|B| and shifts (p_π, q_σ) to N_{1_B}!
      let τ (idx : Fin 4) : Equiv.Perm (Fin k) :=
        match idx.1 with
        | 0 => Equiv.swap i a
        | 1 => Equiv.swap i' a'
        | 2 => Equiv.swap j b
        | _ => Equiv.swap j' b'
      let πAct (B : Finset (Fin 4)) (π : Equiv.Perm (Fin k)) : Equiv.Perm (Fin k) :=
        let π1 := if (0 : Fin 4) ∈ B then π * Equiv.swap i a else π
        if (1 : Fin 4) ∈ B then π1 * Equiv.swap i' a' else π1
      let σAct (B : Finset (Fin 4)) (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin k) :=
        let σ1 := if (2 : Fin 4) ∈ B then σ * Equiv.swap j b else σ
        if (3 : Fin 4) ∈ B then σ1 * Equiv.swap j' b' else σ1
      -- Each (πAct B, σAct B) is a bijection on S_k × S_k, and flips contrast product by (-1)^|B|
      have hflip (B : Finset (Fin 4)) (hB : B ⊆ S) (π σ : Equiv.Perm (Fin k)) (hist : Fin t.1 → Z) (z : Z) :
          contrast4 (f_hz hist z) (πAct B π) (σAct B σ) i a j b *
            contrast4 (f_hz hist z) (πAct B π) (σAct B σ) i' a' j' b' =
          ((-1 : ℝ) ^ B.card) *
            (contrast4 (f_hz hist z) π σ i a j b * contrast4 (f_hz hist z) π σ i' a' j' b') := by
        -- Compute each of the 4 factors (πAct B π i, πAct B π a, ...) by case on 0∈B, 1∈B, 2∈B, 3∈B
        have hdisj_r : (0 : Fin 4) ∈ B ∨ (1 : Fin 4) ∈ B → i ≠ i' ∧ i ≠ a' ∧ a ≠ i' ∧ a ≠ a' := by
          intro hor; rcases hor with h0 | h1
          · exact hS_row.2 (hB h0)
          · exact hS_row.2 (hS_row.1.mpr (hB h1))
        have hdisj_c : (2 : Fin 4) ∈ B ∨ (3 : Fin 4) ∈ B → j ≠ j' ∧ j ≠ b' ∧ b ≠ j' ∧ b ≠ b' := by
          intro hor; rcases hor with h2 | h3
          · exact hS_col.2 (hB h2)
          · exact hS_col.2 (hS_col.1.mpr (hB h3))
        have hcard_split : B.card =
            (if (0 : Fin 4) ∈ B then 1 else 0) + (if (1 : Fin 4) ∈ B then 1 else 0) +
            (if (2 : Fin 4) ∈ B then 1 else 0) + (if (3 : Fin 4) ∈ B then 1 else 0) := by
          have h1 : B.card = ∑ x : Fin 4, if x ∈ B then 1 else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
          rw [h1, Fin.sum_univ_four]
        rw [hcard_split, pow_add, pow_add, pow_add]
        -- Row effect of πAct B on (i, a) and (i', a')
        have hπ_i : πAct B π i = if (0 : Fin 4) ∈ B then π a else π i := by
          unfold πAct
          by_cases h0 : (0 : Fin 4) ∈ B <;> by_cases h1 : (1 : Fin 4) ∈ B
          · have hr := hdisj_r (Or.inl h0)
            simp [h0, h1, Equiv.swap_apply_of_ne_of_ne hr.1 hr.2.1, Equiv.swap_apply_left]
          · simp [h0, h1, Equiv.swap_apply_left]
          · have hr := hdisj_r (Or.inr h1)
            simp [h0, h1, Equiv.swap_apply_of_ne_of_ne hr.1 hr.2.1]
          · simp [h0, h1]
        have hπ_a : πAct B π a = if (0 : Fin 4) ∈ B then π i else π a := by
          unfold πAct
          by_cases h0 : (0 : Fin 4) ∈ B <;> by_cases h1 : (1 : Fin 4) ∈ B
          · have hr := hdisj_r (Or.inl h0)
            simp [h0, h1, Equiv.swap_apply_of_ne_of_ne hr.2.2.1 hr.2.2.2, Equiv.swap_apply_right]
          · simp [h0, h1, Equiv.swap_apply_right]
          · have hr := hdisj_r (Or.inr h1)
            simp [h0, h1, Equiv.swap_apply_of_ne_of_ne hr.2.2.1 hr.2.2.2]
          · simp [h0, h1]
        have hσ_j : σAct B σ j = if (2 : Fin 4) ∈ B then σ b else σ j := by
          unfold σAct
          by_cases h2 : (2 : Fin 4) ∈ B <;> by_cases h3 : (3 : Fin 4) ∈ B
          · have hc := hdisj_c (Or.inl h2)
            simp [h2, h3, Equiv.swap_apply_of_ne_of_ne hc.1 hc.2.1, Equiv.swap_apply_left]
          · simp [h2, h3, Equiv.swap_apply_left]
          · have hc := hdisj_c (Or.inr h3)
            simp [h2, h3, Equiv.swap_apply_of_ne_of_ne hc.1 hc.2.1]
          · simp [h2, h3]
        have hσ_b : σAct B σ b = if (2 : Fin 4) ∈ B then σ j else σ b := by
          unfold σAct
          by_cases h2 : (2 : Fin 4) ∈ B <;> by_cases h3 : (3 : Fin 4) ∈ B
          · have hc := hdisj_c (Or.inl h2)
            simp [h2, h3, Equiv.swap_apply_of_ne_of_ne hc.2.2.1 hc.2.2.2, Equiv.swap_apply_right]
          · simp [h2, h3, Equiv.swap_apply_right]
          · have hc := hdisj_c (Or.inr h3)
            simp [h2, h3, Equiv.swap_apply_of_ne_of_ne hc.2.2.1 hc.2.2.2]
          · simp [h2, h3]
        have hr1 : contrast4 (f_hz hist z) (πAct B π) (σAct B σ) i a j b =
            ((-1 : ℝ) ^ (if (0 : Fin 4) ∈ B then 1 else 0)) *
            ((-1 : ℝ) ^ (if (2 : Fin 4) ∈ B then 1 else 0)) *
            contrast4 (f_hz hist z) π σ i a j b := by
          unfold contrast4; rw [hπ_i, hπ_a, hσ_j, hσ_b]
          by_cases h0 : (0 : Fin 4) ∈ B <;> by_cases h2 : (2 : Fin 4) ∈ B <;> simp [h0, h2] <;> ring
        have hπ_i' : πAct B π i' = if (1 : Fin 4) ∈ B then π a' else π i' := by
          unfold πAct
          by_cases h0 : (0 : Fin 4) ∈ B <;> by_cases h1 : (1 : Fin 4) ∈ B
          · have hr := hdisj_r (Or.inl h0)
            simp [h0, h1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hr.2.1.symm hr.2.2.2.symm]
          · have hr := hdisj_r (Or.inl h0)
            simp [h0, h1, Equiv.swap_apply_of_ne_of_ne hr.1.symm hr.2.2.1.symm]
          · simp [h0, h1, Equiv.swap_apply_left]
          · simp [h0, h1]
        have hπ_a' : πAct B π a' = if (1 : Fin 4) ∈ B then π i' else π a' := by
          unfold πAct
          by_cases h0 : (0 : Fin 4) ∈ B <;> by_cases h1 : (1 : Fin 4) ∈ B
          · have hr := hdisj_r (Or.inl h0)
            simp [h0, h1, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hr.1.symm hr.2.2.1.symm]
          · have hr := hdisj_r (Or.inl h0)
            simp [h0, h1, Equiv.swap_apply_of_ne_of_ne hr.2.1.symm hr.2.2.2.symm]
          · simp [h0, h1, Equiv.swap_apply_right]
          · simp [h0, h1]
        have hσ_j' : σAct B σ j' = if (3 : Fin 4) ∈ B then σ b' else σ j' := by
          unfold σAct
          by_cases h2 : (2 : Fin 4) ∈ B <;> by_cases h3 : (3 : Fin 4) ∈ B
          · have hc := hdisj_c (Or.inl h2)
            simp [h2, h3, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hc.2.1.symm hc.2.2.2.symm]
          · have hc := hdisj_c (Or.inl h2)
            simp [h2, h3, Equiv.swap_apply_of_ne_of_ne hc.1.symm hc.2.2.1.symm]
          · simp [h2, h3, Equiv.swap_apply_left]
          · simp [h2, h3]
        have hσ_b' : σAct B σ b' = if (3 : Fin 4) ∈ B then σ j' else σ b' := by
          unfold σAct
          by_cases h2 : (2 : Fin 4) ∈ B <;> by_cases h3 : (3 : Fin 4) ∈ B
          · have hc := hdisj_c (Or.inl h2)
            simp [h2, h3, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hc.1.symm hc.2.2.1.symm]
          · have hc := hdisj_c (Or.inl h2)
            simp [h2, h3, Equiv.swap_apply_of_ne_of_ne hc.2.1.symm hc.2.2.2.symm]
          · simp [h2, h3, Equiv.swap_apply_right]
          · simp [h2, h3]
        have hr2 : contrast4 (f_hz hist z) (πAct B π) (σAct B σ) i' a' j' b' =
            ((-1 : ℝ) ^ (if (1 : Fin 4) ∈ B then 1 else 0)) *
            ((-1 : ℝ) ^ (if (3 : Fin 4) ∈ B then 1 else 0)) *
            contrast4 (f_hz hist z) π σ i' a' j' b' := by
          unfold contrast4; rw [hπ_i', hπ_a', hσ_j', hσ_b']
          by_cases h1 : (1 : Fin 4) ∈ B <;> by_cases h3 : (3 : Fin 4) ∈ B <;> simp [h1, h3] <;> ring
        rw [hr1, hr2]; ring
      -- For fixed (π, σ), build the SwapConfig at (permMarginal P.fst π, permMarginal P.snd σ)
      let cfg_πσ (π σ : Equiv.Perm (Fin k)) : SwapConfig k :=
        { p := permMarginal P.fst π
          q := permMarginal P.snd σ
          S := S
          i₁ := π i, a₁ := π a, i₂ := π i', a₂ := π a'
          j₁ := σ j, b₁ := σ b, j₂ := σ j', b₂ := σ b'
          row_disj := fun h0 _ => by
            have hd := hS_row.2 h0
            exact ⟨π.injective.ne hd.1, π.injective.ne hd.2.1, π.injective.ne hd.2.2.1, π.injective.ne hd.2.2.2⟩
          col_disj := fun h2 _ => by
            have hd := hS_col.2 h2
            exact ⟨σ.injective.ne hd.1, σ.injective.ne hd.2.1, σ.injective.ne hd.2.2.1, σ.injective.ne hd.2.2.2⟩ }
      -- Match permMarginal at πAct B π with pTheta at 1_B!
      have hdist_eq (π σ : Equiv.Perm (Fin k)) (B : Finset (Fin 4)) (hB : B ⊆ S) :
          (permMarginal P.fst (πAct B π)).prod (permMarginal P.snd (σAct B σ)) =
            (cfg_πσ π σ).distTheta (fun idx => if idx ∈ B then 1 else 0)
              (fun idx => by split_ifs <;> norm_num) := by
        have hdisj_r : (0 : Fin 4) ∈ S → (1 : Fin 4) ∈ S → i ≠ i' ∧ i ≠ a' ∧ a ≠ i' ∧ a ≠ a' :=
          fun h0 _ => hS_row.2 h0
        have hdisj_c : (2 : Fin 4) ∈ S → (3 : Fin 4) ∈ S → j ≠ j' ∧ j ≠ b' ∧ b ≠ j' ∧ b ≠ b' :=
          fun h2 _ => hS_col.2 h2
        have hpmf : ((permMarginal P.fst (πAct B π)).prod (permMarginal P.snd (σAct B σ))).pmf =
            ((cfg_πσ π σ).distTheta (fun idx => if idx ∈ B then 1 else 0)
              (fun idx => by split_ifs <;> norm_num)).pmf := by
          funext ⟨x, y⟩
          simp only [ProbDist.prod, SwapConfig.distTheta]
          congr 1
          · -- Row marginal: (permMarginal P.fst (πAct B π)).pmf x = (cfg_πσ π σ).pTheta (1_B) x
            have hmul_s : ∀ (p₁ p₂ : Equiv.Perm (Fin k)) (y : Fin k), (p₁ * p₂).symm y = p₂.symm (p₁.symm y) :=
              fun _ _ _ => rfl
            unfold permMarginal SwapConfig.pTheta SwapConfig.rowDelta cfg_πσ πAct
            dsimp only
            by_cases h0 : (0 : Fin 4) ∈ B <;> by_cases h1 : (1 : Fin 4) ∈ B
            · have h0S : (0 : Fin 4) ∈ S := hB h0
              have h1S : (1 : Fin 4) ∈ S := hB h1
              have hd := hdisj_r h0S h1S
              simp only [h0, h1, h0S, h1S, ↓reduceIte, one_mul, show (1 : Fin 2) ≠ 0 by decide,
                hmul_s, Equiv.symm_swap, permMarginal]
              by_cases hxi : x = π i
              · subst hxi
                rw [Equiv.symm_apply_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hd.2.2.1 hd.2.2.2]
                simp [π.injective.ne hd.1, π.injective.ne hd.2.1]; split_ifs with h <;> simp [h]
              · by_cases hxa : x = π a
                · subst hxa
                  rw [Equiv.symm_apply_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hd.1 hd.2.1]
                  simp [hxi, π.injective.ne hd.2.2.1, π.injective.ne hd.2.2.2]; split_ifs with h <;> simp [h]
                · by_cases hxi' : x = π i'
                  · subst hxi'
                    rw [Equiv.symm_apply_apply, Equiv.swap_apply_of_ne_of_ne hd.1.symm hd.2.2.1.symm, Equiv.swap_apply_left]
                    simp [hxi, hxa]; split_ifs with h <;> simp [h]
                  · by_cases hxa' : x = π a'
                    · subst hxa'
                      rw [Equiv.symm_apply_apply, Equiv.swap_apply_of_ne_of_ne hd.2.1.symm hd.2.2.2.symm, Equiv.swap_apply_right]
                      simp [hxi, hxa, hxi']; split_ifs with h <;> simp [h]
                    · have hne1 : π.symm x ≠ i := fun h => hxi (by rw [← h, Equiv.apply_symm_apply])
                      have hne2 : π.symm x ≠ a := fun h => hxa (by rw [← h, Equiv.apply_symm_apply])
                      have hne3 : π.symm x ≠ i' := fun h => hxi' (by rw [← h, Equiv.apply_symm_apply])
                      have hne4 : π.symm x ≠ a' := fun h => hxa' (by rw [← h, Equiv.apply_symm_apply])
                      simp [hxi, hxa, hxi', hxa', Equiv.swap_apply_of_ne_of_ne hne1 hne2,
                        Equiv.swap_apply_of_ne_of_ne hne3 hne4]
            · have h0S : (0 : Fin 4) ∈ S := hB h0
              simp only [h0, h1, h0S, ↓reduceIte, one_mul, zero_mul, add_zero, hmul_s, Equiv.symm_swap, permMarginal]
              by_cases hxi : x = π i
              · subst hxi; rw [Equiv.symm_apply_apply, Equiv.swap_apply_left]; simp; split_ifs with h <;> simp [h]
              · by_cases hxa : x = π a
                · subst hxa; rw [Equiv.symm_apply_apply, Equiv.swap_apply_right]; simp [hxi]; split_ifs with h <;> simp [h]
                · have hne1 : π.symm x ≠ i := fun h => hxi (by rw [← h, Equiv.apply_symm_apply])
                  have hne2 : π.symm x ≠ a := fun h => hxa (by rw [← h, Equiv.apply_symm_apply])
                  simp [hxi, hxa, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
            · have h1S : (1 : Fin 4) ∈ S := hB h1
              simp only [h0, h1, h1S, ↓reduceIte, one_mul, zero_mul, add_zero, show (1 : Fin 2) ≠ 0 by decide,
                hmul_s, Equiv.symm_swap, permMarginal]
              by_cases hxi' : x = π i'
              · subst hxi'; rw [Equiv.symm_apply_apply, Equiv.swap_apply_left]; simp; split_ifs with h <;> simp [h]
              · by_cases hxa' : x = π a'
                · subst hxa'; rw [Equiv.symm_apply_apply, Equiv.swap_apply_right]; simp [hxi']; split_ifs with h <;> simp [h]
                · have hne3 : π.symm x ≠ i' := fun h => hxi' (by rw [← h, Equiv.apply_symm_apply])
                  have hne4 : π.symm x ≠ a' := fun h => hxa' (by rw [← h, Equiv.apply_symm_apply])
                  simp [hxi', hxa', Equiv.swap_apply_of_ne_of_ne hne3 hne4]
            · simp [h0, h1, permMarginal]
          · -- Column marginal: identical
            have hmul_s : ∀ (p₁ p₂ : Equiv.Perm (Fin k)) (z : Fin k), (p₁ * p₂).symm z = p₂.symm (p₁.symm z) :=
              fun _ _ _ => rfl
            unfold permMarginal SwapConfig.qTheta SwapConfig.colDelta cfg_πσ σAct
            dsimp only
            by_cases h2 : (2 : Fin 4) ∈ B <;> by_cases h3 : (3 : Fin 4) ∈ B
            · have h2S : (2 : Fin 4) ∈ S := hB h2
              have h3S : (3 : Fin 4) ∈ S := hB h3
              have hd := hdisj_c h2S h3S
              simp only [h2, h3, h2S, h3S, ↓reduceIte, one_mul, show (1 : Fin 2) ≠ 0 by decide,
                hmul_s, Equiv.symm_swap, permMarginal]
              by_cases hyj : y = σ j
              · subst hyj
                rw [Equiv.symm_apply_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hd.2.2.1 hd.2.2.2]
                simp [σ.injective.ne hd.1, σ.injective.ne hd.2.1]; split_ifs with h <;> simp [h]
              · by_cases hyb : y = σ b
                · subst hyb
                  rw [Equiv.symm_apply_apply, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hd.1 hd.2.1]
                  simp [hyj, σ.injective.ne hd.2.2.1, σ.injective.ne hd.2.2.2]; split_ifs with h <;> simp [h]
                · by_cases hyj' : y = σ j'
                  · subst hyj'
                    rw [Equiv.symm_apply_apply, Equiv.swap_apply_of_ne_of_ne hd.1.symm hd.2.2.1.symm, Equiv.swap_apply_left]
                    simp [hyj, hyb]; split_ifs with h <;> simp [h]
                  · by_cases hyb' : y = σ b'
                    · subst hyb'
                      rw [Equiv.symm_apply_apply, Equiv.swap_apply_of_ne_of_ne hd.2.1.symm hd.2.2.2.symm, Equiv.swap_apply_right]
                      simp [hyj, hyb, hyj']; split_ifs with h <;> simp [h]
                    · have hne1 : σ.symm y ≠ j := fun h => hyj (by rw [← h, Equiv.apply_symm_apply])
                      have hne2 : σ.symm y ≠ b := fun h => hyb (by rw [← h, Equiv.apply_symm_apply])
                      have hne3 : σ.symm y ≠ j' := fun h => hyj' (by rw [← h, Equiv.apply_symm_apply])
                      have hne4 : σ.symm y ≠ b' := fun h => hyb' (by rw [← h, Equiv.apply_symm_apply])
                      simp [hyj, hyb, hyj', hyb', Equiv.swap_apply_of_ne_of_ne hne1 hne2,
                        Equiv.swap_apply_of_ne_of_ne hne3 hne4]
            · have h2S : (2 : Fin 4) ∈ S := hB h2
              simp only [h2, h3, h2S, ↓reduceIte, one_mul, zero_mul, add_zero, hmul_s, Equiv.symm_swap, permMarginal]
              by_cases hyj : y = σ j
              · subst hyj; rw [Equiv.symm_apply_apply, Equiv.swap_apply_left]; simp; split_ifs with h <;> simp [h]
              · by_cases hyb : y = σ b
                · subst hyb; rw [Equiv.symm_apply_apply, Equiv.swap_apply_right]; simp [hyj]; split_ifs with h <;> simp [h]
                · have hne1 : σ.symm y ≠ j := fun h => hyj (by rw [← h, Equiv.apply_symm_apply])
                  have hne2 : σ.symm y ≠ b := fun h => hyb (by rw [← h, Equiv.apply_symm_apply])
                  simp [hyj, hyb, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
            · have h3S : (3 : Fin 4) ∈ S := hB h3
              simp only [h2, h3, h3S, ↓reduceIte, one_mul, zero_mul, add_zero, show (1 : Fin 2) ≠ 0 by decide,
                hmul_s, Equiv.symm_swap, permMarginal]
              by_cases hyj' : y = σ j'
              · subst hyj'; rw [Equiv.symm_apply_apply, Equiv.swap_apply_left]; simp; split_ifs with h <;> simp [h]
              · by_cases hyb' : y = σ b'
                · subst hyb'; rw [Equiv.symm_apply_apply, Equiv.swap_apply_right]; simp [hyj']; split_ifs with h <;> simp [h]
                · have hne3 : σ.symm y ≠ j' := fun h => hyj' (by rw [← h, Equiv.apply_symm_apply])
                  have hne4 : σ.symm y ≠ b' := fun h => hyb' (by rw [← h, Equiv.apply_symm_apply])
                  simp [hyj', hyb', Equiv.swap_apply_of_ne_of_ne hne3 hne4]
            · simp [h2, h3, permMarginal]
        exact (ProbDist.mk.injEq ..).mpr hpmf
      -- Average Ival over B ∈ S.powerset (of cardinality 2^|S|)
      have havg_I : Ival i a i' a' j b j' b' =
          (1 / ((2 : ℝ) ^ S.card * (Nat.factorial k : ℝ) ^ 2)) *
            ∑ π : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
              ∑ hist : Fin t.1 → Z,
                altCubeSum S (fun θ => dPrefixProb proto (cfg_πσ π σ) u t.1 t.2.le ∅ θ hist) *
                  ∑ z : Z, channelMinWeight hkpos (proto.channel t u hist) z *
                    (contrast4 (f_hz hist z) π σ i a j b * contrast4 (f_hz hist z) π σ i' a' j' b') := by
        have hper_B (B : Finset (Fin 4)) (hB : B ∈ S.powerset) :
            Ival i a i' a' j b j' b' =
              (1 / ((Nat.factorial k : ℝ) ^ 2)) *
                ∑ π : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
                  ∑ hist : Fin t.1 → Z,
                    ((-1 : ℝ) ^ B.card) *
                      dPrefixProb proto (cfg_πσ π σ) u t.1 t.2.le ∅ (fun idx => if idx ∈ B then 1 else 0) hist *
                      ∑ z : Z, channelMinWeight hkpos (proto.channel t u hist) z *
                        (contrast4 (f_hz hist z) π σ i a j b * contrast4 (f_hz hist z) π σ i' a' j' b') := by
          -- Reindex (π, σ) by the bijection (πAct B, σAct B)
          let eπ : Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin k) :=
            (if (0 : Fin 4) ∈ B then Equiv.mulRight (Equiv.swap i a) else Equiv.refl _).trans
              (if (1 : Fin 4) ∈ B then Equiv.mulRight (Equiv.swap i' a') else Equiv.refl _)
          let eσ : Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin k) :=
            (if (2 : Fin 4) ∈ B then Equiv.mulRight (Equiv.swap j b) else Equiv.refl _).trans
              (if (3 : Fin 4) ∈ B then Equiv.mulRight (Equiv.swap j' b') else Equiv.refl _)
          have heπ (π : Equiv.Perm (Fin k)) : eπ π = πAct B π := by
            dsimp [eπ, πAct]; split_ifs <;> rfl
          have heσ (σ : Equiv.Perm (Fin k)) : eσ σ = σAct B σ := by
            dsimp [eσ, σAct]; split_ifs <;> rfl
          dsimp [Ival]
          congr 1
          rw [← Equiv.sum_comp eπ]
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [← Equiv.sum_comp eσ]
          refine Finset.sum_congr rfl fun σ _ => ?_
          simp_rw [heπ, heσ]
          refine Finset.sum_congr rfl fun hist _ => ?_
          rw [hdist_eq π σ B (Finset.mem_powerset.mp hB),
            ← dPrefixProb_empty proto (cfg_πσ π σ) u _ _ t.1 t.2.le hist]
          simp_rw [hflip B (Finset.mem_powerset.mp hB) π σ hist]
          simp_rw [mul_left_comm (channelMinWeight hkpos _ _) ((-1 : ℝ) ^ B.card)]
          rw [← Finset.mul_sum]; ring
        have hsum_B : ((2 : ℝ) ^ S.card) * Ival i a i' a' j b j' b' =
            ∑ B ∈ S.powerset, Ival i a i' a' j b j' b' := by
          rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ S.card := by positivity
        rw [← mul_right_inj' hpos2.ne', hsum_B]
        rw [Finset.sum_congr rfl hper_B]
        rw [← Finset.mul_sum, Finset.sum_comm]
        have hswap2 : ∑ π : Equiv.Perm (Fin k), ∑ B ∈ S.powerset, ∑ σ : Equiv.Perm (Fin k),
              ∑ hist : Fin t.1 → Z, ((-1 : ℝ) ^ B.card) *
                dPrefixProb proto (cfg_πσ π σ) u t.1 t.2.le ∅ (fun idx => if idx ∈ B then 1 else 0) hist *
                ∑ z : Z, channelMinWeight hkpos (proto.channel t u hist) z *
                  (contrast4 (f_hz hist z) π σ i a j b * contrast4 (f_hz hist z) π σ i' a' j' b') =
            ∑ π : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k), ∑ hist : Fin t.1 → Z,
              altCubeSum S (fun θ => dPrefixProb proto (cfg_πσ π σ) u t.1 t.2.le ∅ θ hist) *
                ∑ z : Z, channelMinWeight hkpos (proto.channel t u hist) z *
                  (contrast4 (f_hz hist z) π σ i a j b * contrast4 (f_hz hist z) π σ i' a' j' b') := by
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun hist _ => ?_
          rw [← Finset.sum_mul]; rfl
        rw [hswap2]; field_simp [hpos2.ne', hfac_pos.ne']
      -- Take absolute values and apply four_swap_history_l1_bound!
      rw [havg_I, abs_mul, abs_of_pos (by positivity)]
      have hgap_prod (π σ : Equiv.Perm (Fin k)) :
          ∏ idx ∈ S, (cfg_πσ π σ).gap idx =
            (if (0 : Fin 4) ∈ S then |P.fst.pmf i - P.fst.pmf a| * |P.fst.pmf i' - P.fst.pmf a'| else 1) *
            (if (2 : Fin 4) ∈ S then |P.snd.pmf j - P.snd.pmf b| * |P.snd.pmf j' - P.snd.pmf b'| else 1) := by
        have hg0 : (cfg_πσ π σ).gap 0 = |P.fst.pmf i - P.fst.pmf a| := by simp [SwapConfig.gap, cfg_πσ, permMarginal]
        have hg1' : (cfg_πσ π σ).gap 1 = |P.fst.pmf i' - P.fst.pmf a'| := by simp [SwapConfig.gap, cfg_πσ, permMarginal]
        have hg2 : (cfg_πσ π σ).gap 2 = |P.snd.pmf j - P.snd.pmf b| := by simp [SwapConfig.gap, cfg_πσ, permMarginal]
        have hg3' : (cfg_πσ π σ).gap 3 = |P.snd.pmf j' - P.snd.pmf b'| := by simp [SwapConfig.gap, cfg_πσ, permMarginal]
        by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h2 : (2 : Fin 4) ∈ S
        · have h1 := hS_row.1.mp h0; have h3 := hS_col.1.mp h2
          have hSeq : S = Finset.univ := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
          rw [hSeq, Fin.prod_univ_four, hg0, hg1', hg2, hg3']; simp [h0, h2]; ring
        · have h1 := hS_row.1.mp h0; have h3 : (3 : Fin 4) ∉ S := fun h => h2 (hS_col.1.mpr h)
          have hSeq : S = {0, 1} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
          rw [hSeq, Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1), hg0, hg1']; simp [h0, h2]
        · have h1 : (1 : Fin 4) ∉ S := fun h => h0 (hS_row.1.mpr h); have h3 := hS_col.1.mp h2
          have hSeq : S = {2, 3} := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
          rw [hSeq, Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3), hg2, hg3']; simp [h0, h2]
        · have h1 : (1 : Fin 4) ∉ S := fun h => h0 (hS_row.1.mpr h)
          have h3 : (3 : Fin 4) ∉ S := fun h => h2 (hS_col.1.mpr h)
          have hSeq : S = ∅ := by ext x; fin_cases x <;> simp [h0, h1, h2, h3]
          rw [hSeq]; simp [h0, h2]
      have hC_le : 4 * Real.sqrt (martConst S.card) / (2 : ℝ) ^ S.card ≤ C_sw := by
        have hcard_le4 : S.card ≤ 4 := by
          have := Finset.card_le_univ S; simpa using this
        have h1 : martConst S.card ≤ martConst 4 := martConst_mono hcard_le4
        have h2 : Real.sqrt (martConst S.card) ≤ 10 ^ 6 := by
          calc Real.sqrt (martConst S.card) ≤ Real.sqrt (martConst 4) := Real.sqrt_le_sqrt h1
            _ = 10 ^ 6 := by
                rw [show martConst 4 = (10 ^ 6 : ℝ) ^ 2 by norm_num [martConst],
                  Real.sqrt_sq (by positivity)]
        have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ S.card := one_le_pow₀ (by norm_num)
        rw [div_le_iff₀ (by positivity)]
        dsimp [C_sw]; nlinarith [Real.sqrt_nonneg (martConst S.card)]
      -- Bound inner sum over hist, z by 4 * L¹(altCubeSum) ≤ 4 * √(C_|S|) * H^(|S|/2) * ∏ Δ_b
      have hper_πσ (π σ : Equiv.Perm (Fin k)) :
          |∑ hist : Fin t.1 → Z,
              altCubeSum S (fun θ => dPrefixProb proto (cfg_πσ π σ) u t.1 t.2.le ∅ θ hist) *
                ∑ z : Z, channelMinWeight hkpos (proto.channel t u hist) z *
                  (contrast4 (f_hz hist z) π σ i a j b * contrast4 (f_hz hist z) π σ i' a' j' b')| ≤
            4 * Real.sqrt (martConst S.card) * (Real.sqrt H) ^ S.card *
              ((if (0 : Fin 4) ∈ S then |P.fst.pmf i - P.fst.pmf a| * |P.fst.pmf i' - P.fst.pmf a'| else 1) *
               (if (2 : Fin 4) ∈ S then |P.snd.pmf j - P.snd.pmf b| * |P.snd.pmf j' - P.snd.pmf b'| else 1)) := by
        calc _ ≤ ∑ hist : Fin t.1 → Z,
              |altCubeSum S (fun θ => dPrefixProb proto (cfg_πσ π σ) u t.1 t.2.le ∅ θ hist)| * 4 := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun hist _ => ?_)
              rw [abs_mul]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              calc |∑ z : Z, channelMinWeight hkpos (proto.channel t u hist) z *
                      (contrast4 (f_hz hist z) π σ i a j b * contrast4 (f_hz hist z) π σ i' a' j' b')|
                  ≤ ∑ z : Z, channelMinWeight hkpos (proto.channel t u hist) z * 4 := by
                    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
                    rw [abs_mul, abs_of_nonneg (channelMinWeight_nonneg hkpos _ z)]
                    refine mul_le_mul_of_nonneg_left ?_ (channelMinWeight_nonneg hkpos _ z)
                    rw [abs_mul]
                    have hc1 := abs_contrast4_le_two (hf_bd hist z) π σ i a j b
                    have hc2 := abs_contrast4_le_two (hf_bd hist z) π σ i' a' j' b'
                    nlinarith [abs_nonneg (contrast4 (f_hz hist z) π σ i a j b),
                      abs_nonneg (contrast4 (f_hz hist z) π σ i' a' j' b')]
                _ ≤ 4 := by
                    rw [← Finset.sum_mul]
                    exact (mul_le_mul_of_nonneg_right (sum_channelMinWeight_le_one hkpos _) (by norm_num)).trans_eq (one_mul _)
          _ = 4 * ∑ hist : Fin t.1 → Z,
                |altCubeSum S (fun θ => dPrefixProb proto (cfg_πσ π σ) u t.1 t.2.le ∅ θ hist)| := by
              rw [← Finset.sum_mul, mul_comm]
          _ ≤ 4 * (Real.sqrt (martConst S.card) * (Real.sqrt H) ^ S.card * ∏ idx ∈ S, (cfg_πσ π σ).gap idx) :=
              mul_le_mul_of_nonneg_left (four_swap_history_l1_bound hkpos hε0 hε1 proto (cfg_πσ π σ) u t.1 t.2.le)
                (by norm_num)
          _ = _ := by rw [hgap_prod π σ]; ring
      -- Average over (π, σ) and apply hC_le
      have htot_abs : |∑ π : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
            ∑ hist : Fin t.1 → Z,
              altCubeSum S (fun θ => dPrefixProb proto (cfg_πσ π σ) u t.1 t.2.le ∅ θ hist) *
                ∑ z : Z, channelMinWeight hkpos (proto.channel t u hist) z *
                  (contrast4 (f_hz hist z) π σ i a j b * contrast4 (f_hz hist z) π σ i' a' j' b')| ≤
          ((Nat.factorial k : ℝ) ^ 2) *
            (4 * Real.sqrt (martConst S.card) * (Real.sqrt H) ^ S.card *
              ((if (0 : Fin 4) ∈ S then |P.fst.pmf i - P.fst.pmf a| * |P.fst.pmf i' - P.fst.pmf a'| else 1) *
               (if (2 : Fin 4) ∈ S then |P.snd.pmf j - P.snd.pmf b| * |P.snd.pmf j' - P.snd.pmf b'| else 1))) := by
        calc _ ≤ ∑ π : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
              4 * Real.sqrt (martConst S.card) * (Real.sqrt H) ^ S.card *
                ((if (0 : Fin 4) ∈ S then |P.fst.pmf i - P.fst.pmf a| * |P.fst.pmf i' - P.fst.pmf a'| else 1) *
                 (if (2 : Fin 4) ∈ S then |P.snd.pmf j - P.snd.pmf b| * |P.snd.pmf j' - P.snd.pmf b'| else 1)) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ =>
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => hper_πσ π σ))
          _ = _ := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]; ring
      have hmul := mul_le_mul_of_nonneg_left htot_abs
        (by positivity : (0 : ℝ) ≤ 1 / ((2 : ℝ) ^ S.card * (Nat.factorial k : ℝ) ^ 2))
      have hrew : (1 / ((2 : ℝ) ^ S.card * (Nat.factorial k : ℝ) ^ 2)) *
            (((Nat.factorial k : ℝ) ^ 2) *
              (4 * Real.sqrt (martConst S.card) * (Real.sqrt H) ^ S.card *
                ((if (0 : Fin 4) ∈ S then |P.fst.pmf i - P.fst.pmf a| * |P.fst.pmf i' - P.fst.pmf a'| else 1) *
                 (if (2 : Fin 4) ∈ S then |P.snd.pmf j - P.snd.pmf b| * |P.snd.pmf j' - P.snd.pmf b'| else 1)))) =
          (4 * Real.sqrt (martConst S.card) / (2 : ℝ) ^ S.card) * (Real.sqrt H) ^ S.card *
            (if (0 : Fin 4) ∈ S then |P.fst.pmf i - P.fst.pmf a| * |P.fst.pmf i' - P.fst.pmf a'| else 1) *
            (if (2 : Fin 4) ∈ S then |P.snd.pmf j - P.snd.pmf b| * |P.snd.pmf j' - P.snd.pmf b'| else 1) := by
        field_simp [hfac_pos.ne']
      rw [hrew] at hmul
      have hnn_rest : 0 ≤ (Real.sqrt H) ^ S.card *
          (if (0 : Fin 4) ∈ S then |P.fst.pmf i - P.fst.pmf a| * |P.fst.pmf i' - P.fst.pmf a'| else 1) *
          (if (2 : Fin 4) ∈ S then |P.snd.pmf j - P.snd.pmf b| * |P.snd.pmf j' - P.snd.pmf b'| else 1) := by
        refine mul_nonneg (mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) ?_) ?_ <;>
          (split_ifs <;> positivity)
      have hfin := mul_le_mul_of_nonneg_right hC_le hnn_rest
      linarith [hmul, hfin]
    -- Now partition (i, a, i', a'; j, b, j', b') into the 4 collision cases!
    let rowColl (i a i' a' : Fin k) : Prop := i = i' ∨ i = a' ∨ a = i' ∨ a = a'
    let colColl (j b j' b' : Fin k) : Prop := j = j' ∨ j = b' ∨ b = j' ∨ b = b'
    have hI_4cases (i a i' a' j b j' b' : Fin k) :
        |Ival i a i' a' j b j' b'| ≤
          C_sw * H ^ 2 * |P.fst.pmf i - P.fst.pmf a| * |P.fst.pmf i' - P.fst.pmf a'| *
            |P.snd.pmf j - P.snd.pmf b| * |P.snd.pmf j' - P.snd.pmf b'| +
          (if rowColl i a i' a' then
            C_sw * H * |P.snd.pmf j - P.snd.pmf b| * |P.snd.pmf j' - P.snd.pmf b'| else 0) +
          (if colColl j b j' b' then
            C_sw * H * |P.fst.pmf i - P.fst.pmf a| * |P.fst.pmf i' - P.fst.pmf a'| else 0) +
          (if rowColl i a i' a' ∧ colColl j b j' b' then C_sw else 0) := by
      have hC_ge4 : 4 ≤ C_sw := by dsimp [C_sw]; norm_num
      have hnn1 : 0 ≤ C_sw * H ^ 2 * |P.fst.pmf i - P.fst.pmf a| * |P.fst.pmf i' - P.fst.pmf a'| *
          |P.snd.pmf j - P.snd.pmf b| * |P.snd.pmf j' - P.snd.pmf b'| := by dsimp [C_sw]; positivity
      have hnn2 : 0 ≤ (if rowColl i a i' a' then
          C_sw * H * |P.snd.pmf j - P.snd.pmf b| * |P.snd.pmf j' - P.snd.pmf b'| else 0) := by
        split_ifs; dsimp [C_sw]; positivity; exact le_rfl
      have hnn3 : 0 ≤ (if colColl j b j' b' then
          C_sw * H * |P.fst.pmf i - P.fst.pmf a| * |P.fst.pmf i' - P.fst.pmf a'| else 0) := by
        split_ifs; dsimp [C_sw]; positivity; exact le_rfl
      have hnn4 : 0 ≤ (if rowColl i a i' a' ∧ colColl j b j' b' then C_sw else 0) := by
        split_ifs; dsimp [C_sw]; positivity; exact le_rfl
      by_cases hr : rowColl i a i' a' <;> by_cases hc : colColl j b j' b'
      · -- Both collide: |I| ≤ 4 ≤ C_sw
        have h4 := (hI_triv i a i' a' j b j' b').trans hC_ge4
        have hnn2' : 0 ≤ C_sw * H * |P.snd.pmf j - P.snd.pmf b| * |P.snd.pmf j' - P.snd.pmf b'| := by
          dsimp [C_sw]; positivity
        have hnn3' : 0 ≤ C_sw * H * |P.fst.pmf i - P.fst.pmf a| * |P.fst.pmf i' - P.fst.pmf a'| := by
          dsimp [C_sw]; positivity
        simp only [hr, hc, and_self, ↓reduceIte]; linarith only [h4, hnn1, hnn2', hnn3']
      · -- Only rows collide: S = {2, 3}
        have hnc : j ≠ j' ∧ j ≠ b' ∧ b ≠ j' ∧ b ≠ b' := by
          dsimp [colColl] at hc; push Not at hc; exact hc
        have h23 := hI_swap i a i' a' j b j' b' {2, 3}
          ⟨by decide, fun h => by exfalso; revert h; decide⟩
          ⟨by decide, fun _ => hnc⟩
        have hcard2 : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
        rw [hcard2, Real.sq_sqrt hH_pos.le] at h23
        simp only [show (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) by decide,
          show (2 : Fin 4) ∈ ({2, 3} : Finset (Fin 4)) by decide, ↓reduceIte, mul_one] at h23
        rw [if_pos hr]
        have hrew : C_sw * H * (|P.snd.pmf j - P.snd.pmf b| * |P.snd.pmf j' - P.snd.pmf b'|) =
            C_sw * H * |P.snd.pmf j - P.snd.pmf b| * |P.snd.pmf j' - P.snd.pmf b'| := by ring
        linarith only [h23, hrew, hnn1, hnn3, hnn4]
      · -- Only columns collide: S = {0, 1}
        have hnr : i ≠ i' ∧ i ≠ a' ∧ a ≠ i' ∧ a ≠ a' := by
          dsimp [rowColl] at hr; push Not at hr; exact hr
        have h01 := hI_swap i a i' a' j b j' b' {0, 1}
          ⟨by decide, fun _ => hnr⟩
          ⟨by decide, fun h => by exfalso; revert h; decide⟩
        have hcard2 : ({0, 1} : Finset (Fin 4)).card = 2 := by decide
        rw [hcard2, Real.sq_sqrt hH_pos.le] at h01
        simp only [show (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) by decide,
          show (2 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)) by decide, ↓reduceIte, mul_one] at h01
        rw [if_pos hc]
        have hrew : C_sw * H * (|P.fst.pmf i - P.fst.pmf a| * |P.fst.pmf i' - P.fst.pmf a'|) =
            C_sw * H * |P.fst.pmf i - P.fst.pmf a| * |P.fst.pmf i' - P.fst.pmf a'| := by ring
        linarith only [h01, hrew, hnn1, hnn2, hnn4]
      · -- Neither collides: S = univ = {0, 1, 2, 3}
        have hnr : i ≠ i' ∧ i ≠ a' ∧ a ≠ i' ∧ a ≠ a' := by
          dsimp [rowColl] at hr; push Not at hr; exact hr
        have hnc : j ≠ j' ∧ j ≠ b' ∧ b ≠ j' ∧ b ≠ b' := by
          dsimp [colColl] at hc; push Not at hc; exact hc
        have hall := hI_swap i a i' a' j b j' b' Finset.univ
          ⟨by simp, fun _ => hnr⟩ ⟨by simp, fun _ => hnc⟩
        have hcard4 : (Finset.univ : Finset (Fin 4)).card = 4 := by decide
        rw [hcard4, show (Real.sqrt H) ^ 4 = H ^ 2 by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hH_pos.le]] at hall
        simp only [Finset.mem_univ, ↓reduceIte] at hall
        have hrew : C_sw * H ^ 2 * (|P.fst.pmf i - P.fst.pmf a| * |P.fst.pmf i' - P.fst.pmf a'|) *
              (|P.snd.pmf j - P.snd.pmf b| * |P.snd.pmf j' - P.snd.pmf b'|) =
            C_sw * H ^ 2 * |P.fst.pmf i - P.fst.pmf a| * |P.fst.pmf i' - P.fst.pmf a'| *
              |P.snd.pmf j - P.snd.pmf b| * |P.snd.pmf j' - P.snd.pmf b'| := by ring
        linarith only [hall, hrew, hnn2, hnn3, hnn4]
    -- Collision probability bound: (1/k²) ∑_{a, a'} 1_{rowColl} ≤ 1_{i = i'} + 3/k
    have hcoll_prob (x x' : Fin k) :
        (1 / (k : ℝ) ^ 2) * ∑ a : Fin k, ∑ a' : Fin k, (if rowColl x a x' a' then (1 : ℝ) else 0) ≤
          (if x = x' then (1 : ℝ) else 0) + 3 / (k : ℝ) := by
      by_cases heq : x = x'
      · rw [if_pos heq]
        calc (1 / (k : ℝ) ^ 2) * ∑ a : Fin k, ∑ a' : Fin k, (if rowColl x a x' a' then (1 : ℝ) else 0)
            ≤ (1 / (k : ℝ) ^ 2) * ∑ _a : Fin k, ∑ _a' : Fin k, (1 : ℝ) := by
              gcongr; split_ifs <;> norm_num
          _ = 1 := by simp [Finset.sum_const]; field_simp [hkR.ne']
          _ ≤ 1 + 3 / (k : ℝ) := by linarith [show (0 : ℝ) ≤ 3 / (k : ℝ) by positivity]
      · rw [if_neg heq, zero_add]
        have hpt (a a' : Fin k) :
            (if rowColl x a x' a' then (1 : ℝ) else 0) ≤
              (if a' = x then (1 : ℝ) else 0) + (if a = x' then 1 else 0) + (if a = a' then 1 else 0) := by
          dsimp [rowColl]; split_ifs <;> simp_all <;> norm_num
        have hsum : ∑ a : Fin k, ∑ a' : Fin k, (if rowColl x a x' a' then (1 : ℝ) else 0) ≤ 3 * (k : ℝ) := by
          calc _ ≤ ∑ a : Fin k, ∑ a' : Fin k,
                ((if a' = x then (1 : ℝ) else 0) + (if a = x' then 1 else 0) + (if a = a' then 1 else 0)) :=
                Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun a' _ => hpt a a'
            _ = (k : ℝ) + (k : ℝ) + (k : ℝ) := by
                simp_rw [Finset.sum_add_distrib]
                simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
                  Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
                have h2 : ∑ a : Fin k, (k : ℝ) * (if a = x' then (1 : ℝ) else 0) = (k : ℝ) := by
                  rw [← Finset.mul_sum]; simp
                have h3 : ∑ a : Fin k, ∑ a' : Fin k, (if a = a' then (1 : ℝ) else 0) = (k : ℝ) := by
                  simp [Finset.sum_ite_eq]
                rw [h2, h3]
            _ = 3 * (k : ℝ) := by ring
        have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2)
        have hrew : (1 / (k : ℝ) ^ 2) * (3 * (k : ℝ)) = 3 / (k : ℝ) := by field_simp [hkR.ne']
        linarith only [hmul, hrew]
    -- Bound the 4 cases summed over (i, j, i', j', a, a', b, b'):
    -- Case 1: (∑_{i, j} Umat i j * v i * w' j)² ≤ 10^30 / k⁴
    have hcase1 : (∑ i : Fin k, ∑ j : Fin k, Umat i j * v i * w' j) ^ 2 ≤ (10 ^ 30 : ℝ) / (k : ℝ) ^ 4 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k × Fin k))
        (fun x => Real.sqrt (Umat x.1 x.2) * v x.1) (fun x => Real.sqrt (Umat x.1 x.2) * w' x.2)
      have hrew : ∑ x : Fin k × Fin k, (Real.sqrt (Umat x.1 x.2) * v x.1) *
            (Real.sqrt (Umat x.1 x.2) * w' x.2) =
          ∑ i : Fin k, ∑ j : Fin k, Umat i j * v i * w' j := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hsq : Real.sqrt (Umat i j) * Real.sqrt (Umat i j) = Umat i j := Real.mul_self_sqrt (hU_nn i j)
        calc Real.sqrt (Umat i j) * v i * (Real.sqrt (Umat i j) * w' j)
            = (Real.sqrt (Umat i j) * Real.sqrt (Umat i j)) * v i * w' j := by ring
          _ = Umat i j * v i * w' j := by rw [hsq]
      rw [hrew] at hcs
      have h1 : ∑ x : Fin k × Fin k, (Real.sqrt (Umat x.1 x.2) * v x.1) ^ 2 ≤
          2 * (120000000000004 / (k : ℝ) ^ 2) := by
        rw [Fintype.sum_prod_type]
        calc ∑ i : Fin k, ∑ j : Fin k, (Real.sqrt (Umat i j) * v i) ^ 2
            = ∑ i : Fin k, (∑ j : Fin k, Umat i j) * (v i) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hU_nn i j)]
          _ ≤ ∑ i : Fin k, (2 * P.fst.pmf i) * (v i) ^ 2 :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hU_row i) (sq_nonneg _)
          _ ≤ ∑ i : Fin k, 2 * (v i) ^ 3 :=
              Finset.sum_le_sum fun i _ => by
                have hpv : P.fst.pmf i ≤ v i := by dsimp [v]; linarith [show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]
                nlinarith [sq_nonneg (v i), hpv]
          _ = 2 * ∑ i : Fin k, (v i) ^ 3 := (Finset.mul_sum ..).symm
          _ ≤ 2 * (120000000000004 / (k : ℝ) ^ 2) := by linarith only [hv_cube]
      have h2 : ∑ x : Fin k × Fin k, (Real.sqrt (Umat x.1 x.2) * w' x.2) ^ 2 ≤
          2 * (120000000000004 / (k : ℝ) ^ 2) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        calc ∑ j : Fin k, ∑ i : Fin k, (Real.sqrt (Umat i j) * w' j) ^ 2
            = ∑ j : Fin k, (∑ i : Fin k, Umat i j) * (w' j) ^ 2 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hU_nn i j)]
          _ ≤ ∑ j : Fin k, (2 * P.snd.pmf j) * (w' j) ^ 2 :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hU_col j) (sq_nonneg _)
          _ ≤ ∑ j : Fin k, 2 * (w' j) ^ 3 :=
              Finset.sum_le_sum fun j _ => by
                have hqw : P.snd.pmf j ≤ w' j := by dsimp [w']; linarith [show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]
                nlinarith [sq_nonneg (w' j), hqw]
          _ = 2 * ∑ j : Fin k, (w' j) ^ 3 := (Finset.mul_sum ..).symm
          _ ≤ 2 * (120000000000004 / (k : ℝ) ^ 2) := by linarith only [hw'_cube]
      have hprod := mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      have hnum : (2 * (120000000000004 / (k : ℝ) ^ 2)) * (2 * (120000000000004 / (k : ℝ) ^ 2)) ≤
          (10 ^ 30 : ℝ) / (k : ℝ) ^ 4 := by
        have hrew2 : (2 * (120000000000004 / (k : ℝ) ^ 2)) * (2 * (120000000000004 / (k : ℝ) ^ 2)) =
            (4 * 120000000000004 ^ 2 : ℝ) / (k : ℝ) ^ 4 := by ring
        rw [hrew2]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      exact hcs.trans (hprod.trans hnum)
    -- Case 2 (rows collide): ∑_i (∑_j U_ij w'_j)² + (3/k)(∑_{i,j} U_ij w'_j)² ≤ 5e29 * g / k³
    have hcase2 : (∑ i : Fin k, (∑ j : Fin k, Umat i j * w' j) ^ 2) +
          (3 / (k : ℝ)) * (∑ i : Fin k, ∑ j : Fin k, Umat i j * w' j) ^ 2 ≤
        (5 * 10 ^ 29 : ℝ) * g / (k : ℝ) ^ 3 := by
      have hpartA : ∑ i : Fin k, (∑ j : Fin k, Umat i j * w' j) ^ 2 ≤
          20 * g * (120000000000004 / (k : ℝ) ^ 3) := by
        have hper_i (i : Fin k) :
            (∑ j : Fin k, Umat i j * w' j) ^ 2 ≤ (10 * g / (k : ℝ)) * ∑ j : Fin k, Umat i j * (w' j) ^ 2 := by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
            (fun j => Real.sqrt (Umat i j)) (fun j => Real.sqrt (Umat i j) * w' j)
          have h1 : ∑ j : Fin k, Real.sqrt (Umat i j) * (Real.sqrt (Umat i j) * w' j) =
              ∑ j : Fin k, Umat i j * w' j :=
            Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, Real.mul_self_sqrt (hU_nn i j)]
          have h2 : ∑ j : Fin k, (Real.sqrt (Umat i j)) ^ 2 = ∑ j : Fin k, Umat i j :=
            Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hU_nn i j)
          have h3 : ∑ j : Fin k, (Real.sqrt (Umat i j) * w' j) ^ 2 = ∑ j : Fin k, Umat i j * (w' j) ^ 2 :=
            Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hU_nn i j)]
          rw [h1, h2, h3] at hcs
          have hrow_cap : ∑ j : Fin k, Umat i j ≤ 10 * g / (k : ℝ) := by
            have h1 : P.fst.pmf i ≤ 5 * g / (k : ℝ) := hmp.1 i
            have h2 := hU_row i
            linarith [show 2 * (5 * g / (k : ℝ)) = 10 * g / (k : ℝ) by ring]
          exact hcs.trans (mul_le_mul_of_nonneg_right hrow_cap
            (Finset.sum_nonneg fun j _ => mul_nonneg (hU_nn i j) (sq_nonneg _)))
        calc ∑ i : Fin k, (∑ j : Fin k, Umat i j * w' j) ^ 2
            ≤ ∑ i : Fin k, (10 * g / (k : ℝ)) * ∑ j : Fin k, Umat i j * (w' j) ^ 2 :=
              Finset.sum_le_sum fun i _ => hper_i i
          _ = (10 * g / (k : ℝ)) * ∑ j : Fin k, (∑ i : Fin k, Umat i j) * (w' j) ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_comm]
              congr 1; refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul ..).symm
          _ ≤ (10 * g / (k : ℝ)) * (2 * (120000000000004 / (k : ℝ) ^ 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              calc ∑ j : Fin k, (∑ i : Fin k, Umat i j) * (w' j) ^ 2
                  ≤ ∑ j : Fin k, (2 * P.snd.pmf j) * (w' j) ^ 2 :=
                    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hU_col j) (sq_nonneg _)
                _ ≤ ∑ j : Fin k, 2 * (w' j) ^ 3 :=
                    Finset.sum_le_sum fun j _ => by
                      have hqw : P.snd.pmf j ≤ w' j := by dsimp [w']; linarith [show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]
                      nlinarith [sq_nonneg (w' j), hqw]
                _ = 2 * ∑ j : Fin k, (w' j) ^ 3 := (Finset.mul_sum ..).symm
                _ ≤ 2 * (120000000000004 / (k : ℝ) ^ 2) := by linarith only [hw'_cube]
          _ = 20 * g * (120000000000004 / (k : ℝ) ^ 3) := by ring
      have hpartB : (3 / (k : ℝ)) * (∑ i : Fin k, ∑ j : Fin k, Umat i j * w' j) ^ 2 ≤
          3 * (2 * 1200000002) ^ 2 / (k : ℝ) ^ 3 := by
        have hsum_le : ∑ i : Fin k, ∑ j : Fin k, Umat i j * w' j ≤ 2 * (1200000002 / (k : ℝ)) := by
          rw [Finset.sum_comm]
          calc ∑ j : Fin k, ∑ i : Fin k, Umat i j * w' j
              = ∑ j : Fin k, (∑ i : Fin k, Umat i j) * w' j :=
                Finset.sum_congr rfl fun j _ => (Finset.sum_mul ..).symm
            _ ≤ ∑ j : Fin k, (2 * P.snd.pmf j) * w' j :=
                Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hU_col j) (hw'_nn j)
            _ ≤ ∑ j : Fin k, 2 * (w' j) ^ 2 :=
                Finset.sum_le_sum fun j _ => by
                  have hqw : P.snd.pmf j ≤ w' j := by dsimp [w']; linarith [show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]
                  nlinarith [hw'_nn j, hqw]
            _ = 2 * ∑ j : Fin k, (w' j) ^ 2 := (Finset.mul_sum ..).symm
            _ ≤ 2 * (1200000002 / (k : ℝ)) := by linarith only [hw'_sq]
        have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg (hU_nn _ _) (hw'_nn _)) hsum_le 2
        have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 3 / (k : ℝ))
        have hrew : (3 / (k : ℝ)) * (2 * (1200000002 / (k : ℝ))) ^ 2 =
            3 * (2 * 1200000002) ^ 2 / (k : ℝ) ^ 3 := by ring
        linarith only [hmul, hrew]
      have hcmp1 : 20 * g * (120000000000004 / (k : ℝ) ^ 3) ≤ (10 ^ 29 : ℝ) * g / (k : ℝ) ^ 3 := by
        rw [show 20 * g * (120000000000004 / (k : ℝ) ^ 3) = (20 * 120000000000004 : ℝ) * g / (k : ℝ) ^ 3 by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hg_pos.le) (by positivity)
      have hcmp2 : 3 * (2 * 1200000002) ^ 2 / (k : ℝ) ^ 3 ≤ (10 ^ 29 : ℝ) * g / (k : ℝ) ^ 3 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith only [hg1]
      have hnn : (0 : ℝ) ≤ (10 ^ 29 : ℝ) * g / (k : ℝ) ^ 3 := by positivity
      have hr : (5 * 10 ^ 29 : ℝ) * g / (k : ℝ) ^ 3 = 5 * ((10 ^ 29 : ℝ) * g / (k : ℝ) ^ 3) := by ring
      linarith only [hpartA, hpartB, hcmp1, hcmp2, hnn, hr]
    -- Case 3 (columns collide): symmetric to Case 2
    have hcase3 : (∑ j : Fin k, (∑ i : Fin k, Umat i j * v i) ^ 2) +
          (3 / (k : ℝ)) * (∑ i : Fin k, ∑ j : Fin k, Umat i j * v i) ^ 2 ≤
        (5 * 10 ^ 29 : ℝ) * g / (k : ℝ) ^ 3 := by
      have hpartA : ∑ j : Fin k, (∑ i : Fin k, Umat i j * v i) ^ 2 ≤
          20 * g * (120000000000004 / (k : ℝ) ^ 3) := by
        have hper_j (j : Fin k) :
            (∑ i : Fin k, Umat i j * v i) ^ 2 ≤ (10 * g / (k : ℝ)) * ∑ i : Fin k, Umat i j * (v i) ^ 2 := by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
            (fun i => Real.sqrt (Umat i j)) (fun i => Real.sqrt (Umat i j) * v i)
          have h1 : ∑ i : Fin k, Real.sqrt (Umat i j) * (Real.sqrt (Umat i j) * v i) =
              ∑ i : Fin k, Umat i j * v i :=
            Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, Real.mul_self_sqrt (hU_nn i j)]
          have h2 : ∑ i : Fin k, (Real.sqrt (Umat i j)) ^ 2 = ∑ i : Fin k, Umat i j :=
            Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hU_nn i j)
          have h3 : ∑ i : Fin k, (Real.sqrt (Umat i j) * v i) ^ 2 = ∑ i : Fin k, Umat i j * (v i) ^ 2 :=
            Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.sq_sqrt (hU_nn i j)]
          rw [h1, h2, h3] at hcs
          have hcol_cap : ∑ i : Fin k, Umat i j ≤ 10 * g / (k : ℝ) := by
            have h1 : P.snd.pmf j ≤ 5 * g / (k : ℝ) := hmq.1 j
            have h2 := hU_col j
            linarith [show 2 * (5 * g / (k : ℝ)) = 10 * g / (k : ℝ) by ring]
          exact hcs.trans (mul_le_mul_of_nonneg_right hcol_cap
            (Finset.sum_nonneg fun i _ => mul_nonneg (hU_nn i j) (sq_nonneg _)))
        calc ∑ j : Fin k, (∑ i : Fin k, Umat i j * v i) ^ 2
            ≤ ∑ j : Fin k, (10 * g / (k : ℝ)) * ∑ i : Fin k, Umat i j * (v i) ^ 2 :=
              Finset.sum_le_sum fun j _ => hper_j j
          _ = (10 * g / (k : ℝ)) * ∑ i : Fin k, (∑ j : Fin k, Umat i j) * (v i) ^ 2 := by
              rw [← Finset.mul_sum, Finset.sum_comm]
              congr 1; refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul ..).symm
          _ ≤ (10 * g / (k : ℝ)) * (2 * (120000000000004 / (k : ℝ) ^ 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              calc ∑ i : Fin k, (∑ j : Fin k, Umat i j) * (v i) ^ 2
                  ≤ ∑ i : Fin k, (2 * P.fst.pmf i) * (v i) ^ 2 :=
                    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hU_row i) (sq_nonneg _)
                _ ≤ ∑ i : Fin k, 2 * (v i) ^ 3 :=
                    Finset.sum_le_sum fun i _ => by
                      have hpv : P.fst.pmf i ≤ v i := by dsimp [v]; linarith [show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]
                      nlinarith [sq_nonneg (v i), hpv]
                _ = 2 * ∑ i : Fin k, (v i) ^ 3 := (Finset.mul_sum ..).symm
                _ ≤ 2 * (120000000000004 / (k : ℝ) ^ 2) := by linarith only [hv_cube]
          _ = 20 * g * (120000000000004 / (k : ℝ) ^ 3) := by ring
      have hpartB : (3 / (k : ℝ)) * (∑ i : Fin k, ∑ j : Fin k, Umat i j * v i) ^ 2 ≤
          3 * (2 * 1200000002) ^ 2 / (k : ℝ) ^ 3 := by
        have hsum_le : ∑ i : Fin k, ∑ j : Fin k, Umat i j * v i ≤ 2 * (1200000002 / (k : ℝ)) := by
          calc ∑ i : Fin k, ∑ j : Fin k, Umat i j * v i
              = ∑ i : Fin k, (∑ j : Fin k, Umat i j) * v i :=
                Finset.sum_congr rfl fun i _ => (Finset.sum_mul ..).symm
            _ ≤ ∑ i : Fin k, (2 * P.fst.pmf i) * v i :=
                Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hU_row i) (hv_nn i)
            _ ≤ ∑ i : Fin k, 2 * (v i) ^ 2 :=
                Finset.sum_le_sum fun i _ => by
                  have hpv : P.fst.pmf i ≤ v i := by dsimp [v]; linarith [show (0 : ℝ) ≤ 1 / (k : ℝ) by positivity]
                  nlinarith [hv_nn i, hpv]
            _ = 2 * ∑ i : Fin k, (v i) ^ 2 := (Finset.mul_sum ..).symm
            _ ≤ 2 * (1200000002 / (k : ℝ)) := by linarith only [hv_sq]
        have hsq := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          mul_nonneg (hU_nn _ _) (hv_nn _)) hsum_le 2
        have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 3 / (k : ℝ))
        have hrew : (3 / (k : ℝ)) * (2 * (1200000002 / (k : ℝ))) ^ 2 =
            3 * (2 * 1200000002) ^ 2 / (k : ℝ) ^ 3 := by ring
        linarith only [hmul, hrew]
      have hcmp1 : 20 * g * (120000000000004 / (k : ℝ) ^ 3) ≤ (10 ^ 29 : ℝ) * g / (k : ℝ) ^ 3 := by
        rw [show 20 * g * (120000000000004 / (k : ℝ) ^ 3) = (20 * 120000000000004 : ℝ) * g / (k : ℝ) ^ 3 by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hg_pos.le) (by positivity)
      have hcmp2 : 3 * (2 * 1200000002) ^ 2 / (k : ℝ) ^ 3 ≤ (10 ^ 29 : ℝ) * g / (k : ℝ) ^ 3 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        nlinarith only [hg1]
      have hnn : (0 : ℝ) ≤ (10 ^ 29 : ℝ) * g / (k : ℝ) ^ 3 := by positivity
      have hr : (5 * 10 ^ 29 : ℝ) * g / (k : ℝ) ^ 3 = 5 * ((10 ^ 29 : ℝ) * g / (k : ℝ) ^ 3) := by ring
      linarith only [hpartA, hpartB, hcmp1, hcmp2, hnn, hr]
    -- Case 4 (both collide): ∑ U_ij² + (3/k)(∑_i (∑_j U_ij)² + ∑_j (∑_i U_ij)²) + (9/k²)(∑ U_ij)² ≤ 10^30 (R + 1/k²)
    have hcase4 : (∑ i : Fin k, ∑ j : Fin k, (Umat i j) ^ 2) +
          (3 / (k : ℝ)) * (∑ i : Fin k, (∑ j : Fin k, Umat i j) ^ 2) +
          (3 / (k : ℝ)) * (∑ j : Fin k, (∑ i : Fin k, Umat i j) ^ 2) +
          (9 / (k : ℝ) ^ 2) * (∑ i : Fin k, ∑ j : Fin k, Umat i j) ^ 2 ≤
        (10 ^ 30 : ℝ) * (R + 1 / (k : ℝ) ^ 2) := by
      have hU2 : ∑ i : Fin k, ∑ j : Fin k, (Umat i j) ^ 2 = R := by
        dsimp only [R]; rw [← hP_frob]; unfold frobeniusSqK; rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq_abs _
      have hUrow2 : ∑ i : Fin k, (∑ j : Fin k, Umat i j) ^ 2 ≤ 4 * (600000000 / (k : ℝ)) := by
        calc ∑ i : Fin k, (∑ j : Fin k, Umat i j) ^ 2
            ≤ ∑ i : Fin k, (2 * P.fst.pmf i) ^ 2 :=
              Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hU_nn _ _) (hU_row i) 2
          _ = 4 * ∑ i : Fin k, (P.fst.pmf i) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ 4 * (600000000 / (k : ℝ)) := by linarith only [hmp.2.1]
      have hUcol2 : ∑ j : Fin k, (∑ i : Fin k, Umat i j) ^ 2 ≤ 4 * (600000000 / (k : ℝ)) := by
        calc ∑ j : Fin k, (∑ i : Fin k, Umat i j) ^ 2
            ≤ ∑ j : Fin k, (2 * P.snd.pmf j) ^ 2 :=
              Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hU_nn _ _) (hU_col j) 2
          _ = 4 * ∑ j : Fin k, (P.snd.pmf j) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ 4 * (600000000 / (k : ℝ)) := by linarith only [hmq.2.1]
      have hUtot : ∑ i : Fin k, ∑ j : Fin k, Umat i j ≤ 2 := by
        calc ∑ i : Fin k, ∑ j : Fin k, Umat i j
            ≤ ∑ i : Fin k, 2 * P.fst.pmf i := Finset.sum_le_sum fun i _ => hU_row i
          _ = 2 := by rw [← Finset.mul_sum, P.fst.sum_one, mul_one]
      have hUtot2 : (∑ i : Fin k, ∑ j : Fin k, Umat i j) ^ 2 ≤ 4 :=
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hU_nn _ _) hUtot 2).trans_eq (by norm_num)
      have h1 : (3 / (k : ℝ)) * (∑ i : Fin k, (∑ j : Fin k, Umat i j) ^ 2) ≤ 7200000000 / (k : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hUrow2 (by positivity : (0 : ℝ) ≤ 3 / (k : ℝ))
        linarith [show (3 / (k : ℝ)) * (4 * (600000000 / (k : ℝ))) = 7200000000 / (k : ℝ) ^ 2 by ring]
      have h2 : (3 / (k : ℝ)) * (∑ j : Fin k, (∑ i : Fin k, Umat i j) ^ 2) ≤ 7200000000 / (k : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hUcol2 (by positivity : (0 : ℝ) ≤ 3 / (k : ℝ))
        linarith [show (3 / (k : ℝ)) * (4 * (600000000 / (k : ℝ))) = 7200000000 / (k : ℝ) ^ 2 by ring]
      have h3 : (9 / (k : ℝ) ^ 2) * (∑ i : Fin k, ∑ j : Fin k, Umat i j) ^ 2 ≤ 36 / (k : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hUtot2 (by positivity : (0 : ℝ) ≤ 9 / (k : ℝ) ^ 2)
        linarith [show (9 / (k : ℝ) ^ 2) * 4 = 36 / (k : ℝ) ^ 2 by ring]
      have h1k2 : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2 := by positivity
      rw [hU2]
      have hrew1 : 7200000000 / (k : ℝ) ^ 2 = 7200000000 * (1 / (k : ℝ) ^ 2) := by ring
      have hrew2 : 36 / (k : ℝ) ^ 2 = 36 * (1 / (k : ℝ) ^ 2) := by ring
      linarith only [h1, h2, h3, hrew1, hrew2, hR_pos, h1k2]
    -- Assemble hexpand + triangle inequality + hI_4cases + hcoll_prob + hsum_gap_p/q + hcase1..4!
    rw [hexpand]
    -- Bound each (i, j, i', j') term by Umat i j * Umat i' j' * (4-case average over a, a', b, b')
    have hper_quad (i j i' j' : Fin k) :
        (1 / (k : ℝ) ^ 4) * (covMatrix P (i, j) * covMatrix P (i', j') *
          ∑ a : Fin k, ∑ a' : Fin k, ∑ b : Fin k, ∑ b' : Fin k, Ival i a i' a' j b j' b') ≤
        C_sw * H ^ 2 * (Umat i j * v i * w' j) * (Umat i' j' * v i' * w' j') +
        C_sw * H * (((if i = i' then (1 : ℝ) else 0) + 3 / (k : ℝ)) * (Umat i j * w' j) * (Umat i' j' * w' j')) +
        C_sw * H * (((if j = j' then (1 : ℝ) else 0) + 3 / (k : ℝ)) * (Umat i j * v i) * (Umat i' j' * v i')) +
        C_sw * (((if i = i' then (1 : ℝ) else 0) + 3 / (k : ℝ)) *
                ((if j = j' then (1 : ℝ) else 0) + 3 / (k : ℝ)) * (Umat i j * Umat i' j')) := by
      have habs_le : covMatrix P (i, j) * covMatrix P (i', j') *
            ∑ a : Fin k, ∑ a' : Fin k, ∑ b : Fin k, ∑ b' : Fin k, Ival i a i' a' j b j' b' ≤
          Umat i j * Umat i' j' *
            ∑ a : Fin k, ∑ a' : Fin k, ∑ b : Fin k, ∑ b' : Fin k, |Ival i a i' a' j b j' b'| := by
        calc _ ≤ |covMatrix P (i, j) * covMatrix P (i', j') *
              ∑ a, ∑ a', ∑ b, ∑ b', Ival i a i' a' j b j' b'| := le_abs_self _
          _ = Umat i j * Umat i' j' * |∑ a, ∑ a', ∑ b, ∑ b', Ival i a i' a' j b j' b'| := by
              rw [abs_mul, abs_mul]
          _ ≤ Umat i j * Umat i' j' * ∑ a, ∑ a', ∑ b, ∑ b', |Ival i a i' a' j b j' b'| := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hU_nn i j) (hU_nn i' j'))
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a' _ => ?_)
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
              exact Finset.abs_sum_le_sum_abs _ _
      -- Bound (1/k⁴) ∑_{a,a',b,b'} |Ival| using hI_4cases, hsum_gap_p/q, hcoll_prob
      have havg_abs : (1 / (k : ℝ) ^ 4) *
            ∑ a : Fin k, ∑ a' : Fin k, ∑ b : Fin k, ∑ b' : Fin k, |Ival i a i' a' j b j' b'| ≤
          C_sw * H ^ 2 * (v i * v i' * w' j * w' j') +
          C_sw * H * (((if i = i' then (1 : ℝ) else 0) + 3 / (k : ℝ)) * (w' j * w' j')) +
          C_sw * H * (((if j = j' then (1 : ℝ) else 0) + 3 / (k : ℝ)) * (v i * v i')) +
          C_sw * (((if i = i' then (1 : ℝ) else 0) + 3 / (k : ℝ)) *
                  ((if j = j' then (1 : ℝ) else 0) + 3 / (k : ℝ))) := by
        have hsum4 := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
          Finset.sum_le_sum fun a' (_ : a' ∈ Finset.univ) =>
          Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) =>
          Finset.sum_le_sum fun b' (_ : b' ∈ Finset.univ) => hI_4cases i a i' a' j b j' b'
        simp_rw [Finset.sum_add_distrib] at hsum4
        have hmul4 := mul_le_mul_of_nonneg_left hsum4 (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 4)
        -- Term 1
        have ht1 : (1 / (k : ℝ) ^ 4) * ∑ a, ∑ a', ∑ b, ∑ b',
              C_sw * H ^ 2 * |P.fst.pmf i - P.fst.pmf a| * |P.fst.pmf i' - P.fst.pmf a'| *
                |P.snd.pmf j - P.snd.pmf b| * |P.snd.pmf j' - P.snd.pmf b'| ≤
            C_sw * H ^ 2 * (v i * v i' * w' j * w' j') := by
          have hfac : (1 / (k : ℝ) ^ 4) * ∑ a, ∑ a', ∑ b, ∑ b',
                C_sw * H ^ 2 * |P.fst.pmf i - P.fst.pmf a| * |P.fst.pmf i' - P.fst.pmf a'| *
                  |P.snd.pmf j - P.snd.pmf b| * |P.snd.pmf j' - P.snd.pmf b'| =
              C_sw * H ^ 2 *
                (((1 / (k : ℝ)) * ∑ a, |P.fst.pmf i - P.fst.pmf a|) *
                 ((1 / (k : ℝ)) * ∑ a', |P.fst.pmf i' - P.fst.pmf a'|) *
                 ((1 / (k : ℝ)) * ∑ b, |P.snd.pmf j - P.snd.pmf b|) *
                 ((1 / (k : ℝ)) * ∑ b', |P.snd.pmf j' - P.snd.pmf b'|)) := by
            have h1 : ∑ a, ∑ a', ∑ b, ∑ b',
                  C_sw * H ^ 2 * |P.fst.pmf i - P.fst.pmf a| * |P.fst.pmf i' - P.fst.pmf a'| *
                    |P.snd.pmf j - P.snd.pmf b| * |P.snd.pmf j' - P.snd.pmf b'| =
                C_sw * H ^ 2 * (∑ a, |P.fst.pmf i - P.fst.pmf a|) * (∑ a', |P.fst.pmf i' - P.fst.pmf a'|) *
                  (∑ b, |P.snd.pmf j - P.snd.pmf b|) * (∑ b', |P.snd.pmf j' - P.snd.pmf b'|) := by
              simp_rw [← Finset.mul_sum]; simp_rw [← Finset.sum_mul]
              simp_rw [← Finset.mul_sum]; simp_rw [← Finset.sum_mul]
              simp_rw [← Finset.mul_sum]; simp_rw [← Finset.sum_mul]
              simp_rw [← Finset.mul_sum]
            rw [h1]; ring
          rw [hfac]
          refine mul_le_mul_of_nonneg_left ?_ (by dsimp [C_sw]; positivity)
          have hp1 := hsum_gap_p i; have hp2 := hsum_gap_p i'
          have hq1 := hsum_gap_q j; have hq2 := hsum_gap_q j'
          have hm12 := mul_le_mul hp1 hp2 (by positivity) (hv_nn i)
          have hm34 := mul_le_mul hq1 hq2 (by positivity) (hw'_nn j)
          have hm := mul_le_mul hm12 hm34 (by positivity) (mul_nonneg (hv_nn i) (hv_nn i'))
          linarith [show v i * v i' * (w' j * w' j') = v i * v i' * w' j * w' j' by ring,
            show ((1 / (k : ℝ)) * ∑ a, |P.fst.pmf i - P.fst.pmf a|) *
              ((1 / (k : ℝ)) * ∑ a', |P.fst.pmf i' - P.fst.pmf a'|) *
              (((1 / (k : ℝ)) * ∑ b, |P.snd.pmf j - P.snd.pmf b|) *
              ((1 / (k : ℝ)) * ∑ b', |P.snd.pmf j' - P.snd.pmf b'|)) =
              ((1 / (k : ℝ)) * ∑ a, |P.fst.pmf i - P.fst.pmf a|) *
              ((1 / (k : ℝ)) * ∑ a', |P.fst.pmf i' - P.fst.pmf a'|) *
              ((1 / (k : ℝ)) * ∑ b, |P.snd.pmf j - P.snd.pmf b|) *
              ((1 / (k : ℝ)) * ∑ b', |P.snd.pmf j' - P.snd.pmf b'|) by ring]
        -- Term 2 (rows collide)
        have ht2 : (1 / (k : ℝ) ^ 4) * ∑ a, ∑ a', ∑ b, ∑ b',
              (if rowColl i a i' a' then C_sw * H * |P.snd.pmf j - P.snd.pmf b| * |P.snd.pmf j' - P.snd.pmf b'| else 0) ≤
            C_sw * H * (((if i = i' then (1 : ℝ) else 0) + 3 / (k : ℝ)) * (w' j * w' j')) := by
          have hfac : (1 / (k : ℝ) ^ 4) * ∑ a, ∑ a', ∑ b, ∑ b',
                (if rowColl i a i' a' then C_sw * H * |P.snd.pmf j - P.snd.pmf b| * |P.snd.pmf j' - P.snd.pmf b'| else 0) =
              C_sw * H *
                (((1 / (k : ℝ) ^ 2) * ∑ a, ∑ a', (if rowColl i a i' a' then (1 : ℝ) else 0)) *
                 (((1 / (k : ℝ)) * ∑ b, |P.snd.pmf j - P.snd.pmf b|) *
                  ((1 / (k : ℝ)) * ∑ b', |P.snd.pmf j' - P.snd.pmf b'|))) := by
            have hpt (a a' b b' : Fin k) :
                (if rowColl i a i' a' then C_sw * H * |P.snd.pmf j - P.snd.pmf b| * |P.snd.pmf j' - P.snd.pmf b'| else 0) =
                  (if rowColl i a i' a' then (1 : ℝ) else 0) *
                    (C_sw * H * |P.snd.pmf j - P.snd.pmf b| * |P.snd.pmf j' - P.snd.pmf b'|) := by
              split_ifs <;> ring
            simp_rw [hpt]
            have h1 : ∑ a, ∑ a', ∑ b, ∑ b',
                  (if rowColl i a i' a' then (1 : ℝ) else 0) *
                    (C_sw * H * |P.snd.pmf j - P.snd.pmf b| * |P.snd.pmf j' - P.snd.pmf b'|) =
                (∑ a, ∑ a', (if rowColl i a i' a' then (1 : ℝ) else 0)) *
                  (C_sw * H * (∑ b, |P.snd.pmf j - P.snd.pmf b|) * (∑ b', |P.snd.pmf j' - P.snd.pmf b'|)) := by
              simp_rw [← Finset.mul_sum]; simp_rw [← Finset.sum_mul]
              simp_rw [← Finset.mul_sum]
            rw [h1]; ring
          rw [hfac]
          refine mul_le_mul_of_nonneg_left ?_ (by dsimp [C_sw]; positivity)
          exact mul_le_mul (hcoll_prob i i') (mul_le_mul (hsum_gap_q j) (hsum_gap_q j') (by positivity) (hw'_nn j))
            (by positivity) (by split_ifs <;> positivity)
        -- Term 3 (cols collide)
        have ht3 : (1 / (k : ℝ) ^ 4) * ∑ a, ∑ a', ∑ b, ∑ b',
              (if colColl j b j' b' then C_sw * H * |P.fst.pmf i - P.fst.pmf a| * |P.fst.pmf i' - P.fst.pmf a'| else 0) ≤
            C_sw * H * (((if j = j' then (1 : ℝ) else 0) + 3 / (k : ℝ)) * (v i * v i')) := by
          have hfac : (1 / (k : ℝ) ^ 4) * ∑ a, ∑ a', ∑ b, ∑ b',
                (if colColl j b j' b' then C_sw * H * |P.fst.pmf i - P.fst.pmf a| * |P.fst.pmf i' - P.fst.pmf a'| else 0) =
              C_sw * H *
                (((1 / (k : ℝ) ^ 2) * ∑ b, ∑ b', (if rowColl j b j' b' then (1 : ℝ) else 0)) *
                 (((1 / (k : ℝ)) * ∑ a, |P.fst.pmf i - P.fst.pmf a|) *
                  ((1 / (k : ℝ)) * ∑ a', |P.fst.pmf i' - P.fst.pmf a'|))) := by
            have hpt (a a' b b' : Fin k) :
                (if colColl j b j' b' then C_sw * H * |P.fst.pmf i - P.fst.pmf a| * |P.fst.pmf i' - P.fst.pmf a'| else 0) =
                  (C_sw * H * |P.fst.pmf i - P.fst.pmf a| * |P.fst.pmf i' - P.fst.pmf a'|) *
                    (if rowColl j b j' b' then (1 : ℝ) else 0) := by
              have : colColl j b j' b' ↔ rowColl j b j' b' := Iff.rfl
              split_ifs <;> ring
            simp_rw [hpt]
            have h1 : ∑ a, ∑ a', ∑ b, ∑ b',
                  (C_sw * H * |P.fst.pmf i - P.fst.pmf a| * |P.fst.pmf i' - P.fst.pmf a'|) *
                    (if rowColl j b j' b' then (1 : ℝ) else 0) =
                (C_sw * H * (∑ a, |P.fst.pmf i - P.fst.pmf a|) * (∑ a', |P.fst.pmf i' - P.fst.pmf a'|)) *
                  (∑ b, ∑ b', (if rowColl j b j' b' then (1 : ℝ) else 0)) := by
              simp_rw [← Finset.mul_sum]; simp_rw [← Finset.sum_mul]
              simp_rw [← Finset.mul_sum]; simp_rw [← Finset.sum_mul]
              simp_rw [← Finset.mul_sum]
            rw [h1]; ring
          rw [hfac]
          refine mul_le_mul_of_nonneg_left ?_ (by dsimp [C_sw]; positivity)
          exact mul_le_mul (hcoll_prob j j') (mul_le_mul (hsum_gap_p i) (hsum_gap_p i') (by positivity) (hv_nn i))
            (by positivity) (by split_ifs <;> positivity)
        -- Term 4 (both collide)
        have ht4 : (1 / (k : ℝ) ^ 4) * ∑ a, ∑ a', ∑ b, ∑ b',
              (if rowColl i a i' a' ∧ colColl j b j' b' then C_sw else 0) ≤
            C_sw * (((if i = i' then (1 : ℝ) else 0) + 3 / (k : ℝ)) *
                    ((if j = j' then (1 : ℝ) else 0) + 3 / (k : ℝ))) := by
          have hfac : (1 / (k : ℝ) ^ 4) * ∑ a, ∑ a', ∑ b, ∑ b',
                (if rowColl i a i' a' ∧ colColl j b j' b' then C_sw else 0) =
              C_sw *
                (((1 / (k : ℝ) ^ 2) * ∑ a, ∑ a', (if rowColl i a i' a' then (1 : ℝ) else 0)) *
                 ((1 / (k : ℝ) ^ 2) * ∑ b, ∑ b', (if rowColl j b j' b' then (1 : ℝ) else 0))) := by
            have hpt (a a' b b' : Fin k) :
                (if rowColl i a i' a' ∧ colColl j b j' b' then C_sw else 0) =
                  C_sw * ((if rowColl i a i' a' then (1 : ℝ) else 0) * (if rowColl j b j' b' then (1 : ℝ) else 0)) := by
              by_cases h1 : rowColl i a i' a' <;> by_cases h2 : rowColl j b j' b'
              all_goals simp [colColl, rowColl] at h1 h2 ⊢
              all_goals simp [h1, h2]
            simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul]; ring
          rw [hfac]
          refine mul_le_mul_of_nonneg_left ?_ (by dsimp [C_sw]; positivity)
          exact mul_le_mul (hcoll_prob i i') (hcoll_prob j j')
            (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
            (by split_ifs <;> positivity)
        have hlin : (1 / (k : ℝ) ^ 4) *
              ((∑ a, ∑ a', ∑ b, ∑ b', C_sw * H ^ 2 * |P.fst.pmf i - P.fst.pmf a| * |P.fst.pmf i' - P.fst.pmf a'| *
                  |P.snd.pmf j - P.snd.pmf b| * |P.snd.pmf j' - P.snd.pmf b'|) +
               (∑ a, ∑ a', ∑ b, ∑ b', if rowColl i a i' a' then C_sw * H * |P.snd.pmf j - P.snd.pmf b| * |P.snd.pmf j' - P.snd.pmf b'| else 0) +
               (∑ a, ∑ a', ∑ b, ∑ b', if colColl j b j' b' then C_sw * H * |P.fst.pmf i - P.fst.pmf a| * |P.fst.pmf i' - P.fst.pmf a'| else 0) +
               (∑ a, ∑ a', ∑ b, ∑ b', if rowColl i a i' a' ∧ colColl j b j' b' then C_sw else 0)) =
            (1 / (k : ℝ) ^ 4) * (∑ a, ∑ a', ∑ b, ∑ b', C_sw * H ^ 2 * |P.fst.pmf i - P.fst.pmf a| * |P.fst.pmf i' - P.fst.pmf a'| *
                  |P.snd.pmf j - P.snd.pmf b| * |P.snd.pmf j' - P.snd.pmf b'|) +
            (1 / (k : ℝ) ^ 4) * (∑ a, ∑ a', ∑ b, ∑ b', if rowColl i a i' a' then C_sw * H * |P.snd.pmf j - P.snd.pmf b| * |P.snd.pmf j' - P.snd.pmf b'| else 0) +
            (1 / (k : ℝ) ^ 4) * (∑ a, ∑ a', ∑ b, ∑ b', if colColl j b j' b' then C_sw * H * |P.fst.pmf i - P.fst.pmf a| * |P.fst.pmf i' - P.fst.pmf a'| else 0) +
            (1 / (k : ℝ) ^ 4) * (∑ a, ∑ a', ∑ b, ∑ b', if rowColl i a i' a' ∧ colColl j b j' b' then C_sw else 0) := by ring
        linarith only [hmul4, hlin, ht1, ht2, ht3, ht4]
      have hmul1 := mul_le_mul_of_nonneg_left habs_le (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 4)
      have hmul2 := mul_le_mul_of_nonneg_left havg_abs (mul_nonneg (hU_nn i j) (hU_nn i' j'))
      have hrew_l : (1 / (k : ℝ) ^ 4) * (Umat i j * Umat i' j' *
            ∑ a, ∑ a', ∑ b, ∑ b', |Ival i a i' a' j b j' b'|) =
          Umat i j * Umat i' j' * ((1 / (k : ℝ) ^ 4) *
            ∑ a, ∑ a', ∑ b, ∑ b', |Ival i a i' a' j b j' b'|) := by ring
      have hrew_r : Umat i j * Umat i' j' *
            (C_sw * H ^ 2 * (v i * v i' * w' j * w' j') +
             C_sw * H * (((if i = i' then (1 : ℝ) else 0) + 3 / (k : ℝ)) * (w' j * w' j')) +
             C_sw * H * (((if j = j' then (1 : ℝ) else 0) + 3 / (k : ℝ)) * (v i * v i')) +
             C_sw * (((if i = i' then (1 : ℝ) else 0) + 3 / (k : ℝ)) *
                     ((if j = j' then (1 : ℝ) else 0) + 3 / (k : ℝ)))) =
          C_sw * H ^ 2 * (Umat i j * v i * w' j) * (Umat i' j' * v i' * w' j') +
          C_sw * H * (((if i = i' then (1 : ℝ) else 0) + 3 / (k : ℝ)) * (Umat i j * w' j) * (Umat i' j' * w' j')) +
          C_sw * H * (((if j = j' then (1 : ℝ) else 0) + 3 / (k : ℝ)) * (Umat i j * v i) * (Umat i' j' * v i')) +
          C_sw * (((if i = i' then (1 : ℝ) else 0) + 3 / (k : ℝ)) *
                  ((if j = j' then (1 : ℝ) else 0) + 3 / (k : ℝ)) * (Umat i j * Umat i' j')) := by ring
      linarith only [hmul1, hmul2, hrew_l, hrew_r]
    -- Sum hper_quad over (i, j, i', j') and apply hcase1..4
    have hsum_all : (1 / (k : ℝ) ^ 4) * ∑ i, ∑ j, ∑ i', ∑ j',
          covMatrix P (i, j) * covMatrix P (i', j') *
            ∑ a, ∑ a', ∑ b, ∑ b', Ival i a i' a' j b j' b' ≤
        C_sw * H ^ 2 * (∑ i, ∑ j, Umat i j * v i * w' j) ^ 2 +
        C_sw * H * ((∑ i, (∑ j, Umat i j * w' j) ^ 2) + (3 / (k : ℝ)) * (∑ i, ∑ j, Umat i j * w' j) ^ 2) +
        C_sw * H * ((∑ j, (∑ i, Umat i j * v i) ^ 2) + (3 / (k : ℝ)) * (∑ i, ∑ j, Umat i j * v i) ^ 2) +
        C_sw * ((∑ i, ∑ j, (Umat i j) ^ 2) + (3 / (k : ℝ)) * (∑ i, (∑ j, Umat i j) ^ 2) +
          (3 / (k : ℝ)) * (∑ j, (∑ i, Umat i j) ^ 2) + (9 / (k : ℝ) ^ 2) * (∑ i, ∑ j, Umat i j) ^ 2) := by
      have h1 : (1 / (k : ℝ) ^ 4) * ∑ i, ∑ j, ∑ i', ∑ j',
            covMatrix P (i, j) * covMatrix P (i', j') *
              ∑ a, ∑ a', ∑ b, ∑ b', Ival i a i' a' j b j' b' =
          ∑ i, ∑ j, ∑ i', ∑ j',
            (1 / (k : ℝ) ^ 4) * (covMatrix P (i, j) * covMatrix P (i', j') *
              ∑ a, ∑ a', ∑ b, ∑ b', Ival i a i' a' j b j' b') := by
        simp_rw [Finset.mul_sum]
      rw [h1]
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        Finset.sum_le_sum fun i' _ => Finset.sum_le_sum fun j' _ => hper_quad i j i' j').trans_eq ?_
      simp_rw [Finset.sum_add_distrib]
      congr 1; congr 1; congr 1
      · -- Case 1 factorization
        symm
        rw [sq (∑ i, ∑ j, Umat i j * v i * w' j), Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i' _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ => by ring
      · -- Case 2 factorization
        simp_rw [add_mul, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        · -- Diagonal i = i'
          have hdiag : ∑ i : Fin k, ∑ j : Fin k, ∑ i' : Fin k, ∑ j' : Fin k,
                (if i = i' then (1 : ℝ) else 0) * (Umat i j * w' j) * (Umat i' j' * w' j') =
              ∑ i : Fin k, (∑ j : Fin k, Umat i j * w' j) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_eq_single i]
            · simp only [↓reduceIte, one_mul, Finset.mul_sum]
            · intro i' _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ i) h
          rw [← hdiag]; simp_rw [Finset.mul_sum]
        · -- Off-diagonal 3/k
          have hrew : (3 / (k : ℝ)) * (∑ i, ∑ j, Umat i j * w' j) ^ 2 =
              ∑ i, ∑ j, ∑ i', ∑ j', (3 / (k : ℝ)) * (Umat i j * w' j) * (Umat i' j' * w' j') := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i' _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j' _ => by ring
          rw [hrew]; simp_rw [Finset.mul_sum]
      · -- Case 3 factorization
        simp_rw [add_mul, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        · -- Diagonal j = j'
          have hdiag : ∑ i : Fin k, ∑ j : Fin k, ∑ i' : Fin k, ∑ j' : Fin k,
                (if j = j' then (1 : ℝ) else 0) * (Umat i j * v i) * (Umat i' j' * v i') =
              ∑ j : Fin k, (∑ i : Fin k, Umat i j * v i) ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i' _ => ?_
            rw [Finset.sum_eq_single j]
            · simp only [↓reduceIte, one_mul]
            · intro j' _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ j) h
          rw [← hdiag]
        · -- Off-diagonal 3/k
          have hrew : (3 / (k : ℝ)) * (∑ i, ∑ j, Umat i j * v i) ^ 2 =
              ∑ i, ∑ j, ∑ i', ∑ j', (3 / (k : ℝ)) * (Umat i j * v i) * (Umat i' j' * v i') := by
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i' _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j' _ => by ring
          rw [hrew]; simp_rw [Finset.mul_sum]
      · -- Case 4 factorization
        have h4eq : ∑ i : Fin k, ∑ j : Fin k, ∑ i' : Fin k, ∑ j' : Fin k,
              (((if i = i' then (1 : ℝ) else 0) + 3 / (k : ℝ)) *
               ((if j = j' then (1 : ℝ) else 0) + 3 / (k : ℝ)) * (Umat i j * Umat i' j')) =
            (∑ i, ∑ j, (Umat i j) ^ 2) + (3 / (k : ℝ)) * (∑ i, (∑ j, Umat i j) ^ 2) +
            (3 / (k : ℝ)) * (∑ j, (∑ i, Umat i j) ^ 2) + (9 / (k : ℝ) ^ 2) * (∑ i, ∑ j, Umat i j) ^ 2 := by
          have hexp4 (i j i' j' : Fin k) :
              ((if i = i' then (1 : ℝ) else 0) + 3 / (k : ℝ)) *
                ((if j = j' then (1 : ℝ) else 0) + 3 / (k : ℝ)) * (Umat i j * Umat i' j') =
              (if i = i' then (1 : ℝ) else 0) * (if j = j' then (1 : ℝ) else 0) * (Umat i j * Umat i' j') +
              (3 / (k : ℝ)) * ((if i = i' then (1 : ℝ) else 0) * (Umat i j * Umat i' j')) +
              (3 / (k : ℝ)) * ((if j = j' then (1 : ℝ) else 0) * (Umat i j * Umat i' j')) +
              (9 / (k : ℝ) ^ 2) * (Umat i j * Umat i' j') := by ring
          simp_rw [hexp4, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1; congr 1; congr 1
          · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_eq_single i]
            · rw [Finset.sum_eq_single j]
              · simp [sq]
              · intro j' _ hne; simp [hne.symm]
              · intro h; exact absurd (Finset.mem_univ j) h
            · intro i' _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ i) h
          · congr 1; refine Finset.sum_congr rfl fun i _ => ?_
            rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_eq_single i]
            · simp [Finset.mul_sum]
            · intro i' _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ i) h
          · congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i' _ => ?_
            rw [Finset.sum_eq_single j]
            · simp
            · intro j' _ hne; simp [hne.symm]
            · intro h; exact absurd (Finset.mem_univ j) h
          · congr 1; rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
        rw [← h4eq]; simp_rw [Finset.mul_sum]
    refine hsum_all.trans ?_
    have hCsw_nn : 0 ≤ C_sw := by dsimp [C_sw]; positivity
    have h1 := mul_le_mul_of_nonneg_left hcase1 (mul_nonneg hCsw_nn (sq_nonneg H))
    have h2 := mul_le_mul_of_nonneg_left hcase2 (mul_nonneg hCsw_nn hH_pos.le)
    have h3 := mul_le_mul_of_nonneg_left hcase3 (mul_nonneg hCsw_nn hH_pos.le)
    have h4 := mul_le_mul_of_nonneg_left hcase4 hCsw_nn
    have hr : C_sw * H ^ 2 * ((10 ^ 30 : ℝ) / (k : ℝ) ^ 4) +
        C_sw * H * ((5 * 10 ^ 29 : ℝ) * g / (k : ℝ) ^ 3) +
        C_sw * H * ((5 * 10 ^ 29 : ℝ) * g / (k : ℝ) ^ 3) +
        C_sw * ((10 ^ 30 : ℝ) * (R + 1 / (k : ℝ) ^ 2)) =
      C_sw * ((10 ^ 30 : ℝ) * H ^ 2 / (k : ℝ) ^ 4 +
        (10 ^ 30 : ℝ) * H * g / (k : ℝ) ^ 3 + (10 ^ 30 : ℝ) * (R + 1 / (k : ℝ) ^ 2)) := by ring
    linarith only [h1, h2, h3, h4, hr]
  -- Bound the RHS of hE_step by C_tot * R using H ≤ (2/c₂) k g, g³ ≤ k, and R ≥ c₂ / (k g)
  have hRHS_le : C_sw * ((10 ^ 30 : ℝ) * H ^ 2 / (k : ℝ) ^ 4 +
      (10 ^ 30 : ℝ) * H * g / (k : ℝ) ^ 3 + (10 ^ 30 : ℝ) * (R + 1 / (k : ℝ) ^ 2)) ≤ C_tot * R := by
    have h1kg : 1 / ((k : ℝ) * g) ≤ (1 / c₂) * R := by
      have h1 := mul_le_mul_of_nonneg_left hR_lb (by positivity : (0 : ℝ) ≤ 1 / c₂)
      have h2 : (1 / c₂) * (c₂ / ((k : ℝ) * g)) = 1 / ((k : ℝ) * g) := by field_simp [hc₂_pos.ne']
      linarith only [h1, h2]
    have hg2k2 : g ^ 2 / (k : ℝ) ^ 2 ≤ (1 / c₂) * R := by
      have h1 : g ^ 2 / (k : ℝ) ^ 2 ≤ 1 / ((k : ℝ) * g) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hg3_le_k, hkR]
      exact h1.trans h1kg
    have hH2k4 : H ^ 2 / (k : ℝ) ^ 4 ≤ (4 / c₂ ^ 3) * R := by
      have h1 : H ^ 2 ≤ ((2 / c₂) * (k : ℝ) * g) ^ 2 := pow_le_pow_left₀ hH_pos.le hH_le_kg 2
      have h2 : H ^ 2 / (k : ℝ) ^ 4 ≤ (4 / c₂ ^ 2) * (g ^ 2 / (k : ℝ) ^ 2) := by
        have hrew : ((2 / c₂) * (k : ℝ) * g) ^ 2 / (k : ℝ) ^ 4 = (4 / c₂ ^ 2) * (g ^ 2 / (k : ℝ) ^ 2) := by
          field_simp [hc₂_pos.ne', hkR.ne']; ring
        rw [← hrew]; exact div_le_div_of_nonneg_right h1 (by positivity)
      have h3 := mul_le_mul_of_nonneg_left hg2k2 (by positivity : (0 : ℝ) ≤ 4 / c₂ ^ 2)
      have h4 : (4 / c₂ ^ 2) * ((1 / c₂) * R) = (4 / c₂ ^ 3) * R := by ring
      linarith only [h2, h3, h4]
    have hHgk3 : H * g / (k : ℝ) ^ 3 ≤ (2 / c₂ ^ 2) * R := by
      have h1 : H * g ≤ ((2 / c₂) * (k : ℝ) * g) * g := mul_le_mul_of_nonneg_right hH_le_kg hg_pos.le
      have h2 : H * g / (k : ℝ) ^ 3 ≤ (2 / c₂) * (g ^ 2 / (k : ℝ) ^ 2) := by
        have hrew : ((2 / c₂) * (k : ℝ) * g) * g / (k : ℝ) ^ 3 = (2 / c₂) * (g ^ 2 / (k : ℝ) ^ 2) := by
          field_simp [hc₂_pos.ne', hkR.ne']
        rw [← hrew]; exact div_le_div_of_nonneg_right h1 (by positivity)
      have h3 := mul_le_mul_of_nonneg_left hg2k2 (by positivity : (0 : ℝ) ≤ 2 / c₂)
      have h4 : (2 / c₂) * ((1 / c₂) * R) = (2 / c₂ ^ 2) * R := by ring
      linarith only [h2, h3, h4]
    have h1k2 : 1 / (k : ℝ) ^ 2 ≤ (1 / c₂) * R := by
      have h1 : 1 / (k : ℝ) ^ 2 ≤ g ^ 2 / (k : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right (by nlinarith only [hg1]) (by positivity)
      exact h1.trans hg2k2
    have hCsw_nn : 0 ≤ C_sw := by dsimp [C_sw]; positivity
    have hcomb : (10 ^ 30 : ℝ) * H ^ 2 / (k : ℝ) ^ 4 + (10 ^ 30 : ℝ) * H * g / (k : ℝ) ^ 3 +
          (10 ^ 30 : ℝ) * (R + 1 / (k : ℝ) ^ 2) ≤
        ((10 ^ 30 : ℝ) * (4 / c₂ ^ 3) + (10 ^ 30 : ℝ) * (2 / c₂ ^ 2) + (10 ^ 30 : ℝ) * (1 + 1 / c₂)) * R := by
      have hr1 : (10 ^ 30 : ℝ) * H ^ 2 / (k : ℝ) ^ 4 = (10 ^ 30 : ℝ) * (H ^ 2 / (k : ℝ) ^ 4) := by ring
      have hr2 : (10 ^ 30 : ℝ) * H * g / (k : ℝ) ^ 3 = (10 ^ 30 : ℝ) * (H * g / (k : ℝ) ^ 3) := by ring
      linarith only [hH2k4, hHgk3, h1k2, hr1, hr2]
    dsimp [C_tot]
    have := mul_le_mul_of_nonneg_left hcomb hCsw_nn
    linarith [show C_sw * (((10 ^ 30 : ℝ) * (4 / c₂ ^ 3) + (10 ^ 30 : ℝ) * (2 / c₂ ^ 2) +
        (10 ^ 30 : ℝ) * (1 + 1 / c₂)) * R) =
      C_sw * ((10 ^ 30 : ℝ) * (4 / c₂ ^ 3) + (10 ^ 30 : ℝ) * (2 / c₂ ^ 2) +
        (10 ^ 30 : ℝ) * (1 + 1 / c₂)) * R by ring]
  -- Apply Lemma 1 (reverse_kl_chain_rule) to every (π, σ) and average!
  have hper_πσ_kl (π σ : Equiv.Perm (Fin k)) :
      (2 / 9 : ℝ) ≤ (Real.exp ε - 1) ^ 2 *
        ∑ t : Fin n, ∑ uh : U × (Fin t.1 → Z),
          (prefixDist proto ((permMarginal P.fst π).prod (permMarginal P.snd σ)) t.1 t.2.le).pmf uh *
            ∑ z : Z, channelMinWeight hkpos (proto.channel t uh.1 uh.2) z *
              (∑ x : Fin k × Fin k, covMatrix (permJointDist P π.symm σ.symm) x *
                normQuery hkpos ε (proto.channel t uh.1 uh.2) z x) ^ 2 := by
    have h1 := reverse_kl_chain_rule hkpos hε0 proto hsol (permMarginal P.fst π) (permMarginal P.snd σ)
      (permJointDist P π.symm σ.symm) (permJointDist_alternative hP_alt π.symm σ.symm)
    have hfst : (permJointDist P π.symm σ.symm).fst = permMarginal P.fst π := by
      have hpmf : (permJointDist P π.symm σ.symm).fst.pmf = (permMarginal P.fst π).pmf := by
        funext i; unfold ProbDist.fst permJointDist permMarginal; dsimp only
        exact Equiv.sum_comp σ.symm (fun j => P.pmf (π.symm i, j))
      exact (ProbDist.mk.injEq ..).mpr hpmf
    have hsnd : (permJointDist P π.symm σ.symm).snd = permMarginal P.snd σ := by
      have hpmf : (permJointDist P π.symm σ.symm).snd.pmf = (permMarginal P.snd σ).pmf := by
        funext j; unfold ProbDist.snd permJointDist permMarginal; dsimp only
        exact Equiv.sum_comp π.symm (fun i => P.pmf (i, σ.symm j))
      exact (ProbDist.mk.injEq ..).mpr hpmf
    have hcov_eq (x : Fin k × Fin k) :
        (permJointDist P π.symm σ.symm).pmf x - ((permMarginal P.fst π).prod (permMarginal P.snd σ)).pmf x =
          covMatrix (permJointDist P π.symm σ.symm) x := by
      unfold covMatrix; rw [hfst, hsnd]
    simpa only [hcov_eq] using h1
  -- Average over (π, σ) ∈ S_k × S_k
  have havg_kl : (2 / 9 : ℝ) ≤ (Real.exp ε - 1) ^ 2 * ((n : ℝ) * (C_tot * R)) := by
    have hsum_kl : ((Nat.factorial k : ℝ) ^ 2) * (2 / 9 : ℝ) ≤
        (Real.exp ε - 1) ^ 2 *
          ∑ π : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
            ∑ t : Fin n, ∑ u : U, proto.pubLaw.pmf u *
              ∑ hist : Fin t.1 → Z,
                prefixProb proto ((permMarginal P.fst π).prod (permMarginal P.snd σ)) u t.1 t.2.le hist *
                  ∑ z : Z, channelMinWeight hkpos (proto.channel t u hist) z *
                    (∑ x : Fin k × Fin k, covMatrix (permJointDist P π.symm σ.symm) x *
                      normQuery hkpos ε (proto.channel t u hist) z x) ^ 2 := by
      have h1 : ((Nat.factorial k : ℝ) ^ 2) * (2 / 9 : ℝ) ≤
          ∑ π : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
            (Real.exp ε - 1) ^ 2 *
              ∑ t : Fin n, ∑ uh : U × (Fin t.1 → Z),
                (prefixDist proto ((permMarginal P.fst π).prod (permMarginal P.snd σ)) t.1 t.2.le).pmf uh *
                  ∑ z : Z, channelMinWeight hkpos (proto.channel t uh.1 uh.2) z *
                    (∑ x : Fin k × Fin k, covMatrix (permJointDist P π.symm σ.symm) x *
                      normQuery hkpos ε (proto.channel t uh.1 uh.2) z x) ^ 2 := by
        calc ((Nat.factorial k : ℝ) ^ 2) * (2 / 9 : ℝ)
            = ∑ _π : Equiv.Perm (Fin k), ∑ _σ : Equiv.Perm (Fin k), (2 / 9 : ℝ) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ _ := Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun σ _ => hper_πσ_kl π σ
      refine h1.trans_eq ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun π _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => ?_
      congr 1; refine Finset.sum_congr rfl fun t _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun hist _ => by simp [prefixDist, mul_assoc]
    -- Divide by (k!)² and swap (π, σ) inside (t, u)
    have hdiv := mul_le_mul_of_nonneg_left hsum_kl (by positivity : (0 : ℝ) ≤ 1 / ((Nat.factorial k : ℝ) ^ 2))
    have hlhs : (1 / ((Nat.factorial k : ℝ) ^ 2)) * (((Nat.factorial k : ℝ) ^ 2) * (2 / 9 : ℝ)) = 2 / 9 := by
      field_simp [hfac_pos.ne']
    have hrhs : (1 / ((Nat.factorial k : ℝ) ^ 2)) *
          ((Real.exp ε - 1) ^ 2 *
            ∑ π : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
              ∑ t : Fin n, ∑ u : U, proto.pubLaw.pmf u *
                ∑ hist : Fin t.1 → Z,
                  prefixProb proto ((permMarginal P.fst π).prod (permMarginal P.snd σ)) u t.1 t.2.le hist *
                    ∑ z : Z, channelMinWeight hkpos (proto.channel t u hist) z *
                      (∑ x : Fin k × Fin k, covMatrix (permJointDist P π.symm σ.symm) x *
                        normQuery hkpos ε (proto.channel t u hist) z x) ^ 2) ≤
        (Real.exp ε - 1) ^ 2 * ((n : ℝ) * (C_tot * R)) := by
      have hswap : (1 / ((Nat.factorial k : ℝ) ^ 2)) *
            ∑ π : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
              ∑ t : Fin n, ∑ u : U, proto.pubLaw.pmf u *
                ∑ hist : Fin t.1 → Z,
                  prefixProb proto ((permMarginal P.fst π).prod (permMarginal P.snd σ)) u t.1 t.2.le hist *
                    ∑ z : Z, channelMinWeight hkpos (proto.channel t u hist) z *
                      (∑ x : Fin k × Fin k, covMatrix (permJointDist P π.symm σ.symm) x *
                        normQuery hkpos ε (proto.channel t u hist) z x) ^ 2 =
          ∑ t : Fin n, ∑ u : U, proto.pubLaw.pmf u *
            ((1 / ((Nat.factorial k : ℝ) ^ 2)) *
              ∑ π : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
                ∑ hist : Fin t.1 → Z,
                  prefixProb proto ((permMarginal P.fst π).prod (permMarginal P.snd σ)) u t.1 t.2.le hist *
                    ∑ z : Z, channelMinWeight hkpos (proto.channel t u hist) z *
                      (∑ x : Fin k × Fin k, covMatrix (permJointDist P π.symm σ.symm) x *
                        normQuery hkpos ε (proto.channel t u hist) z x) ^ 2) := by
        have h1 : ∀ π : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k), ∑ t : Fin n, ∑ u : U,
              proto.pubLaw.pmf u * ∑ hist : Fin t.1 → Z,
                prefixProb proto ((permMarginal P.fst π).prod (permMarginal P.snd σ)) u t.1 t.2.le hist *
                  ∑ z : Z, channelMinWeight hkpos (proto.channel t u hist) z *
                    (∑ x : Fin k × Fin k, covMatrix (permJointDist P π.symm σ.symm) x *
                      normQuery hkpos ε (proto.channel t u hist) z x) ^ 2 =
            ∑ t : Fin n, ∑ u : U, ∑ σ : Equiv.Perm (Fin k),
              proto.pubLaw.pmf u * ∑ hist : Fin t.1 → Z,
                prefixProb proto ((permMarginal P.fst π).prod (permMarginal P.snd σ)) u t.1 t.2.le hist *
                  ∑ z : Z, channelMinWeight hkpos (proto.channel t u hist) z *
                    (∑ x : Fin k × Fin k, covMatrix (permJointDist P π.symm σ.symm) x *
                      normQuery hkpos ε (proto.channel t u hist) z x) ^ 2 := fun π => by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ => Finset.sum_comm
        simp_rw [h1]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp_rw [← Finset.mul_sum]; ring
      have hbound_tu : ∑ t : Fin n, ∑ u : U, proto.pubLaw.pmf u *
            ((1 / ((Nat.factorial k : ℝ) ^ 2)) *
              ∑ π : Equiv.Perm (Fin k), ∑ σ : Equiv.Perm (Fin k),
                ∑ hist : Fin t.1 → Z,
                  prefixProb proto ((permMarginal P.fst π).prod (permMarginal P.snd σ)) u t.1 t.2.le hist *
                    ∑ z : Z, channelMinWeight hkpos (proto.channel t u hist) z *
                      (∑ x : Fin k × Fin k, covMatrix (permJointDist P π.symm σ.symm) x *
                        normQuery hkpos ε (proto.channel t u hist) z x) ^ 2) ≤
          (n : ℝ) * (C_tot * R) := by
        calc _ ≤ ∑ t : Fin n, ∑ u : U, proto.pubLaw.pmf u * (C_tot * R) :=
              Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun u _ =>
                mul_le_mul_of_nonneg_left ((hE_step t u).trans hRHS_le) (proto.pubLaw.nonneg u)
          _ = (n : ℝ) * (C_tot * R) := by
              simp only [← Finset.sum_mul, proto.pubLaw.sum_one, one_mul, Finset.sum_const,
                Finset.card_fin, nsmul_eq_mul]; ring
      rw [← mul_assoc, mul_comm (1 / ((Nat.factorial k : ℝ) ^ 2)), mul_assoc, hswap]
      exact mul_le_mul_of_nonneg_left hbound_tu (sq_nonneg _)
    linarith only [hdiv, hlhs, hrhs]
  -- Finish: (e^ε - 1)² ≤ (e - 1)² ε² ⇒ n ≥ 2 / (9 (e-1)² C_tot ε² R) ≥ c₃ / (ε² R)!
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε0)
  have hexp_le : (Real.exp ε - 1) ^ 2 ≤ (Real.exp 1 - 1) ^ 2 * ε ^ 2 := by
    have := pow_le_pow_left₀ hexp_pos.le (exp_sub_one_le_e_sub_one_mul hε0.le hε1) 2
    linarith [show ((Real.exp 1 - 1) * ε) ^ 2 = (Real.exp 1 - 1) ^ 2 * ε ^ 2 by ring]
  have hfinal : (2 / 9 : ℝ) ≤ (Real.exp 1 - 1) ^ 2 * ε ^ 2 * ((n : ℝ) * (C_tot * R)) :=
    havg_kl.trans (mul_le_mul_of_nonneg_right hexp_le (by positivity))
  have hc3_le : c₃ ≤ 2 / (9 * (Real.exp 1 - 1) ^ 2 * C_tot) := min_le_right _ _
  have hstep : c₃ / (ε ^ 2 * R) ≤ 2 / (9 * (Real.exp 1 - 1) ^ 2 * C_tot * ε ^ 2 * R) := by
    have h1 := div_le_div_of_nonneg_right hc3_le (by positivity : (0 : ℝ) ≤ ε ^ 2 * R)
    have h2 : 2 / (9 * (Real.exp 1 - 1) ^ 2 * C_tot) / (ε ^ 2 * R) =
        2 / (9 * (Real.exp 1 - 1) ^ 2 * C_tot * ε ^ 2 * R) := by
      field_simp [he1_pos.ne', hCtot_pos.ne', hε0.ne', hR_pos.ne']
    linarith only [h1, h2]
  refine hstep.trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith [show (Real.exp 1 - 1) ^ 2 * ε ^ 2 * ((n : ℝ) * (C_tot * R)) =
    (n : ℝ) * (9 * (Real.exp 1 - 1) ^ 2 * C_tot * ε ^ 2 * R) / 9 by ring]

/-- **Proposition 2 (General Alphabet Form)**: Four-swap SI converse on `F ≤ 100 s`, `g ≤ k^{1/3}`
    for any general public-coin SI `ε`-LDP protocol (arbitrary `U`, countable `Z`), obtained via
    Remark 1 (`finite_alphabet_compression`). -/
theorem four_swap_si_converse_general :
    ∃ (K₁ : ℕ) (c₃ : ℝ),
      1000000 ≤ K₁ ∧ 0 < c₃ ∧
      ∀ {k n : ℕ} {α ε : ℝ}, K₁ ≤ k → hParam k ≤ FParam k α → FParam k α ≤ 100 * Real.sqrt k →
        gParam k α ≤ (k : ℝ) ^ ((1 : ℝ) / 3) → 0 < ε → ε ≤ 1 →
        ∀ {U Z : Type} [MeasurableSpace U] [Countable Z]
          (proto : GeneralPublicCoinSIProtocol k n ε U Z),
          GeneralSolvesIndependenceTesting proto α →
          c₃ / (ε ^ 2 * variationalK k α) ≤ (n : ℝ) := by
  obtain ⟨K₁, c₃, hK₁, hc₃, hconv⟩ := four_swap_si_converse
  refine ⟨K₁, c₃, hK₁, hc₃, ?_⟩
  intro k n α ε hk hF_lo hF_hi hg_cube hε0 hε1 U Z _ _ proto hsol
  obtain ⟨mU, _, proto', heq⟩ := finite_alphabet_compression (by omega : 0 < k) hε0.le proto
  have hsol' : SolvesIndependenceTesting proto' α :=
    ⟨fun a b => by rw [heq]; exact hsol.1 a b, fun Q hQ => by rw [heq]; exact hsol.2 Q hQ⟩
  exact hconv hk hF_lo hF_hi hg_cube hε0 hε1 proto' hsol'

end InfoTheory.PaperProofs.LdpIndependenceInteractivity
