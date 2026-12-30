import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.SeparateConcavity

/-!
# Theorem 3(2): Universal Collapse to `C_async(W)` for `α ∈ [1/2, 1)`

Proves:
1. `cAsync_isClosed`: `C_async(W)` is closed in `ℝ × ℝ` (by compactness of the probability
   simplex product `Δ(X₁) × Δ(X₂)` and continuity of `macF_S`).
2. `theorem3_collapse_converse`: for every finite DM-MAC `W` and every `α ∈ [1/2, 1)`,
   `partAsyncMacCapacityRegion W α ⊆ cAsync W` (and `partAsyncMacInfCapacityRegion W α ⊆ cAsync W`).
-/

open scoped BigOperators
open Filter Topology
open InfoTheory
open InfoTheory.Bridge
open InfoTheory.Problems.PartiallyAsynchronousMac

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

variable {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]

/-! ### Compactness of the Simplex and Closedness of `cAsync W` -/

/-- The probability simplex as a subset of `α → ℝ`. -/
def simplexSet (α : Type*) [Fintype α] : Set (α → ℝ) :=
  { f | (∀ a, 0 ≤ f a) ∧ ∑ a : α, f a = 1 }

lemma isCompact_simplexSet (α : Type*) [Fintype α] : IsCompact (simplexSet α) := by
  have hsub : simplexSet α ⊆ Set.pi Set.univ (fun _ : α => Set.Icc (0 : ℝ) 1) := by
    intro f ⟨hnn, hsum⟩ a _
    refine ⟨hnn a, ?_⟩
    have hle := Finset.single_le_sum (fun b _ => hnn b) (Finset.mem_univ a)
    linarith
  have hclosed : IsClosed (simplexSet α) := by
    have h1 : IsClosed { f : α → ℝ | ∀ a, 0 ≤ f a } := by
      have : { f : α → ℝ | ∀ a, 0 ≤ f a } = ⋂ a : α, { f : α → ℝ | 0 ≤ f a } := by
        ext f; simp
      rw [this]
      exact isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)
    have h2 : IsClosed { f : α → ℝ | ∑ a : α, f a = 1 } := by
      classical
      have hcs : Continuous (fun f : α → ℝ => ∑ a : α, f a) := by
        induction (Finset.univ : Finset α) using Finset.induction_on with
        | empty => simpa using (continuous_const : Continuous (fun _ : α → ℝ => (0 : ℝ)))
        | @insert a s ha ih =>
          have heq : (fun f : α → ℝ => ∑ b ∈ insert a s, f b) = fun f => f a + ∑ b ∈ s, f b :=
            funext fun f => Finset.sum_insert ha
          rw [heq]; exact (continuous_apply a).add ih
      exact isClosed_eq hcs continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

/-- Continuity of `macF_S W S` on `simplexSet X₁ × simplexSet X₂` (from Audenaert–Zhang). -/
lemma macF_S_continuousOn_simplex [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) (S : SubsetId) :
    ∀ (f₁ : X₁ → ℝ) (hf₁ : f₁ ∈ simplexSet X₁) (f₂ : X₂ → ℝ) (hf₂ : f₂ ∈ simplexSet X₂)
      (ε : ℝ), 0 < ε →
      ∃ δ > 0, ∀ (g₁ : X₁ → ℝ) (hg₁ : g₁ ∈ simplexSet X₁) (g₂ : X₂ → ℝ) (hg₂ : g₂ ∈ simplexSet X₂),
        dist g₁ f₁ < δ → dist g₂ f₂ < δ →
        |macF_S W S ⟨g₁, hg₁.1, hg₁.2⟩ ⟨g₂, hg₂.1, hg₂.2⟩ -
         macF_S W S ⟨f₁, hf₁.1, hf₁.2⟩ ⟨f₂, hf₂.1, hf₂.2⟩| < ε := by
  intro f₁ hf₁ f₂ hf₂ ε hε
  -- Since `binaryEntropy t → 0` as `t → 0+`, `4 * (h₂(2η) + 2η * log2 N) < ε` for small `η > 0`!
  let N : ℝ := (Fintype.card X₁ * Fintype.card X₂ * Fintype.card Y : ℕ)
  have hcont : ContinuousAt (fun η : ℝ => 4 * (binaryEntropy (2 * η) + 2 * η * log2 N)) 0 :=
    (continuous_const.mul ((continuous_binaryEntropy.comp (continuous_const.mul continuous_id)).add
      ((continuous_const.mul continuous_id).mul continuous_const))).continuousAt
  have hval0 : 4 * (binaryEntropy (2 * (0 : ℝ)) + 2 * (0 : ℝ) * log2 N) = 0 := by
    simp [binaryEntropy, negPLogP, log2]
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨η, hη_pos, hη⟩ := hcont ε hε
  let η' := min (η / 2) (1 / 4)
  have hη'_pos : 0 < η' := lt_min (by linarith) (by norm_num)
  have hη'_lt : 4 * (binaryEntropy (2 * η') + 2 * η' * log2 N) < ε := by
    have hdist : dist η' 0 < η := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hη'_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h := hη hdist
    rw [hval0, Real.dist_eq, sub_zero] at h
    exact lt_of_le_of_lt (le_abs_self _) h
  let C : ℝ := max (Fintype.card X₁ : ℝ) (Fintype.card X₂ : ℝ)
  have hC_pos : 0 < C := lt_of_lt_of_le (Nat.cast_pos.mpr Fintype.card_pos) (le_max_left _ _)
  refine ⟨η' / C, div_pos hη'_pos hC_pos, fun g₁ hg₁ g₂ hg₂ hd1 hd2 => ?_⟩
  have htv1 : tvDistance ⟨g₁, hg₁.1, hg₁.2⟩ ⟨f₁, hf₁.1, hf₁.2⟩ ≤ η' := by
    unfold tvDistance
    have hsum : ∑ x : X₁, |g₁ x - f₁ x| ≤ (Fintype.card X₁ : ℝ) * (η' / C) := by
      calc ∑ x : X₁, |g₁ x - f₁ x|
          ≤ ∑ _x : X₁, (η' / C) := Finset.sum_le_sum fun x _ => by
            have := dist_le_pi_dist g₁ f₁ x
            rw [Real.dist_eq] at this; linarith
        _ = (Fintype.card X₁ : ℝ) * (η' / C) := by simp
    have hle1 : (Fintype.card X₁ : ℝ) * (η' / C) ≤ η' := by
      rw [mul_div_assoc', div_le_iff₀ hC_pos, mul_comm η' C]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hη'_pos.le
    linarith
  have htv2 : tvDistance ⟨g₂, hg₂.1, hg₂.2⟩ ⟨f₂, hf₂.1, hf₂.2⟩ ≤ η' := by
    unfold tvDistance
    have hsum : ∑ x : X₂, |g₂ x - f₂ x| ≤ (Fintype.card X₂ : ℝ) * (η' / C) := by
      calc ∑ x : X₂, |g₂ x - f₂ x|
          ≤ ∑ _x : X₂, (η' / C) := Finset.sum_le_sum fun x _ => by
            have := dist_le_pi_dist g₂ f₂ x
            rw [Real.dist_eq] at this; linarith
        _ = (Fintype.card X₂ : ℝ) * (η' / C) := by simp
    have hle2 : (Fintype.card X₂ : ℝ) * (η' / C) ≤ η' := by
      rw [mul_div_assoc', div_le_iff₀ hC_pos, mul_comm η' C]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hη'_pos.le
    linarith
  have haz := macF_S_continuity_audenaert W S ⟨g₁, hg₁.1, hg₁.2⟩ ⟨f₁, hf₁.1, hf₁.2⟩
    ⟨g₂, hg₂.1, hg₂.2⟩ ⟨f₂, hf₂.1, hf₂.2⟩ htv1 htv2 (by have : η' ≤ 1 / 4 := min_le_right _ _; linarith)
  exact lt_of_le_of_lt haz hη'_lt

/-- `cAsync W` is closed in `ℝ × ℝ`. -/
theorem cAsync_isClosed [Nonempty X₁] [Nonempty X₂] [Nonempty Y] (W : MACChannel X₁ X₂ Y) :
    IsClosed (cAsync W) := by
  rw [← isSeqClosed_iff_isClosed]
  intro r x hr hlim
  have hmem : ∀ k : ℕ, ∃ (p : ProbDist X₁) (q : ProbDist X₂), r k ∈ macPentagon W p q := fun k => by
    have hk := hr k
    simp only [cAsync, Set.mem_iUnion] at hk
    exact hk
  choose pk qk hpq using hmem
  let seq : ℕ → (X₁ → ℝ) × (X₂ → ℝ) := fun k => ((pk k).pmf, (qk k).pmf)
  have hseq_mem : ∀ k, seq k ∈ simplexSet X₁ ×ˢ simplexSet X₂ := fun k =>
    ⟨⟨(pk k).nonneg, (pk k).sum_one⟩, ⟨(qk k).nonneg, (qk k).sum_one⟩⟩
  have hcomp : IsCompact (simplexSet X₁ ×ˢ simplexSet X₂) :=
    (isCompact_simplexSet X₁).prod (isCompact_simplexSet X₂)
  obtain ⟨⟨f₁, f₂⟩, ⟨hf₁, hf₂⟩, φ, hφ_mono, hφ_lim⟩ := hcomp.isSeqCompact hseq_mem
  let p : ProbDist X₁ := ⟨f₁, hf₁.1, hf₁.2⟩
  let q : ProbDist X₂ := ⟨f₂, hf₂.1, hf₂.2⟩
  have hr_sub : Tendsto (r ∘ φ) atTop (𝓝 x) := hlim.comp hφ_mono.tendsto_atTop
  have hlim1 : Tendsto (fun k => (pk (φ k)).pmf) atTop (𝓝 f₁) :=
    (continuous_fst.tendsto _).comp hφ_lim
  have hlim2 : Tendsto (fun k => (qk (φ k)).pmf) atTop (𝓝 f₂) :=
    (continuous_snd.tendsto _).comp hφ_lim
  have hF_lim : ∀ S : SubsetId,
      Tendsto (fun k => macF_S W S (pk (φ k)) (qk (φ k))) atTop (𝓝 (macF_S W S p q)) := by
    intro S
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := macF_S_continuousOn_simplex W S f₁ hf₁ f₂ hf₂ ε hε
    rw [Metric.tendsto_atTop] at hlim1 hlim2
    obtain ⟨N₁, hN₁⟩ := hlim1 δ hδ_pos
    obtain ⟨N₂, hN₂⟩ := hlim2 δ hδ_pos
    refine ⟨max N₁ N₂, fun k hk => ?_⟩
    rw [Real.dist_eq]
    exact hδ (pk (φ k)).pmf ⟨(pk (φ k)).nonneg, (pk (φ k)).sum_one⟩
      (qk (φ k)).pmf ⟨(qk (φ k)).nonneg, (qk (φ k)).sum_one⟩
      (hN₁ k (le_trans (le_max_left _ _) hk)) (hN₂ k (le_trans (le_max_right _ _) hk))
  have hx1_nn : 0 ≤ x.1 :=
    ge_of_tendsto ((continuous_fst.tendsto _).comp hr_sub) (Eventually.of_forall fun k => (hpq (φ k)).1)
  have hx2_nn : 0 ≤ x.2 :=
    ge_of_tendsto ((continuous_snd.tendsto _).comp hr_sub) (Eventually.of_forall fun k => (hpq (φ k)).2.1)
  have hS_le : ∀ S : SubsetId, rateSum S x.1 x.2 ≤ macF_S W S p q := by
    intro S
    have hrate_lim : Tendsto (fun k => rateSum S (r (φ k)).1 (r (φ k)).2) atTop (𝓝 (rateSum S x.1 x.2)) := by
      cases S with
      | s1 => exact (continuous_fst.tendsto _).comp hr_sub
      | s2 => exact (continuous_snd.tendsto _).comp hr_sub
      | s12 => exact ((continuous_fst.tendsto _).comp hr_sub).add ((continuous_snd.tendsto _).comp hr_sub)
    refine le_of_tendsto_of_tendsto hrate_lim (hF_lim S) (Eventually.of_forall fun k => ?_)
    have hk := hpq (φ k)
    cases S with
    | s1 => exact hk.2.2.1
    | s2 => exact hk.2.2.2.1
    | s12 => exact hk.2.2.2.2
  simp only [cAsync, Set.mem_iUnion]
  exact ⟨p, q, hx1_nn, hx2_nn, hS_le .s1, hS_le .s2, hS_le .s12⟩

/-- Restrict an informed multi-block output to the original decoder's block window. -/
lemma partAsyncMacAchievable_to_inf {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {α R₁ R₂ : ℝ}
    (h : IsPartAsyncMacAchievable W α R₁ R₂) :
    IsPartAsyncMacInfAchievable W α R₁ R₂ := by
  refine ⟨h.1, h.2.1, fun ε hε => ?_⟩
  obtain ⟨N, hN1, hN⟩ := h.2.2 ε hε
  refine ⟨N, hN1, fun n hn => ?_⟩
  obtain ⟨enc₁, enc₂, dec, herr⟩ := hN n hn
  refine ⟨enc₁, enc₂, fun B hB d₁ d₂ hd₁ hd₂ => ?_⟩
  refine ⟨fun blk _ _ _ _ y => dec (fun t => y ⟨blk.val * n + t.val, by
      have h1 : (blk.val + 1) * n ≤ B * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt blk.isLt)
      rw [Nat.add_mul, one_mul] at h1; omega⟩), fun blk => ?_⟩
  rw [singleBlock_to_multiBlock_error W _ hB (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _))
    (lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)) enc₁ enc₂ dec d₁ d₂ hd₁ hd₂ blk]
  exact herr d₁ d₂ hd₁ hd₂

/-- Every rate pair in the finite-window region lies in the informed region. -/
theorem partAsyncMacCapacityRegion_subset_inf
    (W : MACChannel X₁ X₂ Y) (α : ℝ) :
    partAsyncMacCapacityRegion W α ⊆ partAsyncMacInfCapacityRegion W α := by
  apply closure_mono
  intro r h
  change IsPartAsyncMacAchievable W α r.1 r.2 at h
  change IsPartAsyncMacInfAchievable W α r.1 r.2
  exact partAsyncMacAchievable_to_inf W h

/-- The informed converse for Theorem 3(2). -/
theorem theorem3_collapse_inf_converse [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) {α : ℝ} (hα_half : 1 / 2 ≤ α) (hα1 : α < 1) :
    partAsyncMacInfCapacityRegion W α ⊆ cAsync W := by
  apply closure_minimal _ (cAsync_isClosed W)
  rintro ⟨R₁, R₂⟩ ⟨hR₁, hR₂, hach⟩
  rw [← (cAsync_isClosed W).closure_eq, Metric.mem_closure_iff]
  intro δ hδ
  let ε : ℝ := min (1 / 2) (δ / (4 * (R₁ + R₂ + 2)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ (by linarith))
  obtain ⟨N, hN1, hN⟩ := hach ε hε_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (max (N : ℝ) (12 / δ))
  have hn_ge_N : N ≤ n := by
    have : (N : ℝ) < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
    exact_mod_cast this.le
  have hn1 : 1 ≤ n := le_trans hN1 hn_ge_N
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨enc₁, enc₂, hdec⟩ := hN n hn_ge_N
  have hε_le_one : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let d := min (Nat.floor (α * (n : ℝ))) (n - 1)
  have hd_lt : d < n := Nat.lt_of_le_of_lt (min_le_right _ _) (by omega)
  -- Since `α ≥ 1/2`, `2 * d + 1 ≥ n`!
  have h2d1 : n ≤ 2 * d + 1 := by
    have hfl : n / 2 ≤ Nat.floor (α * (n : ℝ)) := by
      have h1 : ((n / 2 : ℕ) : ℝ) ≤ α * (n : ℝ) := by
        have hdiv : ((n / 2 : ℕ) : ℝ) * 2 ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n 2
        nlinarith
      exact Nat.le_floor h1
    have hmin : min (n / 2) (n - 1) ≤ d := min_le_min hfl le_rfl
    omega
  let M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
  let M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)))
  have hM₁ : 0 < M₁ := Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)
  have hM₂ : 0 < M₂ := Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)
  let p₁ := phaseMarginal hM₁ enc₁
  let p₂ := phaseMarginal hM₂ enc₂
  let pbar₁ := avgProbDist (by omega : 0 < n) p₁
  let pbar₂ := avgProbDist (by omega : 0 < n) p₂
  -- Every residue `r : Fin n` is realized as `(d₁ + n - d₂) % n` with `d₁, d₂ ≤ d`!
  have havg_bound : ∀ S : SubsetId,
      (1 - ε) * rateSum S (log2 (M₁ : ℝ)) (log2 (M₂ : ℝ)) - 1 ≤
        (n : ℝ) * macF_S W S pbar₁ pbar₂ := by
    intro S
    have hper : ∀ r : Fin n,
        (1 - ε) * rateSum S (log2 (M₁ : ℝ)) (log2 (M₂ : ℝ)) - 1 ≤
          ∑ j : Fin n, macF_S W S (p₁ j) (p₂ ⟨(j.val + r.val) % n, Nat.mod_lt _ (by omega)⟩) := by
      intro r
      by_cases hr : r.val ≤ d
      · have hL := lemma2_phase_converse_inf W hd_lt hM₁ hM₂ enc₁ enc₂ r.val 0 hr (Nat.zero_le d)
          hε_pos.le hε_le_one (fun B hB => hdec B hB r.val 0 hr (Nat.zero_le d)) S
        refine le_trans hL (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
        congr 2; apply Fin.ext; dsimp only
        rw [Nat.sub_zero, Nat.add_mod_right]
      · have hr2 : n - r.val ≤ d := by omega
        have hL := lemma2_phase_converse_inf W hd_lt hM₁ hM₂ enc₁ enc₂ 0 (n - r.val) (Nat.zero_le d) hr2
          hε_pos.le hε_le_one (fun B hB => hdec B hB 0 (n - r.val) (Nat.zero_le d) hr2) S
        refine le_trans hL (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
        congr 2; apply Fin.ext; dsimp only
        rw [add_zero, show j.val + n - (n - r.val) = j.val + r.val by omega]
    -- Average `hper` over `r : Fin n`
    have hsum := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hper r
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    -- Rewrite RHS `∑ r, ∑ j, f_S(p₁ j, p₂ ((j+r)%n)) = ∑ j, ∑ k, f_S(p₁ j, p₂ k)`
    have hrhs : ∑ r : Fin n, ∑ j : Fin n, macF_S W S (p₁ j) (p₂ ⟨(j.val + r.val) % n, Nat.mod_lt _ (by omega)⟩) =
        ∑ j : Fin n, ∑ k : Fin n, macF_S W S (p₁ j) (p₂ k) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      let e : Fin n ≃ Fin n :=
        { toFun := fun r => ⟨(j.val + r.val) % n, Nat.mod_lt _ (by omega)⟩
          invFun := fun k => ⟨(k.val + (n - j.val)) % n, Nat.mod_lt _ (by omega)⟩
          left_inv := fun r => by
            apply Fin.ext; dsimp only
            have h1 := (Nat.mod_modEq (j.val + r.val) n).add_right (n - j.val)
            rw [Nat.ModEq] at h1; rw [h1, show j.val + r.val + (n - j.val) = r.val + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
          right_inv := fun k => by
            apply Fin.ext; dsimp only
            have h1 := (Nat.mod_modEq (k.val + (n - j.val)) n).add_left j.val
            rw [Nat.ModEq] at h1; rw [h1, show j.val + (k.val + (n - j.val)) = k.val + n by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt] }
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hrhs] at hsum
    have hjen := macF_S_double_avg_le (by omega : 0 < n) W S p₁ p₂
    have hmul : ∑ j : Fin n, ∑ k : Fin n, macF_S W S (p₁ j) (p₂ k) ≤ (n : ℝ) ^ 2 * macF_S W S pbar₁ pbar₂ := by
      have h1 := mul_le_mul_of_nonneg_left hjen (sq_nonneg (n : ℝ))
      have h2 : (n : ℝ) ^ 2 * ((1 : ℝ) / (n : ℝ) ^ 2 * ∑ j : Fin n, ∑ k : Fin n, macF_S W S (p₁ j) (p₂ k)) =
          ∑ j : Fin n, ∑ k : Fin n, macF_S W S (p₁ j) (p₂ k) := by
        field_simp [hn_pos.ne']
      linarith
    have h3 : (n : ℝ) * ((1 - ε) * rateSum S (log2 (M₁ : ℝ)) (log2 (M₂ : ℝ)) - 1) ≤
        (n : ℝ) * ((n : ℝ) * macF_S W S pbar₁ pbar₂) := by nlinarith
    exact le_of_mul_le_mul_left h3 hn_pos
  -- Lower bound `log2 M_i ≥ n * R_i - 1`
  have hlogM : ∀ (R : ℝ), 0 ≤ R →
      (n : ℝ) * R - 1 ≤ log2 ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) : ℕ) : ℝ) := by
    intro R hR
    have hfl_ge : (2 : ℝ) ^ ((n : ℝ) * R) / 2 ≤ ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) : ℕ) : ℝ) := by
      by_cases h2 : (2 : ℝ) ^ ((n : ℝ) * R) < 2
      · have h1 : (1 : ℝ) ≤ ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_max_left 1 _
        linarith
      · push_neg at h2
        have hfl : (2 : ℝ) ^ ((n : ℝ) * R) - 1 ≤ (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) := by
          linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ ((n : ℝ) * R))]
        have hmax : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R)) : ℝ) ≤
            ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_max_right 1 _
        linarith
    have hlog_mono : log2 ((2 : ℝ) ^ ((n : ℝ) * R) / 2) ≤
        log2 ((Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))) : ℕ) : ℝ) := by
      unfold log2
      exact div_le_div_of_nonneg_right (Real.log_le_log (by positivity) hfl_ge) (Real.log_pos (by norm_num)).le
    have hlog_lhs : log2 ((2 : ℝ) ^ ((n : ℝ) * R) / 2) = (n : ℝ) * R - 1 := by
      unfold log2
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow (by norm_num)]
      have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp [hlog2_ne]
    linarith
  have hbound : ∀ S : SubsetId, rateSum S R₁ R₂ ≤ macF_S W S pbar₁ pbar₂ + δ / 2 := by
    intro S
    have havg := havg_bound S
    have hrate_log : (n : ℝ) * rateSum S R₁ R₂ - 2 ≤ rateSum S (log2 (M₁ : ℝ)) (log2 (M₂ : ℝ)) := by
      have h1 := hlogM R₁ hR₁; have h2 := hlogM R₂ hR₂
      cases S <;> dsimp [rateSum] <;> linarith
    have hrate_le : rateSum S R₁ R₂ ≤ R₁ + R₂ := by cases S <;> dsimp [rateSum] <;> linarith
    have hrate_nn : 0 ≤ rateSum S R₁ R₂ := by cases S <;> dsimp [rateSum] <;> linarith
    have hn_gt : 12 / δ < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
    have h3n_le : 3 / (n : ℝ) ≤ δ / 4 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num)]
      have := (div_lt_iff₀ hδ).mp hn_gt; linarith
    have hε_le : ε ≤ δ / (4 * (R₁ + R₂ + 2)) := min_le_right _ _
    have hε_le1 : ε ≤ 1 / 2 := min_le_left _ _
    have herr_rate : ε * rateSum S R₁ R₂ ≤ δ / 4 := by
      have h1 : ε * rateSum S R₁ R₂ ≤ (δ / (4 * (R₁ + R₂ + 2))) * (R₁ + R₂) :=
        mul_le_mul hε_le hrate_le hrate_nn (by positivity)
      have h2 : (δ / (4 * (R₁ + R₂ + 2))) * (R₁ + R₂) ≤ δ / 4 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
      linarith
    have hnum : (n : ℝ) * ((1 - ε) * rateSum S R₁ R₂) - 3 ≤ (n : ℝ) * macF_S W S pbar₁ pbar₂ := by
      nlinarith
    have hdiv := div_le_div_of_nonneg_right hnum hn_pos.le
    rw [sub_div, mul_div_cancel_left₀ _ hn_pos.ne', mul_div_cancel_left₀ _ hn_pos.ne'] at hdiv
    linarith
  -- Clip `R_i' := max 0 (R_i - δ / 2)`
  let R₁' := max 0 (R₁ - δ / 2)
  let R₂' := max 0 (R₂ - δ / 2)
  have hmem' : (R₁', R₂') ∈ cAsync W := by
    simp only [cAsync, Set.mem_iUnion]
    refine ⟨pbar₁, pbar₂, le_max_left _ _, le_max_left _ _, ?_, ?_, ?_⟩
    · have hS := hbound .s1; dsimp only [rateSum, macF_S] at hS
      have hnn : 0 ≤ condMutualInfo ((W.joint (pbar₁.prod pbar₂)).map (fun t => (t.1.1, t.2, t.1.2))) :=
        condMutualInfo_nonneg _
      exact max_le hnn (by linarith)
    · have hS := hbound .s2; dsimp only [rateSum, macF_S] at hS
      have hnn : 0 ≤ condMutualInfo ((W.joint (pbar₁.prod pbar₂)).map (fun t => (t.1.2, t.2, t.1.1))) :=
        condMutualInfo_nonneg _
      exact max_le hnn (by linarith)
    · have hS := hbound .s12; dsimp only [rateSum, macF_S] at hS
      have hnn : 0 ≤ mutualInfo (W.joint (pbar₁.prod pbar₂)) := mutualInfo_nonneg _
      dsimp only [R₁', R₂']
      rcases le_total 0 (R₁ - δ / 2) with h1 | h1 <;> rcases le_total 0 (R₂ - δ / 2) with h2 | h2
      · rw [max_eq_right h1, max_eq_right h2]; linarith
      · rw [max_eq_right h1, max_eq_left h2]; linarith
      · rw [max_eq_left h1, max_eq_right h2]; linarith
      · rw [max_eq_left h1, max_eq_left h2]; linarith
  refine ⟨(R₁', R₂'), hmem', ?_⟩
  rw [Prod.dist_eq]
  have hd1 : dist R₁ R₁' ≤ δ / 2 := by
    rw [Real.dist_eq]; dsimp only [R₁']
    rcases le_total 0 (R₁ - δ / 2) with h1 | h1
    · rw [max_eq_right h1, abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left h1, abs_of_nonneg (by linarith)]; linarith
  have hd2 : dist R₂ R₂' ≤ δ / 2 := by
    rw [Real.dist_eq]; dsimp only [R₂']
    rcases le_total 0 (R₂ - δ / 2) with h2 | h2
    · rw [max_eq_right h2, abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left h2, abs_of_nonneg (by linarith)]; linarith
  exact lt_of_le_of_lt (max_le hd1 hd2) (by linarith)

/-- The finite-window converse follows from the informed converse. -/
theorem theorem3_collapse_converse [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : MACChannel X₁ X₂ Y) {α : ℝ} (hα_half : 1 / 2 ≤ α) (hα1 : α < 1) :
    partAsyncMacCapacityRegion W α ⊆ cAsync W :=
  (partAsyncMacCapacityRegion_subset_inf W α).trans (theorem3_collapse_inf_converse W hα_half hα1)

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
