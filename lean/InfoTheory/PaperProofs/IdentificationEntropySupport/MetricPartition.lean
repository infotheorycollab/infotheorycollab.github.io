import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Random Metric Partitions (Lemma 1)

Formalizes Lemma 1 (the Călinescu–Karloff–Rabani / Mendel–Naor random partition estimate)
on a finite pseudometric space of `K` points, together with the deterministic multi-scale
padding extraction used in the tree construction.
-/

open scoped BigOperators
open MeasureTheory Set

namespace InfoTheory.PaperProofs.IdentificationEntropy

section PartitionDef

variable {α : Type*} [Fintype α] [DecidableEq α] [PseudoMetricSpace α]

/-- Given an ordering `ord : Fin (Fintype.card α) ≃ α` and a radius `u ≥ 0`, assign each point `x`
to the first center in `ord` within distance `u` of `x`. -/
noncomputable def ckrAssign (ord : Fin (Fintype.card α) ≃ α) (u : ℝ) (hu : 0 ≤ u) (x : α) : α :=
  let S : Finset (Fin (Fintype.card α)) := Finset.univ.filter fun i => dist (ord i) x ≤ u
  have hS : S.Nonempty := ⟨ord.symm x, by simp [S, hu]⟩
  ord (S.min' hS)

lemma ckrAssign_dist_le (ord : Fin (Fintype.card α) ≃ α) (u : ℝ) (hu : 0 ≤ u) (x : α) :
    dist (ckrAssign ord u hu x) x ≤ u := by
  unfold ckrAssign
  set S : Finset (Fin (Fintype.card α)) := Finset.univ.filter fun i => dist (ord i) x ≤ u
  have hS : S.Nonempty := ⟨ord.symm x, by simp [S, hu]⟩
  have hmem := Finset.min'_mem S hS
  exact (Finset.mem_filter.mp hmem).2

/-- Every part of the CKR partition at radius `u ≤ a / 2` has diameter at most `a`. -/
lemma ckrAssign_diam_le (ord : Fin (Fintype.card α) ≃ α) {a u : ℝ} (hu0 : 0 ≤ u)
    (hua : u ≤ a / 2) {x y : α} (hxy : ckrAssign ord u hu0 x = ckrAssign ord u hu0 y) :
    dist x y ≤ a := by
  have hx := ckrAssign_dist_le ord u hu0 x
  have hy := ckrAssign_dist_le ord u hu0 y
  rw [hxy] at hx
  calc
    dist x y ≤ dist x (ckrAssign ord u hu0 y) + dist (ckrAssign ord u hu0 y) y := dist_triangle _ _ _
    _ = dist (ckrAssign ord u hu0 y) x + dist (ckrAssign ord u hu0 y) y := by rw [dist_comm]
    _ ≤ u + u := add_le_add hx hy
    _ ≤ a := by linarith

/-- The closed ball of radius `r` around `x` as a `Finset`. -/
noncomputable def closedBallFinset (x : α) (r : ℝ) : Finset α :=
  by classical exact Finset.univ.filter fun y => dist x y ≤ r

lemma mem_closedBallFinset {x y : α} {r : ℝ} :
    y ∈ closedBallFinset x r ↔ dist x y ≤ r := by
  classical
  simp [closedBallFinset]

lemma self_mem_closedBallFinset {x : α} {r : ℝ} (hr : 0 ≤ r) :
    x ∈ closedBallFinset x r := by
  rw [mem_closedBallFinset, dist_self]
  exact hr

lemma closedBallFinset_mono {x : α} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    closedBallFinset x r₁ ⊆ closedBallFinset x r₂ := by
  intro y hy
  rw [mem_closedBallFinset] at hy ⊢
  exact le_trans hy h

/-- The first element of a nonempty `Finset S` under ordering `ord`. -/
noncomputable def firstIn (ord : Fin (Fintype.card α) ≃ α) (S : Finset α) (hS : S.Nonempty) : α :=
  let I : Finset (Fin (Fintype.card α)) := Finset.univ.filter fun i => ord i ∈ S
  have hI : I.Nonempty := by
    rcases hS with ⟨y, hy⟩
    exact ⟨ord.symm y, by simp [I, hy]⟩
  ord (I.min' hI)

lemma firstIn_mem (ord : Fin (Fintype.card α) ≃ α) (S : Finset α) (hS : S.Nonempty) :
    firstIn ord S hS ∈ S := by
  unfold firstIn
  set I : Finset (Fin (Fintype.card α)) := Finset.univ.filter fun i => ord i ∈ S
  have hI : I.Nonempty := by
    rcases hS with ⟨y, hy⟩
    exact ⟨ord.symm y, by simp [I, hy]⟩
  exact (Finset.mem_filter.mp (Finset.min'_mem I hI)).2

lemma firstIn_min (ord : Fin (Fintype.card α) ≃ α) (S : Finset α) (hS : S.Nonempty)
    {i : Fin (Fintype.card α)} (hi : ord i ∈ S) :
    ord.symm (firstIn ord S hS) ≤ i := by
  unfold firstIn
  set I : Finset (Fin (Fintype.card α)) := Finset.univ.filter fun j => ord j ∈ S
  have hI : I.Nonempty := by
    rcases hS with ⟨y, hy⟩
    exact ⟨ord.symm y, by simp [I, hy]⟩
  rw [Equiv.symm_apply_apply]
  exact Finset.min'_le I i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)

/-- Key padding criterion: if the first center within `u + b` of `x` actually lies within
`u - b` of `x`, then the entire closed `b`-ball around `x` is assigned to that same center. -/
lemma ckrAssign_ball_contained (ord : Fin (Fintype.card α) ≃ α) {u b : ℝ}
    (hb : 0 ≤ b) (hub : b ≤ u) (x : α)
    (hfirst : firstIn ord (closedBallFinset x (u + b))
      ⟨x, self_mem_closedBallFinset (by linarith)⟩ ∈ closedBallFinset x (u - b)) :
    ∀ z : α, dist x z ≤ b → ckrAssign ord u (by linarith) z = ckrAssign ord u (by linarith) x := by
  have hu : 0 ≤ u := by linarith
  have hS_out : (closedBallFinset x (u + b)).Nonempty := ⟨x, self_mem_closedBallFinset (by linarith)⟩
  set c := firstIn ord (closedBallFinset x (u + b)) hS_out
  have hc_dist : dist x c ≤ u - b := mem_closedBallFinset.mp hfirst
  -- Show that every z with dist x z ≤ b is assigned to c.
  have hassign : ∀ z : α, dist x z ≤ b → ckrAssign ord u hu z = c := by
    intro z hz
    unfold ckrAssign
    set Sz : Finset (Fin (Fintype.card α)) := Finset.univ.filter fun i => dist (ord i) z ≤ u
    have hSz : Sz.Nonempty := ⟨ord.symm z, by simp [Sz, hu]⟩
    have hc_in_Sz : ord.symm c ∈ Sz := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Equiv.apply_symm_apply]
      calc
        dist c z ≤ dist c x + dist x z := dist_triangle _ _ _
        _ = dist x c + dist x z := by rw [dist_comm]
        _ ≤ (u - b) + b := add_le_add hc_dist hz
        _ = u := by ring
    have hle1 : Sz.min' hSz ≤ ord.symm c := Finset.min'_le Sz _ hc_in_Sz
    have hmin_in_out : ord (Sz.min' hSz) ∈ closedBallFinset x (u + b) := by
      rw [mem_closedBallFinset]
      have hmz : dist (ord (Sz.min' hSz)) z ≤ u := (Finset.mem_filter.mp (Finset.min'_mem Sz hSz)).2
      calc
        dist x (ord (Sz.min' hSz)) ≤ dist x z + dist z (ord (Sz.min' hSz)) := dist_triangle _ _ _
        _ = dist x z + dist (ord (Sz.min' hSz)) z := by rw [dist_comm z]
        _ ≤ b + u := add_le_add hz hmz
        _ = u + b := by ring
    have hle2 : ord.symm c ≤ Sz.min' hSz := firstIn_min ord _ hS_out hmin_in_out
    have heq : Sz.min' hSz = ord.symm c := le_antisymm hle1 hle2
    change ord (Sz.min' hSz) = c
    rw [heq, Equiv.apply_symm_apply]
  intro z hz
  rw [hassign z hz, hassign x (by rw [dist_self]; exact hb)]

/-- Under a uniformly random permutation `π : Equiv.Perm α` applied to a base ordering `e`,
every element of a nonempty `Finset S` is equally likely to be the first element of `S`. -/
lemma card_firstIn_eq (e : Fin (Fintype.card α) ≃ α) (S : Finset α) (hS : S.Nonempty)
    {c₁ c₂ : α} (hc₁ : c₁ ∈ S) (hc₂ : c₂ ∈ S) :
    (Finset.univ.filter fun π : Equiv.Perm α => firstIn (e.trans π) S hS = c₁).card =
    (Finset.univ.filter fun π : Equiv.Perm α => firstIn (e.trans π) S hS = c₂).card := by
  let τ : Equiv.Perm α := Equiv.swap c₁ c₂
  have hτS : ∀ y : α, τ y ∈ S ↔ y ∈ S := by
    intro y
    by_cases hy1 : y = c₁
    · subst hy1; simp [τ, hc₁, hc₂]
    · by_cases hy2 : y = c₂
      · subst hy2; simp [τ, hc₁, hc₂]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne hy1 hy2]
  have hfirst_eq : ∀ π : Equiv.Perm α,
      firstIn (e.trans (π.trans τ)) S hS = τ (firstIn (e.trans π) S hS) := by
    intro π
    have hmem1 : firstIn (e.trans (π.trans τ)) S hS ∈ S := firstIn_mem _ S hS
    have hmem2 : τ (firstIn (e.trans π) S hS) ∈ S := (hτS _).mpr (firstIn_mem _ S hS)
    have h1 : (e.trans (π.trans τ)).symm (firstIn (e.trans (π.trans τ)) S hS) ≤
        (e.trans π).symm (firstIn (e.trans π) S hS) := by
      have h := firstIn_min (e.trans (π.trans τ)) S hS
        (i := (e.trans π).symm (firstIn (e.trans π) S hS))
        (by simpa [Equiv.trans_apply] using hmem2)
      exact h
    have h2 : (e.trans π).symm (firstIn (e.trans π) S hS) ≤
        (e.trans (π.trans τ)).symm (firstIn (e.trans (π.trans τ)) S hS) := by
      have h := firstIn_min (e.trans π) S hS
        (i := (e.trans (π.trans τ)).symm (firstIn (e.trans (π.trans τ)) S hS))
        (by
          have hmem' : τ ((e.trans π) ((e.trans (π.trans τ)).symm (firstIn (e.trans (π.trans τ)) S hS))) ∈ S := by
            simpa [Equiv.trans_apply] using hmem1
          exact (hτS _).mp hmem')
      exact h
    have heq := le_antisymm h1 h2
    have happ := congrArg (e.trans (π.trans τ)) heq
    simpa [Equiv.trans_apply] using happ
  refine Finset.card_bij (fun π _ => π.trans τ) ?_ ?_ ?_
  · intro π hπ
    rw [Finset.mem_filter] at hπ ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hfirst_eq π, hπ.2]
    simp [τ]
  · intro π₁ _ π₂ _ h
    ext x
    have := Equiv.congr_fun h x
    exact τ.injective this
  · intro π hπ
    rw [Finset.mem_filter] at hπ
    refine ⟨π.trans τ, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hfirst_eq π, hπ.2]
      simp [τ]
    · ext x
      simp [τ]

/-- Exact probability that the first element of `S_out` lies in `S_in ⊆ S_out` under a uniform
random permutation of `α`. -/
lemma prob_firstIn_mem (e : Fin (Fintype.card α) ≃ α) {S_in S_out : Finset α}
    (hsub : S_in ⊆ S_out) (hS_out : S_out.Nonempty) :
    ((Finset.univ.filter fun π : Equiv.Perm α => firstIn (e.trans π) S_out hS_out ∈ S_in).card : ℝ) /
      (Fintype.card (Equiv.Perm α) : ℝ) =
    (S_in.card : ℝ) / (S_out.card : ℝ) := by
  classical
  rcases hS_out with ⟨c₀, hc₀⟩
  have hS_out' : S_out.Nonempty := ⟨c₀, hc₀⟩
  set N₀ : ℕ := (Finset.univ.filter fun π : Equiv.Perm α => firstIn (e.trans π) S_out hS_out' = c₀).card
  have hfiber : ∀ c ∈ S_out,
      (Finset.univ.filter fun π : Equiv.Perm α => firstIn (e.trans π) S_out hS_out' = c).card = N₀ := by
    intro c hc
    exact card_firstIn_eq e S_out hS_out' hc hc₀
  have hsum_set : ∀ T : Finset α, T ⊆ S_out →
      (Finset.univ.filter fun π : Equiv.Perm α => firstIn (e.trans π) S_out hS_out' ∈ T).card =
      T.card * N₀ := by
    intro T hT
    have hdisj :
        (Finset.univ.filter fun π : Equiv.Perm α => firstIn (e.trans π) S_out hS_out' ∈ T) =
        T.biUnion (fun c => Finset.univ.filter fun π : Equiv.Perm α => firstIn (e.trans π) S_out hS_out' = c) := by
      ext π
      simp
    rw [hdisj, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun c hc => hfiber c (hT hc)), Finset.sum_const, smul_eq_mul]
    · intro c₁ _ c₂ _ hne
      exact Finset.disjoint_left.mpr fun π h1 h2 => by
        rw [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
  have htot : Fintype.card (Equiv.Perm α) = S_out.card * N₀ := by
    have h1 := hsum_set S_out (Finset.Subset.refl _)
    have h2 : (Finset.univ.filter fun π : Equiv.Perm α => firstIn (e.trans π) S_out hS_out' ∈ S_out) =
        Finset.univ := by
      ext π
      simp [firstIn_mem]
    rw [h2, Finset.card_univ] at h1
    exact h1
  have hnum := hsum_set S_in hsub
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := by
    have hcard_pos : 0 < Fintype.card (Equiv.Perm α) := Fintype.card_pos
    rw [htot] at hcard_pos
    exact Nat.cast_pos.mpr (Nat.pos_of_mul_pos_left hcard_pos)
  have hSout_pos : (0 : ℝ) < (S_out.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hS_out')
  rw [hnum, htot]
  push_cast
  field_simp [hN₀_pos.ne', hSout_pos.ne']

/-- Conditional failure probability of the `b`-ball padding event at fixed radius `u`,
averaged over uniform permutations `π : Equiv.Perm α`. -/
noncomputable def condFailProb (e : Fin (Fintype.card α) ≃ α) (x : α) (b u : ℝ) : ℝ :=
  if hu : 0 ≤ u then
    ((Finset.univ.filter fun π : Equiv.Perm α =>
      ¬ ∀ z : α, dist x z ≤ b → ckrAssign (e.trans π) u hu z = ckrAssign (e.trans π) u hu x).card : ℝ) /
      (Fintype.card (Equiv.Perm α) : ℝ)
  else 0

lemma condFailProb_le_log_diff (e : Fin (Fintype.card α) ≃ α) (x : α) {b u : ℝ}
    (hb : 0 ≤ b) (hub : b ≤ u) :
    condFailProb e x b u ≤
      Real.log ((closedBallFinset x (u + b)).card : ℝ) -
      Real.log ((closedBallFinset x (u - b)).card : ℝ) := by
  have hu : 0 ≤ u := by linarith
  have hS_in_pos : (0 : ℝ) < ((closedBallFinset x (u - b)).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, self_mem_closedBallFinset (by linarith)⟩)
  have hS_out_ne : (closedBallFinset x (u + b)).Nonempty :=
    ⟨x, self_mem_closedBallFinset (by linarith)⟩
  have hS_out_pos : (0 : ℝ) < ((closedBallFinset x (u + b)).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hS_out_ne)
  have hsub : closedBallFinset x (u - b) ⊆ closedBallFinset x (u + b) :=
    closedBallFinset_mono (by linarith)
  have hstep1 : condFailProb e x b u ≤
      1 - ((closedBallFinset x (u - b)).card : ℝ) / ((closedBallFinset x (u + b)).card : ℝ) := by
    unfold condFailProb
    rw [dif_pos hu]
    have hcard_le :
        (Finset.univ.filter fun π : Equiv.Perm α =>
          ¬ ∀ z : α, dist x z ≤ b → ckrAssign (e.trans π) u hu z = ckrAssign (e.trans π) u hu x).card ≤
        (Finset.univ.filter fun π : Equiv.Perm α =>
          firstIn (e.trans π) (closedBallFinset x (u + b)) hS_out_ne ∉ closedBallFinset x (u - b)).card := by
      refine Finset.card_le_card ?_
      intro π hπ
      rw [Finset.mem_filter] at hπ ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hmem
      exact hπ.2 (ckrAssign_ball_contained (e.trans π) hb hub x hmem)
    have hcompl :
        ((Finset.univ.filter fun π : Equiv.Perm α =>
          firstIn (e.trans π) (closedBallFinset x (u + b)) hS_out_ne ∉ closedBallFinset x (u - b)).card : ℝ) +
        ((Finset.univ.filter fun π : Equiv.Perm α =>
          firstIn (e.trans π) (closedBallFinset x (u + b)) hS_out_ne ∈ closedBallFinset x (u - b)).card : ℝ) =
        (Fintype.card (Equiv.Perm α) : ℝ) := by
      norm_cast
      rw [add_comm]
      exact Finset.card_filter_add_card_filter_not _
    have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm α) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hprob := prob_firstIn_mem e hsub hS_out_ne
    calc
      ((Finset.univ.filter fun π : Equiv.Perm α =>
          ¬ ∀ z : α, dist x z ≤ b → ckrAssign (e.trans π) u hu z = ckrAssign (e.trans π) u hu x).card : ℝ) /
        (Fintype.card (Equiv.Perm α) : ℝ)
        ≤ ((Finset.univ.filter fun π : Equiv.Perm α =>
            firstIn (e.trans π) (closedBallFinset x (u + b)) hS_out_ne ∉ closedBallFinset x (u - b)).card : ℝ) /
          (Fintype.card (Equiv.Perm α) : ℝ) := by
            exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_le) hperm_pos.le
      _ = 1 - ((Finset.univ.filter fun π : Equiv.Perm α =>
            firstIn (e.trans π) (closedBallFinset x (u + b)) hS_out_ne ∈ closedBallFinset x (u - b)).card : ℝ) /
          (Fintype.card (Equiv.Perm α) : ℝ) := by
            field_simp [hperm_pos.ne']
            linarith
      _ = 1 - ((closedBallFinset x (u - b)).card : ℝ) / ((closedBallFinset x (u + b)).card : ℝ) := by
            rw [hprob]
  -- Now use `1 - r ≤ -log r` for `r = |B(u-b)| / |B(u+b)| > 0`.
  have hstep2 :
      1 - ((closedBallFinset x (u - b)).card : ℝ) / ((closedBallFinset x (u + b)).card : ℝ) ≤
      Real.log ((closedBallFinset x (u + b)).card : ℝ) -
      Real.log ((closedBallFinset x (u - b)).card : ℝ) := by
    have hr_pos : 0 < ((closedBallFinset x (u - b)).card : ℝ) / ((closedBallFinset x (u + b)).card : ℝ) :=
      div_pos hS_in_pos hS_out_pos
    have hlog := Real.log_le_sub_one_of_pos hr_pos
    rw [Real.log_div hS_in_pos.ne' hS_out_pos.ne'] at hlog
    linarith
  exact le_trans hstep1 hstep2

lemma log_closedBall_monotone (x : α) :
    MonotoneOn (fun r : ℝ => Real.log ((closedBallFinset x r).card : ℝ)) (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  have hpos1 : (0 : ℝ) < ((closedBallFinset x r₁).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, self_mem_closedBallFinset hr₁⟩)
  exact Real.log_le_log hpos1 (Nat.cast_le.mpr (Finset.card_le_card (closedBallFinset_mono hle)))

lemma log_closedBall_intervalIntegrable (x : α) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    IntervalIntegrable (fun r : ℝ => Real.log ((closedBallFinset x r).card : ℝ)) volume c d := by
  have hmono : MonotoneOn (fun r : ℝ => Real.log ((closedBallFinset x r).card : ℝ)) (uIcc c d) := by
    intro r₁ hr₁ r₂ hr₂ hle
    exact log_closedBall_monotone x (le_trans (le_min hc hd) hr₁.1) (le_trans (le_min hc hd) hr₂.1) hle
  exact hmono.intervalIntegrable

lemma measurableSet_ckrAssign_eq (ord : Fin (Fintype.card α) ≃ α) (z c : α) :
    MeasurableSet {u : ℝ | ∃ hu : 0 ≤ u, ckrAssign ord u hu z = c} := by
  have heq :
      {u : ℝ | ∃ hu : 0 ≤ u, ckrAssign ord u hu z = c} =
      Ici (0 : ℝ) ∩ Ici (dist c z) ∩
        ⋂ (i : Fin (Fintype.card α)) (_ : i < ord.symm c), Iio (dist (ord i) z) := by
    ext u
    simp only [mem_setOf_eq, mem_inter_iff, mem_Ici, mem_iInter, mem_Iio]
    constructor
    · rintro ⟨hu, hassign⟩
      refine ⟨⟨hu, ?_⟩, ?_⟩
      · rw [← hassign]; exact ckrAssign_dist_le ord u hu z
      · intro i hi
        by_contra hle
        push_neg at hle
        unfold ckrAssign at hassign
        set S : Finset (Fin (Fintype.card α)) := Finset.univ.filter fun j => dist (ord j) z ≤ u
        have hS : S.Nonempty := ⟨ord.symm z, by simp [S, hu]⟩
        have hmin : S.min' hS ≤ i := Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
        have hmin_eq : S.min' hS = ord.symm c := by
          rw [← hassign, Equiv.symm_apply_apply]
        rw [hmin_eq] at hmin
        exact not_lt_of_ge hmin hi
    · rintro ⟨⟨hu, hcz⟩, hlt⟩
      refine ⟨hu, ?_⟩
      unfold ckrAssign
      set S : Finset (Fin (Fintype.card α)) := Finset.univ.filter fun j => dist (ord j) z ≤ u
      have hS : S.Nonempty := ⟨ord.symm z, by simp [S, hu]⟩
      have hc_mem : ord.symm c ∈ S := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simpa using hcz⟩
      have hle1 : S.min' hS ≤ ord.symm c := Finset.min'_le S _ hc_mem
      have hle2 : ord.symm c ≤ S.min' hS := by
        by_contra hgt
        push_neg at hgt
        have hmem := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
        have := hlt (S.min' hS) hgt
        linarith
      change ord (S.min' hS) = c
      rw [le_antisymm hle1 hle2, Equiv.apply_symm_apply]
  rw [heq]
  exact ((measurableSet_Ici.inter measurableSet_Ici).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_Iio))

lemma condFailProb_intervalIntegrable (e : Fin (Fintype.card α) ≃ α) (x : α) {a b : ℝ}
    (ha : 0 < a) :
    IntervalIntegrable (fun u : ℝ => condFailProb e x b u) volume (a / 4) (a / 2) := by
  have hmeas_fail : ∀ π : Equiv.Perm α,
      MeasurableSet {u : ℝ | ∃ hu : 0 ≤ u,
        ¬ ∀ z : α, dist x z ≤ b → ckrAssign (e.trans π) u hu z = ckrAssign (e.trans π) u hu x} := by
    intro π
    have heq :
        {u : ℝ | ∃ hu : 0 ≤ u,
          ¬ ∀ z : α, dist x z ≤ b → ckrAssign (e.trans π) u hu z = ckrAssign (e.trans π) u hu x} =
        Ici (0 : ℝ) ∩ (⋂ (z : α) (_ : dist x z ≤ b),
          ⋃ (c : α), {u : ℝ | ∃ hu : 0 ≤ u, ckrAssign (e.trans π) u hu z = c} ∩
            {u : ℝ | ∃ hu : 0 ≤ u, ckrAssign (e.trans π) u hu x = c})ᶜ := by
      ext u
      simp only [mem_setOf_eq, mem_inter_iff, mem_Ici, mem_compl_iff, mem_iInter, mem_iUnion]
      constructor
      · rintro ⟨hu, hnot⟩
        refine ⟨hu, ?_⟩
        intro hall
        apply hnot
        intro z hz
        rcases hall z hz with ⟨c, ⟨_, hzc⟩, ⟨_, hxc⟩⟩
        rw [hzc, hxc]
      · rintro ⟨hu, hnot⟩
        refine ⟨hu, ?_⟩
        intro hall
        apply hnot
        intro z hz
        exact ⟨ckrAssign (e.trans π) u hu x, ⟨hu, hall z hz⟩, ⟨hu, rfl⟩⟩
    rw [heq]
    exact measurableSet_Ici.inter
      (MeasurableSet.compl (MeasurableSet.iInter fun z => MeasurableSet.iInter fun _ =>
        MeasurableSet.iUnion fun c =>
          (measurableSet_ckrAssign_eq (e.trans π) z c).inter
          (measurableSet_ckrAssign_eq (e.trans π) x c)))
  have hcond_eq : ∀ u : ℝ, condFailProb e x b u =
      (∑ π : Equiv.Perm α,
        ({u : ℝ | ∃ hu : 0 ≤ u,
          ¬ ∀ z : α, dist x z ≤ b → ckrAssign (e.trans π) u hu z = ckrAssign (e.trans π) u hu x}).indicator
          (fun _ => (1 : ℝ)) u) / (Fintype.card (Equiv.Perm α) : ℝ) := by
    intro u
    unfold condFailProb
    by_cases hu : 0 ≤ u
    · rw [dif_pos hu]
      congr 1
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl ?_
      intro π _
      by_cases hfail : ¬ ∀ z : α, dist x z ≤ b →
          ckrAssign (e.trans π) u hu z = ckrAssign (e.trans π) u hu x
      · rw [if_pos hfail, Set.indicator_of_mem]
        exact ⟨hu, hfail⟩
      · rw [if_neg hfail, Set.indicator_of_notMem]
        rintro ⟨_, h⟩
        exact hfail h
    · rw [dif_neg hu]
      symm
      rw [div_eq_zero_iff]
      left
      refine Finset.sum_eq_zero ?_
      intro π _
      simp [Set.indicator_of_notMem, hu]
  have hmeas : Measurable (fun u : ℝ => condFailProb e x b u) := by
    have hfun : (fun u : ℝ => condFailProb e x b u) =
        fun u => (∑ π : Equiv.Perm α,
          ({u : ℝ | ∃ hu : 0 ≤ u,
            ¬ ∀ z : α, dist x z ≤ b → ckrAssign (e.trans π) u hu z = ckrAssign (e.trans π) u hu x}).indicator
            (fun _ => (1 : ℝ)) u) / (Fintype.card (Equiv.Perm α) : ℝ) :=
      funext hcond_eq
    rw [hfun]
    refine Measurable.div_const ?_ _
    exact Finset.measurable_sum Finset.univ fun π _ =>
      measurable_const.indicator (hmeas_fail π)
  have hbound : ∀ u : ℝ, ‖condFailProb e x b u‖ ≤ 1 := by
    intro u
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · unfold condFailProb
      split_ifs with hu
      · exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_le_univ _)) (Nat.cast_nonneg _)
      · norm_num
    · unfold condFailProb
      split_ifs with hu
      · positivity
      · rfl
  exact (IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (1 : ℝ)))
    hmeas.aestronglyMeasurable (ae_of_all _ hbound))

/-- **Lemma 1** (`lem:partition` in `main.tex`):
At scale `a > 0` in a finite metric space of `K = Fintype.card α` points, and for `0 < b < a / 4`,
the CKR random partition (uniform random ordering `π` and independent uniform radius `u ∈ [a/4, a/2]`)
partitions `α` into sets of diameter at most `a` such that any fixed point `x` has its closed
`b`-ball contained in its own part except with probability at most `8 * (b / a) * Real.log K`. -/
theorem lemma1_random_partition (e : Fin (Fintype.card α) ≃ α) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hba : b < a / 4) :
    (∀ (π : Equiv.Perm α) (u : ℝ) (hu : a / 4 ≤ u) (hua : u ≤ a / 2) (x y : α),
      ckrAssign (e.trans π) u (by linarith) x = ckrAssign (e.trans π) u (by linarith) y →
      dist x y ≤ a) ∧
    (∀ x : α,
      (4 / a) * ∫ u in (a / 4)..(a / 2), condFailProb e x b u ≤
        8 * (b / a) * Real.log (Fintype.card α : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro π u hu hua x y hxy
    exact ckrAssign_diam_le (e.trans π) (by linarith) hua hxy
  · intro x
    set f : ℝ → ℝ := fun r => Real.log ((closedBallFinset x r).card : ℝ)
    have hle_pt : ∀ u ∈ Icc (a / 4) (a / 2), condFailProb e x b u ≤ f (u + b) - f (u - b) := by
      intro u hu
      exact condFailProb_le_log_diff e x hb.le (by linarith [hu.1])
    have hint_fail : IntervalIntegrable (fun u => condFailProb e x b u) volume (a / 4) (a / 2) :=
      condFailProb_intervalIntegrable e x ha
    have hint_plus : IntervalIntegrable (fun u => f (u + b)) volume (a / 4) (a / 2) := by
      have h := log_closedBall_intervalIntegrable x (c := a / 4 + b) (d := a / 2 + b)
        (by linarith) (by linarith)
      simpa using h.comp_add_right b
    have hint_minus : IntervalIntegrable (fun u => f (u - b)) volume (a / 4) (a / 2) := by
      have h := log_closedBall_intervalIntegrable x (c := a / 4 - b) (d := a / 2 - b)
        (by linarith) (by linarith)
      simpa using h.comp_sub_right b
    have hint_le :
        ∫ u in (a / 4)..(a / 2), condFailProb e x b u ≤
        ∫ u in (a / 4)..(a / 2), (f (u + b) - f (u - b)) :=
      intervalIntegral.integral_mono_on (by linarith) hint_fail (hint_plus.sub hint_minus) hle_pt
    have hshift :
        ∫ u in (a / 4)..(a / 2), (f (u + b) - f (u - b)) =
        (∫ v in (a / 2 - b)..(a / 2 + b), f v) - (∫ v in (a / 4 - b)..(a / 4 + b), f v) := by
      rw [intervalIntegral.integral_sub hint_plus hint_minus,
        intervalIntegral.integral_comp_add_right (fun v => f v) b,
        intervalIntegral.integral_comp_sub_right (fun v => f v) b]
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (log_closedBall_intervalIntegrable x (c := a / 4 + b) (d := a / 2 - b) (by linarith) (by linarith))
        (log_closedBall_intervalIntegrable x (c := a / 2 - b) (d := a / 2 + b) (by linarith) (by linarith))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (log_closedBall_intervalIntegrable x (c := a / 4 - b) (d := a / 4 + b) (by linarith) (by linarith))
        (log_closedBall_intervalIntegrable x (c := a / 4 + b) (d := a / 2 - b) (by linarith) (by linarith))
      linarith
    have hupper : ∫ v in (a / 2 - b)..(a / 2 + b), f v ≤
        2 * b * Real.log (Fintype.card α : ℝ) := by
      have hle_const : ∀ v ∈ Icc (a / 2 - b) (a / 2 + b), f v ≤ Real.log (Fintype.card α : ℝ) := by
        intro v hv
        have hpos : (0 : ℝ) < ((closedBallFinset x v).card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x, self_mem_closedBallFinset (by linarith [hv.1])⟩)
        exact Real.log_le_log hpos (Nat.cast_le.mpr (Finset.card_le_univ _))
      have hint_v := log_closedBall_intervalIntegrable x (c := a / 2 - b) (d := a / 2 + b)
        (by linarith) (by linarith)
      calc
        ∫ v in (a / 2 - b)..(a / 2 + b), f v
          ≤ ∫ _ in (a / 2 - b)..(a / 2 + b), Real.log (Fintype.card α : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith) hint_v intervalIntegrable_const hle_const
        _ = ((a / 2 + b) - (a / 2 - b)) * Real.log (Fintype.card α : ℝ) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]
        _ = 2 * b * Real.log (Fintype.card α : ℝ) := by ring
    have hlower : 0 ≤ ∫ v in (a / 4 - b)..(a / 4 + b), f v := by
      refine intervalIntegral.integral_nonneg (by linarith) ?_
      intro v hv
      have hge1 : (1 : ℝ) ≤ ((closedBallFinset x v).card : ℝ) := by
        exact_mod_cast Finset.one_le_card.mpr ⟨x, self_mem_closedBallFinset (by linarith [hv.1])⟩
      exact Real.log_nonneg hge1
    have h4a : 0 ≤ 4 / a := by positivity
    calc
      (4 / a) * ∫ u in (a / 4)..(a / 2), condFailProb e x b u
        ≤ (4 / a) * (2 * b * Real.log (Fintype.card α : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ h4a
          linarith
      _ = 8 * (b / a) * Real.log (Fintype.card α : ℝ) := by ring

/-- Deterministic single-scale extraction from Lemma 1: there exists a partition `part : α → α`
whose parts have diameter at most `a` and where the number of points failing the closed `b`-ball
padding condition is at most `8 * (b / a) * Real.log (Fintype.card α) * Fintype.card α`. -/
theorem exists_padded_partition [Nonempty α] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : b < a / 4) :
    ∃ part : α → α,
      (∀ x y : α, part x = part y → dist x y ≤ a) ∧
      ((Finset.univ.filter fun x : α => ¬ ∀ z : α, dist x z ≤ b → part z = part x).card : ℝ) ≤
        8 * (b / a) * Real.log (Fintype.card α : ℝ) * (Fintype.card α : ℝ) := by
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  have hL1 := lemma1_random_partition e ha hb hba
  -- Average over x ∈ α of the integral of `condFailProb e x b u` over `u ∈ [a/4, a/2]`.
  have hsum_int :
      ∫ u in (a / 4)..(a / 2), (∑ x : α, condFailProb e x b u) ≤
        (a / 4) * (8 * (b / a) * Real.log (Fintype.card α : ℝ) * (Fintype.card α : ℝ)) := by
    rw [intervalIntegral.integral_finsetSum (fun x _ => condFailProb_intervalIntegrable e x ha)]
    have h4a_pos : 0 < 4 / a := by positivity
    have hterm : ∀ x : α,
        ∫ u in (a / 4)..(a / 2), condFailProb e x b u ≤
          (a / 4) * (8 * (b / a) * Real.log (Fintype.card α : ℝ)) := by
      intro x
      have hx := hL1.2 x
      have hmul := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ a / 4)
      have hcancel : (a / 4) * (4 / a) = 1 := by field_simp [ha.ne']
      calc
        ∫ u in (a / 4)..(a / 2), condFailProb e x b u
          = (a / 4) * ((4 / a) * ∫ u in (a / 4)..(a / 2), condFailProb e x b u) := by
            rw [← mul_assoc, hcancel, one_mul]
        _ ≤ (a / 4) * (8 * (b / a) * Real.log (Fintype.card α : ℝ)) := hmul
    calc
      ∑ x : α, ∫ u in (a / 4)..(a / 2), condFailProb e x b u
        ≤ ∑ _x : α, (a / 4) * (8 * (b / a) * Real.log (Fintype.card α : ℝ)) :=
          Finset.sum_le_sum fun x _ => hterm x
      _ = (a / 4) * (8 * (b / a) * Real.log (Fintype.card α : ℝ) * (Fintype.card α : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  -- Therefore there exists `u ∈ [a/4, a/2]` with `∑ x, condFailProb e x b u ≤ B`.
  set B : ℝ := 8 * (b / a) * Real.log (Fintype.card α : ℝ) * (Fintype.card α : ℝ)
  set g : ℝ → ℝ := fun u => ∑ x : α, condFailProb e x b u
  have hg_int : IntervalIntegrable g volume (a / 4) (a / 2) := by
    change IntervalIntegrable (fun u => ∑ x ∈ (Finset.univ : Finset α), condFailProb e x b u) volume (a / 4) (a / 2)
    induction (Finset.univ : Finset α) using Finset.cons_induction with
    | empty => simpa using intervalIntegrable_const (c := (0 : ℝ))
    | cons x s hx ih =>
      simpa only [Finset.sum_cons] using (condFailProb_intervalIntegrable e x ha).add ih
  have hex_u : ∃ u ∈ Icc (a / 4) (a / 2), g u ≤ B := by
    by_contra hnone
    push_neg at hnone
    have hdiff_int : IntegrableOn (fun u => g u - B) (Ioc (a / 4) (a / 2)) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : a / 4 ≤ a / 2)).mp
        (hg_int.sub (intervalIntegrable_const (c := B)))
    have hdiff_pos : 0 < ∫ u in Ioc (a / 4) (a / 2), (g u - B) := by
      rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
      · have hsub : Ioc (a / 4) (a / 2) ⊆ Function.support (fun u => g u - B) ∩ Ioc (a / 4) (a / 2) := by
          intro u hu
          refine ⟨?_, hu⟩
          simp only [Function.mem_support, ne_eq, sub_eq_zero]
          exact (ne_of_lt (hnone u ⟨hu.1.le, hu.2⟩)).symm
        calc
          (0 : ENNReal) < volume (Ioc (a / 4) (a / 2)) := by
            rw [Real.volume_Ioc]
            exact ENNReal.ofReal_pos.mpr (by linarith)
          _ ≤ volume (Function.support (fun u => g u - B) ∩ Ioc (a / 4) (a / 2)) :=
            measure_mono hsub
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact sub_nonneg.mpr (le_of_lt (hnone u ⟨hu.1.le, hu.2⟩))
      · exact hdiff_int
    have hval : ∫ u in Ioc (a / 4) (a / 2), (g u - B) =
        (∫ u in (a / 4)..(a / 2), g u) - (a / 4) * B := by
      rw [← intervalIntegral.integral_of_le (by linarith : a / 4 ≤ a / 2),
        intervalIntegral.integral_sub hg_int intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    linarith
  rcases hex_u with ⟨u, ⟨hu1, hu2⟩, hgu⟩
  have hu0 : 0 ≤ u := by linarith
  -- Swap the sum over `x` and `π` to find a single permutation `π`.
  have hswap :
      (∑ π : Equiv.Perm α,
        ((Finset.univ.filter fun x : α =>
          ¬ ∀ z : α, dist x z ≤ b →
            ckrAssign (e.trans π) u hu0 z = ckrAssign (e.trans π) u hu0 x).card : ℝ)) ≤
      (Fintype.card (Equiv.Perm α) : ℝ) * B := by
    have hperm_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm α) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have hsum_eq :
        (∑ π : Equiv.Perm α,
          ((Finset.univ.filter fun x : α =>
            ¬ ∀ z : α, dist x z ≤ b →
              ckrAssign (e.trans π) u hu0 z = ckrAssign (e.trans π) u hu0 x).card : ℝ)) =
        (Fintype.card (Equiv.Perm α) : ℝ) * g u := by
      have h1 : ∀ x : α, condFailProb e x b u * (Fintype.card (Equiv.Perm α) : ℝ) =
          ((Finset.univ.filter fun π : Equiv.Perm α =>
            ¬ ∀ z : α, dist x z ≤ b →
              ckrAssign (e.trans π) u hu0 z = ckrAssign (e.trans π) u hu0 x).card : ℝ) := by
        intro x
        unfold condFailProb
        rw [dif_pos hu0, div_mul_cancel₀ _ hperm_pos.ne']
      calc
        (∑ π : Equiv.Perm α,
          ((Finset.univ.filter fun x : α =>
            ¬ ∀ z : α, dist x z ≤ b →
              ckrAssign (e.trans π) u hu0 z = ckrAssign (e.trans π) u hu0 x).card : ℝ))
          = ∑ π : Equiv.Perm α, ∑ x : α,
              if ¬ ∀ z : α, dist x z ≤ b →
                ckrAssign (e.trans π) u hu0 z = ckrAssign (e.trans π) u hu0 x then (1 : ℝ) else 0 := by
              refine Finset.sum_congr rfl fun π _ => ?_
              rw [Finset.card_filter]; push_cast; rfl
        _ = ∑ x : α, ∑ π : Equiv.Perm α,
              if ¬ ∀ z : α, dist x z ≤ b →
                ckrAssign (e.trans π) u hu0 z = ckrAssign (e.trans π) u hu0 x then (1 : ℝ) else 0 :=
              Finset.sum_comm
        _ = ∑ x : α, condFailProb e x b u * (Fintype.card (Equiv.Perm α) : ℝ) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [h1 x, Finset.card_filter]; push_cast; rfl
        _ = (Fintype.card (Equiv.Perm α) : ℝ) * g u := by
              rw [← Finset.sum_mul, mul_comm]
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_left hgu hperm_pos.le
  have hex_pi : ∃ π : Equiv.Perm α,
      ((Finset.univ.filter fun x : α =>
        ¬ ∀ z : α, dist x z ≤ b →
          ckrAssign (e.trans π) u hu0 z = ckrAssign (e.trans π) u hu0 x).card : ℝ) ≤ B := by
    by_contra hnone
    have hgt : ∀ π : Equiv.Perm α, B <
        ((Finset.univ.filter fun x : α =>
          ¬ ∀ z : α, dist x z ≤ b →
            ckrAssign (e.trans π) u hu0 z = ckrAssign (e.trans π) u hu0 x).card : ℝ) :=
      fun π => lt_of_not_ge fun hle => hnone ⟨π, hle⟩
    have hlt :
        (Fintype.card (Equiv.Perm α) : ℝ) * B <
        ∑ π : Equiv.Perm α,
          ((Finset.univ.filter fun x : α =>
            ¬ ∀ z : α, dist x z ≤ b →
              ckrAssign (e.trans π) u hu0 z = ckrAssign (e.trans π) u hu0 x).card : ℝ) := by
      calc
        (Fintype.card (Equiv.Perm α) : ℝ) * B
          = ∑ _π : Equiv.Perm α, B := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ < ∑ π : Equiv.Perm α, _ :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun π _ => hgt π)
    linarith
  rcases hex_pi with ⟨π, hπ⟩
  exact ⟨ckrAssign (e.trans π) u hu0, fun x y hxy => hL1.1 π u hu1 hu2 x y hxy, hπ⟩

/-- Multi-scale deterministic padding extraction: given `J` scales `(a j, b j)` with
`0 < b j < a j / 4` and total expected failure fraction `∑ j, 8 (b j / a j) log K ≤ 1/2`,
there exist partitions `part j : α → α` of diameter at most `a j` and a subset `S' : Finset α`
of size at least `K / 2` such that at every scale `j`, distinct parts separate points of `S'`
by strictly more than `b j`. -/
theorem exists_multiscale_padded_partitions [Nonempty α] {J : ℕ} (a b : Fin J → ℝ)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j) (hba : ∀ j, b j < a j / 4)
    (hsum : ∑ j : Fin J, 8 * (b j / a j) * Real.log (Fintype.card α : ℝ) ≤ 1 / 2) :
    ∃ (part : Fin J → α → α) (S' : Finset α),
      (Fintype.card α : ℝ) / 2 ≤ (S'.card : ℝ) ∧
      (∀ j x y, part j x = part j y → dist x y ≤ a j) ∧
      (∀ j, ∀ x ∈ S', ∀ y ∈ S', part j x ≠ part j y → b j < dist x y) := by
  have hchoose : ∀ j : Fin J, ∃ p : α → α,
      (∀ x y : α, p x = p y → dist x y ≤ a j) ∧
      ((Finset.univ.filter fun x : α => ¬ ∀ z : α, dist x z ≤ b j → p z = p x).card : ℝ) ≤
        8 * (b j / a j) * Real.log (Fintype.card α : ℝ) * (Fintype.card α : ℝ) :=
    fun j => exists_padded_partition (ha j) (hb j) (hba j)
  choose part hdiam hfail using hchoose
  let bad : Fin J → Finset α := fun j =>
    Finset.univ.filter fun x : α => ¬ ∀ z : α, dist x z ≤ b j → part j z = part j x
  let S' : Finset α := Finset.univ \ (Finset.univ.biUnion bad)
  refine ⟨part, S', ?_, hdiam, ?_⟩
  · have hbad_card : ((Finset.univ.biUnion bad).card : ℝ) ≤ (Fintype.card α : ℝ) / 2 := by
      calc
        ((Finset.univ.biUnion bad).card : ℝ)
          ≤ ∑ j : Fin J, ((bad j).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ j : Fin J, 8 * (b j / a j) * Real.log (Fintype.card α : ℝ) * (Fintype.card α : ℝ) :=
            Finset.sum_le_sum fun j _ => hfail j
        _ = (∑ j : Fin J, 8 * (b j / a j) * Real.log (Fintype.card α : ℝ)) * (Fintype.card α : ℝ) := by
            rw [Finset.sum_mul]
        _ ≤ (1 / 2) * (Fintype.card α : ℝ) :=
            mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg _)
        _ = (Fintype.card α : ℝ) / 2 := by ring
    have hS'_card : (S'.card : ℝ) + ((Finset.univ.biUnion bad).card : ℝ) = (Fintype.card α : ℝ) := by
      have hsub : Finset.univ.biUnion bad ⊆ (Finset.univ : Finset α) := Finset.subset_univ _
      have h := Finset.card_sdiff_add_card_eq_card hsub
      exact_mod_cast h
    linarith
  · intro j x hx y _ hne
    by_contra hle
    push_neg at hle
    have hx_not_bad : x ∉ bad j := by
      intro hmem
      have hmem' : x ∈ Finset.univ.biUnion bad := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hmem⟩
      exact (Finset.mem_sdiff.mp hx).2 hmem'
    have hpad : ∀ z : α, dist x z ≤ b j → part j z = part j x := by
      simpa [bad] using hx_not_bad
    exact hne (hpad y hle).symm

end PartitionDef

end InfoTheory.PaperProofs.IdentificationEntropy
