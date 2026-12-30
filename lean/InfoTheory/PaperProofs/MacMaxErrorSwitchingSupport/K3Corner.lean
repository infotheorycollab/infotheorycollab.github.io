import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.Basic
import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.SwitchingCommon
import InfoTheory.Known.ZeroError
import InfoTheory.Bridge.FeketeAndCopyLemma
import InfoTheory.Bridge.Coding
import InfoTheory.Bridge.NetworkIT
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Theorem 4: Edge-Partition Corner Separation on `K₃`

Formalizes Theorem 4 (`thm:k3-corner`) of `mac-maximal-error-switching`:

* `edgePartitionMac G`: for any finite simple graph `G` with nonempty edge set `E = G.edgeFinset`,
  the deterministic switching MAC with `X₁ = V`, `X₂ = E`, revealing `e = {a, b}` and merging
  `{a, b}` while keeping `v ∉ e` as singletons.
* `edgePartitionMac_exact_corner_eq_log_theta`: Theorem 4(a),
  `sup { R₁ ≥ 0 | (R₁, log₂ |E|) ∈ C_max(W_G) } = log₂ Θ(G)`.
* `closureCorner`: `L(W) := sup { R₁ ≥ 0 | (R₁, log₂ |X₂|) ∈ cl C_max(W) }`.
* `edgePartitionMac_closure_corner_lim`: the limit identity
  `L(W_G) = lim_{δ ↓ 0} sup { R₁ ≥ 0 | (R₁, max (log₂ |E| - δ) 0) ∈ C_max(W_G) }`.
* `k3_shannonCapacity_eq_one`: `log₂ Θ(K₃) = 0`.
* `k3_closure_corner_lower`: `(1/2) log₂(9/5) ≤ L(K₃)` via the first-moment random-code method.
* `k3_closure_corner_upper`: `L(K₃) ≤ h₂(1/3)` via `mac_capacity_theorem` and `pinsker_inequality`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Known InfoTheory.Bridge
open InfoTheory.Problems.MacDeterministicMaximalErrorCapacity

namespace InfoTheory.PaperProofs.MacMaxErrorSwitching

/-! ### 1. Edge-partition deterministic switching MAC -/

section EdgePartition

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edge type of a finite simple graph `G`. -/
abbrev GraphEdge (G : SimpleGraph V) [DecidableRel G.Adj] :=
  { e : Sym2 V // e ∈ G.edgeFinset }

/-- Deterministic output map of the edge-partition MAC `W_G`:
    reveals `e = {a, b}` noiselessly, merges `{a, b}` into `none`, and keeps `v ∉ e` as `some v`. -/
def edgePartitionOut (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V × GraphEdge G) : GraphEdge G × Option V :=
  (x.2, if x.1 ∈ x.2.1 then none else some x.1)

/-- The edge-partition deterministic switching MAC `W_G` associated with a finite simple graph `G`. -/
noncomputable def edgePartitionMac (G : SimpleGraph V) [DecidableRel G.Adj] :
    DMC (V × GraphEdge G) (GraphEdge G × Option V) where
  trans := fun x y => if y = edgePartitionOut G x then 1 else 0
  nonneg := fun _ _ => by split_ifs <;> norm_num
  sum_one := fun x => by simp

lemma edgePartitionMac_det (G : SimpleGraph V) [DecidableRel G.Adj]
    (x : V × GraphEdge G) (y : GraphEdge G × Option V) :
    (edgePartitionMac G).trans x y = 0 ∨ (edgePartitionMac G).trans x y = 1 := by
  unfold edgePartitionMac; dsimp only; split_ifs <;> simp

/-- Under `edgePartitionOut G`, two vertices `u, u'` collide under some edge `e` iff
    `u = u' ∨ G.Adj u u'`. -/
lemma edgePartitionOut_collision_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty (GraphEdge G)] (u u' : V) :
    (∃ e : GraphEdge G, edgePartitionOut G (u, e) = edgePartitionOut G (u', e)) ↔
      u = u' ∨ G.Adj u u' := by
  constructor
  · rintro ⟨e, he⟩
    simp only [edgePartitionOut, Prod.mk.injEq, true_and] at he
    by_cases hu : u ∈ e.1
    · by_cases hu' : u' ∈ e.1
      · by_cases heq : u = u'
        · exact Or.inl heq
        · right
          have hmem : e.1 ∈ G.edgeSet := (SimpleGraph.mem_edgeFinset).mp e.2
          have hsym : e.1 = s(u, u') := by
            revert hu hu'
            induction e.1 using Sym2.ind with
            | _ a b =>
              intro hu hu'
              simp only [Sym2.mem_iff] at hu hu'
              rcases hu with rfl | rfl <;> rcases hu' with rfl | rfl
              · exact (heq rfl).elim
              · rfl
              · exact Sym2.eq_swap
              · exact (heq rfl).elim
          rw [hsym] at hmem
          exact hmem
      · simp [hu, hu'] at he
    · by_cases hu' : u' ∈ e.1
      · simp [hu, hu'] at he
      · simp [hu, hu'] at he
        exact Or.inl he
  · rintro (rfl | hadj)
    · obtain ⟨e⟩ := ‹Nonempty (GraphEdge G)›
      exact ⟨e, rfl⟩
    · refine ⟨⟨s(u, u'), SimpleGraph.mem_edgeFinset.mpr hadj⟩, ?_⟩
      simp [edgePartitionOut]

/-- Two length-`n` words `u, u' : Fin n → V` collide under some `e : Fin n → GraphEdge G`
    iff `u = u' ∨ (strongPower G n).Adj u u'`. -/
lemma edgePartitionOut_word_collision_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    [Nonempty (GraphEdge G)] {n : ℕ} (u u' : Fin n → V) :
    (∃ e : Fin n → GraphEdge G,
      (fun i => edgePartitionOut G (u i, e i)) = (fun i => edgePartitionOut G (u' i, e i))) ↔
      u = u' ∨ (strongPower G n).Adj u u' := by
  constructor
  · rintro ⟨e, he⟩
    by_cases heq : u = u'
    · exact Or.inl heq
    · right
      refine ⟨heq, fun i => ?_⟩
      exact (edgePartitionOut_collision_iff G (u i) (u' i)).mp ⟨e i, congrFun he i⟩
  · rintro (rfl | ⟨_, hcoord⟩)
    · obtain ⟨e₀⟩ := ‹Nonempty (GraphEdge G)›
      exact ⟨fun _ => e₀, rfl⟩
    · have hex : ∀ i : Fin n, ∃ e : GraphEdge G,
          edgePartitionOut G (u i, e) = edgePartitionOut G (u' i, e) :=
        fun i => (edgePartitionOut_collision_iff G (u i) (u' i)).mpr (hcoord i)
      choose e he using hex
      exact ⟨e, funext he⟩

/-- Helper: `max 1 ⌊2 ^ (n * log₂ |E|)⌋ = |E| ^ n` for nonempty `E`. -/
lemma max_one_floor_rpow_logb_card (n : ℕ) {E : Type*} [Fintype E] [Nonempty E] :
    Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (Fintype.card E : ℝ)))) =
      (Fintype.card E) ^ n := by
  have hE : (0 : ℝ) < (Fintype.card E : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpow : (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (Fintype.card E : ℝ)) =
      (((Fintype.card E) ^ n : ℕ) : ℝ) := by
    rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hE, Real.rpow_natCast]
    push_cast; rfl
  rw [hpow, Nat.floor_natCast]
  exact max_eq_right (Nat.one_le_pow n _ Fintype.card_pos)

/-- **Fekete limit for Shannon capacity:** `log₂ α(G^{⊠n}) / n → log₂ Θ(G)`. -/
lemma logb_indepNumber_strongPower_tendsto [Nonempty V] (G : SimpleGraph V) :
    Filter.Tendsto (fun n : ℕ => Real.logb 2 (indepNumber (strongPower G n) : ℝ) / (n : ℝ))
      Filter.atTop (nhds (Real.logb 2 (shannonCapacity G))) := by
  let a : ℕ → ℝ := fun n => Real.logb 2 (indepNumber (strongPower G n) : ℝ)
  have hsup : ∀ m n : ℕ, 0 < m → 0 < n → a m + a n ≤ a (m + n) := by
    intro m n _ _
    dsimp only [a]
    have hm : (0 : ℝ) < indepNumber (strongPower G m) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (one_le_indepNumber _))
    have hn : (0 : ℝ) < indepNumber (strongPower G n) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (one_le_indepNumber _))
    rw [← Real.logb_mul hm.ne' hn.ne']
    refine Real.logb_le_logb_of_le one_lt_two (mul_pos hm hn) ?_
    exact_mod_cast indepNumber_strongPower_add_ge G m n
  have hbdd : ∃ C : ℝ, ∀ n : ℕ, 0 < n → a n ≤ C * (n : ℝ) := by
    refine ⟨Real.logb 2 (Fintype.card V : ℝ), fun n hn => ?_⟩
    dsimp only [a]
    have hpos : (0 : ℝ) < indepNumber (strongPower G n) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (one_le_indepNumber _))
    have hle : (indepNumber (strongPower G n) : ℝ) ≤ (Fintype.card V : ℝ) ^ n := by
      exact_mod_cast indepNumber_strongPower_le G n
    calc Real.logb 2 (indepNumber (strongPower G n) : ℝ)
        ≤ Real.logb 2 ((Fintype.card V : ℝ) ^ n) :=
          Real.logb_le_logb_of_le one_lt_two hpos hle
      _ = (n : ℝ) * Real.logb 2 (Fintype.card V : ℝ) := Real.logb_pow 2 (Fintype.card V : ℝ) n
      _ = Real.logb 2 (Fintype.card V : ℝ) * (n : ℝ) := mul_comm _ _
  have htend := fekete_superadditive_tendsto hsup hbdd
  -- Identify `sSup { r | ∃ k > 0, r = a k / k }` with `logb 2 (shannonCapacity G)`
  have hsup_eq : sSup { r : ℝ | ∃ k : ℕ, 0 < k ∧ r = a k / (k : ℝ) } =
      Real.logb 2 (shannonCapacity G) := by
    have hne : ({ r : ℝ | ∃ k : ℕ, 0 < k ∧ r = a k / (k : ℝ) }).Nonempty :=
      ⟨a 1 / (1 : ℕ), 1, one_pos, rfl⟩
    have hθ_pos : 0 < shannonCapacity G := lt_of_lt_of_le zero_lt_one (one_le_shannonCapacity G)
    refine le_antisymm ?_ ?_
    · refine csSup_le hne ?_
      rintro r ⟨k, hk, rfl⟩
      dsimp only [a]
      have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have halph_pos : (0 : ℝ) < indepNumber (strongPower G k) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (one_le_indepNumber _))
      have h1 : Real.logb 2 (indepNumber (strongPower G k) : ℝ) / (k : ℝ) =
          Real.logb 2 ((indepNumber (strongPower G k) : ℝ) ^ ((1 : ℝ) / (k : ℝ))) := by
        rw [Real.logb_rpow_eq_mul_logb_of_pos halph_pos]; ring
      rw [h1]
      exact Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos halph_pos _)
        (indepNumber_strongPower_rpow_le_shannonCapacity G hk)
    · have hS_bdd : BddAbove { r : ℝ | ∃ k : ℕ, 0 < k ∧ r = a k / (k : ℝ) } := by
        obtain ⟨C, hC⟩ := hbdd
        refine ⟨C, ?_⟩
        rintro r ⟨k, hk, rfl⟩
        exact (div_le_iff₀ (Nat.cast_pos.mpr hk)).mpr (hC k hk)
      -- Show `shannonCapacity G ≤ 2 ^ (sSup S)`
      have h2pow : shannonCapacity G ≤ (2 : ℝ) ^ (sSup { r : ℝ | ∃ k : ℕ, 0 < k ∧ r = a k / (k : ℝ) }) := by
        rw [shannonCapacity_le_iff]
        intro k hk
        have hle : a k / (k : ℝ) ≤ sSup { r : ℝ | ∃ k : ℕ, 0 < k ∧ r = a k / (k : ℝ) } :=
          le_csSup hS_bdd ⟨k, hk, rfl⟩
        have halph_pos : (0 : ℝ) < indepNumber (strongPower G k) :=
          Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (one_le_indepNumber _))
        have h1 : Real.logb 2 ((indepNumber (strongPower G k) : ℝ) ^ ((1 : ℝ) / (k : ℝ))) =
            a k / (k : ℝ) := by
          dsimp only [a]; rw [Real.logb_rpow_eq_mul_logb_of_pos halph_pos]; ring
        calc ((indepNumber (strongPower G k) : ℝ)) ^ ((1 : ℝ) / (k : ℝ))
            = (2 : ℝ) ^ Real.logb 2 ((indepNumber (strongPower G k) : ℝ) ^ ((1 : ℝ) / (k : ℝ))) :=
              (Real.rpow_logb (by norm_num) (by norm_num) (Real.rpow_pos_of_pos halph_pos _)).symm
          _ = (2 : ℝ) ^ (a k / (k : ℝ)) := by rw [h1]
          _ ≤ (2 : ℝ) ^ (sSup { r : ℝ | ∃ k : ℕ, 0 < k ∧ r = a k / (k : ℝ) }) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
      have hlog := Real.logb_le_logb_of_le one_lt_two hθ_pos h2pow
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  rwa [hsup_eq] at htend

/-- With sender 1 fixed, the receiver reads the complete edge word from
its output. The controller therefore attains the full alphabet rate exactly. -/
theorem edgePartitionMac_full_controller_rate [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty (GraphEdge G)] :
    IsMacMaxErrorAchievable (edgePartitionMac G) 0 (Real.logb 2 (Fintype.card (GraphEdge G) : ℝ)) := by
  set W := edgePartitionMac G
  set R₂ := Real.logb 2 (Fintype.card (GraphEdge G) : ℝ)
  have hR₂_nn : 0 ≤ R₂ := Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos)
  refine ⟨le_rfl, hR₂_nn, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
  dsimp only
  have hM₁ : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (0 : ℝ)))) = 1 := by simp
  have hM₂ : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂))) = (Fintype.card (GraphEdge G)) ^ n :=
    max_one_floor_rpow_logb_card n
  rw [hM₁, hM₂]
  let e₂ : (Fin n → GraphEdge G) ≃ Fin ((Fintype.card (GraphEdge G)) ^ n) :=
    Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun _ _ => Classical.arbitrary V, fun m₂ => e₂.symm m₂,
    fun y => (⟨0, Nat.zero_lt_one⟩, e₂ (fun i => (y i).1)), fun m₁ m₂ => ?_⟩
  have herr : macMsgPairError W n 1 ((Fintype.card (GraphEdge G)) ^ n)
      (fun _ _ => Classical.arbitrary V) (fun m₂ => e₂.symm m₂)
      (fun y => (⟨0, Nat.zero_lt_one⟩, e₂ (fun i => (y i).1))) m₁ m₂ = 0 := by
    unfold macMsgPairError
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs with hy
    · have hex : ∃ i : Fin n, y i ≠ edgePartitionOut G (Classical.arbitrary V, e₂.symm m₂ i) := by
        by_contra hall; push Not at hall
        apply hy
        refine Prod.ext (Subsingleton.elim _ _) ?_
        have h1 : (fun i => (y i).1) = e₂.symm m₂ := funext fun i => by rw [hall i]; rfl
        simp [h1]
      obtain ⟨i₀, hi₀⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [W, edgePartitionMac, hi₀])
    · rfl
  rw [herr]; exact hε.le

/-- **Theorem 4(a) (Exact full-rate corner):** for any finite simple graph `G` with nonempty
    edge set `E`, the exact full-rate controller corner of `W_G` equals `log₂ Θ(G)`. -/
theorem edgePartitionMac_exact_corner_eq_log_theta [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty (GraphEdge G)] :
    sSup { R₁ : ℝ | 0 ≤ R₁ ∧
      IsMacMaxErrorAchievable (edgePartitionMac G) R₁ (Real.logb 2 (Fintype.card (GraphEdge G) : ℝ)) } =
      Real.logb 2 (shannonCapacity G) := by
  set W := edgePartitionMac G
  set R₂ := Real.logb 2 (Fintype.card (GraphEdge G) : ℝ)
  set S := { R₁ : ℝ | 0 ≤ R₁ ∧ IsMacMaxErrorAchievable W R₁ R₂ }
  have hR₂_nn : 0 ≤ R₂ := (edgePartitionMac_full_controller_rate G).2.1
  have h0_mem : (0 : ℝ) ∈ S := ⟨le_rfl, edgePartitionMac_full_controller_rate G⟩
  -- Upper bound: every `R₁ ∈ S` satisfies `R₁ ≤ log₂ Θ(G)`.
  have hupper : ∀ R₁ ∈ S, R₁ ≤ Real.logb 2 (shannonCapacity G) := by
    rintro R₁ ⟨hR₁0, _, _, hach⟩
    obtain ⟨N, hN⟩ := hach (1 / 2) (by norm_num)
    by_contra hgt
    push Not at hgt
    set δ := R₁ - Real.logb 2 (shannonCapacity G)
    have hδ : 0 < δ := sub_pos.mpr hgt
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
    set n := max (max N 1) m
    have hnN : N ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
    have hn1 : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) (le_max_left _ _))
    have hnm : m ≤ n := le_max_right _ _
    set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    have hM₂ : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂))) = (Fintype.card (GraphEdge G)) ^ n :=
      max_one_floor_rpow_logb_card n
    have hNn := hN n hnN
    dsimp only at hNn
    rw [hM₂] at hNn
    obtain ⟨f₁, f₂, dec, herr⟩ := hNn
    -- Zero error for every `(m₁, m₂)`
    have hzero : ∀ m₁ m₂, macMsgPairError W n M₁ ((Fintype.card (GraphEdge G)) ^ n) f₁ f₂ dec m₁ m₂ = 0 :=
      fun m₁ m₂ => macMaxError_det_zero_error W (edgePartitionMac_det G) f₁ f₂ dec m₁ m₂
        (lt_of_le_of_lt (herr m₁ m₂) (by norm_num))
    -- Zero error implies `dec (fun i => edgePartitionOut G (f₁ m₁ i, f₂ m₂ i)) = (m₁, m₂)`
    have hdec_eq : ∀ m₁ m₂, dec (fun i => edgePartitionOut G (f₁ m₁ i, f₂ m₂ i)) = (m₁, m₂) := by
      intro m₁ m₂
      by_contra hne
      have h0 := hzero m₁ m₂
      unfold macMsgPairError at h0
      have hpos_term : (1 : ℝ) ≤ ∑ y : Fin n → GraphEdge G × Option V,
          if dec y ≠ (m₁, m₂) then (∏ i : Fin n, W.trans (f₁ m₁ i, f₂ m₂ i) (y i)) else 0 := by
        have h1 := Finset.single_le_sum
          (f := fun y : Fin n → GraphEdge G × Option V =>
            if dec y ≠ (m₁, m₂) then (∏ i : Fin n, W.trans (f₁ m₁ i, f₂ m₂ i) (y i)) else 0)
          (fun y _ => by split_ifs; exact Finset.prod_nonneg fun _ _ => W.nonneg _ _; exact le_rfl)
          (Finset.mem_univ (fun i => edgePartitionOut G (f₁ m₁ i, f₂ m₂ i)))
        have hprod1 : (∏ i : Fin n, W.trans (f₁ m₁ i, f₂ m₂ i) (edgePartitionOut G (f₁ m₁ i, f₂ m₂ i))) = 1 :=
          Finset.prod_eq_one fun i _ => by simp [W, edgePartitionMac]
        simpa [hne, hprod1] using h1
      linarith
    -- `f₂` is injective, hence surjective onto `Fin n → GraphEdge G`
    have hf₂_inj : Function.Injective f₂ := by
      intro a b hab
      have h1 := hdec_eq ⟨0, max_one_floor_rpow_pos n R₁⟩ a
      have h2 := hdec_eq ⟨0, max_one_floor_rpow_pos n R₁⟩ b
      rw [hab] at h1
      exact congrArg Prod.snd (h1.symm.trans h2)
    have hf₂_surj : Function.Surjective f₂ := by
      have hcard : Fintype.card (Fin ((Fintype.card (GraphEdge G)) ^ n)) =
          Fintype.card (Fin n → GraphEdge G) := by simp
      exact (Fintype.bijective_iff_injective_and_card f₂).mpr ⟨hf₂_inj, hcard⟩ |>.2
    -- `f₁` is injective and its image is an independent set in `strongPower G n`
    have hf₁_inj : Function.Injective f₁ := by
      intro a b hab
      obtain ⟨e₀⟩ := ‹Nonempty (GraphEdge G)›
      obtain ⟨m₂, _⟩ := hf₂_surj (fun _ => e₀)
      have h1 := hdec_eq a m₂
      have h2 := hdec_eq b m₂
      rw [hab] at h1
      exact congrArg Prod.fst (h1.symm.trans h2)
    have hindep : IsIndepSet (strongPower G n) (Finset.univ.image f₁) := by
      intro u hu v hv hadj
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hu hv
      obtain ⟨a, rfl⟩ := hu
      obtain ⟨b, rfl⟩ := hv
      obtain ⟨e, he⟩ := (edgePartitionOut_word_collision_iff G (f₁ a) (f₁ b)).mpr (Or.inr hadj)
      obtain ⟨m₂, hm₂⟩ := hf₂_surj e
      rw [← hm₂] at he
      have h1 := hdec_eq a m₂
      have h2 := hdec_eq b m₂
      rw [he] at h1
      have hab : a = b := congrArg Prod.fst (h1.symm.trans h2)
      exact hadj.1 (congrArg f₁ hab)
    have hM₁_le : M₁ ≤ indepNumber (strongPower G n) := by
      have hc := card_le_indepNumber hindep
      rwa [Finset.card_image_of_injective _ hf₁_inj, Finset.card_univ, Fintype.card_fin] at hc
    -- Combine `2^(n R₁) / 2 ≤ M₁ ≤ α(G^{⊠n}) ≤ Θ(G)^n`
    have hθ_pow : (indepNumber (strongPower G n) : ℝ) ≤ (shannonCapacity G) ^ n := by
      have h1 := indepNumber_strongPower_rpow_le_shannonCapacity G hn1
      have h2 := Real.rpow_le_rpow (by positivity) h1 (Nat.cast_nonneg n)
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (Nat.cast_ne_zero.mpr hn1.ne'),
        Real.rpow_one, Real.rpow_natCast] at h2
      exact h2
    have hhalf : (2 : ℝ) ^ ((n : ℝ) * R₁) / 2 ≤ (M₁ : ℝ) := by
      have hfl : (2 : ℝ) ^ ((n : ℝ) * R₁) - 1 < (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)) : ℝ) :=
        Nat.sub_one_lt_floor _
      have hfl_le : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)) : ℝ) ≤ (M₁ : ℝ) := by
        exact_mod_cast le_max_right 1 _
      have h1_le : (1 : ℝ) ≤ (M₁ : ℝ) := by exact_mod_cast le_max_left 1 _
      by_cases h2 : (2 : ℝ) ^ ((n : ℝ) * R₁) ≤ 2 <;> linarith
    have hineq : (2 : ℝ) ^ ((n : ℝ) * R₁) / 2 ≤ (shannonCapacity G) ^ n :=
      hhalf.trans ((Nat.cast_le.mpr hM₁_le).trans hθ_pow)
    have hlog := Real.logb_le_logb_of_le one_lt_two (by positivity) hineq
    rw [Real.logb_div (by positivity) (by norm_num),
      Real.logb_rpow (by norm_num) (by norm_num),
      Real.logb_self_eq_one one_lt_two, Real.logb_pow] at hlog
    have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnm
    have hlt : 1 < (n : ℝ) * δ := by
      have := (div_lt_iff₀ hδ).mp (lt_of_lt_of_le hm hmn)
      linarith
    linarith
  refine le_antisymm (csSup_le ⟨0, h0_mem⟩ hupper) ?_
  -- Lower bound: every `0 < R₁ < log₂ Θ(G)` belongs to `S`
  have hS_bdd : BddAbove S := ⟨Real.logb 2 (shannonCapacity G), hupper⟩
  have hθ_nn : 0 ≤ Real.logb 2 (shannonCapacity G) :=
    Real.logb_nonneg one_lt_two (one_le_shannonCapacity G)
  rcases eq_or_lt_of_le hθ_nn with h0 | hθ_pos
  · rw [← h0]; exact le_csSup hS_bdd h0_mem
  · by_contra hlt
    push Not at hlt
    set R₁ := (sSup S + Real.logb 2 (shannonCapacity G)) / 2
    have hsSup_nn : 0 ≤ sSup S := le_csSup hS_bdd h0_mem
    have hR₁_pos : 0 < R₁ := by dsimp only [R₁]; linarith
    have hR₁_lt : R₁ < Real.logb 2 (shannonCapacity G) := by dsimp only [R₁]; linarith
    have hR₁_gt : sSup S < R₁ := by dsimp only [R₁]; linarith
    -- By Fekete, eventually `R₁ < log₂ α(G^{⊠n}) / n`, so `max 1 ⌊2^(n R₁)⌋ ≤ α(G^{⊠n})`.
    have htend := logb_indepNumber_strongPower_tendsto G
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        R₁ < Real.logb 2 (indepNumber (strongPower G n) : ℝ) / (n : ℝ) :=
      htend.eventually (Ioi_mem_nhds hR₁_lt)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    have hR₁_mem : R₁ ∈ S := by
      refine ⟨hR₁_pos.le, hR₁_pos.le, hR₂_nn, fun ε hε => ⟨max N 1, fun n hn => ?_⟩⟩
      dsimp only
      have hnN : N ≤ n := le_trans (le_max_left _ _) hn
      have hn1 : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hn)
      have hM₂ : Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂))) = (Fintype.card (GraphEdge G)) ^ n :=
        max_one_floor_rpow_logb_card n
      rw [hM₂]
      set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
      have hM₁_le : M₁ ≤ indepNumber (strongPower G n) := by
        refine max_le (one_le_indepNumber _) (Nat.floor_le_of_le ?_)
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        have hlt_n : (n : ℝ) * R₁ < Real.logb 2 (indepNumber (strongPower G n) : ℝ) := by
          have := (lt_div_iff₀ hn_pos).mp (hN n hnN)
          linarith
        have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlt_n.le
        have halph_pos : (0 : ℝ) < indepNumber (strongPower G n) :=
          Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (one_le_indepNumber _))
        rwa [Real.rpow_logb (by norm_num) (by norm_num) halph_pos] at h2
      obtain ⟨C, hC_indep, hC_card⟩ := exists_indepSet_card_eq_indepNumber (strongPower G n)
      have hM₁_le_C : M₁ ≤ C.card := hC_card ▸ hM₁_le
      let eC : Fin C.card ≃ C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
      let f₁ : Fin M₁ → Fin n → V := fun m₁ => (eC (Fin.castLE hM₁_le_C m₁)).1
      let e₂ : (Fin n → GraphEdge G) ≃ Fin ((Fintype.card (GraphEdge G)) ^ n) :=
        Fintype.equivFinOfCardEq (by simp)
      let f₂ : Fin ((Fintype.card (GraphEdge G)) ^ n) → Fin n → GraphEdge G := fun m₂ => e₂.symm m₂
      have hinj : Function.Injective (fun p : Fin M₁ × Fin ((Fintype.card (GraphEdge G)) ^ n) =>
          fun i => edgePartitionOut G (f₁ p.1 i, f₂ p.2 i)) := by
        rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ heq
        have h2 : f₂ a₂ = f₂ b₂ := funext fun i => by
          have := congrArg Prod.fst (congrFun heq i)
          simpa [edgePartitionOut] using this
        have ha2 : a₂ = b₂ := e₂.symm.injective h2
        subst ha2
        have hcoll : f₁ a₁ = f₁ b₁ ∨ (strongPower G n).Adj (f₁ a₁) (f₁ b₁) :=
          (edgePartitionOut_word_collision_iff G (f₁ a₁) (f₁ b₁)).mp ⟨f₂ a₂, heq⟩
        rcases hcoll with h1 | hadj
        · have ha1 : a₁ = b₁ := by
            have := eC.injective (Subtype.ext h1)
            exact Fin.castLE_injective hM₁_le_C this
          rw [ha1]
        · exact (hC_indep _ (eC (Fin.castLE hM₁_le_C a₁)).2 _ (eC (Fin.castLE hM₁_le_C b₁)).2 hadj).elim
      have hne1 : Nonempty (Fin M₁) := ⟨⟨0, max_one_floor_rpow_pos n R₁⟩⟩
      have hne2 : Nonempty (Fin ((Fintype.card (GraphEdge G)) ^ n)) :=
        ⟨⟨0, Nat.pow_pos Fintype.card_pos⟩⟩
      let dec : (Fin n → GraphEdge G × Option V) → Fin M₁ × Fin ((Fintype.card (GraphEdge G)) ^ n) :=
        Function.invFun (fun p => fun i => edgePartitionOut G (f₁ p.1 i, f₂ p.2 i))
      refine ⟨f₁, f₂, dec, fun m₁ m₂ => ?_⟩
      have herr : macMsgPairError W n M₁ ((Fintype.card (GraphEdge G)) ^ n) f₁ f₂ dec m₁ m₂ = 0 := by
        unfold macMsgPairError
        refine Finset.sum_eq_zero fun y _ => ?_
        split_ifs with hy
        · have hex : ∃ i : Fin n, y i ≠ edgePartitionOut G (f₁ m₁ i, f₂ m₂ i) := by
            by_contra hall; push Not at hall
            apply hy
            have hy' : y = fun i => edgePartitionOut G (f₁ m₁ i, f₂ m₂ i) := funext hall
            rw [hy']
            exact Function.leftInverse_invFun hinj (m₁, m₂)
          obtain ⟨i₀, hi₀⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [W, edgePartitionMac, hi₀])
        · rfl
      rw [herr]; exact hε.le
    have := le_csSup hS_bdd hR₁_mem
    linarith

/-! ### 2. Closure corner `L(W)` and limit identity -/

/-- Closure corner `L(W) := sup { R₁ ≥ 0 | (R₁, log₂ |X₂|) ∈ cl C_max(W) }`. -/
noncomputable def closureCorner {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : DMC (X₁ × X₂) Y) : ℝ :=
  sSup { R₁ : ℝ | 0 ≤ R₁ ∧ (R₁, Real.logb 2 (Fintype.card X₂ : ℝ)) ∈ closure (macMaxErrorRegion W) }

/-- **Theorem 4(b) (Limit identity for `L(G)`):**
    `L(W) = lim_{δ ↓ 0} sup { R₁ ≥ 0 | (R₁, max (log₂ |X₂| - δ) 0) ∈ C_max(W) }`. -/
theorem closureCorner_tendsto {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    [Nonempty X₁] [Nonempty X₂] [Nonempty Y]
    (W : DMC (X₁ × X₂) Y)
    (h0 : (0, Real.logb 2 (Fintype.card X₂ : ℝ)) ∈ closure (macMaxErrorRegion W)) :
    Filter.Tendsto
      (fun δ : ℝ => sSup { R₁ : ℝ | 0 ≤ R₁ ∧
        IsMacMaxErrorAchievable W R₁ (max (Real.logb 2 (Fintype.card X₂ : ℝ) - δ) 0) })
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (closureCorner W)) := by
  set R₂ := Real.logb 2 (Fintype.card X₂ : ℝ)
  set f : ℝ → ℝ := fun δ =>
    sSup { R₁ : ℝ | 0 ≤ R₁ ∧ IsMacMaxErrorAchievable W R₁ (max (R₂ - δ) 0) }
  have hR₂_nn : 0 ≤ R₂ := Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos)
  -- Helper: `f δ` is bounded above by `log₂ |X₁|`
  have hf_bdd : ∀ δ : ℝ, BddAbove { R₁ : ℝ | 0 ≤ R₁ ∧ IsMacMaxErrorAchievable W R₁ (max (R₂ - δ) 0) } := by
    intro δ
    refine ⟨Real.logb 2 (Fintype.card X₁ : ℝ), ?_⟩
    rintro R₁ ⟨_, hach⟩
    exact (InfoTheory.Known.Certificates.MacDeterministicMaximalErrorCapacity.macMaxError_le_log_card W hach).1
  -- Helper: `L(W)` set is bounded above by `log₂ |X₁|`
  have hL_bdd : BddAbove { R₁ : ℝ | 0 ≤ R₁ ∧ (R₁, R₂) ∈ closure (macMaxErrorRegion W) } := by
    refine ⟨Real.logb 2 (Fintype.card X₁ : ℝ), ?_⟩
    rintro R₁ ⟨_, hcl⟩
    rw [Metric.mem_closure_iff] at hcl
    by_contra hgt; push Not at hgt
    obtain ⟨p, hp, hd⟩ := hcl ((R₁ - Real.logb 2 (Fintype.card X₁ : ℝ)) / 2) (by linarith)
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at hd
    have h1 := (InfoTheory.Known.Certificates.MacDeterministicMaximalErrorCapacity.macMaxError_le_log_card W hp).1
    have h2 := (abs_lt.mp hd.1).2
    linarith
  have hL_nn : 0 ≤ closureCorner W := le_csSup hL_bdd ⟨le_rfl, h0⟩
  -- For any `δ > 0`, `closureCorner W ≤ f δ`
  have hL_le : ∀ δ > 0, closureCorner W ≤ f δ := by
    intro δ hδ
    have h0_f : (0 : ℝ) ∈ { R₁ : ℝ | 0 ≤ R₁ ∧ IsMacMaxErrorAchievable W R₁ (max (R₂ - δ) 0) } := by
      refine ⟨le_rfl, ?_⟩
      by_cases hR₂δ : R₂ - δ ≤ 0
      · rw [max_eq_right hR₂δ]
        exact InfoTheory.Known.Certificates.MacDeterministicMaximalErrorCapacity.isMacMaxErrorAchievable_zero W
      · push Not at hR₂δ
        rw [Metric.mem_closure_iff] at h0
        obtain ⟨p, hp, hd⟩ := h0 δ hδ
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hd
        have hp2 : R₂ - δ ≤ p.2 := by have := (abs_lt.mp hd.2).2; linarith
        rw [max_eq_left hR₂δ.le]
        exact macMaxError_downward_closed W hp le_rfl hR₂δ.le hp.1 hp2
    refine csSup_le ⟨0, le_rfl, h0⟩ ?_
    rintro R₁ ⟨hR₁0, hR₁⟩
    rcases eq_or_lt_of_le hR₁0 with rfl | hR₁_pos
    · exact le_csSup (hf_bdd δ) h0_f
    · by_contra hgt; push Not at hgt
      set R₁' := (f δ + R₁) / 2
      have hf_nn : 0 ≤ f δ := le_csSup (hf_bdd δ) h0_f
      have hR₁'_nn : 0 ≤ R₁' := by dsimp only [R₁']; linarith
      have hR₁'_lt : R₁' < R₁ := by dsimp only [R₁']; linarith
      rw [Metric.mem_closure_iff] at hR₁
      obtain ⟨p, hp, hd⟩ := hR₁ (min (R₁ - R₁') δ) (lt_min (by linarith) hδ)
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hd
      have hp1 : R₁' ≤ p.1 := by
        have := (abs_lt.mp hd.1).2
        have : min (R₁ - R₁') δ ≤ R₁ - R₁' := min_le_left _ _
        linarith
      have hp2 : max (R₂ - δ) 0 ≤ p.2 := by
        refine max_le ?_ hp.2.1
        have := (abs_lt.mp hd.2).2
        have : min (R₁ - R₁') δ ≤ δ := min_le_right _ _
        linarith
      have hmem : R₁' ∈ { r : ℝ | 0 ≤ r ∧ IsMacMaxErrorAchievable W r (max (R₂ - δ) 0) } :=
        ⟨hR₁'_nn, macMaxError_downward_closed W hp hR₁'_nn (le_max_right _ _) hp1 hp2⟩
      have := le_csSup (hf_bdd δ) hmem
      dsimp only [R₁'] at this; linarith
  -- Show `Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds (closureCorner W))`
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  -- For `ε > 0`, show there exists `δ₀ > 0` such that `f δ₀ < closureCorner W + ε`.
  -- Suppose for contradiction that `f δ ≥ closureCorner W + ε` for all `δ > 0`.
  have hex : ∃ δ₀ > 0, f δ₀ < closureCorner W + ε := by
    by_contra hall
    push Not at hall
    -- Then `R₁' := closureCorner W + ε / 2` satisfies `(R₁', R₂) ∈ closure (macMaxErrorRegion W)`!
    set R₁' := closureCorner W + ε / 2
    have hcl : (R₁', R₂) ∈ closure (macMaxErrorRegion W) := by
      rw [Metric.mem_closure_iff]
      intro η hη
      set δ := η / 2
      have hδ : 0 < δ := half_pos hη
      have hf_ge : closureCorner W + ε ≤ f δ := hall δ hδ
      have hne_f : ({ r : ℝ | 0 ≤ r ∧ IsMacMaxErrorAchievable W r (max (R₂ - δ) 0) }).Nonempty := by
        by_contra hemp
        rw [Set.not_nonempty_iff_eq_empty] at hemp
        have hf0 : f δ = 0 := by simp [f, hemp]
        linarith
      obtain ⟨r, ⟨_, hr_ach⟩, hr_gt⟩ := exists_lt_of_lt_csSup hne_f (show R₁' < f δ by dsimp only [R₁']; linarith)
      have hR₁'_ach : IsMacMaxErrorAchievable W R₁' (max (R₂ - δ) 0) :=
        macMaxError_downward_closed W hr_ach (by dsimp only [R₁']; linarith) (le_max_right _ _) hr_gt.le le_rfl
      refine ⟨(R₁', max (R₂ - δ) 0), hR₁'_ach, ?_⟩
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      refine ⟨by simp [hη], ?_⟩
      rw [abs_lt]
      have hmax_le : max (R₂ - δ) 0 ≤ R₂ := max_le (by linarith) hR₂_nn
      have hmax_ge : R₂ - δ ≤ max (R₂ - δ) 0 := le_max_left _ _
      constructor <;> (dsimp only [δ] at hmax_le hmax_ge ⊢; linarith)
    have hle : R₁' ≤ closureCorner W := le_csSup hL_bdd ⟨by dsimp only [R₁']; linarith, hcl⟩
    dsimp only [R₁'] at hle; linarith
  obtain ⟨δ₀, hδ₀, hfδ₀⟩ := hex
  refine ⟨δ₀, hδ₀, fun δ hδ_pos hdist => ?_⟩
  rw [Set.mem_Ioi] at hδ_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos] at hdist
  have hf_mono : f δ ≤ f δ₀ := by
    have hsub : { r : ℝ | 0 ≤ r ∧ IsMacMaxErrorAchievable W r (max (R₂ - δ) 0) } ⊆
        { r : ℝ | 0 ≤ r ∧ IsMacMaxErrorAchievable W r (max (R₂ - δ₀) 0) } := by
      rintro r ⟨hr0, hr⟩
      refine ⟨hr0, macMaxError_downward_closed W hr hr0 (le_max_right _ _) le_rfl ?_⟩
      exact max_le_max (by linarith) le_rfl
    have h0_f : (0 : ℝ) ∈ { r : ℝ | 0 ≤ r ∧ IsMacMaxErrorAchievable W r (max (R₂ - δ) 0) } := by
      refine ⟨le_rfl, ?_⟩
      by_cases hR₂δ : R₂ - δ ≤ 0
      · rw [max_eq_right hR₂δ]
        exact InfoTheory.Known.Certificates.MacDeterministicMaximalErrorCapacity.isMacMaxErrorAchievable_zero W
      · push Not at hR₂δ
        rw [Metric.mem_closure_iff] at h0
        obtain ⟨p, hp, hd⟩ := h0 δ hδ_pos
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hd
        have hp2 : R₂ - δ ≤ p.2 := by have := (abs_lt.mp hd.2).2; linarith
        rw [max_eq_left hR₂δ.le]
        exact macMaxError_downward_closed W hp le_rfl hR₂δ.le hp.1 hp2
    exact csSup_le_csSup (hf_bdd δ₀) ⟨0, h0_f⟩ hsub
  have hlow := hL_le δ hδ_pos
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The printed closure-corner limit holds for every edge-partition MAC
with a nonempty controller alphabet. -/
theorem edgePartitionMac_closure_corner_lim [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty (GraphEdge G)] :
    Filter.Tendsto
      (fun δ : ℝ => sSup { R₁ : ℝ | 0 ≤ R₁ ∧
        IsMacMaxErrorAchievable (edgePartitionMac G) R₁
          (max (Real.logb 2 (Fintype.card (GraphEdge G) : ℝ) - δ) 0) })
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (closureCorner (edgePartitionMac G))) :=
  closureCorner_tendsto _ (subset_closure (edgePartitionMac_full_controller_rate G))

end EdgePartition

/-! ### 3. The Triangle `K₃`: Exact Corner `0`, Lower Bound `(1/2) log₂(9/5)`, Upper Bound `h₂(1/3)` -/

section K3Separation

/-- The triangle graph `K₃` on `Fin 3`. -/
abbrev K3 : SimpleGraph (Fin 3) := ⊤

instance : DecidableRel K3.Adj := fun a b => inferInstanceAs (Decidable (a ≠ b))

/-- Every strong power of `K₃` is a complete graph, so `α(K₃^{⊠n}) = 1`. -/
lemma indepNumber_strongPower_K3 (n : ℕ) : indepNumber (strongPower K3 n) = 1 := by
  refine le_antisymm ?_ (one_le_indepNumber _)
  rw [indepNumber_le_iff]
  intro S hS
  rw [Finset.card_le_one_iff]
  intro u v hu hv
  by_contra hne
  exact hS u hu v hv ⟨hne, fun i => by by_cases h : u i = v i; exact Or.inl h; exact Or.inr h⟩

/-- `Θ(K₃) = 1`, hence `log₂ Θ(K₃) = 0`. -/
theorem k3_shannonCapacity_eq_one : shannonCapacity K3 = 1 := by
  refine le_antisymm ?_ (one_le_shannonCapacity K3)
  rw [shannonCapacity_le_iff]
  intro k _
  rw [indepNumber_strongPower_K3 k]
  simp

theorem k3_log_shannonCapacity_eq_zero : Real.logb 2 (shannonCapacity K3) = 0 := by
  rw [k3_shannonCapacity_eq_one, Real.logb_one]

/-- Bijection between `GraphEdge K3` and `Fin 3` sending each edge `{a, b}` to its omitted vertex. -/
def k3EdgeEquiv : GraphEdge K3 ≃ Fin 3 where
  toFun := fun e =>
    if (0 : Fin 3) ∉ e.1 then 0
    else if (1 : Fin 3) ∉ e.1 then 1
    else 2
  invFun := fun s =>
    match s with
    | 0 => ⟨s(1, 2), by decide⟩
    | 1 => ⟨s(0, 2), by decide⟩
    | 2 => ⟨s(0, 1), by decide⟩
  left_inv := by decide
  right_inv := by decide

instance : Nonempty (GraphEdge K3) := ⟨k3EdgeEquiv.symm 0⟩

lemma k3_edge_card : Fintype.card (GraphEdge K3) = 3 := by
  rw [Fintype.card_congr k3EdgeEquiv, Fintype.card_fin]

/-- Under `k3EdgeEquiv`, `u` and `u'` collide under edge `e` iff `u = u' ∨ (u ≠ s ∧ u' ≠ s)`
    where `s = k3EdgeEquiv e` is the omitted vertex. -/
lemma k3_edgePartitionOut_eq_iff (u u' : Fin 3) (e : GraphEdge K3) :
    edgePartitionOut K3 (u, e) = edgePartitionOut K3 (u', e) ↔
      u = u' ∨ (u ≠ k3EdgeEquiv e ∧ u' ≠ k3EdgeEquiv e) := by
  revert u u' e
  decide

/-- For any `u, u' : Fin n → Fin 3`, the number of `b : Fin n → Fin 3` confusing `(u, u')`
    (i.e. `∀ i, u i = u' i ∨ (u i ≠ b i ∧ u' i ≠ b i)`) is `3 ^ (n - d_H(u, u'))`. -/
lemma k3_confused_card {n : ℕ} (u u' : Fin n → Fin 3) :
    ((Finset.univ.filter (fun b : Fin n → Fin 3 =>
        ∀ i : Fin n, u i = u' i ∨ (u i ≠ b i ∧ u' i ≠ b i))).card : ℝ) =
      (3 : ℝ) ^ n * (∏ i : Fin n, if u i = u' i then (1 : ℝ) else (1 : ℝ) / 3) := by
  -- Express the filter as a Fintype.piFinset of per-coordinate sets
  let S : Fin n → Finset (Fin 3) := fun i =>
    Finset.univ.filter (fun s : Fin 3 => u i = u' i ∨ (u i ≠ s ∧ u' i ≠ s))
  have hfilt : Finset.univ.filter (fun b : Fin n → Fin 3 =>
      ∀ i : Fin n, u i = u' i ∨ (u i ≠ b i ∧ u' i ≠ b i)) = Fintype.piFinset S := by
    ext b; simp [S, Fintype.mem_piFinset]
  rw [hfilt, Fintype.card_piFinset, Nat.cast_prod]
  have hS_card : ∀ i : Fin n, ((S i).card : ℝ) =
      3 * (if u i = u' i then (1 : ℝ) else (1 : ℝ) / 3) := by
    intro i
    dsimp only [S]
    have h3 : ∀ a b : Fin 3,
        ((Finset.univ.filter (fun s : Fin 3 => a = b ∨ (a ≠ s ∧ b ≠ s))).card : ℕ) =
          if a = b then 3 else 1 := by decide
    rw [h3 (u i) (u' i)]
    split_ifs <;> norm_num
  simp_rw [hS_card, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Pairwise expectation: `∑_{u, u' : Fin n → Fin 3} ∏_i (if u_i = u'_i then 1 else 1/3) = 5^n`. -/
lemma k3_pair_confusion_sum (n : ℕ) :
    ∑ u : Fin n → Fin 3, ∑ u' : Fin n → Fin 3,
      (∏ i : Fin n, if u i = u' i then (1 : ℝ) else (1 : ℝ) / 3) = (5 : ℝ) ^ n := by
  have hprod : ∑ p : Fin n → Fin 3 × Fin 3,
      (∏ i : Fin n, if (p i).1 = (p i).2 then (1 : ℝ) else (1 : ℝ) / 3) =
      ∏ _i : Fin n, ∑ ab : Fin 3 × Fin 3, if ab.1 = ab.2 then (1 : ℝ) else (1 : ℝ) / 3 :=
    (Fintype.prod_sum (fun (_ : Fin n) (ab : Fin 3 × Fin 3) =>
      if ab.1 = ab.2 then (1 : ℝ) else (1 : ℝ) / 3)).symm
  have hsingle : (∑ ab : Fin 3 × Fin 3, if ab.1 = ab.2 then (1 : ℝ) else (1 : ℝ) / 3) = 5 := by
    rw [Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_three]
  rw [hsingle, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod
  rw [← hprod, ← Fintype.sum_prod_type']
  let e : ((Fin n → Fin 3) × (Fin n → Fin 3)) ≃ (Fin n → Fin 3 × Fin 3) :=
    { toFun := fun p i => (p.1 i, p.2 i)
      invFun := fun q => (fun i => (q i).1, fun i => (q i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- **Theorem 4(b) (Lower bound):** `(1/2) log₂(9/5) ≤ L(K₃)`. -/
theorem k3_closure_corner_lower :
    (1 / 2 : ℝ) * Real.logb 2 (9 / 5) ≤ closureCorner (edgePartitionMac K3) := by
  set W := edgePartitionMac K3
  have hR₂ : Real.logb 2 (Fintype.card (GraphEdge K3) : ℝ) = Real.logb 2 3 := by
    rw [k3_edge_card]; norm_num
  -- First show every `0 ≤ R₁ < (1/2) log₂(9/5)` and `0 ≤ R₂' < log₂ 3` is achievable.
  have hach_pair : ∀ R₁ R₂' : ℝ, 0 ≤ R₁ → R₁ < (1 / 2 : ℝ) * Real.logb 2 (9 / 5) →
      0 ≤ R₂' → R₂' < Real.logb 2 3 → IsMacMaxErrorAchievable W R₁ R₂' := by
    intro R₁ R₂' hR₁0 hR₁_lt hR₂0 hR₂_lt
    refine ⟨hR₁0, hR₂0, fun ε hε => ?_⟩
    set δ₁ := Real.logb 2 (9 / 5) - 2 * R₁
    set δ₂ := Real.logb 2 3 - R₂'
    have hδ₁ : 0 < δ₁ := by linarith
    have hδ₂ : 0 < δ₂ := by linarith
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / δ₁)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / δ₂)
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    dsimp only
    set M₁ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    set M₂ := Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂')))
    -- Confusion weight `w(u, u') = ∏_i (if u_i = u'_i then 1 else 1/3)`
    let w : (Fin n → Fin 3) → (Fin n → Fin 3) → ℝ := fun u u' =>
      ∏ i : Fin n, if u i = u' i then (1 : ℝ) else (1 : ℝ) / 3
    -- `μ(f) = ∑_{i < j} w(f i, f j)`
    let μ : (Fin M₁ → Fin n → Fin 3) → ℝ := fun f =>
      ∑ i : Fin M₁, ∑ j : Fin M₁, if i.val < j.val then w (f i) (f j) else 0
    -- Compute average of `μ(f)` over all `f : Fin M₁ → Fin n → Fin 3`:
    -- For each fixed `i < j`, `∑_f w(f i, f j) = (3^n)^(M₁ - 2) * 5^n` = `|Fin M₁ → Fin n → Fin 3| * (5/9)^n`.
    have hpair_avg : ∀ i j : Fin M₁, i ≠ j →
        (∑ f : Fin M₁ → Fin n → Fin 3, w (f i) (f j)) =
          ((Fintype.card (Fin M₁ → Fin n → Fin 3) : ℝ)) * ((5 / 9 : ℝ) ^ n) := by
      intro i j hij
      -- Split `f` into `(f i, f j)` and `rest : {k // k ≠ i ∧ k ≠ j} → (Fin n → Fin 3)`
      let restEquiv : (Fin M₁ → Fin n → Fin 3) ≃
          ((Fin n → Fin 3) × (Fin n → Fin 3)) ×
            ({k : Fin M₁ // k ≠ i ∧ k ≠ j} → (Fin n → Fin 3)) :=
        { toFun := fun f => ((f i, f j), fun k => f k.1)
          invFun := fun p k =>
            if hk₁ : k = i then p.1.1
            else if hk₂ : k = j then p.1.2
            else p.2 ⟨k, hk₁, hk₂⟩
          left_inv := fun f => by funext k; dsimp only; split_ifs <;> simp_all
          right_inv := fun ⟨⟨u, v⟩, r⟩ => by
            ext k
            · simp
            · simp [hij.symm]
            · simp [k.2.1, k.2.2] }
      have hcard_eq : (Fintype.card (Fin M₁ → Fin n → Fin 3) : ℝ) =
          ((3 : ℝ) ^ n) ^ 2 *
            (Fintype.card ({k : Fin M₁ // k ≠ i ∧ k ≠ j} → (Fin n → Fin 3)) : ℝ) := by
        have hc := Fintype.card_congr restEquiv
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hc
        have hc' : ((3 ^ n) ^ M₁ : ℝ) =
            (((3 ^ n * 3 ^ n) * Fintype.card ({k : Fin M₁ // k ≠ i ∧ k ≠ j} → (Fin n → Fin 3)) : ℕ) : ℝ) := by
          simpa [Fintype.card_fun, Fintype.card_fin] using congrArg (Nat.cast (R := ℝ)) hc
        have hlhs : (Fintype.card (Fin M₁ → Fin n → Fin 3) : ℝ) = ((3 ^ n) ^ M₁ : ℝ) := by
          simp [Fintype.card_fun, Fintype.card_fin]
        rw [hlhs, hc']
        push_cast
        ring
      rw [← Equiv.sum_comp restEquiv.symm]
      simp only [Fintype.sum_prod_type]
      have hval : ∀ (u v : Fin n → Fin 3) (r : {k : Fin M₁ // k ≠ i ∧ k ≠ j} → (Fin n → Fin 3)),
          w (restEquiv.symm ((u, v), r) i) (restEquiv.symm ((u, v), r) j) = w u v := by
        intro u v r; simp [restEquiv, hij.symm]
      simp_rw [hval, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      rw [k3_pair_confusion_sum n, hcard_eq]
      have h9 : ((3 : ℝ) ^ n) ^ 2 = (9 : ℝ) ^ n := by
        rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
      rw [h9, div_pow]
      field_simp [show (9 : ℝ) ^ n ≠ 0 by positivity]
    have havg_μ : (∑ f : Fin M₁ → Fin n → Fin 3, μ f) ≤
        ((Fintype.card (Fin M₁ → Fin n → Fin 3) : ℝ)) * ((1 / 2 : ℝ) * (M₁ : ℝ) ^ 2 * (5 / 9 : ℝ) ^ n) := by
      simp only [μ]
      rw [Finset.sum_comm]
      calc ∑ i : Fin M₁, ∑ f : Fin M₁ → Fin n → Fin 3,
              ∑ j : Fin M₁, (if i.val < j.val then w (f i) (f j) else 0)
          = ∑ i : Fin M₁, ∑ j : Fin M₁,
              (if i.val < j.val then ∑ f : Fin M₁ → Fin n → Fin 3, w (f i) (f j) else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> simp
        _ = ∑ i : Fin M₁, ∑ j : Fin M₁,
              (if i.val < j.val then ((Fintype.card (Fin M₁ → Fin n → Fin 3) : ℝ)) * (5 / 9 : ℝ) ^ n else 0) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            split_ifs with hlt
            · exact hpair_avg i j (fun h => by subst h; omega)
            · rfl
        _ = (((Finset.univ.filter (fun p : Fin M₁ × Fin M₁ => p.1.val < p.2.val)).card : ℕ) : ℝ) *
              (((Fintype.card (Fin M₁ → Fin n → Fin 3) : ℝ)) * (5 / 9 : ℝ) ^ n) := by
            rw [← Fintype.sum_prod_type', Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((1 / 2 : ℝ) * (M₁ : ℝ) ^ 2) *
              (((Fintype.card (Fin M₁ → Fin n → Fin 3) : ℝ)) * (5 / 9 : ℝ) ^ n) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            -- `2 * |{ (i, j) | i < j }| ≤ M₁²`
            have h2 : 2 * (Finset.univ.filter (fun p : Fin M₁ × Fin M₁ => p.1.val < p.2.val)).card ≤
                M₁ * M₁ := by
              have hdisj : Disjoint
                  (Finset.univ.filter (fun p : Fin M₁ × Fin M₁ => p.1.val < p.2.val))
                  (Finset.univ.filter (fun p : Fin M₁ × Fin M₁ => p.2.val < p.1.val)) := by
                rw [Finset.disjoint_left]
                intro p hp1 hp2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
                omega
              have hswap : (Finset.univ.filter (fun p : Fin M₁ × Fin M₁ => p.2.val < p.1.val)).card =
                  (Finset.univ.filter (fun p : Fin M₁ × Fin M₁ => p.1.val < p.2.val)).card := by
                refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
                · intro p hp; simpa using hp
                · intro a _ b _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
                · intro p hp; exact ⟨(p.2, p.1), by simpa using hp, rfl⟩
              have hunion : (Finset.univ.filter (fun p : Fin M₁ × Fin M₁ => p.1.val < p.2.val) ∪
                  Finset.univ.filter (fun p : Fin M₁ × Fin M₁ => p.2.val < p.1.val)).card ≤ M₁ * M₁ := by
                calc _ ≤ (Finset.univ : Finset (Fin M₁ × Fin M₁)).card := Finset.card_le_univ _
                  _ = M₁ * M₁ := by simp
              rw [Finset.card_union_of_disjoint hdisj, hswap, ← two_mul] at hunion
              exact hunion
            have h2r : (2 : ℝ) * ((Finset.univ.filter (fun p : Fin M₁ × Fin M₁ => p.1.val < p.2.val)).card : ℝ) ≤
                (M₁ : ℝ) ^ 2 := by
              rw [sq]; exact_mod_cast h2
            linarith
        _ = ((Fintype.card (Fin M₁ → Fin n → Fin 3) : ℝ)) *
              ((1 / 2 : ℝ) * (M₁ : ℝ) ^ 2 * (5 / 9 : ℝ) ^ n) := by ring
    -- Show `(1/2) * M₁² * (5/9)^n < 1/2`, i.e. `M₁² * (5/9)^n < 1`
    have hbound_lt : (1 / 2 : ℝ) * (M₁ : ℝ) ^ 2 * (5 / 9 : ℝ) ^ n < 1 / 2 := by
      have hM₁_le : (M₁ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) :=
          Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hR₁0)
        have hfl : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) :=
          Nat.floor_le (by positivity)
        by_cases h1le : 1 ≤ Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁))
        · simp [M₁, h1le, hfl]
        · have hlt1 : Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)) ≤ 1 := by omega
          simp [M₁, hlt1, h1]
      have hN₁n : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
      have hδn : 1 < (n : ℝ) * δ₁ := by
        have := (div_lt_iff₀ hδ₁).mp (lt_of_lt_of_le hN₁ hN₁n); linarith
      -- `M₁² * (5/9)^n ≤ 2^(2 n R₁) * 2^(-n log₂(9/5)) = 2^(-n δ₁) < 1`
      have h59 : (5 / 9 : ℝ) ^ n = (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (9 / 5))) := by
        rw [Real.rpow_neg (by norm_num), mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), Real.rpow_natCast,
          ← inv_pow]
        norm_num
      have hprod_le : (M₁ : ℝ) ^ 2 * (5 / 9 : ℝ) ^ n ≤ (2 : ℝ) ^ (-((n : ℝ) * δ₁)) := by
        calc (M₁ : ℝ) ^ 2 * (5 / 9 : ℝ) ^ n
            ≤ ((2 : ℝ) ^ ((n : ℝ) * R₁)) ^ 2 * (5 / 9 : ℝ) ^ n :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg M₁) hM₁_le 2) (by positivity)
          _ = (2 : ℝ) ^ ((n : ℝ) * (2 * R₁)) * (2 : ℝ) ^ (-((n : ℝ) * Real.logb 2 (9 / 5))) := by
              rw [h59, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
              congr 1; ring_nf
          _ = (2 : ℝ) ^ (-((n : ℝ) * δ₁)) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 1; dsimp only [δ₁]; ring
      have hlt1 : (2 : ℝ) ^ (-((n : ℝ) * δ₁)) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      linarith
    -- Pick `f₁` with `μ f₁ < 1 / 2`
    have hex_f₁ : ∃ f₁ : Fin M₁ → Fin n → Fin 3, μ f₁ < 1 / 2 := by
      by_contra hall; push Not at hall
      have hge : ((Fintype.card (Fin M₁ → Fin n → Fin 3) : ℝ)) * (1 / 2 : ℝ) ≤
          ∑ f : Fin M₁ → Fin n → Fin 3, μ f := by
        calc ((Fintype.card (Fin M₁ → Fin n → Fin 3) : ℝ)) * (1 / 2 : ℝ)
            = ∑ _f : Fin M₁ → Fin n → Fin 3, (1 / 2 : ℝ) := by simp
          _ ≤ ∑ f : Fin M₁ → Fin n → Fin 3, μ f := Finset.sum_le_sum fun f _ => hall f
      have hcard_pos : (0 : ℝ) < (Fintype.card (Fin M₁ → Fin n → Fin 3) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      nlinarith
    obtain ⟨f₁, hf₁_μ⟩ := hex_f₁
    -- Good controller words `G_set = { b : Fin n → Fin 3 | ∀ i < j, ¬ b confuses (f₁ i, f₁ j) }`
    let badPair (i j : Fin M₁) : Finset (Fin n → Fin 3) :=
      Finset.univ.filter (fun b => ∀ t : Fin n, f₁ i t = f₁ j t ∨ (f₁ i t ≠ b t ∧ f₁ j t ≠ b t))
    let badAll : Finset (Fin n → Fin 3) :=
      Finset.univ.filter (fun b => ∃ i j : Fin M₁, i.val < j.val ∧ b ∈ badPair i j)
    have hbad_le : (badAll.card : ℝ) ≤ μ f₁ * (3 : ℝ) ^ n := by
      have hsub : badAll ⊆ (Finset.univ.filter (fun p : Fin M₁ × Fin M₁ => p.1.val < p.2.val)).biUnion
          (fun p => badPair p.1 p.2) := by
        intro b hb
        simp only [badAll, Finset.mem_filter, Finset.mem_univ, true_and] at hb
        obtain ⟨i, j, hij, hbp⟩ := hb
        exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, hbp⟩
      have hcard_le : (badAll.card : ℝ) ≤
          ∑ p ∈ Finset.univ.filter (fun p : Fin M₁ × Fin M₁ => p.1.val < p.2.val),
            ((badPair p.1 p.2).card : ℝ) := by
        have hnat := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        exact_mod_cast hnat
      refine hcard_le.trans ?_
      simp_rw [badPair, k3_confused_card]
      rw [← Finset.mul_sum, Finset.sum_filter, Fintype.sum_prod_type]
      simp only [μ, w, mul_comm ((3 : ℝ) ^ n)]
      exact le_rfl
    let good : Finset (Fin n → Fin 3) := Finset.univ \ badAll
    have hgood_card : (3 : ℝ) ^ n / 2 < (good.card : ℝ) := by
      have hgc : (good.card : ℝ) = (3 : ℝ) ^ n - (badAll.card : ℝ) := by
        rw [Finset.card_sdiff, Finset.inter_univ, Nat.cast_sub (Finset.card_le_card (Finset.subset_univ _))]
        simp
      rw [hgc]; nlinarith [show (0 : ℝ) < (3 : ℝ) ^ n by positivity]
    -- Show `M₂ ≤ good.card`
    have hM₂_le : M₂ ≤ good.card := by
      have hM₂_real : (M₂ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂') := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂') :=
          Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hR₂0)
        have hfl : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂')) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂') :=
          Nat.floor_le (by positivity)
        by_cases h1le : 1 ≤ Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂'))
        · simp [M₂, h1le, hfl]
        · have hlt1 : Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂')) ≤ 1 := by omega
          simp [M₂, hlt1, h1]
      have hN₂n : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hn
      have hδn : 1 < (n : ℝ) * δ₂ := by
        have := (div_lt_iff₀ hδ₂).mp (lt_of_lt_of_le hN₂ hN₂n); linarith
      have h2le : (2 : ℝ) ^ ((n : ℝ) * R₂') ≤ (3 : ℝ) ^ n / 2 := by
        have h3n : (3 : ℝ) ^ n / 2 = (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 3 - 1) := by
          rw [Real.rpow_sub (by norm_num), Real.rpow_one, mul_comm,
            Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), Real.rpow_natCast]
        rw [h3n]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp only [δ₂] at hδn; linarith)
      exact_mod_cast (hM₂_real.trans h2le).trans hgood_card.le
    -- Build zero-error code `(f₁, f₂, dec)` using `good` and `k3EdgeEquiv.symm`
    let eGood : Fin good.card ≃ good := (Fintype.equivFinOfCardEq (Fintype.card_coe good)).symm
    let f₂ : Fin M₂ → Fin n → GraphEdge K3 := fun m₂ i =>
      k3EdgeEquiv.symm ((eGood (Fin.castLE hM₂_le m₂)).1 i)
    have hinj : Function.Injective (fun p : Fin M₁ × Fin M₂ =>
        fun i => edgePartitionOut K3 (f₁ p.1 i, f₂ p.2 i)) := by
      rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ heq
      have h2 : f₂ a₂ = f₂ b₂ := funext fun i => by
        have := congrArg Prod.fst (congrFun heq i)
        simpa [edgePartitionOut] using this
      have ha2 : a₂ = b₂ := by
        have h2' : (eGood (Fin.castLE hM₂_le a₂)).1 = (eGood (Fin.castLE hM₂_le b₂)).1 :=
          funext fun i => k3EdgeEquiv.symm.injective (congrFun h2 i)
        exact Fin.castLE_injective hM₂_le (eGood.injective (Subtype.ext h2'))
      subst ha2
      have hconf : ∀ i : Fin n, f₁ a₁ i = f₁ b₁ i ∨
          (f₁ a₁ i ≠ (eGood (Fin.castLE hM₂_le a₂)).1 i ∧
           f₁ b₁ i ≠ (eGood (Fin.castLE hM₂_le a₂)).1 i) := by
        intro i
        have := (k3_edgePartitionOut_eq_iff (f₁ a₁ i) (f₁ b₁ i) (f₂ a₂ i)).mp (congrFun heq i)
        simpa [f₂] using this
      by_contra hne
      have hab : a₁ ≠ b₁ := fun h => hne (by rw [h])
      have hnotbad : (eGood (Fin.castLE hM₂_le a₂)).1 ∉ badAll :=
        (Finset.mem_sdiff.mp (eGood (Fin.castLE hM₂_le a₂)).2).2
      apply hnotbad
      simp only [badAll, badPair, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · exact ⟨a₁, b₁, hlt, hconf⟩
      · exact ⟨b₁, a₁, hgt, fun i => by
          rcases hconf i with h | ⟨h1, h2⟩
          · exact Or.inl h.symm
          · exact Or.inr ⟨h2, h1⟩⟩
    have hne1 : Nonempty (Fin M₁) := ⟨⟨0, max_one_floor_rpow_pos n R₁⟩⟩
    have hne2 : Nonempty (Fin M₂) := ⟨⟨0, max_one_floor_rpow_pos n R₂'⟩⟩
    let dec : (Fin n → GraphEdge K3 × Option (Fin 3)) → Fin M₁ × Fin M₂ :=
      Function.invFun (fun p => fun i => edgePartitionOut K3 (f₁ p.1 i, f₂ p.2 i))
    refine ⟨f₁, f₂, dec, fun m₁ m₂ => ?_⟩
    have herr : macMsgPairError W n M₁ M₂ f₁ f₂ dec m₁ m₂ = 0 := by
      unfold macMsgPairError
      refine Finset.sum_eq_zero fun y _ => ?_
      split_ifs with hy
      · have hex : ∃ i : Fin n, y i ≠ edgePartitionOut K3 (f₁ m₁ i, f₂ m₂ i) := by
          by_contra hall; push Not at hall
          apply hy
          rw [funext hall]
          exact Function.leftInverse_invFun hinj (m₁, m₂)
        obtain ⟨i₀, hi₀⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [W, edgePartitionMac, hi₀])
      · rfl
    rw [herr]; exact hε.le
  -- Consequently `((1/2) log₂(9/5), log₂ 3) ∈ closure (macMaxErrorRegion W)`
  have hmem_cl : ((1 / 2 : ℝ) * Real.logb 2 (9 / 5), Real.logb 2 (Fintype.card (GraphEdge K3) : ℝ)) ∈
      closure (macMaxErrorRegion W) := by
    rw [hR₂, Metric.mem_closure_iff]
    intro ε hε
    have hL1_pos : 0 < (1 / 2 : ℝ) * Real.logb 2 (9 / 5) :=
      mul_pos (by norm_num) (Real.logb_pos one_lt_two (by norm_num))
    have hL2_pos : 0 < Real.logb 2 (3 : ℝ) := Real.logb_pos one_lt_two (by norm_num)
    set δ := min (ε / 2) (min ((1 / 2 : ℝ) * Real.logb 2 (9 / 5)) (Real.logb 2 (3 : ℝ)))
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (lt_min hL1_pos hL2_pos)
    have hδ_le1 : δ ≤ (1 / 2 : ℝ) * Real.logb 2 (9 / 5) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ_le2 : δ ≤ Real.logb 2 (3 : ℝ) := le_trans (min_le_right _ _) (min_le_right _ _)
    have hδ_ltε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    refine ⟨((1 / 2 : ℝ) * Real.logb 2 (9 / 5) - δ, Real.logb 2 3 - δ),
      hach_pair _ _ (by linarith) (by linarith) (by linarith) (by linarith), ?_⟩
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    constructor <;> simp [abs_of_pos hδ_pos, hδ_ltε]
  -- And the set defining `closureCorner W` is bounded above by `log₂ 3`
  have hbdd : BddAbove { R₁ : ℝ | 0 ≤ R₁ ∧
      (R₁, Real.logb 2 (Fintype.card (GraphEdge K3) : ℝ)) ∈ closure (macMaxErrorRegion W) } := by
    refine ⟨Real.logb 2 (Fintype.card (Fin 3) : ℝ), ?_⟩
    rintro R₁ ⟨_, hcl⟩
    rw [Metric.mem_closure_iff] at hcl
    by_contra hgt; push Not at hgt
    obtain ⟨p, hp, hd⟩ := hcl ((R₁ - Real.logb 2 (Fintype.card (Fin 3) : ℝ)) / 2) (by linarith)
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at hd
    have h1 := (InfoTheory.Known.Certificates.MacDeterministicMaximalErrorCapacity.macMaxError_le_log_card W hp).1
    have h2 := (abs_lt.mp hd.1).2
    linarith
  exact le_csSup hbdd ⟨mul_nonneg (by norm_num) (Real.logb_nonneg one_lt_two (by norm_num)), hmem_cl⟩

/-- **Theorem 4(b) (Upper bound):** `L(K₃) ≤ binaryEntropy (1 / 3)` via `mac_capacity_theorem`
    and `pinsker_inequality`. -/
theorem k3_closure_corner_upper :
    closureCorner (edgePartitionMac K3) ≤ binaryEntropy (1 / 3) := by
  set W := edgePartitionMac K3
  have hR₂ : Real.logb 2 (Fintype.card (GraphEdge K3) : ℝ) = Real.logb 2 3 := by
    rw [k3_edge_card]; norm_num
  have h0_cl : (0, Real.logb 2 (Fintype.card (GraphEdge K3) : ℝ)) ∈ closure (macMaxErrorRegion W) := by
    have h1 := k3_closure_corner_lower
    -- Better: `(0, log₂ 3) ∈ macMaxErrorRegion W` directly from `edgePartitionMac_exact_corner_eq_log_theta`
    have hR₂_nn : 0 ≤ Real.logb 2 (Fintype.card (GraphEdge K3) : ℝ) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast Fintype.card_pos)
    refine subset_closure ⟨le_rfl, hR₂_nn, fun ε hε => ⟨0, fun n _ => ?_⟩⟩
    dsimp only
    rw [show Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * (0 : ℝ)))) = 1 by simp,
      max_one_floor_rpow_logb_card n]
    let e₂ : (Fin n → GraphEdge K3) ≃ Fin ((Fintype.card (GraphEdge K3)) ^ n) :=
      Fintype.equivFinOfCardEq (by simp)
    refine ⟨fun _ _ => 0, fun m₂ => e₂.symm m₂,
      fun y => (⟨0, Nat.zero_lt_one⟩, e₂ (fun i => (y i).1)), fun m₁ m₂ => ?_⟩
    have herr : macMsgPairError W n 1 ((Fintype.card (GraphEdge K3)) ^ n)
        (fun _ _ => 0) (fun m₂ => e₂.symm m₂)
        (fun y => (⟨0, Nat.zero_lt_one⟩, e₂ (fun i => (y i).1))) m₁ m₂ = 0 := by
      unfold macMsgPairError
      refine Finset.sum_eq_zero fun y _ => ?_
      split_ifs with hy
      · have hex : ∃ i : Fin n, y i ≠ edgePartitionOut K3 (0, e₂.symm m₂ i) := by
          by_contra hall; push Not at hall
          apply hy
          refine Prod.ext (Subsingleton.elim _ _) ?_
          have h1 : (fun i => (y i).1) = e₂.symm m₂ := funext fun i => by rw [hall i]; rfl
          simp [h1]
        obtain ⟨i₀, hi₀⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [W, edgePartitionMac, hi₀])
      · rfl
    rw [herr]; exact hε.le
  -- Define the closed convex outer bound
  -- `B := { (r₁, r₂) | r₂ ≤ log₂ 3 ∧ r₁ ≤ h₂(1/3) + √((ln 2 / 2) * (log₂ 3 - r₂)) }`
  let g : ℝ → ℝ := fun r₂ =>
    binaryEntropy (1 / 3) + Real.sqrt ((Real.log 2 / 2) * (Real.logb 2 3 - r₂))
  let B : Set (ℝ × ℝ) := { p : ℝ × ℝ | p.2 ≤ Real.logb 2 3 ∧ p.1 ≤ g p.2 }
  have hB_closed : IsClosed B := by
    have h1 : IsClosed { p : ℝ × ℝ | p.2 ≤ Real.logb 2 3 } :=
      isClosed_Iic.preimage continuous_snd
    have h2 : IsClosed { p : ℝ × ℝ | p.1 ≤ g p.2 } := by
      have hcont : Continuous (fun p : ℝ × ℝ => p.1 - g p.2) :=
        continuous_fst.sub (continuous_const.add
          (Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.sub continuous_snd))))
      have heq : { p : ℝ × ℝ | p.1 ≤ g p.2 } = (fun p : ℝ × ℝ => p.1 - g p.2) ⁻¹' Set.Iic 0 := by
        ext p; simp [sub_nonpos]
      rw [heq]
      exact isClosed_Iic.preimage hcont
    exact h1.inter h2
  have hB_convex : Convex ℝ B := by
    intro x hx y hy a b ha hb hab
    refine ⟨?_, ?_⟩
    · show a * x.2 + b * y.2 ≤ Real.logb 2 3
      calc a * x.2 + b * y.2
          ≤ a * Real.logb 2 3 + b * Real.logb 2 3 :=
            add_le_add (mul_le_mul_of_nonneg_left hx.1 ha) (mul_le_mul_of_nonneg_left hy.1 hb)
        _ = (a + b) * Real.logb 2 3 := by ring
        _ = Real.logb 2 3 := by rw [hab, one_mul]
    · show a * x.1 + b * y.1 ≤ g (a * x.2 + b * y.2)
      have hlin : a * x.1 + b * y.1 ≤ a * g x.2 + b * g y.2 :=
        add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
      have hux : 0 ≤ (Real.log 2 / 2) * (Real.logb 2 3 - x.2) :=
        mul_nonneg (by positivity) (by linarith [hx.1])
      have huy : 0 ≤ (Real.log 2 / 2) * (Real.logb 2 3 - y.2) :=
        mul_nonneg (by positivity) (by linarith [hy.1])
      have hsq_conc : a * Real.sqrt ((Real.log 2 / 2) * (Real.logb 2 3 - x.2)) +
          b * Real.sqrt ((Real.log 2 / 2) * (Real.logb 2 3 - y.2)) ≤
          Real.sqrt (a * ((Real.log 2 / 2) * (Real.logb 2 3 - x.2)) +
                     b * ((Real.log 2 / 2) * (Real.logb 2 3 - y.2))) := by
        set sx := Real.sqrt ((Real.log 2 / 2) * (Real.logb 2 3 - x.2))
        set sy := Real.sqrt ((Real.log 2 / 2) * (Real.logb 2 3 - y.2))
        have hsx2 : sx ^ 2 = (Real.log 2 / 2) * (Real.logb 2 3 - x.2) := Real.sq_sqrt hux
        have hsy2 : sy ^ 2 = (Real.log 2 / 2) * (Real.logb 2 3 - y.2) := Real.sq_sqrt huy
        refine Real.le_sqrt_of_sq_le ?_
        rw [← hsx2, ← hsy2]
        have : a + b = 1 := hab
        nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (sx - sy))]
      have haff : a * ((Real.log 2 / 2) * (Real.logb 2 3 - x.2)) +
          b * ((Real.log 2 / 2) * (Real.logb 2 3 - y.2)) =
          (Real.log 2 / 2) * (Real.logb 2 3 - (a * x.2 + b * y.2)) := by
        calc a * ((Real.log 2 / 2) * (Real.logb 2 3 - x.2)) +
              b * ((Real.log 2 / 2) * (Real.logb 2 3 - y.2))
            = (Real.log 2 / 2) * ((a + b) * Real.logb 2 3 - (a * x.2 + b * y.2)) := by ring
          _ = (Real.log 2 / 2) * (Real.logb 2 3 - (a * x.2 + b * y.2)) := by rw [hab, one_mul]
      rw [haff] at hsq_conc
      have hconst : a * binaryEntropy (1 / 3) + b * binaryEntropy (1 / 3) = binaryEntropy (1 / 3) := by
        rw [← add_mul, hab, one_mul]
      dsimp only [g] at hlin ⊢
      linarith
  -- Show every product-input pentagon `macPentagon W P Q` is contained in `B`
  have hpent : ∀ (P : ProbDist (Fin 3)) (Q : ProbDist (GraphEdge K3)), macPentagon W P Q ⊆ B := by
    intro P Q r hr
    set J := W.joint (P.prod Q)
    have hr2_le : r.2 ≤ shannonEntropy Q :=
      hr.2.2.2.1.trans (condMutualInfo_snd_le_shannonEntropy W P Q)
    -- Define the uniform distribution on `GraphEdge K3`
    let unifE : ProbDist (GraphEdge K3) :=
      { pmf := fun _ => (1 : ℝ) / 3
        nonneg := fun _ => by positivity
        sum_one := by rw [Finset.sum_const, Finset.card_univ, k3_edge_card]; norm_num }
    have hkl : klDivergence Q unifE = Real.logb 2 3 - shannonEntropy Q := by
      unfold klDivergence shannonEntropy
      have hterm : ∀ e : GraphEdge K3,
          (if Q.pmf e ≤ 0 then (0 : ℝ) else Q.pmf e * log2 (Q.pmf e / unifE.pmf e)) =
            Q.pmf e * Real.logb 2 3 - negPLogP (Q.pmf e) := by
        intro e
        unfold negPLogP
        by_cases h0 : Q.pmf e ≤ 0
        · have hq0 : Q.pmf e = 0 := le_antisymm h0 (Q.nonneg e)
          simp [h0, hq0]
        · have hpos : 0 < Q.pmf e := lt_of_not_ge h0
          simp only [h0, ↓reduceIte, unifE, log2, Real.logb]
          have hdiv : Q.pmf e / ((1 : ℝ) / 3) = Q.pmf e * 3 := by ring
          rw [hdiv, Real.log_mul hpos.ne' (by norm_num)]
          ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, Q.sum_one, one_mul]
    have hp_ac : ∀ e : GraphEdge K3, unifE.pmf e = 0 → Q.pmf e = 0 := by
      intro e h; exfalso; simp [unifE] at h
    have hHQ_le : shannonEntropy Q ≤ Real.logb 2 3 := by
      have hnn := klDivergence_nonneg Q unifE hp_ac
      linarith
    refine ⟨hr2_le.trans hHQ_le, ?_⟩
    have hpinsker := pinsker_inequality Q unifE hp_ac
    rw [hkl] at hpinsker
    -- `tvDistance Q unifE ≤ √((ln 2 / 2) * (log₂ 3 - H(Q)))`
    have htv_le : tvDistance Q unifE ≤ Real.sqrt ((Real.log 2 / 2) * (Real.logb 2 3 - shannonEntropy Q)) := by
      refine Real.le_sqrt_of_sq_le ?_
      linarith
    -- Next, show `I(X₁; Y | X₂) ≤ ∑_e Q(e) * binaryEntropy (P (k3EdgeEquiv e))`
    have hI1_le : condMutualInfo (J.map (fun t => (t.1.1, t.2, t.1.2))) ≤
        ∑ e : GraphEdge K3, Q.pmf e * binaryEntropy (P.pmf (k3EdgeEquiv e)) := by
      -- Since `I(X₁; Y | X₂) = H(Y | X₂) - H(Y | X₁, X₂) ≤ H(Y | X₂)`.
      have hI_le_HY : condMutualInfo (J.map (fun t => (t.1.1, t.2, t.1.2))) ≤
          condEntropy ((J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2))) := by
        set T := J.map (fun t => (t.1.1, t.2, t.1.2))
        have hnn := condEntropy_nonneg (T.map (fun t => (t.2.1, (t.1, t.2.2))))
        have heq_snd : (T.map (fun t => (t.2.1, (t.1, t.2.2)))).snd = T.map (fun t => (t.1, t.2.2)) := by
          apply probDist_ext; intro ⟨x, e⟩
          simp only [ProbDist.snd, ProbDist.map]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases h : (t.1, t.2.2) = (x, e)
          · rw [Finset.sum_eq_single t.2.1]
            · simp [h]
            · intro y _ hy; simp only [ite_eq_right_iff]; intro hEq
              exact absurd (congrArg Prod.fst hEq).symm hy
            · simp
          · rw [Finset.sum_eq_zero]
            · simp [h]
            · intro y _; simp only [ite_eq_right_iff]; intro hEq
              exact absurd (congrArg Prod.snd hEq) h
        have heq_id : shannonEntropy (T.map (fun t => (t.2.1, (t.1, t.2.2)))) = shannonEntropy T := by
          let eSwap : (Fin 3 × (GraphEdge K3 × Option (Fin 3)) × GraphEdge K3) ≃
              ((GraphEdge K3 × Option (Fin 3)) × Fin 3 × GraphEdge K3) :=
            { toFun := fun t => (t.2.1, (t.1, t.2.2))
              invFun := fun t => (t.2.1, (t.1, t.2.2))
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          unfold shannonEntropy
          rw [← Equiv.sum_comp eSwap]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hpmf : (T.map (fun t => (t.2.1, (t.1, t.2.2)))).pmf (eSwap t) = T.pmf t := by
            simp only [ProbDist.map]
            rw [Finset.sum_eq_single t]
            · simp [eSwap]
            · intro t' _ ht'
              simp only [ite_eq_right_iff]
              intro hEq
              exact absurd (eSwap.injective hEq) ht'
            · simp
          rw [hpmf]
        have heq_z : (T.map (fun t => (t.2.1, t.2.2))).snd = T.map (fun t => t.2.2) := by
          apply probDist_ext; intro e
          simp only [ProbDist.snd, ProbDist.map]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases h : t.2.2 = e
          · rw [Finset.sum_eq_single t.2.1]
            · simp [h]
            · intro y _ hy; simp only [ite_eq_right_iff]; intro hEq
              exact absurd (congrArg Prod.fst hEq).symm hy
            · simp
          · rw [Finset.sum_eq_zero]
            · simp [h]
            · intro y _; simp only [ite_eq_right_iff]; intro hEq
              exact absurd (congrArg Prod.snd hEq) h
        unfold condMutualInfo condEntropy at hnn ⊢
        rw [heq_snd, heq_id] at hnn
        rw [heq_z]
        linarith
      refine hI_le_HY.trans ?_
      -- Compute `H(Y | X₂)` explicitly using `condEntropy_eq_sum_cond` or direct definition
      -- Notice `Y = (X₂, f(X₁, X₂))` where `f(x, e) : Bool := (x == k3EdgeEquiv e)` determines `Y` given `X₂`!
      -- Specifically, `g_e : Bool → GraphEdge K3 × Option (Fin 3)` sending `true ↦ (e, some (k3EdgeEquiv e))`,
      -- `false ↦ (e, none)` satisfies `edgePartitionOut K3 (x, e) = g_e (decide (x = k3EdgeEquiv e))`!
      have hY_eq : ∀ (x : Fin 3) (e : GraphEdge K3),
          edgePartitionOut K3 (x, e) =
            (e, if x = k3EdgeEquiv e then some (k3EdgeEquiv e) else none) := by
        decide
      -- Compute `condEntropy` of `(Y, X₂)` directly: `H(Y | X₂) = H(Y, X₂) - H(X₂)`
      -- Or even simpler: `condEntropy P_YX₂ = ∑ e, Q(e) * H(Y | X₂ = e)`!
      -- Let's evaluate `condEntropy` directly from its definition `shannonEntropy P_YX₂ - shannonEntropy P_YX₂.snd`.
      set PYX₂ := (J.map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2))
      have hPYX₂_pmf : ∀ (y : GraphEdge K3 × Option (Fin 3)) (e : GraphEdge K3),
          PYX₂.pmf (y, e) =
            if y = (e, some (k3EdgeEquiv e)) then Q.pmf e * P.pmf (k3EdgeEquiv e)
            else if y = (e, none) then Q.pmf e * (1 - P.pmf (k3EdgeEquiv e))
            else 0 := by
        intro y e
        dsimp only [PYX₂, J]
        rw [map_comp_eq]
        simp only [ProbDist.map, ProbDist.prod, DMC.joint, Function.comp_apply]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        -- Only `b = e` and `y' = edgePartitionOut K3 (a, e)` survive
        have hinner : ∀ a : Fin 3, ∀ b : GraphEdge K3,
            ∑ y' : GraphEdge K3 × Option (Fin 3),
              (if (y', b) = (y, e) then (P.pmf a * Q.pmf b) * W.trans (a, b) y' else 0) =
              if b = e ∧ edgePartitionOut K3 (a, e) = y then P.pmf a * Q.pmf e else 0 := by
          intro a b
          by_cases hb : b = e
          · subst hb
            rw [Finset.sum_eq_single y (fun y' _ hy' => by simp [hy']) (by simp)]
            simp only [true_and, ↓reduceIte, W, edgePartitionMac]
            by_cases hy : y = edgePartitionOut K3 (a, b)
            · simp [hy]
            · simp [hy, Ne.symm hy]
          · simp only [hb, false_and, ↓reduceIte]
            exact Finset.sum_eq_zero fun y' _ => by simp [Prod.mk.injEq, hb]
        simp_rw [hinner]
        have hsum_b : ∀ a : Fin 3,
            ∑ b : GraphEdge K3, (if b = e ∧ edgePartitionOut K3 (a, e) = y then P.pmf a * Q.pmf e else 0) =
              if edgePartitionOut K3 (a, e) = y then P.pmf a * Q.pmf e else 0 := by
          intro a
          rw [Finset.sum_eq_single e (fun b _ hb => by simp [hb]) (by simp)]
          simp
        simp_rw [hsum_b, hY_eq]
        by_cases h1 : y = (e, some (k3EdgeEquiv e))
        · subst h1
          simp only [↓reduceIte, Prod.mk.injEq, true_and]
          rw [Finset.sum_eq_single (k3EdgeEquiv e) (fun a _ ha => by simp [ha]) (by simp)]
          simp [mul_comm]
        · by_cases h2 : y = (e, none)
          · subst h2
            simp only [h1, ↓reduceIte, Prod.mk.injEq, true_and]
            have hsum_ne : ∑ a : Fin 3,
                (if (if a = k3EdgeEquiv e then some (k3EdgeEquiv e) else none) = none
                 then P.pmf a * Q.pmf e else 0) =
                (∑ a : Fin 3, P.pmf a - P.pmf (k3EdgeEquiv e)) * Q.pmf e := by
              rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (k3EdgeEquiv e))]
              have hrest : ∑ a ∈ Finset.univ.erase (k3EdgeEquiv e),
                  (if (if a = k3EdgeEquiv e then some (k3EdgeEquiv e) else none) = none
                   then P.pmf a * Q.pmf e else 0) =
                  (∑ a ∈ Finset.univ.erase (k3EdgeEquiv e), P.pmf a) * Q.pmf e := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun a ha => ?_
                simp [Finset.ne_of_mem_erase ha]
              rw [hrest]
              simp only [↓reduceIte, reduceCtorEq, add_zero]
              have hPsum : ∑ a ∈ Finset.univ.erase (k3EdgeEquiv e), P.pmf a =
                  ∑ a : Fin 3, P.pmf a - P.pmf (k3EdgeEquiv e) := by
                rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (k3EdgeEquiv e))]
                ring
              rw [hPsum]
            rw [hsum_ne, P.sum_one, mul_comm]
          · simp only [h1, h2, ↓reduceIte]
            refine Finset.sum_eq_zero fun a _ => ?_
            by_cases hax : a = k3EdgeEquiv e <;> simp [hax, Ne.symm h1, Ne.symm h2]
      have hPYX₂_snd : PYX₂.snd = Q := by
        apply probDist_ext; intro e
        simp only [ProbDist.snd, hPYX₂_pmf]
        have hne : ((e, some (k3EdgeEquiv e)) : GraphEdge K3 × Option (Fin 3)) ≠ (e, none) := by simp
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (e, some (k3EdgeEquiv e))),
          ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
        have hrest0 : ∑ y ∈ (Finset.univ.erase (e, some (k3EdgeEquiv e))).erase (e, none),
            (if y = (e, some (k3EdgeEquiv e)) then Q.pmf e * P.pmf (k3EdgeEquiv e)
             else if y = (e, none) then Q.pmf e * (1 - P.pmf (k3EdgeEquiv e)) else 0) = 0 := by
          refine Finset.sum_eq_zero fun y hy => ?_
          have hy2 := Finset.ne_of_mem_erase hy
          have hy1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy)
          simp [hy1, hy2]
        rw [hrest0, zero_add]
        simp [hne.symm]; ring
      -- Now evaluate `condEntropy PYX₂ = shannonEntropy PYX₂ - shannonEntropy Q`
      unfold condEntropy
      rw [hPYX₂_snd]
      unfold shannonEntropy
      rw [Fintype.sum_prod_type_right]
      have hinner_H : ∀ e : GraphEdge K3,
          (∑ y : GraphEdge K3 × Option (Fin 3), negPLogP (PYX₂.pmf (y, e))) - negPLogP (Q.pmf e) =
            Q.pmf e * binaryEntropy (P.pmf (k3EdgeEquiv e)) := by
        intro e
        have hne : ((e, some (k3EdgeEquiv e)) : GraphEdge K3 × Option (Fin 3)) ≠ (e, none) := by simp
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (e, some (k3EdgeEquiv e))),
          ← Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩)]
        have hrest0 : ∑ y ∈ (Finset.univ.erase (e, some (k3EdgeEquiv e))).erase (e, none),
            negPLogP (PYX₂.pmf (y, e)) = 0 := by
          refine Finset.sum_eq_zero fun y hy => ?_
          have hy2 := Finset.ne_of_mem_erase hy
          have hy1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hy)
          simp [hPYX₂_pmf, hy1, hy2, negPLogP]
        rw [hrest0, zero_add]
        simp only [hPYX₂_pmf, ↓reduceIte, hne.symm]
        set q := Q.pmf e
        set p := P.pmf (k3EdgeEquiv e)
        have hq0 : 0 ≤ q := Q.nonneg e
        have hp0 : 0 ≤ p := P.nonneg _
        have hp1 : p ≤ 1 := by
          rw [← P.sum_one]
          exact Finset.single_le_sum (fun a _ => P.nonneg a) (Finset.mem_univ _)
        unfold binaryEntropy negPLogP
        by_cases hq : q = 0
        · simp [hq]
        · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq)
          have hq_notle : ¬ q ≤ 0 := not_le.mpr hq_pos
          by_cases hp : p = 0
          · simp [hp, hq_notle, log2]
          · by_cases hp' : p = 1
            · simp [hp', hq_notle, log2]
            · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
              have h1mp_pos : 0 < 1 - p := by
                have : p < 1 := lt_of_le_of_ne hp1 hp'
                linarith
              have hqp_notle : ¬ q * p ≤ 0 := not_le.mpr (mul_pos hq_pos hp_pos)
              have hq1mp_notle : ¬ q * (1 - p) ≤ 0 := not_le.mpr (mul_pos hq_pos h1mp_pos)
              have hp_notle : ¬ p ≤ 0 := not_le.mpr hp_pos
              have h1mp_notle : ¬ 1 - p ≤ 0 := not_le.mpr h1mp_pos
              simp only [hq_notle, hqp_notle, hq1mp_notle, hp_notle, h1mp_notle, ↓reduceIte, log2]
              rw [Real.log_mul hq_pos.ne' hp_pos.ne', Real.log_mul hq_pos.ne' h1mp_pos.ne']
              ring
      have hsum_eq :
          (∑ e : GraphEdge K3, ∑ y : GraphEdge K3 × Option (Fin 3), negPLogP (PYX₂.pmf (y, e))) -
          (∑ e : GraphEdge K3, negPLogP (Q.pmf e)) =
          ∑ e : GraphEdge K3, Q.pmf e * binaryEntropy (P.pmf (k3EdgeEquiv e)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun e _ => hinner_H e
      exact hsum_eq.le
    -- Next, show `∑ e, Q(e) * h₂(P(k3EdgeEquiv e)) ≤ h₂(1/3) + tvDistance Q unifE`
    have hconc_h2 : (1 / 3 : ℝ) * ∑ e : GraphEdge K3, binaryEntropy (P.pmf (k3EdgeEquiv e)) ≤
        binaryEntropy (1 / 3) := by
      -- Express `binaryEntropy p` as `shannonEntropy` of a `Bool` distribution, and use `shannonEntropy_concave`!
      let bDist (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ProbDist Bool :=
        { pmf := fun b => if b then p else 1 - p
          nonneg := fun b => by split_ifs <;> linarith
          sum_one := by simp }
      have hb_ent : ∀ (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1),
          shannonEntropy (bDist p hp0 hp1) = binaryEntropy p := by
        intro p hp0 hp1
        unfold shannonEntropy binaryEntropy
        simp only [Fintype.sum_bool, bDist, ↓reduceIte, Bool.false_eq_true]
      have hP1 : ∀ s : Fin 3, P.pmf s ≤ 1 := fun s => by
        rw [← P.sum_one]; exact Finset.single_le_sum (fun a _ => P.nonneg a) (Finset.mem_univ s)
      -- Apply `shannonEntropy_concave` twice to mix `bDist (P 0)`, `bDist (P 1)`, `bDist (P 2)` with weights `1/3`
      let D0 := bDist (P.pmf 0) (P.nonneg 0) (hP1 0)
      let D1 := bDist (P.pmf 1) (P.nonneg 1) (hP1 1)
      let D2 := bDist (P.pmf 2) (P.nonneg 2) (hP1 2)
      let D12 := probMix (1 / 2) (by norm_num) (by norm_num) D1 D2
      let D012 := probMix (1 / 3) (by norm_num) (by norm_num) D0 D12
      have hD012 : D012 = bDist (1 / 3) (by norm_num) (by norm_num) := by
        apply probDist_ext; intro b
        have hPsum : P.pmf 0 + P.pmf 1 + P.pmf 2 = 1 := by
          simpa [Fin.sum_univ_three, add_assoc] using P.sum_one
        cases b <;> simp [D012, D12, D0, D1, D2, probMix, bDist] <;> linarith
      have hc1 : (1 / 2 : ℝ) * shannonEntropy D1 + (1 - 1 / 2) * shannonEntropy D2 ≤ shannonEntropy D12 :=
        shannonEntropy_concave (1 / 2) (by norm_num) (by norm_num) D1 D2
      have hc2 : (1 / 3 : ℝ) * shannonEntropy D0 + (1 - 1 / 3) * shannonEntropy D12 ≤ shannonEntropy D012 :=
        shannonEntropy_concave (1 / 3) (by norm_num) (by norm_num) D0 D12
      rw [hD012, hb_ent (1 / 3) (by norm_num) (by norm_num), hb_ent (P.pmf 0) (P.nonneg 0) (hP1 0)] at hc2
      rw [hb_ent (P.pmf 1) (P.nonneg 1) (hP1 1), hb_ent (P.pmf 2) (P.nonneg 2) (hP1 2)] at hc1
      have hsum_e : ∑ e : GraphEdge K3, binaryEntropy (P.pmf (k3EdgeEquiv e)) =
          binaryEntropy (P.pmf 0) + binaryEntropy (P.pmf 1) + binaryEntropy (P.pmf 2) := by
        rw [← Equiv.sum_comp k3EdgeEquiv.symm]
        simp [Fin.sum_univ_three, add_assoc]
      rw [hsum_e]
      linarith
    have hdiff_le : ∑ e : GraphEdge K3, (Q.pmf e - (1 / 3 : ℝ)) * binaryEntropy (P.pmf (k3EdgeEquiv e)) ≤
        tvDistance Q unifE := by
      -- Since `0 ≤ h₂(p) ≤ 1`, `(Q e - 1/3) * h₂(p) ≤ max (Q e - 1/3) 0`, and
      -- `∑_e max (Q e - 1/3) 0 = (1/2) ∑_e |Q e - 1/3| = tvDistance Q unifE`.
      have hh2_nn : ∀ e : GraphEdge K3, 0 ≤ binaryEntropy (P.pmf (k3EdgeEquiv e)) := by
        intro e
        have hp0 : 0 ≤ P.pmf (k3EdgeEquiv e) := P.nonneg _
        have hp1 : P.pmf (k3EdgeEquiv e) ≤ 1 := by
          rw [← P.sum_one]; exact Finset.single_le_sum (fun a _ => P.nonneg a) (Finset.mem_univ _)
        exact binaryEntropy_nonneg hp0 hp1
      have hh2_le1 : ∀ e : GraphEdge K3, binaryEntropy (P.pmf (k3EdgeEquiv e)) ≤ 1 := by
        intro e
        have hp0 : 0 ≤ P.pmf (k3EdgeEquiv e) := P.nonneg _
        have hp1 : P.pmf (k3EdgeEquiv e) ≤ 1 := by
          rw [← P.sum_one]; exact Finset.single_le_sum (fun a _ => P.nonneg a) (Finset.mem_univ _)
        exact binaryEntropy_le_one hp0 hp1
      have hterm : ∀ e : GraphEdge K3,
          (Q.pmf e - (1 / 3 : ℝ)) * binaryEntropy (P.pmf (k3EdgeEquiv e)) ≤
            ((Q.pmf e - (1 / 3 : ℝ)) + |Q.pmf e - (1 / 3 : ℝ)|) / 2 := by
        intro e
        by_cases hge : 0 ≤ Q.pmf e - (1 / 3 : ℝ)
        · rw [abs_of_nonneg hge]
          nlinarith [hh2_le1 e]
        · push Not at hge
          rw [abs_of_neg hge]
          nlinarith [hh2_nn e]
      calc ∑ e : GraphEdge K3, (Q.pmf e - (1 / 3 : ℝ)) * binaryEntropy (P.pmf (k3EdgeEquiv e))
          ≤ ∑ e : GraphEdge K3, ((Q.pmf e - (1 / 3 : ℝ)) + |Q.pmf e - (1 / 3 : ℝ)|) / 2 :=
            Finset.sum_le_sum fun e _ => hterm e
        _ = (∑ e : GraphEdge K3, (Q.pmf e - (1 / 3 : ℝ))) / 2 +
            (1 / 2 : ℝ) * ∑ e : GraphEdge K3, |Q.pmf e - unifE.pmf e| := by
            rw [← Finset.sum_div, Finset.sum_add_distrib, add_div]; simp [unifE]; ring
        _ = tvDistance Q unifE := by
            have hzero : ∑ e : GraphEdge K3, (Q.pmf e - (1 / 3 : ℝ)) = 0 := by
              rw [Finset.sum_sub_distrib, Q.sum_one, Finset.sum_const, Finset.card_univ, k3_edge_card]
              norm_num
            rw [hzero, zero_div, zero_add]
            rfl
    have hsplit : ∑ e : GraphEdge K3, Q.pmf e * binaryEntropy (P.pmf (k3EdgeEquiv e)) =
        (1 / 3 : ℝ) * ∑ e : GraphEdge K3, binaryEntropy (P.pmf (k3EdgeEquiv e)) +
        ∑ e : GraphEdge K3, (Q.pmf e - (1 / 3 : ℝ)) * binaryEntropy (P.pmf (k3EdgeEquiv e)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ => by ring
    have hsqrt_mono : Real.sqrt ((Real.log 2 / 2) * (Real.logb 2 3 - shannonEntropy Q)) ≤
        Real.sqrt ((Real.log 2 / 2) * (Real.logb 2 3 - r.2)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    dsimp only [g]
    linarith [hr.2.2.1, hI1_le, hsplit, hconc_h2, hdiff_le, htv_le, hsqrt_mono]
  -- Therefore `closure (macMaxErrorRegion W) ⊆ macOperationalRegion W = macSingleLetterRegion W ⊆ B`
  have hsub_B : closure (macMaxErrorRegion W) ⊆ B := by
    refine (closure_macMaxErrorRegion_subset_macOperationalRegion W).trans ?_
    rw [mac_capacity_theorem W]
    unfold macSingleLetterRegion
    refine closure_minimal ?_ hB_closed
    refine convexHull_min ?_ hB_convex
    rintro p hp
    simp only [Set.mem_iUnion] at hp
    obtain ⟨P, Q, hPQ⟩ := hp
    exact hpent P Q hPQ
  -- Evaluate at `R₂ = log₂ 3`
  refine csSup_le ⟨0, le_rfl, h0_cl⟩ ?_
  rintro R₁ ⟨_, hcl⟩
  have hmem := hsub_B hcl
  have h2 := hmem.2
  rw [hR₂] at h2
  simpa [g] using h2

end K3Separation

run_cmd do
  for result in #[``edgePartitionMac_full_controller_rate, ``edgePartitionMac_closure_corner_lim] do
    for ax in ← Lean.collectAxioms result do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{result} depends on non-standard axiom {ax}"

end InfoTheory.PaperProofs.MacMaxErrorSwitching
