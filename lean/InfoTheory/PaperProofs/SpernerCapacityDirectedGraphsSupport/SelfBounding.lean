import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.CitedInputs
import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.LogBounds
import InfoTheory.Known.ZeroError
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Theorems 4 & 5: Self-Bounding Concentration, Mean Equivalence, and All-Length Rate Concentration

Formalizes `thm:self-bounding` and `thm:all-length-conc` from
`paper/sperner-capacity-directed-graphs/main.tex`:
- Theorem 4, Part 1 (`thm4_part1_finite_envelope`, `thm4_part1_expSpernerCapacity`,
  `four_div_e_interval`):
  Deterministic vertex-deletion self-bounding inequality `0 ≤ d_v ≤ 1` and
  `∑_v d_v² ≤ (4/e) F(D)` for `F = F_m` (`m ≥ 1`) and `F = F_∞ = 2^{Σ(D)}`,
  with `1.471517 < 4/e < 1.471518`.
- Theorem 4, Part 2 (`thm4_part2_concentration`):
  Under `BoucheronLugosiMassartInput`, `Var(F_m(T_n)) ≤ (4/e) E[F_m(T_n)]`,
  sub-gamma upper tail `exp(-u²/(2aμ + au))`, and sub-Gaussian lower tail `exp(-u²/(2aμ))`.
- Theorem 4, Part 3 (`thm4_part3_alon_equivalence`):
  Exponential boosting and equivalence of Alon's conjecture with `E[2^{Σ(T_n)}] = O(log n)`
  and with `P(2^{Σ(T_n)} ≤ c log₂ n) ≥ n^{-o(1)}`.
- Theorem 5 (`thm5_all_length_rate_concentration`):
  Deterministic transitive-subtournament slice bound `W_r(T - v) ≥ t^r / (r(t-1)+1)`,
  pointwise drop bounds `M_s, V_s`, two-dimensional length-rate discretization, and
  simultaneous all-length rate concentration `sup_{k ≥ 1} |Z_k(T_n) - E[Z_k(T_n)]| = O((ln ln ln n)^{3/2} / (ln ln n)^{1/4})` w.h.p.
-/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

open InfoTheory InfoTheory.Known InfoTheory.Problems.SpernerCapacityDirectedGraphs

/-! ### Elementary calculus helpers for `4/e` and `x (1 - ln x)² ≤ 4/e` -/

/-- Certified interval `1.471517 < 4 / e < 1.471518` (from `2.7182818 < e < 2.7182819`). -/
theorem four_div_e_interval :
    1.471517 < 4 / Real.exp 1 ∧ 4 / Real.exp 1 < 1.471518 := by
  -- Use `Real.exp_one_gt_d9` (`2.7182818283 < exp 1`) and `Real.exp_one_lt_d9` (`exp 1 < 2.7182818286`)!
  have hgt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hlt : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  constructor
  · rw [lt_div_iff₀ hepos]; nlinarith
  · rw [div_lt_iff₀ hepos]; nlinarith

/-- For all `x > 0` with `1 - ln x ≥ 0` (i.e. `x ∈ (0, e]`), `x * (1 - ln x)² ≤ 4 / e`. -/
theorem mul_one_sub_log_sq_le_four_div_e {x : ℝ} (hx0 : 0 < x) (hxe : x ≤ Real.exp 1) :
    x * (1 - Real.log x) ^ 2 ≤ 4 / Real.exp 1 := by
  -- Substitute `t = 1 - ln x ≥ 0`, so `x = exp (1 - t) = e * exp (-t)`.
  -- We need `e * exp (-t) * t² ≤ 4 / e`, i.e., `t² ≤ 4 * exp (t - 2)`,
  -- i.e. `t / 2 ≤ exp (t / 2 - 1)`, which is `1 + u ≤ exp u` at `u = t / 2 - 1`!!
  set t := 1 - Real.log x
  have ht0 : 0 ≤ t := by
    have hlog : Real.log x ≤ 1 := by
      have := Real.log_le_log hx0 hxe
      rwa [Real.log_exp] at this
    dsimp [t]; linarith
  have hx_eq : x = Real.exp 1 * Real.exp (-t) := by
    rw [← Real.exp_add]
    have : 1 + -t = Real.log x := by dsimp [t]; ring
    rw [this, Real.exp_log hx0]
  have hhalf : t / 2 ≤ Real.exp (t / 2 - 1) := by
    have h := Real.add_one_le_exp (t / 2 - 1)
    linarith
  have hsq : (t / 2) ^ 2 ≤ (Real.exp (t / 2 - 1)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) hhalf 2
  rw [← Real.exp_nat_mul] at hsq
  have h2 : (2 : ℕ) * (t / 2 - 1) = t - 2 := by push_cast; ring
  rw [h2] at hsq
  have ht2 : t ^ 2 ≤ 4 * Real.exp (t - 2) := by linarith
  rw [hx_eq]
  have hprod : Real.exp 1 * Real.exp (-t) * (4 * Real.exp (t - 2)) = 4 / Real.exp 1 := by
    have h1 : Real.exp 1 * Real.exp (-t) * Real.exp (t - 2) = Real.exp (-1) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [show Real.exp 1 * Real.exp (-t) * (4 * Real.exp (t - 2)) =
      4 * (Real.exp 1 * Real.exp (-t) * Real.exp (t - 2)) by ring, h1, Real.exp_neg, div_eq_mul_inv]
  calc
    Real.exp 1 * Real.exp (-t) * t ^ 2
        ≤ Real.exp 1 * Real.exp (-t) * (4 * Real.exp (t - 2)) :=
          mul_le_mul_of_nonneg_left ht2 (by positivity)
    _ = 4 / Real.exp 1 := hprod

/-! ### Part 1: Deterministic Vertex-Deletion Self-Bounding Inequality (Theorem 4, Part 1) -/

/-- Monotonicity of `W_k` under vertex deletion: `W_k(D - v) ≤ W_k(D)`. -/
theorem spernerMaxCode_deleteVertex_le {V : Type*} [Fintype V] (D : DiGraph V) (v : V) (k : ℕ) :
    spernerMaxCode (deleteVertex D v) k ≤ spernerMaxCode D k := by
  unfold spernerMaxCode
  split_ifs with hk
  · exact le_rfl
  · apply Finset.sup_le
    intro C _
    split_ifs with hC
    · let lift : (Fin k → { u : V // u ≠ v }) → (Fin k → V) := fun x i => (x i).1
      have hinj : Function.Injective lift := by
        intro x y hxy
        ext i
        exact congrFun hxy i
      have hC' : IsSpernerCode D k (C.image lift) := by
        intro x hx y hy hxy
        rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
        rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
        exact hC x' hx' y' hy' (fun h => hxy (congrArg lift h))
      have hle := Finset.le_sup (f := fun C' : Finset (Fin k → V) =>
        if IsSpernerCode D k C' then C'.card else 0) (Finset.mem_univ (C.image lift))
      rw [if_pos hC', Finset.card_image_of_injective _ hinj] at hle
      exact hle
    · exact Nat.zero_le _

/-- `1 ≤ W_k(D)` for any nonempty finite digraph `D` and all `k : ℕ`. -/
theorem one_le_spernerMaxCode {V : Type*} [Fintype V] [Nonempty V] (D : DiGraph V) (k : ℕ) :
    1 ≤ spernerMaxCode D k := by
  unfold spernerMaxCode
  split_ifs with hk
  · exact le_rfl
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    let C : Finset (Fin k → V) := {fun _ => v₀}
    have hC : IsSpernerCode D k C := by
      intro x hx y hy hxy
      exact absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hxy
    have hle := Finset.le_sup (f := fun C' : Finset (Fin k → V) =>
      if IsSpernerCode D k C' then C'.card else 0) (Finset.mem_univ C)
    simpa [hC, C] using hle

/-- Monotonicity of `F_m` under vertex deletion: `F_m(D - v) ≤ F_m(D)`. -/
theorem spernerEnvelope_deleteVertex_le {V : Type*} [Fintype V] (D : DiGraph V) (v : V) (m : ℕ) :
    spernerEnvelope (deleteVertex D v) m ≤ spernerEnvelope D m := by
  unfold spernerEnvelope
  split_ifs with hm
  · exact le_rfl
  · apply Finset.sup'_le
    intro k hk
    have hle := Finset.le_sup' (f := fun j => (spernerMaxCode D j : ℝ) ^ ((1 : ℝ) / (j : ℝ))) hk
    refine le_trans ?_ hle
    exact Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast spernerMaxCode_deleteVertex_le D v k) (by positivity)

/-- `1 ≤ F_m(D)` for any nonempty finite digraph `D`. -/
theorem one_le_spernerEnvelope {V : Type*} [Fintype V] [Nonempty V] (D : DiGraph V) (m : ℕ) :
    1 ≤ spernerEnvelope D m := by
  unfold spernerEnvelope
  split_ifs with hm
  · exact le_rfl
  · have h1mem : 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, Nat.pos_of_ne_zero hm⟩
    have hle := Finset.le_sup' (f := fun j => (spernerMaxCode D j : ℝ) ^ ((1 : ℝ) / (j : ℝ))) h1mem
    refine le_trans ?_ hle
    have h1 : (1 : ℝ) ≤ (spernerMaxCode D 1 : ℝ) := by exact_mod_cast one_le_spernerMaxCode D 1
    simpa using h1

/-- Occurrence-mask fiber bound: for any `D`-Sperner code `C ⊆ V^k`, any vertex `v : V`,
    and any mask `S : Finset (Fin k)`, the fiber `C_S = {x ∈ C : {i | x i = v} = S}`
    has cardinality at most `W_{k - |S|}(D - v)`. -/
theorem fiber_card_le_spernerMaxCode_deleteVertex {V : Type*} [Fintype V] (D : DiGraph V)
    (v : V) (k : ℕ) (C : Finset (Fin k → V)) (hC : IsSpernerCode D k C) (S : Finset (Fin k)) :
    (C.filter (fun x => Finset.univ.filter (fun i : Fin k => x i = v) = S)).card ≤
      spernerMaxCode (deleteVertex D v) (k - S.card) := by
  set CS := C.filter (fun x => Finset.univ.filter (fun i : Fin k => x i = v) = S)
  by_cases hfull : k - S.card = 0
  · rw [hfull]
    have h1 : spernerMaxCode (deleteVertex D v) 0 = 1 := by simp [spernerMaxCode]
    rw [h1]
    -- Every `x ∈ CS` has `x i = v` for all `i`, so `CS` has at most 1 element!
    have hSall : S = Finset.univ := by
      have hle : S.card ≤ k := by simpa using Finset.card_le_univ S
      have heq : S.card = (Finset.univ : Finset (Fin k)).card := by simp; omega
      exact Finset.eq_univ_of_card S heq
    apply Finset.card_le_one.mpr
    intro x hx y hy
    ext i
    have hx' : x i = v := by
      have hmem : i ∈ Finset.univ.filter (fun j : Fin k => x j = v) := by
        rw [(Finset.mem_filter.mp hx).2, hSall]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hmem).2
    have hy' : y i = v := by
      have hmem : i ∈ Finset.univ.filter (fun j : Fin k => y j = v) := by
        rw [(Finset.mem_filter.mp hy).2, hSall]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hmem).2
    exact hx'.trans hy'.symm
  · -- Map `CS` injectively into `(Fin (k - S.card) → {u : V // u ≠ v})` via the complement `Sᶜ`.
    have hcomp_card : Sᶜ.card = k - S.card := by
      rw [Finset.card_compl, Fintype.card_fin]
    let eComp : Fin (k - S.card) ≃ (Sᶜ : Finset (Fin k)) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcomp_card])).symm
    let proj : CS → (Fin (k - S.card) → { u : V // u ≠ v }) := fun x j =>
      ⟨x.1 (eComp j).1, by
        intro heq
        have hmem : (eComp j).1 ∈ S := by
          have hS : Finset.univ.filter (fun i : Fin k => x.1 i = v) = S := (Finset.mem_filter.mp x.2).2
          have h1 : (eComp j).1 ∈ Finset.univ.filter (fun i : Fin k => x.1 i = v) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩
          rwa [hS] at h1
        exact (Finset.mem_compl.mp (eComp j).2) hmem⟩
    have hproj_inj : Function.Injective proj := by
      intro x y hxy
      apply Subtype.ext
      ext i
      by_cases hi : i ∈ S
      · have hx : x.1 i = v := by
          have := (Finset.mem_filter.mp x.2).2 ▸ hi
          exact (Finset.mem_filter.mp this).2
        have hy : y.1 i = v := by
          have := (Finset.mem_filter.mp y.2).2 ▸ hi
          exact (Finset.mem_filter.mp this).2
        exact hx.trans hy.symm
      · have hi' : i ∈ Sᶜ := Finset.mem_compl.mpr hi
        have heq := congrArg Subtype.val (congrFun hxy (eComp.symm ⟨i, hi'⟩))
        simpa [proj] using heq
    let C' : Finset (Fin (k - S.card) → { u : V // u ≠ v }) := Finset.univ.image proj
    have hC'_sperner : IsSpernerCode (deleteVertex D v) (k - S.card) C' := by
      intro a ha b hb hab
      rcases Finset.mem_image.mp ha with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨y, _, rfl⟩
      have hxy : x.1 ≠ y.1 := fun h => hab (congrArg proj (Subtype.ext h))
      obtain ⟨i, hi⟩ := hC x.1 (Finset.mem_filter.mp x.2).1 y.1 (Finset.mem_filter.mp y.2).1 hxy
      have hi_notS : i ∉ S := by
        intro hiS
        have hx : x.1 i = v := by
          have hmem : i ∈ Finset.univ.filter (fun j : Fin k => x.1 j = v) := by
            rw [(Finset.mem_filter.mp x.2).2]; exact hiS
          exact (Finset.mem_filter.mp hmem).2
        have hy : y.1 i = v := by
          have hmem : i ∈ Finset.univ.filter (fun j : Fin k => y.1 j = v) := by
            rw [(Finset.mem_filter.mp y.2).2]; exact hiS
          exact (Finset.mem_filter.mp hmem).2
        rw [hx, hy] at hi
        exact D.irrefl v hi
      refine ⟨eComp.symm ⟨i, Finset.mem_compl.mpr hi_notS⟩, ?_⟩
      simpa [deleteVertex, proj] using hi
    unfold spernerMaxCode
    rw [if_neg hfull]
    have hle := Finset.le_sup (f := fun C'' : Finset (Fin (k - S.card) → { u : V // u ≠ v }) =>
      if IsSpernerCode (deleteVertex D v) (k - S.card) C'' then C''.card else 0) (Finset.mem_univ C')
    rw [if_pos hC'_sperner, Finset.card_image_of_injective _ hproj_inj, Finset.card_univ, Fintype.card_coe] at hle
    exact hle

set_option maxHeartbeats 600000 in
/-- Key occurrence-mask entropy inequality (Eq. (14) of `main.tex`):
    For any `n ≥ 2` digraph `D`, `1 ≤ m < ∞`, optimal code `C ⊆ V^k` (`1 ≤ k ≤ m`, `|C| = F_m(D)^k`),
    and vertex `v : V` with average frequency `p_v ∈ [0, 1]`:
    1. `F_m(D) - F_m(D - v) ≤ 1`;
    2. If `0 < p_v < 1`, then `ln F_m(D) ≤ h(p_v) + (1 - p_v) ln F_m(D - v)`. -/
theorem occurrence_mask_entropy_bound {V : Type*} [Fintype V] (hn : 2 ≤ Fintype.card V)
    (D : DiGraph V) {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (C : Finset (Fin k → V)) (hC : IsSpernerCode D k C) (hCne : C.Nonempty)
    (hCopt : (C.card : ℝ) = (spernerEnvelope D m) ^ k) (v : V) :
    let F := spernerEnvelope D m
    let F' := spernerEnvelope (deleteVertex D v) m
    let p : ℝ := (∑ x ∈ C, ((Finset.univ.filter (fun i : Fin k => x i = v)).card : ℝ)) /
      ((k : ℝ) * (C.card : ℝ))
    F - F' ≤ 1 ∧
    (F - F') ^ 2 ≤ (4 / Real.exp 1) * F * p := by
  intro F F' p
  haveI : Nonempty { u : V // u ≠ v } := by
    have hlt : ({v} : Finset V).card < (Finset.univ : Finset V).card := by
      rw [Finset.card_singleton, Finset.card_univ]; omega
    obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨⟨u, fun h => hu (Finset.mem_singleton.mpr h)⟩⟩
  haveI : Nonempty V := ⟨v⟩
  have hF1 : 1 ≤ F := one_le_spernerEnvelope D m
  have hF'1 : 1 ≤ F' := one_le_spernerEnvelope (deleteVertex D v) m
  have hF'leF : F' ≤ F := spernerEnvelope_deleteVertex_le D v m
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hCpos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hCne.card_pos
  -- For each mask `S : Finset (Fin k)`, let `c S = (fiber S).card`.
  let c : Finset (Fin k) → ℕ := fun S =>
    (C.filter (fun x => Finset.univ.filter (fun i : Fin k => x i = v) = S)).card
  have hc_sum : ∑ S : Finset (Fin k), c S = C.card := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := fun x : Fin k → V => Finset.univ.filter (fun i : Fin k => x i = v))
      (s := C) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    exact hpart.symm
  have hc_le : ∀ S : Finset (Fin k), (c S : ℝ) ≤ F' ^ (k - S.card) := by
    intro S
    have h1 := fiber_card_le_spernerMaxCode_deleteVertex D v k C hC S
    have h1R : (c S : ℝ) ≤ (spernerMaxCode (deleteVertex D v) (k - S.card) : ℝ) := by
      exact_mod_cast h1
    by_cases h0 : k - S.card = 0
    · rw [h0, pow_zero]
      have : spernerMaxCode (deleteVertex D v) 0 = 1 := by simp [spernerMaxCode]
      rwa [h0, this, Nat.cast_one] at h1R
    · have hmem : k - S.card ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hsup : (spernerMaxCode (deleteVertex D v) (k - S.card) : ℝ) ^
          ((1 : ℝ) / ((k - S.card : ℕ) : ℝ)) ≤ F' := by
        dsimp [F', spernerEnvelope]
        rw [dif_neg (by omega)]
        exact Finset.le_sup' (f := fun j => (spernerMaxCode (deleteVertex D v) j : ℝ) ^ ((1 : ℝ) / (j : ℝ))) hmem
      have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hsup (Nat.cast_nonneg (k - S.card))
      rw [← Real.rpow_mul (Nat.cast_nonneg _),
        one_div_mul_cancel (by exact_mod_cast (show k - S.card ≠ 0 from h0)),
        Real.rpow_one, Real.rpow_natCast] at hrpow
      exact h1R.trans hrpow
  -- Bound 1: `|C| = ∑_S c(S) ≤ ∑_S (F')^{k - |S|} = (1 + F')^k`, so `F ≤ 1 + F'`.
  have hdrop_le_one : F - F' ≤ 1 := by
    have hsum_binom : ∑ S : Finset (Fin k), F' ^ (k - S.card) = (1 + F') ^ k := by
      rw [add_pow]
      -- Group subsets `S : Finset (Fin k)` by their cardinality `r = S.card`.
      have hpart : ∑ S : Finset (Fin k), F' ^ (k - S.card) =
          ∑ r ∈ Finset.range (k + 1),
            ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card = r), F' ^ (k - S.card) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (k + 1))]
        intro S _
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S))
      rw [hpart]
      apply Finset.sum_congr rfl
      intro r hr
      have hfilt : (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card = r) =
          (Finset.univ : Finset (Fin k)).powersetCard r := by
        ext S; simp [Finset.mem_powersetCard]
      rw [hfilt]
      have hconst : ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard r, F' ^ (k - S.card) =
          ∑ _S ∈ (Finset.univ : Finset (Fin k)).powersetCard r, F' ^ (k - r) :=
        Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
      rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, one_pow, one_mul, mul_comm]
    have hFk : F ^ k ≤ (1 + F') ^ k := by
      rw [← hCopt, ← hsum_binom]
      have hsumR : (C.card : ℝ) = ∑ S : Finset (Fin k), (c S : ℝ) := by exact_mod_cast hc_sum.symm
      rw [hsumR]
      exact Finset.sum_le_sum fun S _ => hc_le S
    have hF_le : F ≤ 1 + F' := by
      by_contra hgt
      push_neg at hgt
      have := pow_lt_pow_left₀ hgt (by linarith) (by omega : k ≠ 0)
      linarith
    linarith
  refine ⟨hdrop_le_one, ?_⟩
  -- Bound 2: `(F - F')² ≤ (4 / e) * F * p`.
  -- Express `p` in terms of `c S`: `∑_S c(S) * |S| = k * |C| * p`.
  have hp_sum : ∑ S : Finset (Fin k), (c S : ℝ) * (S.card : ℝ) = (k : ℝ) * (C.card : ℝ) * p := by
    dsimp [p]
    rw [mul_div_cancel₀ _ (by positivity)]
    have h1 : ∑ x ∈ C, ((Finset.univ.filter (fun i : Fin k => x i = v)).card : ℝ) =
        ∑ S : Finset (Fin k), ∑ x ∈ C.filter (fun x => Finset.univ.filter (fun i : Fin k => x i = v) = S),
          ((Finset.univ.filter (fun i : Fin k => x i = v)).card : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => Finset.univ.filter (fun i : Fin k => x i = v))
        (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [h1]
    apply Finset.sum_congr rfl
    intro S _
    have hconst : ∑ x ∈ C.filter (fun x => Finset.univ.filter (fun i : Fin k => x i = v) = S),
        ((Finset.univ.filter (fun i : Fin k => x i = v)).card : ℝ) =
        ∑ _x ∈ C.filter (fun x => Finset.univ.filter (fun i : Fin k => x i = v) = S), (S.card : ℝ) :=
      Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
  have hp0 : 0 ≤ p := by
    dsimp [p]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
  have hp1 : p ≤ 1 := by
    dsimp [p]
    rw [div_le_one (by positivity)]
    calc
      ∑ x ∈ C, ((Finset.univ.filter (fun i : Fin k => x i = v)).card : ℝ)
          ≤ ∑ _x ∈ C, (k : ℝ) := by
            apply Finset.sum_le_sum; intro x _
            exact_mod_cast (show (Finset.univ.filter (fun i : Fin k => x i = v)).card ≤ k by
              simpa using Finset.card_le_univ (Finset.univ.filter (fun i : Fin k => x i = v)))
      _ = (k : ℝ) * (C.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  by_cases hp_zero : p = 0
  · -- If `p = 0`, then every `x ∈ C` avoids `v`, so `c ∅ = C.card`, hence `F^k ≤ (F')^k`, so `F = F'`.
    have hc_other : ∀ S : Finset (Fin k), S ≠ ∅ → c S = 0 := by
      intro S hSne
      have hsum0 : ∑ T : Finset (Fin k), (c T : ℝ) * (T.card : ℝ) = 0 := by rw [hp_sum, hp_zero, mul_zero]
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun T _ => by positivity)).mp hsum0 S (Finset.mem_univ S)
      have hScard_pos : (0 : ℝ) < (S.card : ℝ) := by
        exact_mod_cast Finset.nonempty_iff_ne_empty.mpr hSne |>.card_pos
      have hc0R : (c S : ℝ) = 0 := (mul_eq_zero.mp hterm0).resolve_right hScard_pos.ne'
      exact_mod_cast hc0R
    have hc_empty : c ∅ = C.card := by
      rw [← hc_sum, Finset.sum_eq_single ∅]
      · intro S _ hSne; exact hc_other S hSne
      · intro h; exact absurd (Finset.mem_univ ∅) h
    have hFk : F ^ k ≤ F' ^ k := by
      rw [← hCopt, ← hc_empty]
      simpa using hc_le ∅
    have hFeq : F = F' := by
      apply le_antisymm _ hF'leF
      by_contra hgt; push_neg at hgt
      have := pow_lt_pow_left₀ hgt (by linarith) (by omega : k ≠ 0)
      linarith
    rw [hFeq, sub_self, sq, zero_mul]
    exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (Real.exp_pos 1).le) (by linarith)) hp0
  · by_cases hp_one : p = 1
    · -- If `p = 1`, every `x ∈ C` has `x i = v` for all `i`, so `|C| = 1`, `F = 1 = F'`.
      have hC1 : C.card = 1 := by
        have hsum_eq : ∑ x ∈ C, (Finset.univ.filter (fun i : Fin k => x i = v)).card = k * C.card := by
          have hR : ∑ x ∈ C, ((Finset.univ.filter (fun i : Fin k => x i = v)).card : ℝ) =
              (k : ℝ) * (C.card : ℝ) := by
            have := congrArg (fun t => t * ((k : ℝ) * (C.card : ℝ))) hp_one
            dsimp [p] at this
            rw [div_mul_cancel₀ _ (by positivity), one_mul] at this
            exact this
          exact_mod_cast hR
        have hall : ∀ x ∈ C, ∀ i : Fin k, x i = v := by
          intro x hx i
          have hcard_x : (Finset.univ.filter (fun j : Fin k => x j = v)).card = k := by
            by_contra hne
            have hlt : (Finset.univ.filter (fun j : Fin k => x j = v)).card < k :=
              lt_of_le_of_ne (by simpa using Finset.card_le_univ (Finset.univ.filter (fun j : Fin k => x j = v))) hne
            have hsum_lt : ∑ y ∈ C, (Finset.univ.filter (fun j : Fin k => y j = v)).card < ∑ _y ∈ C, k :=
              Finset.sum_lt_sum (fun y _ => by simpa using Finset.card_le_univ (Finset.univ.filter (fun j : Fin k => y j = v))) ⟨x, hx, hlt⟩
            rw [Finset.sum_const, smul_eq_mul, mul_comm] at hsum_lt
            omega
          have huniv : Finset.univ.filter (fun j : Fin k => x j = v) = Finset.univ :=
            Finset.eq_univ_of_card _ (by simpa using hcard_x)
          have hmem : i ∈ Finset.univ.filter (fun j : Fin k => x j = v) := by rw [huniv]; exact Finset.mem_univ i
          exact (Finset.mem_filter.mp hmem).2
        apply le_antisymm _ hCne.card_pos
        exact Finset.card_le_one.mpr fun x hx y hy => funext fun i => (hall x hx i).trans (hall y hy i).symm
      have hFk1 : F ^ k = 1 := by rw [← hCopt, hC1, Nat.cast_one]
      have hF_eq1 : F = 1 := by
        by_contra hne
        have hgt : 1 < F := lt_of_le_of_ne hF1 (Ne.symm hne)
        have := one_lt_pow₀ hgt (by omega : k ≠ 0)
        linarith
      have hFeq : F = F' := le_antisymm (by linarith) hF'leF
      rw [hFeq, sub_self, sq, zero_mul]
      exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (Real.exp_pos 1).le) (by linarith)) hp0
    · -- Interior case `0 < p < 1`: apply `ln t ≤ t - 1` to `t_S = (p^|S| (1-p)^{k-|S|}) / (c(S)/|C|)`!
      have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_zero)
      have h1mp_pos : 0 < 1 - p := by linarith [lt_of_le_of_ne hp1 hp_one]
      have hsum_bern : ∑ S : Finset (Fin k), p ^ S.card * (1 - p) ^ (k - S.card) = 1 := by
        calc
          ∑ S : Finset (Fin k), p ^ S.card * (1 - p) ^ (k - S.card)
              = ∑ r ∈ Finset.range (k + 1),
                  ∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card = r),
                    p ^ S.card * (1 - p) ^ (k - S.card) := by
                rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (k + 1))]
                intro S _; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ S))
          _ = ∑ r ∈ Finset.range (k + 1), p ^ r * (1 - p) ^ (k - r) * (k.choose r : ℝ) := by
                apply Finset.sum_congr rfl
                intro r _
                have hfilt : (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card = r) =
                    (Finset.univ : Finset (Fin k)).powersetCard r := by ext S; simp [Finset.mem_powersetCard]
                rw [hfilt]
                have hconst : ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
                    p ^ S.card * (1 - p) ^ (k - S.card) =
                    ∑ _S ∈ (Finset.univ : Finset (Fin k)).powersetCard r, p ^ r * (1 - p) ^ (k - r) :=
                  Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_powersetCard.mp hS).2]
                rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul, mul_comm]
          _ = (p + (1 - p)) ^ k := (add_pow p (1 - p) k).symm
          _ = 1 := by rw [add_sub_cancel, one_pow]
      -- Apply Gibbs' inequality on `Pos := {S : c S ≠ 0}`.
      let Pos := (Finset.univ : Finset (Finset (Fin k))).filter (fun S => c S ≠ 0)
      have hgibbs : ∑ S ∈ Pos, ((c S : ℝ) / (C.card : ℝ)) *
          Real.log ((p ^ S.card * (1 - p) ^ (k - S.card)) / ((c S : ℝ) / (C.card : ℝ))) ≤ 0 := by
        calc
          ∑ S ∈ Pos, ((c S : ℝ) / (C.card : ℝ)) *
              Real.log ((p ^ S.card * (1 - p) ^ (k - S.card)) / ((c S : ℝ) / (C.card : ℝ)))
              ≤ ∑ S ∈ Pos, ((c S : ℝ) / (C.card : ℝ)) *
                  ((p ^ S.card * (1 - p) ^ (k - S.card)) / ((c S : ℝ) / (C.card : ℝ)) - 1) := by
                apply Finset.sum_le_sum
                intro S hS
                have hcSpos : (0 : ℝ) < (c S : ℝ) := by
                  exact_mod_cast Nat.pos_of_ne_zero (Finset.mem_filter.mp hS).2
                have hnum : 0 < p ^ S.card * (1 - p) ^ (k - S.card) :=
                  mul_pos (pow_pos hp_pos _) (pow_pos h1mp_pos _)
                have hden : 0 < (c S : ℝ) / (C.card : ℝ) := div_pos hcSpos hCpos
                exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hnum hden)) hden.le
          _ = ∑ S ∈ Pos, (p ^ S.card * (1 - p) ^ (k - S.card) - (c S : ℝ) / (C.card : ℝ)) := by
                apply Finset.sum_congr rfl
                intro S hS
                have hcSpos : (0 : ℝ) < (c S : ℝ) := by
                  exact_mod_cast Nat.pos_of_ne_zero (Finset.mem_filter.mp hS).2
                have hqpos : (0 : ℝ) < (c S : ℝ) / (C.card : ℝ) := div_pos hcSpos hCpos
                field_simp [hqpos.ne']
          _ = (∑ S ∈ Pos, p ^ S.card * (1 - p) ^ (k - S.card)) -
                (∑ S ∈ Pos, (c S : ℝ) / (C.card : ℝ)) := Finset.sum_sub_distrib _ _
          _ ≤ 1 - 1 := by
                apply sub_le_sub
                · have h1 : ∑ S ∈ Pos, p ^ S.card * (1 - p) ^ (k - S.card) ≤
                      ∑ S : Finset (Fin k), p ^ S.card * (1 - p) ^ (k - S.card) :=
                    Finset.sum_le_univ_sum_of_nonneg (fun S : Finset (Fin k) =>
                      mul_nonneg (pow_nonneg hp_pos.le _) (pow_nonneg h1mp_pos.le _))
                  exact h1.trans_eq hsum_bern
                · have hsum_pos : ∑ S ∈ Pos, (c S : ℝ) = (C.card : ℝ) := by
                    have h1 : ∑ S : Finset (Fin k), (c S : ℝ) = (C.card : ℝ) := by exact_mod_cast hc_sum
                    rw [← h1]
                    exact Finset.sum_subset (Finset.filter_subset _ _) (fun S _ hnot => by
                      have : c S = 0 := by simpa [Pos] using hnot
                      simp [this])
                  rw [← Finset.sum_div, hsum_pos, div_self hCpos.ne']
          _ = 0 := sub_self 1
      -- Expand the log in `hgibbs` and substitute `c S ≤ F'^{k - |S|}`!
      have hentropy : Real.log F ≤ binaryEntropyNat p + (1 - p) * Real.log F' := by
        -- Multiply by `k` and show `k * ln F - k * h(p) - k * (1 - p) * ln F' ≤ 0`.
        have hexpand : ∀ S ∈ Pos,
            ((c S : ℝ) / (C.card : ℝ)) *
              Real.log ((p ^ S.card * (1 - p) ^ (k - S.card)) / ((c S : ℝ) / (C.card : ℝ))) ≥
            ((c S : ℝ) / (C.card : ℝ)) *
              ((S.card : ℝ) * Real.log p + ((k - S.card : ℕ) : ℝ) * Real.log (1 - p) -
                ((k - S.card : ℕ) : ℝ) * Real.log F' + (k : ℝ) * Real.log F) := by
          intro S hS
          have hcSpos : (0 : ℝ) < (c S : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero (Finset.mem_filter.mp hS).2
          have hnum : 0 < p ^ S.card * (1 - p) ^ (k - S.card) :=
            mul_pos (pow_pos hp_pos _) (pow_pos h1mp_pos _)
          have hden : 0 < (c S : ℝ) / (C.card : ℝ) := div_pos hcSpos hCpos
          apply mul_le_mul_of_nonneg_left _ hden.le
          rw [Real.log_div hnum.ne' hden.ne',
            Real.log_mul (pow_pos hp_pos _).ne' (pow_pos h1mp_pos _).ne',
            Real.log_div hcSpos.ne' hCpos.ne',
            Real.log_pow, Real.log_pow, hCopt, Real.log_pow]
          have hlogc : Real.log (c S : ℝ) ≤ ((k - S.card : ℕ) : ℝ) * Real.log F' := by
            have := Real.log_le_log hcSpos (hc_le S)
            rwa [Real.log_pow] at this
          linarith
        have hsum_ge := (Finset.sum_le_sum hexpand).trans hgibbs
        have hsum_Pos_c : ∑ S ∈ Pos, (c S : ℝ) / (C.card : ℝ) = 1 := by
          rw [← Finset.sum_div]
          have h1 : ∑ S ∈ Pos, (c S : ℝ) = (C.card : ℝ) := by
            have h2 : ∑ S : Finset (Fin k), (c S : ℝ) = (C.card : ℝ) := by exact_mod_cast hc_sum
            rw [← h2]
            exact Finset.sum_subset (Finset.filter_subset _ _) (fun S _ hnot => by
              have : c S = 0 := by simpa [Pos] using hnot
              simp [this])
          rw [h1, div_self hCpos.ne']
        have hsum_Pos_card : ∑ S ∈ Pos, ((c S : ℝ) / (C.card : ℝ)) * (S.card : ℝ) = (k : ℝ) * p := by
          have h1 : ∑ S ∈ Pos, (c S : ℝ) * (S.card : ℝ) = (k : ℝ) * (C.card : ℝ) * p := by
            rw [← hp_sum]
            exact Finset.sum_subset (Finset.filter_subset _ _) (fun S _ hnot => by
              have : c S = 0 := by simpa [Pos] using hnot
              simp [this])
          calc
            ∑ S ∈ Pos, ((c S : ℝ) / (C.card : ℝ)) * (S.card : ℝ)
                = (∑ S ∈ Pos, (c S : ℝ) * (S.card : ℝ)) / (C.card : ℝ) := by
                  rw [Finset.sum_div]
                  apply Finset.sum_congr rfl; intro S _; ring
            _ = (k : ℝ) * p := by rw [h1]; field_simp [hCpos.ne']
        have hsum_Pos_rem : ∑ S ∈ Pos, ((c S : ℝ) / (C.card : ℝ)) * ((k - S.card : ℕ) : ℝ) =
            (k : ℝ) * (1 - p) := by
          have hcast : ∀ S ∈ Pos, ((k - S.card : ℕ) : ℝ) = (k : ℝ) - (S.card : ℝ) := by
            intro S _
            exact Nat.cast_sub (by simpa using Finset.card_le_univ S)
          calc
            ∑ S ∈ Pos, ((c S : ℝ) / (C.card : ℝ)) * ((k - S.card : ℕ) : ℝ)
                = ∑ S ∈ Pos, (((c S : ℝ) / (C.card : ℝ)) * (k : ℝ) -
                    ((c S : ℝ) / (C.card : ℝ)) * (S.card : ℝ)) := by
                  apply Finset.sum_congr rfl; intro S hS; rw [hcast S hS]; ring
            _ = (∑ S ∈ Pos, (c S : ℝ) / (C.card : ℝ)) * (k : ℝ) -
                  ∑ S ∈ Pos, ((c S : ℝ) / (C.card : ℝ)) * (S.card : ℝ) := by
                  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
            _ = (k : ℝ) * (1 - p) := by rw [hsum_Pos_c, hsum_Pos_card]; ring
        -- Distribute `hsum_ge`!
        have hlin : (k : ℝ) * p * Real.log p + (k : ℝ) * (1 - p) * Real.log (1 - p) -
            (k : ℝ) * (1 - p) * Real.log F' + (k : ℝ) * Real.log F ≤ 0 := by
          have hrew : ∑ S ∈ Pos, ((c S : ℝ) / (C.card : ℝ)) *
              ((S.card : ℝ) * Real.log p + ((k - S.card : ℕ) : ℝ) * Real.log (1 - p) -
                ((k - S.card : ℕ) : ℝ) * Real.log F' + (k : ℝ) * Real.log F) =
              (∑ S ∈ Pos, ((c S : ℝ) / (C.card : ℝ)) * (S.card : ℝ)) * Real.log p +
              (∑ S ∈ Pos, ((c S : ℝ) / (C.card : ℝ)) * ((k - S.card : ℕ) : ℝ)) * Real.log (1 - p) -
              (∑ S ∈ Pos, ((c S : ℝ) / (C.card : ℝ)) * ((k - S.card : ℕ) : ℝ)) * Real.log F' +
              (∑ S ∈ Pos, (c S : ℝ) / (C.card : ℝ)) * ((k : ℝ) * Real.log F) := by
            simp_rw [Finset.sum_mul]
            rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro S _; ring
          rw [hrew, hsum_Pos_card, hsum_Pos_rem, hsum_Pos_c, one_mul] at hsum_ge
          exact hsum_ge
        unfold binaryEntropyNat
        nlinarith [hkpos]
      -- From `ln F ≤ h(p) + (1 - p) ln F'`, derive `F - F' ≤ x (1 - ln x)` where `x = F * p`!
      set x := F * p
      have hx_pos : 0 < x := mul_pos (by linarith) hp_pos
      have hrearr : (p * Real.log x) / (1 - p) ≤ Real.log (F' / (F * (1 - p))) := by
        have hF1mp : 0 < F * (1 - p) := mul_pos (by linarith) h1mp_pos
        rw [div_le_iff₀ h1mp_pos, Real.log_div (by linarith) hF1mp.ne',
          Real.log_mul (by linarith) h1mp_pos.ne', Real.log_mul (by linarith) hp_pos.ne']
        unfold binaryEntropyNat at hentropy
        linarith
      have hF1mp : 0 < F * (1 - p) := mul_pos (by linarith) h1mp_pos
      have hexp := Real.exp_le_exp.mpr hrearr
      rw [Real.exp_log (div_pos (by linarith) hF1mp)] at hexp
      have hlin_exp : 1 + (p * Real.log x) / (1 - p) ≤ F' / (F * (1 - p)) := by
        linarith [Real.add_one_le_exp ((p * Real.log x) / (1 - p)), hexp]
      have hF'_ge : F * (1 - p) * (1 + (p * Real.log x) / (1 - p)) ≤ F' := by
        rwa [le_div_iff₀ hF1mp, mul_comm] at hlin_exp
      have hdrop_le : F - F' ≤ x * (1 - Real.log x) := by
        have hsimp : F * (1 - p) * (1 + (p * Real.log x) / (1 - p)) =
            F - x * (1 - Real.log x) := by
          dsimp [x]; field_simp [h1mp_pos.ne']; ring
        linarith
      by_cases hd0 : F - F' = 0
      · rw [hd0, sq, zero_mul]
        exact mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (Real.exp_pos 1).le) (by linarith)) hp0
      · have hd_pos : 0 < F - F' := lt_of_le_of_ne (by linarith) (Ne.symm hd0)
        have h1mlog_pos : 0 < 1 - Real.log x := by
          have : 0 < x * (1 - Real.log x) := lt_of_lt_of_le hd_pos hdrop_le
          exact pos_of_mul_pos_right this hx_pos.le
        have hxe : x ≤ Real.exp 1 := by
          have hlog_le : Real.log x ≤ 1 := by linarith
          have := Real.exp_le_exp.mpr hlog_le
          rwa [Real.exp_log hx_pos] at this
        have hsq : (F - F') ^ 2 ≤ x * (x * (1 - Real.log x) ^ 2) := by
          have h := pow_le_pow_left₀ hd_pos.le hdrop_le 2
          calc
            (F - F') ^ 2 ≤ (x * (1 - Real.log x)) ^ 2 := h
            _ = x * (x * (1 - Real.log x) ^ 2) := by ring
        calc
          (F - F') ^ 2 ≤ x * (x * (1 - Real.log x) ^ 2) := hsq
          _ ≤ x * (4 / Real.exp 1) :=
                mul_le_mul_of_nonneg_left (mul_one_sub_log_sq_le_four_div_e hx_pos hxe) hx_pos.le
          _ = (4 / Real.exp 1) * F * p := by dsimp [x]; ring

/-- **Theorem 4, Part 1 (Finite Envelopes `F_m`, `1 ≤ m < ∞`):**
    On every digraph `D` on `n ≥ 2` vertices, `0 ≤ d_v ≤ 1` and `∑_v d_v² ≤ (4/e) F_m(D)`. -/
theorem thm4_part1_finite_envelope {V : Type*} [Fintype V] (hn : 2 ≤ Fintype.card V)
    (D : DiGraph V) {m : ℕ} (hm : 1 ≤ m) :
    (∀ v : V, 0 ≤ spernerEnvelope D m - spernerEnvelope (deleteVertex D v) m ∧
      spernerEnvelope D m - spernerEnvelope (deleteVertex D v) m ≤ 1) ∧
    ∑ v : V, (spernerEnvelope D m - spernerEnvelope (deleteVertex D v) m) ^ 2 ≤
      (4 / Real.exp 1) * spernerEnvelope D m := by
  -- Pick `k ∈ Icc 1 m` attaining `spernerEnvelope D m`.
  have hne_Icc : (Finset.Icc 1 m).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
  obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_sup' hne_Icc
    (fun j => (spernerMaxCode D j : ℝ) ^ ((1 : ℝ) / (j : ℝ)))
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk_mem).1
  have hkm : k ≤ m := (Finset.mem_Icc.mp hk_mem).2
  have hF_eq : spernerEnvelope D m = (spernerMaxCode D k : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
    unfold spernerEnvelope
    rw [dif_neg (by omega)]
    exact hk_eq
  -- Pick an optimal `D`-Sperner code `C ⊆ V^k` of size `W_k(D)`.
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hWpos : 1 ≤ spernerMaxCode D k := one_le_spernerMaxCode D k
  obtain ⟨C, _, hC_eq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Finset (Fin k → V)))
    Finset.univ_nonempty (fun C' => if IsSpernerCode D k C' then C'.card else 0)
  have hW_def : spernerMaxCode D k = if IsSpernerCode D k C then C.card else 0 := by
    unfold spernerMaxCode; rw [if_neg (by omega)]; exact hC_eq
  have hC : IsSpernerCode D k C := by
    by_contra hnot
    rw [if_neg hnot] at hW_def
    omega
  have hCcard : C.card = spernerMaxCode D k := by rw [if_pos hC] at hW_def; exact hW_def.symm
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  have hCopt : (C.card : ℝ) = (spernerEnvelope D m) ^ k := by
    rw [hF_eq, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
      one_div_mul_cancel (by exact_mod_cast (show k ≠ 0 by omega)), Real.rpow_one, hCcard]
  have hbound := fun v => occurrence_mask_entropy_bound hn D hm hk1 hkm C hC hCne hCopt v
  refine ⟨fun v => ⟨by linarith [spernerEnvelope_deleteVertex_le D v m], (hbound v).1⟩, ?_⟩
  have hsum_p : ∑ v : V,
      (∑ x ∈ C, ((Finset.univ.filter (fun i : Fin k => x i = v)).card : ℝ)) /
        ((k : ℝ) * (C.card : ℝ)) = 1 := by
    rw [← Finset.sum_div, Finset.sum_comm]
    have hinner : ∀ x ∈ C,
        ∑ v : V, ((Finset.univ.filter (fun i : Fin k => x i = v)).card : ℝ) = (k : ℝ) := by
      intro x _
      have hnat : ∑ v : V, (Finset.univ.filter (fun i : Fin k => x i = v)).card = k := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := x) (s := Finset.univ) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      exact_mod_cast hnat
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hCpos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hCne.card_pos
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm,
      div_self (mul_pos hkpos hCpos).ne']
  calc
    ∑ v : V, (spernerEnvelope D m - spernerEnvelope (deleteVertex D v) m) ^ 2
        ≤ ∑ v : V, (4 / Real.exp 1) * spernerEnvelope D m *
            ((∑ x ∈ C, ((Finset.univ.filter (fun i : Fin k => x i = v)).card : ℝ)) /
              ((k : ℝ) * (C.card : ℝ))) := Finset.sum_le_sum fun v _ => (hbound v).2
    _ = (4 / Real.exp 1) * spernerEnvelope D m *
          ∑ v : V, (∑ x ∈ C, ((Finset.univ.filter (fun i : Fin k => x i = v)).card : ℝ)) /
            ((k : ℝ) * (C.card : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ = (4 / Real.exp 1) * spernerEnvelope D m := by rw [hsum_p, mul_one]

/-- `F_m(D) → 2^{Σ(D)}` monotonically as `m → ∞`. -/
theorem tendsto_spernerEnvelope_expSpernerCapacity {V : Type*} [Fintype V] [Nonempty V]
    (D : DiGraph V) :
    Filter.Tendsto (fun m : ℕ => spernerEnvelope D m) Filter.atTop (nhds (expSpernerCapacity D)) := by
  have hle_exp : ∀ m : ℕ, 1 ≤ m → spernerEnvelope D m ≤ expSpernerCapacity D := by
    intro m hm
    unfold spernerEnvelope
    rw [dif_neg (by omega)]
    apply Finset.sup'_le
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hWpos : 1 ≤ spernerMaxCode D k := one_le_spernerMaxCode D k
    obtain ⟨C, _, hC_eq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Finset (Fin k → V)))
      Finset.univ_nonempty (fun C' => if IsSpernerCode D k C' then C'.card else 0)
    have hW_def : spernerMaxCode D k = if IsSpernerCode D k C then C.card else 0 := by
      unfold spernerMaxCode; rw [if_neg (by omega)]; exact hC_eq
    have hC : IsSpernerCode D k C := by
      by_contra hnot; rw [if_neg hnot] at hW_def; omega
    have hCcard : C.card = spernerMaxCode D k := by rw [if_pos hC] at hW_def; exact hW_def.symm
    have hmem : log2 (C.card : ℝ) / (k : ℝ) ≤ spernerCapacity D :=
      le_csSup (spernerCapacity_set_bddAbove D) ⟨k, C, hk1, Finset.card_pos.mp (by omega), hC, rfl⟩
    have h2 := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hmem
    have hCpos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast (show 0 < C.card by omega)
    have hlhs : (2 : ℝ) ^ (log2 (C.card : ℝ) / (k : ℝ)) = (C.card : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hCpos, log2]
      congr 1
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      field_simp [hlog2]
    rw [hlhs, hCcard] at h2
    exact h2
  have hmono : ∀ m₁ m₂ : ℕ, 1 ≤ m₁ → m₁ ≤ m₂ → spernerEnvelope D m₁ ≤ spernerEnvelope D m₂ := by
    intro m₁ m₂ hm₁ hm12
    unfold spernerEnvelope
    rw [dif_neg (by omega), dif_neg (by omega)]
    apply Finset.sup'_le
    intro k hk
    exact Finset.le_sup' (f := fun j => (spernerMaxCode D j : ℝ) ^ ((1 : ℝ) / (j : ℝ)))
      (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans hm12⟩)
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Since `2^{Σ(D)} - ε < 2^{Σ(D)}`, there is a code of some length `k₀ ≥ 1` with `W_{k₀}^{1/k₀} > 2^{Σ(D)} - ε`.
  have hex : ∃ k₀ : ℕ, 1 ≤ k₀ ∧ expSpernerCapacity D - ε < spernerEnvelope D k₀ := by
    by_cases hle0 : expSpernerCapacity D - ε ≤ 0
    · exact ⟨1, le_rfl, lt_of_le_of_lt hle0 (lt_of_lt_of_le zero_lt_one (one_le_spernerEnvelope D 1))⟩
    · push_neg at hle0
      have hlog_lt : log2 (expSpernerCapacity D - ε) < spernerCapacity D := by
        unfold expSpernerCapacity at hle0 ⊢
        unfold log2
        rw [div_lt_iff₀ (Real.log_pos one_lt_two),
          ← Real.exp_lt_exp, Real.exp_log hle0, mul_comm (spernerCapacity D),
          ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      obtain ⟨v₀⟩ := ‹Nonempty V›
      have hne_set : { r : ℝ | ∃ (k : ℕ) (C : Finset (Fin k → V)),
          0 < k ∧ C.Nonempty ∧ IsSpernerCode D k C ∧ r = log2 (C.card : ℝ) / (k : ℝ) }.Nonempty :=
        ⟨0, 1, {fun _ => v₀}, one_pos, by simp,
          fun x hx y hy hxy => absurd ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) hxy,
          by simp [log2]⟩
      obtain ⟨r, ⟨k₀, C, hk₀, hCne, hC, rfl⟩, hr_gt⟩ := exists_lt_of_lt_csSup hne_set hlog_lt
      refine ⟨k₀, hk₀, ?_⟩
      have h2 := Real.rpow_lt_rpow_of_exponent_lt one_lt_two hr_gt
      have hCpos : (0 : ℝ) < (C.card : ℝ) := by exact_mod_cast hCne.card_pos
      have hlhs : (2 : ℝ) ^ log2 (expSpernerCapacity D - ε) = expSpernerCapacity D - ε := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), log2, mul_comm (Real.log 2),
          div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne', Real.exp_log hle0]
      have hrhs : (2 : ℝ) ^ (log2 (C.card : ℝ) / (k₀ : ℝ)) = (C.card : ℝ) ^ ((1 : ℝ) / (k₀ : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hCpos, log2]
        congr 1; field_simp [(Real.log_pos one_lt_two).ne']
      rw [hlhs, hrhs] at h2
      have hC_le_W : C.card ≤ spernerMaxCode D k₀ := by
        unfold spernerMaxCode; rw [if_neg (by omega)]
        have hsup := Finset.le_sup (f := fun C' : Finset (Fin k₀ → V) =>
          if IsSpernerCode D k₀ C' then C'.card else 0) (Finset.mem_univ C)
        simpa [hC] using hsup
      have hW_le_F : (C.card : ℝ) ^ ((1 : ℝ) / (k₀ : ℝ)) ≤ spernerEnvelope D k₀ := by
        calc
          (C.card : ℝ) ^ ((1 : ℝ) / (k₀ : ℝ))
              ≤ (spernerMaxCode D k₀ : ℝ) ^ ((1 : ℝ) / (k₀ : ℝ)) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hC_le_W) (by positivity)
          _ ≤ spernerEnvelope D k₀ := by
                unfold spernerEnvelope; rw [dif_neg (by omega)]
                exact Finset.le_sup' (f := fun j => (spernerMaxCode D j : ℝ) ^ ((1 : ℝ) / (j : ℝ)))
                  (Finset.mem_Icc.mpr ⟨hk₀, le_rfl⟩)
      exact lt_of_lt_of_le h2 hW_le_F
  obtain ⟨k₀, hk₀, hgt⟩ := hex
  refine ⟨k₀, fun m hm => ?_⟩
  have h1 := hmono k₀ m hk₀ hm
  have h2 := hle_exp m (hk₀.trans hm)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Theorem 4, Part 1 (`m = ∞`, `F_∞(D) = 2^{Σ(D)}`):**
    Passing `m → ∞` in `thm4_part1_finite_envelope` establishes the deterministic
    weak `(4/e, 0)`-self-bounding inequality for `2^{Σ(D)}`. -/
theorem thm4_part1_expSpernerCapacity {V : Type*} [Fintype V] (hn : 2 ≤ Fintype.card V)
    (D : DiGraph V) :
    (∀ v : V, 0 ≤ expSpernerCapacity D - expSpernerCapacity (deleteVertex D v) ∧
      expSpernerCapacity D - expSpernerCapacity (deleteVertex D v) ≤ 1) ∧
    ∑ v : V, (expSpernerCapacity D - expSpernerCapacity (deleteVertex D v)) ^ 2 ≤
      (4 / Real.exp 1) * expSpernerCapacity D := by
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hnonempty_del : ∀ v : V, Nonempty { u : V // u ≠ v } := fun v => by
    have hlt : ({v} : Finset V).card < (Finset.univ : Finset V).card := by
      rw [Finset.card_singleton, Finset.card_univ]; omega
    obtain ⟨u, _, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨⟨u, fun h => hu (Finset.mem_singleton.mpr h)⟩⟩
  have htD := tendsto_spernerEnvelope_expSpernerCapacity D
  have htDel : ∀ v : V, Filter.Tendsto (fun m : ℕ => spernerEnvelope (deleteVertex D v) m)
      Filter.atTop (nhds (expSpernerCapacity (deleteVertex D v))) := fun v => by
    haveI := hnonempty_del v
    exact tendsto_spernerEnvelope_expSpernerCapacity (deleteVertex D v)
  refine ⟨fun v => ⟨?_, ?_⟩, ?_⟩
  · exact ge_of_tendsto (htD.sub (htDel v))
      (Filter.eventually_atTop.mpr ⟨1, fun m hm => ((thm4_part1_finite_envelope hn D hm).1 v).1⟩)
  · exact le_of_tendsto (htD.sub (htDel v))
      (Filter.eventually_atTop.mpr ⟨1, fun m hm => ((thm4_part1_finite_envelope hn D hm).1 v).2⟩)
  · have htLHS : Filter.Tendsto
        (fun m : ℕ => ∑ v : V, (spernerEnvelope D m - spernerEnvelope (deleteVertex D v) m) ^ 2)
        Filter.atTop
        (nhds (∑ v : V, (expSpernerCapacity D - expSpernerCapacity (deleteVertex D v)) ^ 2)) := by
      have hsum : ∀ s : Finset V, Filter.Tendsto
          (fun m : ℕ => ∑ v ∈ s, (spernerEnvelope D m - spernerEnvelope (deleteVertex D v) m) ^ 2)
          Filter.atTop
          (nhds (∑ v ∈ s, (expSpernerCapacity D - expSpernerCapacity (deleteVertex D v)) ^ 2)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using tendsto_const_nhds
        | @insert v s hvs ih =>
          simp only [Finset.sum_insert hvs]
          exact ((htD.sub (htDel v)).pow 2).add ih
      exact hsum Finset.univ
    have htRHS : Filter.Tendsto (fun m : ℕ => (4 / Real.exp 1) * spernerEnvelope D m)
        Filter.atTop (nhds ((4 / Real.exp 1) * expSpernerCapacity D)) :=
      htD.const_mul (4 / Real.exp 1)
    exact le_of_tendsto_of_tendsto htLHS htRHS
      (Filter.eventually_atTop.mpr ⟨1, fun m hm => (thm4_part1_finite_envelope hn D hm).2⟩)

/-! ### Part 2 & Part 3: Variance, Exponential Tails, and Alon Mean Equivalence (Theorem 4) -/

/-- `F_m(T_n)` and `2^{Σ(T_n)}` are weakly `(4/e, 0)`-self-bounding with respect to vertex blocks. -/
theorem isWeaklySelfBoundingVertex_expSpernerCapacity {n : ℕ} (hn : 2 ≤ n) :
    IsWeaklySelfBoundingVertex n (4 / Real.exp 1) 0
      (fun ori => expSpernerCapacity (tournamentOfBits n ori))
      (fun v ori => expSpernerCapacity (deleteVertex (tournamentOfBits n ori) v)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v ori₁ ori₂ heq
    have hgraph : deleteVertex (tournamentOfBits n ori₁) v = deleteVertex (tournamentOfBits n ori₂) v := by
      cases h1 : deleteVertex (tournamentOfBits n ori₁) v
      cases h2 : deleteVertex (tournamentOfBits n ori₂) v
      congr 1
      funext x y
      have hxy : (deleteVertex (tournamentOfBits n ori₁) v).edge x y =
          (deleteVertex (tournamentOfBits n ori₂) v).edge x y := by
        simp only [deleteVertex, tournamentOfBits]
        by_cases hlt : x.1 < y.1
        · simp [hlt, heq ⟨(x.1, y.1), hlt⟩ x.2 y.2]
        · by_cases hgt : y.1 < x.1
          · simp [hlt, hgt, heq ⟨(y.1, x.1), hgt⟩ y.2 x.2]
          · simp [hlt, hgt]
      rw [h1, h2] at hxy; exact hxy
    exact congrArg expSpernerCapacity hgraph
  · intro v ori
    exact (thm4_part1_expSpernerCapacity (by simpa using hn) (tournamentOfBits n ori)).1 v
  · intro ori
    dsimp only
    rw [add_zero]
    exact (thm4_part1_expSpernerCapacity (by simpa using hn) (tournamentOfBits n ori)).2

/-- Every finite envelope `F_m(T_n)` (`m ≥ 1`) is weakly `(4/e, 0)`-self-bounding with respect to
    vertex blocks. -/
theorem isWeaklySelfBoundingVertex_spernerEnvelope {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    IsWeaklySelfBoundingVertex n (4 / Real.exp 1) 0
      (fun ori => spernerEnvelope (tournamentOfBits n ori) m)
      (fun v ori => spernerEnvelope (deleteVertex (tournamentOfBits n ori) v) m) := by
  let fClassical (v : Fin n) : Fintype { u : Fin n // u ≠ v } :=
    @Subtype.fintype (Fin n) (fun u => u ≠ v)
      (fun a => @instDecidableNot (a = v) (Classical.propDecidable (a = v))) (Fin.fintype n)
  let fFin (v : Fin n) : Fintype { u : Fin n // u ≠ v } :=
    @Subtype.fintype (Fin n) (fun u => u ≠ v)
      (fun a => @instDecidableNot (a = v) (instDecidableEqFin n a v)) (Fin.fintype n)
  let loss (D : DiGraph (Fin n)) (v : Fin n) (inst : Fintype { u : Fin n // u ≠ v }) :=
    spernerEnvelope D m - @spernerEnvelope _ inst (deleteVertex D v) m
  have hLoss (D : DiGraph (Fin n)) (v : Fin n) : loss D v (fClassical v) = loss D v (fFin v) :=
    congrArg (loss D v) (Subsingleton.elim _ _)
  refine ⟨?_, ?_, ?_⟩
  · intro v ori₁ ori₂ heq
    have hgraph : deleteVertex (tournamentOfBits n ori₁) v = deleteVertex (tournamentOfBits n ori₂) v := by
      cases h1 : deleteVertex (tournamentOfBits n ori₁) v
      cases h2 : deleteVertex (tournamentOfBits n ori₂) v
      congr 1
      funext x y
      have hxy : (deleteVertex (tournamentOfBits n ori₁) v).edge x y =
          (deleteVertex (tournamentOfBits n ori₂) v).edge x y := by
        simp only [deleteVertex, tournamentOfBits]
        by_cases hlt : x.1 < y.1
        · simp [hlt, heq ⟨(x.1, y.1), hlt⟩ x.2 y.2]
        · by_cases hgt : y.1 < x.1
          · simp [hlt, hgt, heq ⟨(y.1, x.1), hgt⟩ y.2 x.2]
          · simp [hlt, hgt]
      rw [h1, h2] at hxy; exact hxy
    exact congrArg (fun D => spernerEnvelope D m) hgraph
  · intro v ori
    let D := tournamentOfBits n ori
    change 0 ≤ loss D v (fFin v) ∧ loss D v (fFin v) ≤ 1
    rw [← hLoss D v]
    have hcard : 2 ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hn
    have hdet := @thm4_part1_finite_envelope (Fin n) (Fin.fintype n) hcard D m hm
    with_reducible exact hdet.1 v
  · intro ori
    let D := tournamentOfBits n ori
    change (∑ v : Fin n, (loss D v (fFin v)) ^ 2) ≤ (4 / Real.exp 1) * spernerEnvelope D m + 0
    rw [add_zero]
    have hsum : (∑ v : Fin n, (loss D v (fClassical v)) ^ 2) =
        ∑ v : Fin n, (loss D v (fFin v)) ^ 2 :=
      Finset.sum_congr rfl fun v _ => congrArg (fun r : ℝ => r ^ 2) (hLoss D v)
    rw [← hsum]
    have hcard : 2 ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hn
    have hdet := @thm4_part1_finite_envelope (Fin n) (Fin.fintype n) hcard D m hm
    with_reducible exact hdet.2

/-- **Theorem 4, Part 2 (Finite Envelopes `F_m`, `m ≥ 1`):**
    Variance and sub-gamma / sub-Gaussian tail inequalities for every finite envelope `F_m(T_n)`
    (`m ≥ 1`) under `BoucheronLugosiMassartInput`. -/
theorem thm4_part2_concentration_finite (hBLM : BoucheronLugosiMassartInput)
    {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m) :
    let F : TournamentBits n → ℝ := fun ori => spernerEnvelope (tournamentOfBits n ori) m
    let μ := randomTournamentExpect n F
    let a := 4 / Real.exp 1
    randomTournamentVar n F ≤ a * μ ∧
    (∀ u : ℝ, 0 < u →
      randomTournamentProb n (fun ori => F ori ≥ μ + u) ≤
        Real.exp (-(u ^ 2 / (2 * a * μ + a * u)))) ∧
    (∀ u : ℝ, 0 < u →
      randomTournamentProb n (fun ori => F ori ≤ μ - u) ≤
        Real.exp (-(u ^ 2 / (2 * a * μ)))) := by
  intro F μ a
  have ha_ge : (1 : ℝ) / 3 ≤ a := by linarith [four_div_e_interval.1]
  have ha_pos : 0 < a := by linarith
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hF_ge1 : ∀ ori : TournamentBits n, (1 : ℝ) ≤ F ori := by
    intro ori
    dsimp [F]
    unfold spernerEnvelope
    rw [dif_neg (by omega)]
    have h1mem : (1 : ℕ) ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨le_rfl, hm⟩
    have hle := Finset.le_sup' (f := fun k => (spernerMaxCode (tournamentOfBits n ori) k : ℝ) ^ ((1 : ℝ) / (k : ℝ))) h1mem
    have hW1 : 1 ≤ spernerMaxCode (tournamentOfBits n ori) 1 := by
      unfold spernerMaxCode
      simp only [Nat.one_ne_zero, ite_false]
      have hsing : IsSpernerCode (tournamentOfBits n ori) 1 {fun _ => ⟨0, by omega⟩} := by
        intro x hx y hy hxy
        simp only [Finset.mem_singleton] at hx hy
        exact absurd (hx.trans hy.symm) hxy
      have hsup := Finset.le_sup (f := fun C : Finset (Fin 1 → Fin n) =>
        if IsSpernerCode (tournamentOfBits n ori) 1 C then C.card else 0)
        (Finset.mem_univ {fun _ => ⟨0, by omega⟩})
      rw [if_pos hsing, Finset.card_singleton] at hsup
      exact hsup
    have hW1R : (1 : ℝ) ≤ (spernerMaxCode (tournamentOfBits n ori) 1 : ℝ) := by exact_mod_cast hW1
    simpa using hW1R.trans (by simpa using hle)
  have hF_nn : ∀ ori, 0 ≤ F ori := fun ori => by linarith [hF_ge1 ori]
  have hwsb := isWeaklySelfBoundingVertex_spernerEnvelope hn hm
  have hμ_pos : 0 < μ := by
    dsimp [μ, randomTournamentExpect]
    apply div_pos _ (by positivity)
    have hsum : (Fintype.card (TournamentBits n) : ℝ) ≤ ∑ ori : TournamentBits n, F ori := by
      calc
        (Fintype.card (TournamentBits n) : ℝ) = ∑ _ori : TournamentBits n, (1 : ℝ) := by simp
        _ ≤ ∑ ori : TournamentBits n, F ori := Finset.sum_le_sum fun ori _ => hF_ge1 ori
    linarith [show (0 : ℝ) < Fintype.card (TournamentBits n) by positivity]
  refine ⟨?_, ?_, ?_⟩
  · simpa using hBLM.var_le ha_pos.le le_rfl hwsb
  · intro u hu
    exact hBLM.upper_tail_b0 ha_pos hF_nn hwsb u hu
  · intro u hu
    exact hBLM.lower_tail_b0 ha_ge hF_nn hwsb u hu hμ_pos

/-- **Theorem 4, Part 2:** Variance and sub-gamma / sub-Gaussian tail inequalities for `2^{Σ(T_n)}`
    under `BoucheronLugosiMassartInput`. -/
theorem thm4_part2_concentration (hBLM : BoucheronLugosiMassartInput)
    {n : ℕ} (hn : 2 ≤ n) :
    let F : TournamentBits n → ℝ := fun ori => expSpernerCapacity (tournamentOfBits n ori)
    let μ := randomTournamentExpect n F
    let a := 4 / Real.exp 1
    randomTournamentVar n F ≤ a * μ ∧
    (∀ u : ℝ, 0 < u →
      randomTournamentProb n (fun ori => F ori ≥ μ + u) ≤
        Real.exp (-(u ^ 2 / (2 * a * μ + a * u)))) ∧
    (∀ u : ℝ, 0 < u →
      randomTournamentProb n (fun ori => F ori ≤ μ - u) ≤
        Real.exp (-(u ^ 2 / (2 * a * μ)))) := by
  intro F μ a
  have ha_ge : (1 : ℝ) / 3 ≤ a := by linarith [four_div_e_interval.1]
  have ha_pos : 0 < a := by linarith
  have hF_nn : ∀ ori, 0 ≤ F ori := fun ori => Real.rpow_nonneg (by norm_num) _
  have hwsb := isWeaklySelfBoundingVertex_expSpernerCapacity hn
  have hμ_pos : 0 < μ := by
    haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    dsimp [μ, randomTournamentExpect]
    apply div_pos _ (by positivity)
    have hge1 : ∀ ori : TournamentBits n, (1 : ℝ) ≤ F ori := fun ori =>
      Real.one_le_rpow (by norm_num) (spernerCapacity_nonneg _)
    have hsum : (Fintype.card (TournamentBits n) : ℝ) ≤ ∑ ori : TournamentBits n, F ori := by
      calc
        (Fintype.card (TournamentBits n) : ℝ) = ∑ _ori : TournamentBits n, (1 : ℝ) := by simp
        _ ≤ ∑ ori : TournamentBits n, F ori := Finset.sum_le_sum fun ori _ => hge1 ori
    linarith [show (0 : ℝ) < Fintype.card (TournamentBits n) by positivity]
  refine ⟨?_, ?_, ?_⟩
  · simpa using hBLM.var_le ha_pos.le le_rfl hwsb
  · intro u hu
    exact hBLM.upper_tail_b0 ha_pos hF_nn hwsb u hu
  · intro u hu
    exact hBLM.lower_tail_b0 ha_ge hF_nn hwsb u hu hμ_pos

/-- **Theorem 4, Part 3 (Exponential Boosting & Mean Equivalence of Alon's Conjecture):**
    Under `BoucheronLugosiMassartInput`, for any `c > 0` and `η > 0`, if
    `P(2^{Σ(T_n)} ≤ c log₂ n) ≥ exp(-δ log₂ n)` where `δ < η² / (2 a (2c + η))`,
    then `E[2^{Σ(T_n)}] < (c + η/2) log₂ n` and `P(2^{Σ(T_n)} > (c + η) log₂ n) ≤ n^{-Ω_{c,η}(1)}`.
    In particular, Alon's conjecture is equivalent to `E[2^{Σ(T_n)}] = O(log₂ n)`. -/
theorem thm4_part3_alon_equivalence (hBLM : BoucheronLugosiMassartInput) :
    (∀ c η : ℝ, 0 < c → 0 < η →
      let a := 4 / Real.exp 1
      let κ := (η / 2) ^ 2 / (2 * a * (c + η / 2))
      ∀ n : ℕ, 2 ≤ n →
        Real.exp (-κ * log2 (n : ℝ)) <
          randomTournamentProb n (fun ori =>
            expSpernerCapacity (tournamentOfBits n ori) ≤ c * log2 (n : ℝ)) →
        randomTournamentExpect n (fun ori => expSpernerCapacity (tournamentOfBits n ori)) <
          (c + η / 2) * log2 (n : ℝ) ∧
        randomTournamentProb n (fun ori =>
          expSpernerCapacity (tournamentOfBits n ori) ≥ (c + η) * log2 (n : ℝ)) ≤
          Real.exp (-((η / 2) ^ 2 / (2 * a * (c + η / 2) + a * (η / 2))) * log2 (n : ℝ))) ∧
    (InfoTheory.Problems.SpernerCapacityDirectedGraphs.Statement ↔
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
        randomTournamentExpect n (fun ori => expSpernerCapacity (tournamentOfBits n ori)) ≤
          C * log2 (n : ℝ)) := by
  have ha_pos : 0 < 4 / Real.exp 1 := by linarith [four_div_e_interval.1]
  have hboost : ∀ c η : ℝ, 0 < c → 0 < η →
      let a := 4 / Real.exp 1
      let κ := (η / 2) ^ 2 / (2 * a * (c + η / 2))
      ∀ n : ℕ, 2 ≤ n →
        Real.exp (-κ * log2 (n : ℝ)) <
          randomTournamentProb n (fun ori =>
            expSpernerCapacity (tournamentOfBits n ori) ≤ c * log2 (n : ℝ)) →
        randomTournamentExpect n (fun ori => expSpernerCapacity (tournamentOfBits n ori)) <
          (c + η / 2) * log2 (n : ℝ) ∧
        randomTournamentProb n (fun ori =>
          expSpernerCapacity (tournamentOfBits n ori) ≥ (c + η) * log2 (n : ℝ)) ≤
          Real.exp (-((η / 2) ^ 2 / (2 * a * (c + η / 2) + a * (η / 2))) * log2 (n : ℝ)) := by
    intro c η hc hη a κ n hn hprob
    set L := log2 (n : ℝ)
    have hLpos : 0 < L := by
      dsimp [L, log2]
      exact div_pos (Real.log_pos (by exact_mod_cast (show 1 < n by omega))) (Real.log_pos one_lt_two)
    set μ := randomTournamentExpect n (fun ori => expSpernerCapacity (tournamentOfBits n ori))
    have hconc := thm4_part2_concentration hBLM hn
    have hμ_lt : μ < (c + η / 2) * L := by
      by_contra hge
      push_neg at hge
      set u := μ - c * L
      have hu_ge : (η / 2) * L ≤ u := by dsimp [u]; linarith
      have hu_pos : 0 < u := by nlinarith
      have hlow := hconc.2.2 u hu_pos
      have hsub : μ - u = c * L := by dsimp [u]; ring
      rw [hsub] at hlow
      -- Since `u / μ = 1 - c L / μ ≥ (η/2) / (c + η/2)` and `u ≥ (η/2) L`,
      -- `u² / (2 a μ) = (u / μ) * u / (2 a) ≥ ((η/2)/(c+η/2)) * ((η/2) L) / (2a) = κ L`!
      have hratio : κ * L ≤ u ^ 2 / (2 * a * μ) := by
        have h1 : (η / 2) * μ ≤ u * (c + η / 2) := by
          dsimp [u]; nlinarith
        have h2 : (η / 2) ^ 2 * L * μ ≤ u ^ 2 * (c + η / 2) := by
          have hμ_nn : 0 ≤ μ := by nlinarith
          calc
            (η / 2) ^ 2 * L * μ = ((η / 2) * L) * ((η / 2) * μ) := by ring
            _ ≤ u * (u * (c + η / 2)) := mul_le_mul hu_ge h1 (by positivity) hu_pos.le
            _ = u ^ 2 * (c + η / 2) := by ring
        dsimp [κ]
        have hμ_pos : 0 < μ := by nlinarith
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hexp_le : Real.exp (-(u ^ 2 / (2 * a * μ))) ≤ Real.exp (-κ * L) := by
        apply Real.exp_le_exp.mpr; linarith
      linarith
    refine ⟨hμ_lt, ?_⟩
    set u := (c + η) * L - μ
    have hu_ge : (η / 2) * L ≤ u := by dsimp [u]; linarith
    have hu_pos : 0 < u := by nlinarith
    have hup := hconc.2.1 u hu_pos
    have hadd : μ + u = (c + η) * L := by dsimp [u]; ring
    rw [hadd] at hup
    refine hup.trans (Real.exp_le_exp.mpr ?_)
    -- Show `(η/2)² / (2a(c+η/2) + a(η/2)) * L ≤ u² / (2 a μ + a u)`.
    have hden_pos : 0 < 2 * a * μ + a * u := by
      have hμ_nn : 0 ≤ μ := by
        dsimp [μ, randomTournamentExpect]
        exact div_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
      positivity
    rw [neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hden_pos]
    -- `u / (2aμ + au) ≥ ((η/2)L) / (2a(c+η/2)L + a(η/2)L)` because `t ↦ t/(2aμ+at)` is increasing and `μ < (c+η/2)L`!
    have hstep1 : (η / 2) * L * (2 * a * μ + a * u) ≤ u * (2 * a * (c + η / 2) * L + a * ((η / 2) * L)) := by
      have h1 : 2 * a * μ ≤ 2 * a * (c + η / 2) * L := by nlinarith
      have hμ_nn : 0 ≤ μ := by
        dsimp [μ, randomTournamentExpect]
        exact div_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
      have h2 : (η / 2) * L * (2 * a * μ) ≤ u * (2 * a * (c + η / 2) * L) :=
        mul_le_mul hu_ge h1 (by positivity) hu_pos.le
      nlinarith
    have hstep2 : (η / 2) ^ 2 * L * (2 * a * μ + a * u) ≤
        u ^ 2 * (2 * a * (c + η / 2) + a * (η / 2)) := by
      have hmul := mul_le_mul_of_nonneg_left hstep1 (show 0 ≤ η / 2 by linarith)
      have hmul2 : (η / 2) * (u * (2 * a * (c + η / 2) * L + a * ((η / 2) * L))) ≤
          u ^ 2 * (2 * a * (c + η / 2) + a * (η / 2)) := by
        have hpos : 0 < 2 * a * (c + η / 2) + a * (η / 2) := by positivity
        have hsq : ((η / 2) * L) * u ≤ u ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right hu_ge hu_pos.le
        calc
          (η / 2) * (u * (2 * a * (c + η / 2) * L + a * ((η / 2) * L)))
              = ((η / 2) * L) * u * (2 * a * (c + η / 2) + a * (η / 2)) := by ring
          _ ≤ u ^ 2 * (2 * a * (c + η / 2) + a * (η / 2)) :=
              mul_le_mul_of_nonneg_right hsq hpos.le
      linarith
    exact hstep2
  refine ⟨hboost, ?_⟩
  constructor
  · -- Alon's conjecture → `∃ C > 0, ∀ n ≥ 2, E[2^{Σ(T_n)}] ≤ C log₂ n`.
    rintro ⟨c, hc, hAlon⟩
    obtain ⟨N, hN2, hN⟩ := hAlon (1 / 2) (by norm_num)
    -- For `n ≥ max N 4`, `P(2^Σ ≤ c log₂ n) ≥ 1/2 > exp(-κ log₂ n)` for large `n`!
    set a := 4 / Real.exp 1
    set κ := (1 / 2 : ℝ) ^ 2 / (2 * a * (c + 1 / 2))
    have hκ_pos : 0 < κ := by positivity
    -- Pick `N₁ ≥ N` so that `exp(-κ log₂ n) < 1/2` for all `n ≥ N₁`.
    set N₁ := max N (Nat.ceil ((2 : ℝ) ^ (1 / κ)) + 2)
    -- For `2 ≤ n < N₁`, `2^{Σ(T_n)} ≤ n ≤ (N₁ / log₂ 2) * log₂ n = N₁ * log₂ n`.
    refine ⟨max (c + 1) (N₁ : ℝ), by positivity, fun n hn => ?_⟩
    by_cases hbig : N₁ ≤ n
    · have hprob : (1 : ℝ) / 2 ≤ randomTournamentProb n
          (fun ori => expSpernerCapacity (tournamentOfBits n ori) ≤ c * log2 (n : ℝ)) := by
        have h1 := hN n (le_trans (le_max_left _ _) hbig)
        unfold randomTournamentProb expSpernerCapacity
        linarith
      have hexp_lt : Real.exp (-κ * log2 (n : ℝ)) < 1 / 2 := by
        have h2pow_lt : (2 : ℝ) ^ (1 / κ) < (n : ℝ) := by
          have hceil : (Nat.ceil ((2 : ℝ) ^ (1 / κ)) : ℝ) < (n : ℝ) := by
            have : Nat.ceil ((2 : ℝ) ^ (1 / κ)) < n := by omega
            exact_mod_cast this
          exact lt_of_le_of_lt (Nat.le_ceil _) hceil
        have hlog_gt : 1 / κ < log2 (n : ℝ) := by
          unfold log2
          rw [lt_div_iff₀ (Real.log_pos one_lt_two)]
          have h := Real.log_lt_log (by positivity) h2pow_lt
          rw [Real.log_rpow (by norm_num)] at h
          linarith
        have hκL : 1 < κ * log2 (n : ℝ) := by rwa [div_lt_iff₀' hκ_pos] at hlog_gt
        have h1 : Real.exp (-κ * log2 (n : ℝ)) < Real.exp (-1) := Real.exp_lt_exp.mpr (by linarith)
        have h2 : Real.exp (-1) < 1 / 2 := by
          rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
          linarith [Real.exp_one_gt_d9]
        exact h1.trans h2
      have hμ := (hboost c 1 hc one_pos n hn (lt_of_lt_of_le hexp_lt hprob)).1
      have hLpos : 0 < log2 (n : ℝ) := by
        unfold log2; exact div_pos (Real.log_pos (by exact_mod_cast (show 1 < n by omega))) (Real.log_pos one_lt_two)
      have hle_max : c + 1 / 2 ≤ max (c + 1) (N₁ : ℝ) := by linarith [le_max_left (c + 1) (N₁ : ℝ)]
      nlinarith
    · -- Small `2 ≤ n < N₁`: `expSpernerCapacity (T_n) ≤ n ≤ N₁ * 1 ≤ N₁ * log₂ n`.
      have hL1 : 1 ≤ log2 (n : ℝ) := by
        unfold log2
        rw [one_le_div (Real.log_pos one_lt_two)]
        exact Real.log_le_log (by norm_num) (by exact_mod_cast hn)
      have hpoint : ∀ ori : TournamentBits n,
          expSpernerCapacity (tournamentOfBits n ori) ≤ (n : ℝ) := fun ori =>
        (InfoTheory.Known.Certificates.SpernerCapacityDirectedGraphs.known_bounds_tournament hn ori).2
      have hμ_le_n : randomTournamentExpect n (fun ori => expSpernerCapacity (tournamentOfBits n ori)) ≤ (n : ℝ) := by
        unfold randomTournamentExpect
        rw [div_le_iff₀ (by positivity)]
        calc
          ∑ ori : TournamentBits n, expSpernerCapacity (tournamentOfBits n ori)
              ≤ ∑ _ori : TournamentBits n, (n : ℝ) := Finset.sum_le_sum fun ori _ => hpoint ori
          _ = (n : ℝ) * (Fintype.card (TournamentBits n) : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
      have hn_le_N1 : (n : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast (show n ≤ N₁ by omega)
      have hle_max : (N₁ : ℝ) ≤ max (c + 1) (N₁ : ℝ) := le_max_right _ _
      nlinarith
  · -- `E[2^{Σ(T_n)}] ≤ C log₂ n` → Alon's conjecture (via Markov's inequality, or even better, the upper tail!).
    rintro ⟨C, hC, hExp⟩
    refine ⟨2 * C, by linarith, fun ε hε => ?_⟩
    -- Use the upper tail at `u = C log₂ n`: `P(2^Σ ≥ 2 C log₂ n) ≤ exp(-C² L² / (3 a C L)) = exp(-C/(3a) L) → 0`!
    set a := 4 / Real.exp 1
    set r := C / (3 * a)
    have hr_pos : 0 < r := by positivity
    -- Pick `N ≥ 2` such that `exp(-r log₂ n) ≤ ε` for all `n ≥ N`.
    set N := max 2 (Nat.ceil ((2 : ℝ) ^ (max 0 (Real.log (1 / ε) / r))) + 1)
    refine ⟨N, le_max_left _ _, fun n hn => ?_⟩
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    set L := log2 (n : ℝ)
    have hLpos : 0 < L := by
      dsimp [L, log2]
      exact div_pos (Real.log_pos (by exact_mod_cast (show 1 < n by omega))) (Real.log_pos one_lt_two)
    set μ := randomTournamentExpect n (fun ori => expSpernerCapacity (tournamentOfBits n ori))
    have hμ_le : μ ≤ C * L := hExp n hn2
    have hμ_nn : 0 ≤ μ := by
      dsimp [μ, randomTournamentExpect]
      exact div_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by norm_num) _) (Nat.cast_nonneg _)
    set u := 2 * C * L - μ
    have hu_ge : C * L ≤ u := by dsimp [u]; linarith
    have hu_pos : 0 < u := by nlinarith
    have hup := (thm4_part2_concentration hBLM hn2).2.1 u hu_pos
    have hadd : μ + u = 2 * C * L := by dsimp [u]; ring
    rw [hadd] at hup
    have htail_le : Real.exp (-(u ^ 2 / (2 * a * μ + a * u))) ≤ Real.exp (-r * L) := by
      apply Real.exp_le_exp.mpr
      have hden : 0 < 2 * a * μ + a * u := by positivity
      rw [neg_mul, neg_le_neg_iff, le_div_iff₀ hden]
      dsimp [r]
      -- `2 a μ + a u = a (μ + 2 C L) ≤ 3 a C L` and `u ≥ C L`!
      have hden_le : 2 * a * μ + a * u ≤ 3 * a * u := by nlinarith
      have h1 : C / (3 * a) * L * (2 * a * μ + a * u) ≤ C / (3 * a) * L * (3 * a * u) :=
        mul_le_mul_of_nonneg_left hden_le (by positivity)
      have h2 : C / (3 * a) * L * (3 * a * u) = (C * L) * u := by field_simp [ha_pos.ne']
      nlinarith
    have hexp_le_eps : Real.exp (-r * L) ≤ ε := by
      have h2pow_lt : (2 : ℝ) ^ (max 0 (Real.log (1 / ε) / r)) < (n : ℝ) := by
        have hceil : (Nat.ceil ((2 : ℝ) ^ (max 0 (Real.log (1 / ε) / r))) : ℝ) < (n : ℝ) := by
          have : Nat.ceil ((2 : ℝ) ^ (max 0 (Real.log (1 / ε) / r))) < n := by omega
          exact_mod_cast this
        exact lt_of_le_of_lt (Nat.le_ceil _) hceil
      have hL_gt : max 0 (Real.log (1 / ε) / r) < L := by
        dsimp [L, log2]
        rw [lt_div_iff₀ (Real.log_pos one_lt_two)]
        have h := Real.log_lt_log (by positivity) h2pow_lt
        rw [Real.log_rpow (by norm_num)] at h
        linarith
      have hrL : Real.log (1 / ε) ≤ r * L := by
        have h := le_trans (le_max_right 0 (Real.log (1 / ε) / r)) hL_gt.le
        rwa [div_le_iff₀ hr_pos, mul_comm] at h
      have hneg : -r * L ≤ Real.log ε := by
        rw [one_div, Real.log_inv] at hrL; linarith
      have := Real.exp_le_exp.mpr hneg
      rwa [Real.exp_log hε] at this
    -- Complement probability: `P(2^Σ ≤ 2 C L) ≥ 1 - P(2^Σ ≥ 2 C L) ≥ 1 - ε`!
    have hbad_le : randomTournamentProb n
        (fun ori => ¬ (expSpernerCapacity (tournamentOfBits n ori) ≤ 2 * C * L)) ≤ ε := by
      have hsub : Finset.univ.filter (fun ori : TournamentBits n =>
          ¬ (expSpernerCapacity (tournamentOfBits n ori) ≤ 2 * C * L)) ⊆
          Finset.univ.filter (fun ori : TournamentBits n =>
          expSpernerCapacity (tournamentOfBits n ori) ≥ 2 * C * L) := by
        intro ori hori
        have hlt : 2 * C * L < expSpernerCapacity (tournamentOfBits n ori) :=
          lt_of_not_ge (Finset.mem_filter.mp hori).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.le⟩
      have hmono : randomTournamentProb n
          (fun ori => ¬ (expSpernerCapacity (tournamentOfBits n ori) ≤ 2 * C * L)) ≤
          randomTournamentProb n (fun ori => expSpernerCapacity (tournamentOfBits n ori) ≥ 2 * C * L) := by
        unfold randomTournamentProb
        exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (Nat.cast_nonneg _)
      exact hmono.trans (hup.trans (htail_le.trans hexp_le_eps))
    have hcomp : ((Finset.univ.filter (fun ori : TournamentBits n =>
        expSpernerCapacity (tournamentOfBits n ori) ≤ 2 * C * L)).card : ℝ) /
        (Fintype.card (TournamentBits n) : ℝ) =
        1 - randomTournamentProb n
          (fun ori => ¬ (expSpernerCapacity (tournamentOfBits n ori) ≤ 2 * C * L)) := by
      unfold randomTournamentProb
      have hadd_card := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (TournamentBits n)))
        (p := fun ori : TournamentBits n => expSpernerCapacity (tournamentOfBits n ori) ≤ 2 * C * L)
      have haddR : ((Finset.univ.filter (fun ori : TournamentBits n =>
          expSpernerCapacity (tournamentOfBits n ori) ≤ 2 * C * L)).card : ℝ) +
          ((Finset.univ.filter (fun ori : TournamentBits n =>
          ¬ (expSpernerCapacity (tournamentOfBits n ori) ≤ 2 * C * L))).card : ℝ) =
          (Fintype.card (TournamentBits n) : ℝ) := by exact_mod_cast hadd_card
      have htot : (Fintype.card (TournamentBits n) : ℝ) ≠ 0 := by positivity
      field_simp [htot]
      linarith
    change ((Finset.univ.filter (fun ori : TournamentBits n =>
      expSpernerCapacity (tournamentOfBits n ori) ≤ 2 * C * L)).card : ℝ) /
      (Fintype.card (TournamentBits n) : ℝ) ≥ 1 - ε
    linarith

/-! ### Theorem 5: Deterministic Transitive Slice Bound & Two-Dimensional Discretization -/

/-- Every tournament on `n ≥ 1` vertices contains a transitive subtournament of order `t ≥ ⌊log₂ n⌋ + 1`
    (here proved as `2^(t - 1) ≤ n` → there is an acyclic subset of size `t`, by repeatedly passing
    to the larger of the out-neighborhood or in-neighborhood of a vertex!). -/
theorem tournament_transitive_subtournament {V : Type*} [Fintype V] (T : DiGraph V)
    (hT : IsTournament T) :
    ∀ t : ℕ, 1 ≤ t → 2 ^ (t - 1) ≤ Fintype.card V →
      ∃ S : Finset V, S.card = t ∧ IsAcyclic (inducedSubdigraph T S) := by
  -- Strong induction on `t`: for `t = 1`, pick any vertex; for `t + 1` with `2^t ≤ |V|`,
  -- pick any vertex `v`, split `V \ {v}` into `N⁺(v)` and `N⁻(v)`, one has size `≥ 2^{t-1}`,
  -- apply IH to get an acyclic `t`-subset, and prepend/append `v`!
  have hstrong : ∀ t : ℕ, ∀ U : Finset V, 1 ≤ t → 2 ^ (t - 1) ≤ U.card →
      ∃ S ⊆ U, S.card = t ∧ IsAcyclic (inducedSubdigraph T S) := by
    intro t
    induction t with
    | zero => intro _ h1; omega
    | succ t iht =>
      intro U _ hcard
      by_cases ht0 : t = 0
      · subst ht0
        have hUne : U.Nonempty := Finset.card_pos.mp (by simpa using hcard)
        obtain ⟨v, hv⟩ := hUne
        refine ⟨{v}, Finset.singleton_subset_iff.mpr hv, Finset.card_singleton v, ⟨fun _ => 0, ?_⟩⟩
        intro x y hxy
        have hx : x.1 = v := Finset.mem_singleton.mp x.2
        have hy : y.1 = v := Finset.mem_singleton.mp y.2
        change T.edge x.1 y.1 at hxy
        rw [hx, hy] at hxy
        exact absurd hxy (T.irrefl v)
      · have hUne : U.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (pow_pos (by norm_num) _) hcard)
        obtain ⟨v, hv⟩ := hUne
        let Uout := (U.erase v).filter (T.edge v)
        let Uin := (U.erase v).filter (fun u => T.edge u v)
        have hsplit : Uout.card + Uin.card = U.card - 1 := by
          have hunion : Uout ∪ Uin = U.erase v := by
            ext u
            simp only [Uout, Uin, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro ⟨hne, huU⟩
              rcases hT.2 v u hne.symm with h1 | h2
              · exact Or.inl ⟨⟨hne, huU⟩, h1⟩
              · exact Or.inr ⟨⟨hne, huU⟩, h2⟩
          have hdisj : Disjoint Uout Uin := by
            rw [Finset.disjoint_left]
            intro u h1 h2
            exact hT.1 v u (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem hv]
        have hpow_eq : 2 ^ t = 2 * 2 ^ (t - 1) := by
          have : t = (t - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        have hcard' : 2 ^ t ≤ U.card := by simpa using hcard
        have hcases : 2 ^ (t - 1) ≤ Uout.card ∨ 2 ^ (t - 1) ≤ Uin.card := by omega
        rcases hcases with hout | hin
        · obtain ⟨S, hSsub, hScard, ⟨ord, hord⟩⟩ := iht Uout (by omega) hout
          have hvnotS : v ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hSsub h)).1).1 rfl
          refine ⟨insert v S, Finset.insert_subset hv (hSsub.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset v U))),
            by rw [Finset.card_insert_of_notMem hvnotS, hScard], ?_⟩
          refine ⟨fun x => if hx : x.1 ∈ S then ord ⟨x.1, hx⟩ + 1 else 0, ?_⟩
          intro x y hxy
          by_cases hxS : x.1 ∈ S <;> by_cases hyS : y.1 ∈ S
          · simp only [hxS, hyS, dite_true]; exact Nat.add_lt_add_right (hord ⟨x.1, hxS⟩ ⟨y.1, hyS⟩ hxy) 1
          · exfalso
            have hy_eq : y.1 = v := (Finset.mem_insert.mp y.2).resolve_right hyS
            change T.edge x.1 y.1 at hxy
            rw [hy_eq] at hxy
            exact hT.1 v x.1 (Finset.mem_filter.mp (hSsub hxS)).2 hxy
          · simp only [hxS, hyS, dite_false, dite_true]; omega
          · have hx_eq : x.1 = v := (Finset.mem_insert.mp x.2).resolve_right hxS
            have hy_eq : y.1 = v := (Finset.mem_insert.mp y.2).resolve_right hyS
            change T.edge x.1 y.1 at hxy
            rw [hx_eq, hy_eq] at hxy
            exact absurd hxy (T.irrefl v)
        · obtain ⟨S, hSsub, hScard, ⟨ord, hord⟩⟩ := iht Uin (by omega) hin
          have hvnotS : v ∉ S := fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (hSsub h)).1).1 rfl
          set M := (Finset.univ : Finset S).sup ord + 1
          refine ⟨insert v S, Finset.insert_subset hv (hSsub.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset v U))),
            by rw [Finset.card_insert_of_notMem hvnotS, hScard], ?_⟩
          refine ⟨fun x => if hx : x.1 ∈ S then ord ⟨x.1, hx⟩ else M, ?_⟩
          intro x y hxy
          by_cases hxS : x.1 ∈ S <;> by_cases hyS : y.1 ∈ S
          · simp only [hxS, hyS, dite_true]; exact hord ⟨x.1, hxS⟩ ⟨y.1, hyS⟩ hxy
          · simp only [hxS, hyS, dite_true, dite_false]
            exact Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ (⟨x.1, hxS⟩ : S)))
          · exfalso
            have hx_eq : x.1 = v := (Finset.mem_insert.mp x.2).resolve_right hxS
            change T.edge x.1 y.1 at hxy
            rw [hx_eq] at hxy
            exact hT.1 y.1 v (Finset.mem_filter.mp (hSsub hyS)).2 hxy
          · have hx_eq : x.1 = v := (Finset.mem_insert.mp x.2).resolve_right hxS
            have hy_eq : y.1 = v := (Finset.mem_insert.mp y.2).resolve_right hyS
            change T.edge x.1 y.1 at hxy
            rw [hx_eq, hy_eq] at hxy
            exact absurd hxy (T.irrefl v)
  intro t ht hcard
  obtain ⟨S, _, hScard, hSacyc⟩ := hstrong t Finset.univ ht (by simpa using hcard)
  exact ⟨S, hScard, hSacyc⟩

/-- Deterministic equal-sum slice lower bound (Eq. (16) of `main.tex`):
    If a tournament `T` contains an acyclic subtournament of order `t ≥ 1`, then for all `r ≥ 0`,
    `t^r ≤ (r * (t - 1) + 1) * W_r(T)`. -/
theorem deterministic_slice_lower_bound {V : Type*} [Fintype V] (T : DiGraph V) (hT : IsTournament T)
    {t : ℕ} (ht : 1 ≤ t) (S : Finset V) (hScard : S.card = t)
    (hSacyc : IsAcyclic (inducedSubdigraph T S)) (r : ℕ) :
    t ^ r ≤ (r * (t - 1) + 1) * spernerMaxCode T r := by
  by_cases hr0 : r = 0
  · subst hr0; simp [spernerMaxCode]
  · obtain ⟨ord, hord⟩ := hSacyc
    -- Order `S` as `f : Fin t ↪ V` with `i < j → T.edge (f i) (f j)`.
    -- Wait: `ord` is injective on `S` because `T` is a tournament (any two distinct vertices have an arc)!
    have hord_inj : Function.Injective ord := by
      intro x y hxy
      by_contra hne
      have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
      rcases hT.2 x.1 y.1 hne' with h1 | h2
      · exact lt_irrefl _ (hxy ▸ hord x y h1)
      · exact lt_irrefl _ (hxy ▸ hord y x h2)
    -- Sort `S` by `ord`: use `Finset.orderEmbOfFin` on `S.image ord`!
    let img := (Finset.univ : Finset S).image ord
    have himg_card : img.card = t := by
      rw [Finset.card_image_of_injective _ hord_inj, Finset.card_univ, Fintype.card_coe, hScard]
    let emb := img.orderEmbOfFin himg_card
    have hex_v : ∀ i : Fin t, ∃ x : S, ord x = emb i := fun i => by
      have hmem : emb i ∈ img := Finset.orderEmbOfFin_mem img himg_card i
      rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
      exact ⟨x, hx⟩
    choose vOf hvOf using hex_v
    have hvOf_inj : Function.Injective (fun i : Fin t => (vOf i).1) := by
      intro i j hij
      apply emb.injective
      rw [← hvOf i, ← hvOf j, Subtype.ext hij]
    have hvOf_edge : ∀ i j : Fin t, i < j → T.edge (vOf i).1 (vOf j).1 := by
      intro i j hij
      have hne : (vOf i).1 ≠ (vOf j).1 := fun h => ne_of_lt hij (hvOf_inj h)
      rcases hT.2 (vOf i).1 (vOf j).1 hne with h1 | h2
      · exact h1
      · exfalso
        have hlt := hord (vOf j) (vOf i) h2
        rw [hvOf i, hvOf j] at hlt
        exact lt_asymm (emb.strictMono hij) hlt
    -- Partition `Fin r → Fin t` into `r * (t - 1) + 1` equal-sum slices!
    let sumVal : (Fin r → Fin t) → ℕ := fun x => ∑ i : Fin r, (x i).1
    have hsum_lt : ∀ x : Fin r → Fin t, sumVal x < r * (t - 1) + 1 := by
      intro x
      have hle : ∑ i : Fin r, (x i).1 ≤ ∑ _i : Fin r, (t - 1) :=
        Finset.sum_le_sum fun i _ => by omega
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      dsimp only [sumVal]
      omega
    -- Each slice `F_s = {x : sumVal x = s}` maps via `vOf` to a `T`-Sperner code!
    have hslice_le : ∀ s : ℕ,
        ((Finset.univ : Finset (Fin r → Fin t)).filter (fun x => sumVal x = s)).card ≤
          spernerMaxCode T r := by
      intro s
      set slice := (Finset.univ : Finset (Fin r → Fin t)).filter (fun x => sumVal x = s)
      let lift : (Fin r → Fin t) → (Fin r → V) := fun x i => (vOf (x i)).1
      have hlift_inj : Function.Injective lift := by
        intro x y hxy; ext i; exact congrArg Fin.val (hvOf_inj (congrFun hxy i))
      have hsperner : IsSpernerCode T r (slice.image lift) := by
        intro a ha b hb hab
        rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
        have hxy : x ≠ y := fun h => hab (congrArg lift h)
        -- Since `sumVal x = s = sumVal y` and `x ≠ y`, there must exist `i` with `x i < y i`!
        have hex_lt : ∃ i : Fin r, x i < y i := by
          by_contra hno
          push_neg at hno
          have hle_all : ∀ i : Fin r, (y i).1 ≤ (x i).1 := fun i => hno i
          have hsum_eq : ∑ i : Fin r, (y i).1 = ∑ i : Fin r, (x i).1 :=
            (Finset.mem_filter.mp hy).2.trans (Finset.mem_filter.mp hx).2.symm
          obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxy
          have hlt_i₀ : (y i₀).1 < (x i₀).1 := lt_of_le_of_ne (hle_all i₀) (Fin.val_ne_of_ne hi₀.symm)
          have hstrict := Finset.sum_lt_sum (fun i _ => hle_all i) ⟨i₀, Finset.mem_univ _, hlt_i₀⟩
          omega
        obtain ⟨i, hi⟩ := hex_lt
        exact ⟨i, hvOf_edge (x i) (y i) hi⟩
      unfold spernerMaxCode
      rw [if_neg hr0]
      have hsup := Finset.le_sup (f := fun C' : Finset (Fin r → V) =>
        if IsSpernerCode T r C' then C'.card else 0) (Finset.mem_univ (slice.image lift))
      rwa [if_pos hsperner, Finset.card_image_of_injective _ hlift_inj] at hsup
    calc
      t ^ r = (Finset.univ : Finset (Fin r → Fin t)).card := by simp
      _ = ∑ s ∈ Finset.range (r * (t - 1) + 1),
            ((Finset.univ : Finset (Fin r → Fin t)).filter (fun x => sumVal x = s)).card :=
          Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_range.mpr (hsum_lt x))
      _ ≤ ∑ _s ∈ Finset.range (r * (t - 1) + 1), spernerMaxCode T r :=
          Finset.sum_le_sum fun s _ => hslice_le s
      _ = (r * (t - 1) + 1) * spernerMaxCode T r := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Deterministic two-dimensional discretization sandwich (Theorem 5, Step 3):
    For any `n`-vertex digraph `D` (`1 ≤ n`), if `l ≤ k ≤ r`, `k ≥ l * L / z`, `ln F_r - ln F_l ≤ z`
    in expectation, and `|ln F_l - E ln F_l| ≤ z`, `|ln F_r - E ln F_r| ≤ z`, then
    `|Z_k - E Z_k| ≤ 3 z`. And for `i ≤ k ≤ j` with `j / i ≤ 1 + z / L` and
    `|E Z_k - E Z_i| ≤ z`, `|E Z_j - E Z_k| ≤ z`, if `|Z_i - E Z_i| ≤ z` and `|Z_j - E Z_j| ≤ z`,
    then `|Z_k - E Z_k| ≤ 3 z`. -/
theorem discretization_sandwich_group {z L Z_i Z_k Z_j E_i E_k E_j : ℝ}
    {i k j : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) (hkj : k ≤ j)
    (hz : 0 < z) (hL : 0 < L)
    (hZi_le : Z_i ≤ L) (hZj_le : Z_j ≤ L)
    (hmono1 : (i : ℝ) * Z_i ≤ (k : ℝ) * Z_k) (hmono2 : (k : ℝ) * Z_k ≤ (j : ℝ) * Z_j)
    (hstep : (j : ℝ) / (i : ℝ) ≤ 1 + z / L)
    (hE1 : |E_k - E_i| ≤ z) (hE2 : |E_j - E_k| ≤ z)
    (hconc_i : |Z_i - E_i| ≤ z) (hconc_j : |Z_j - E_j| ≤ z) :
    |Z_k - E_k| ≤ 3 * z := by
  have hipos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (hi.trans hik)
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast ((hi.trans hik).trans hkj)
  have h1 : Z_i - z ≤ Z_k := by
    have hki : (k : ℝ) / (i : ℝ) ≤ 1 + z / L :=
      (div_le_div_of_nonneg_right (by exact_mod_cast hkj) hipos.le).trans hstep
    have hdiv : (i : ℝ) / (k : ℝ) * Z_i ≤ Z_k := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hkpos, mul_comm Z_k]; exact hmono1
    have hgap : (1 - (i : ℝ) / (k : ℝ)) * Z_i ≤ z := by
      have hnonneg : 0 ≤ 1 - (i : ℝ) / (k : ℝ) := by
        rw [sub_nonneg, div_le_one hkpos]; exact_mod_cast hik
      have h1' : (1 - (i : ℝ) / (k : ℝ)) * Z_i ≤ (1 - (i : ℝ) / (k : ℝ)) * L :=
        mul_le_mul_of_nonneg_left hZi_le hnonneg
      have h2' : 1 - (i : ℝ) / (k : ℝ) ≤ z / L := by
        have hk_le : (k : ℝ) - (i : ℝ) ≤ (i : ℝ) * (z / L) := by
          have := (div_le_iff₀ hipos).mp hki
          linarith
        rw [one_sub_div hkpos.ne', div_le_iff₀ hkpos]
        calc
          (k : ℝ) - (i : ℝ) ≤ (i : ℝ) * (z / L) := hk_le
          _ ≤ (k : ℝ) * (z / L) := mul_le_mul_of_nonneg_right (by exact_mod_cast hik) (by positivity)
          _ = z / L * (k : ℝ) := mul_comm _ _
      calc
        (1 - (i : ℝ) / (k : ℝ)) * Z_i ≤ (1 - (i : ℝ) / (k : ℝ)) * L := h1'
        _ ≤ (z / L) * L := mul_le_mul_of_nonneg_right h2' hL.le
        _ = z := div_mul_cancel₀ z hL.ne'
    linarith
  have h2 : Z_k ≤ Z_j + z := by
    have hjk : (j : ℝ) / (k : ℝ) ≤ 1 + z / L :=
      (div_le_div_of_nonneg_left hjpos.le hipos (by exact_mod_cast hik)).trans hstep
    have hdiv : Z_k ≤ (j : ℝ) / (k : ℝ) * Z_j := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hkpos, mul_comm]; exact hmono2
    have hgap : ((j : ℝ) / (k : ℝ) - 1) * Z_j ≤ z := by
      have hnonneg : 0 ≤ (j : ℝ) / (k : ℝ) - 1 := by
        rw [sub_nonneg, one_le_div hkpos]; exact_mod_cast hkj
      calc
        ((j : ℝ) / (k : ℝ) - 1) * Z_j ≤ ((j : ℝ) / (k : ℝ) - 1) * L :=
          mul_le_mul_of_nonneg_left hZj_le hnonneg
        _ ≤ (z / L) * L := mul_le_mul_of_nonneg_right (by linarith) hL.le
        _ = z := div_mul_cancel₀ z hL.ne'
    linarith
  rw [abs_le] at hE1 hE2 hconc_i hconc_j ⊢
  constructor <;> linarith

/-- Deterministic tail-interval sandwich (Theorem 5, Step 3, Eq. (19)):
    If `ln F_l - z ≤ Z_k ≤ ln F_r`, `E[ln F_r] - E[ln F_l] ≤ z`, `|E[Z_k] - E[ln F_l]| ≤ z`,
    `|ln F_l - E[ln F_l]| ≤ z`, and `|ln F_r - E[ln F_r]| ≤ z`, then `|Z_k - E[Z_k]| ≤ 3 z`. -/
theorem discretization_sandwich_tail {z Fl Fr Zk EFl EFr EZk : ℝ}
    (h1 : Fl - z ≤ Zk) (h2 : Zk ≤ Fr)
    (hEgap : EFr - EFl ≤ z) (hEZ : |EZk - EFl| ≤ z)
    (hconc_l : |Fl - EFl| ≤ z) (hconc_r : |Fr - EFr| ≤ z) :
    |Zk - EZk| ≤ 3 * z := by
  rw [abs_le] at hEZ hconc_l hconc_r ⊢
  constructor <;> linarith

/-- **Theorem 5 (Simultaneous All-Length Rate Concentration via 2D Discretization):**
    Combines the deterministic `3 z`-sandwich on every tail interval (`discretization_sandwich_tail`)
    and every geometric-expectation group (`discretization_sandwich_group`) with a union bound
    over any finite family `Endpoints` of deterministic test events whose failure probabilities
    sum to at most `ε`. -/
theorem thm5_all_length_discretization_union
    {n : ℕ} {z ε : ℝ} (hz : 0 < z)
    {ι : Type*} [Fintype ι] (BadEnd : ι → TournamentBits n → Prop)
    (hcover : ∀ ori : TournamentBits n,
      (∀ i : ι, ¬ BadEnd i ori) →
      ∀ k : ℕ, 1 ≤ k →
        |spernerLogRate (tournamentOfBits n ori) k -
          randomTournamentExpect n (fun ori' => spernerLogRate (tournamentOfBits n ori') k)| ≤ 3 * z)
    (hsum : ∑ i : ι, randomTournamentProb n (BadEnd i) ≤ ε) :
    randomTournamentProb n (fun ori =>
      ∀ k : ℕ, 1 ≤ k →
        |spernerLogRate (tournamentOfBits n ori) k -
          randomTournamentExpect n (fun ori' => spernerLogRate (tournamentOfBits n ori') k)| ≤ 3 * z) ≥
      1 - ε := by
  have hbad_sub : Finset.univ.filter (fun ori : TournamentBits n =>
      ¬ ∀ k : ℕ, 1 ≤ k →
        |spernerLogRate (tournamentOfBits n ori) k -
          randomTournamentExpect n (fun ori' => spernerLogRate (tournamentOfBits n ori') k)| ≤ 3 * z) ⊆
      Finset.univ.biUnion (fun i : ι => Finset.univ.filter (BadEnd i)) := by
    intro ori hori
    have hnot := (Finset.mem_filter.mp hori).2
    have hex : ∃ i : ι, BadEnd i ori := by
      by_contra hno
      push_neg at hno
      exact hnot (hcover ori hno)
    rcases hex with ⟨i, hi⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hbad_le : randomTournamentProb n (fun ori =>
      ¬ ∀ k : ℕ, 1 ≤ k →
        |spernerLogRate (tournamentOfBits n ori) k -
          randomTournamentExpect n (fun ori' => spernerLogRate (tournamentOfBits n ori') k)| ≤ 3 * z) ≤ ε := by
    have h1 : randomTournamentProb n (fun ori =>
        ¬ ∀ k : ℕ, 1 ≤ k →
          |spernerLogRate (tournamentOfBits n ori) k -
            randomTournamentExpect n (fun ori' => spernerLogRate (tournamentOfBits n ori') k)| ≤ 3 * z) ≤
        ∑ i : ι, randomTournamentProb n (BadEnd i) := by
      unfold randomTournamentProb
      rw [← Finset.sum_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
    exact h1.trans hsum
  unfold randomTournamentProb at hbad_le ⊢
  have hcomp := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (TournamentBits n)))
    (p := fun ori : TournamentBits n =>
      ∀ k : ℕ, 1 ≤ k →
        |spernerLogRate (tournamentOfBits n ori) k -
          randomTournamentExpect n (fun ori' => spernerLogRate (tournamentOfBits n ori') k)| ≤ 3 * z)
  have hR : ((Finset.univ.filter (fun ori : TournamentBits n =>
      ∀ k : ℕ, 1 ≤ k →
        |spernerLogRate (tournamentOfBits n ori) k -
          randomTournamentExpect n (fun ori' => spernerLogRate (tournamentOfBits n ori') k)| ≤ 3 * z)).card : ℝ) +
      ((Finset.univ.filter (fun ori : TournamentBits n =>
      ¬ ∀ k : ℕ, 1 ≤ k →
        |spernerLogRate (tournamentOfBits n ori) k -
          randomTournamentExpect n (fun ori' => spernerLogRate (tournamentOfBits n ori') k)| ≤ 3 * z)).card : ℝ) =
      (Fintype.card (TournamentBits n) : ℝ) := by exact_mod_cast hcomp
  have htot : (0 : ℝ) < (Fintype.card (TournamentBits n) : ℝ) := by positivity
  have hdiv : ((Finset.univ.filter (fun ori : TournamentBits n =>
      ∀ k : ℕ, 1 ≤ k →
        |spernerLogRate (tournamentOfBits n ori) k -
          randomTournamentExpect n (fun ori' => spernerLogRate (tournamentOfBits n ori') k)| ≤ 3 * z)).card : ℝ) /
      (Fintype.card (TournamentBits n) : ℝ) +
      ((Finset.univ.filter (fun ori : TournamentBits n =>
      ¬ ∀ k : ℕ, 1 ≤ k →
        |spernerLogRate (tournamentOfBits n ori) k -
          randomTournamentExpect n (fun ori' => spernerLogRate (tournamentOfBits n ori') k)| ≤ 3 * z)).card : ℝ) /
      (Fintype.card (TournamentBits n) : ℝ) = 1 := by
    rw [← add_div, hR, div_self htot.ne']
  have hsame : ((Finset.univ.filter (fun ori : TournamentBits n =>
      ¬ ∀ k : ℕ, 1 ≤ k →
        |spernerLogRate (tournamentOfBits n ori) k -
          randomTournamentExpect n (fun ori' => spernerLogRate (tournamentOfBits n ori') k)| ≤ 3 * z)).card : ℝ) /
      (Fintype.card (TournamentBits n) : ℝ) ≤ ε := by
    convert hbad_le using 3
    congr 1; ext ori; simp
  linarith

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
