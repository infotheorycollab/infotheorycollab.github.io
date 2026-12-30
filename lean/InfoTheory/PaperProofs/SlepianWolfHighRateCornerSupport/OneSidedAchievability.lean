import InfoTheory.PaperProofs.SlepianWolfHighRateCornerSupport.OneSidedConverse
import InfoTheory.PaperProofs.SlepianWolfHighRateCornerSupport.MapDecoder

/-!
# Theorem 1(b): Exact One-Sided Corner Achievability (`E_↗^{SI}(P) = Ê₁(P)`)

Formalizes Theorem 1(b) of `paper/slepian-wolf-high-rate-corner/main.tex`:
- `exists_quantized_joint_type`: columnwise integer quantization preserving exact `X`-marginal.
- `exists_shell_covering`: deterministic greedy covering of a uniform-degree bipartite relation.
- `thm1b_si_achievability`: `hatE1 P ≤ siCornerLimit P` for every strictly positive `P : ProbDist (X × Y)`
  with `2 ≤ |X|`, proved via low-entropy singleton isolation, smoothed auxiliary shell covering,
  conditional conflict-graph coloring (`exists_proper_coloring_of_maxDeg`), bin balancing
  (`exists_balanced_refinement`), and MAP decoding (`siCodeError_mapDecoder_le`).
- `thm1b_exact_si_corner`: exact one-sided corner `siCornerLimit P = hatE1 P` (unconditional for
  `|X| = 2`, and conditional on `ZeroRateCCConverse` for general `|X| ≥ 2`).
-/

open scoped BigOperators Classical
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.SlepianWolfErrorExponent
open InfoTheory.Known.Certificates.SlepianWolfErrorExponent

namespace InfoTheory.PaperProofs.SlepianWolfHighRateCorner

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

private lemma probDist_eq_of_pmf_eq {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; exact funext h

private lemma klDivergence_eq_ite_zero {α : Type*} [Fintype α] (P Q : ProbDist α) :
    klDivergence P Q = ∑ a : α, if P.pmf a = 0 then 0 else P.pmf a * log2 (P.pmf a / Q.pmf a) := by
  unfold klDivergence
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : P.pmf a = 0
  · simp [h]
  · have hpos : 0 < P.pmf a := lt_of_le_of_ne (P.nonneg a) (Ne.symm h)
    rw [if_neg (not_le.mpr hpos), if_neg h]

private lemma shannonEntropy_eq_neg_ite_zero {α : Type*} [Fintype α] (P : ProbDist α) :
    shannonEntropy P = -(∑ a : α, if P.pmf a = 0 then 0 else P.pmf a * log2 (P.pmf a)) := by
  unfold shannonEntropy negPLogP
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : P.pmf a = 0
  · simp [h]
  · have hpos : 0 < P.pmf a := lt_of_le_of_ne (P.nonneg a) (Ne.symm h)
    rw [if_neg (not_le.mpr hpos), if_neg h]; ring

/-! ### Helper: `siErrorExponent` lower bound from eventual error decay -/

/-- Minimum side-information error probability is bounded below by `pmin ^ n` when `M₁ < |X|^n`. -/
lemma siMinError_ge_min_pmf_pow [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (n M₁ : ℕ) (hM₁ : 0 < M₁) (hM₁_lt : M₁ < (Fintype.card X) ^ n) :
    (Finset.univ.inf' Finset.univ_nonempty (fun p : X × Y => P.pmf p)) ^ n ≤
      siMinError P n M₁ := by
  set pmin := Finset.univ.inf' Finset.univ_nonempty (fun p : X × Y => P.pmf p)
  haveI : Nonempty (Fin M₁) := ⟨⟨0, hM₁⟩⟩
  unfold siMinError
  refine le_csInf ⟨siCodeError P n M₁ (fun _ : Fin n → X => (⟨0, hM₁⟩ : Fin M₁))
      (fun _ => fun _ => Classical.arbitrary X), _, _, rfl⟩ ?_
  rintro _ ⟨f, d, rfl⟩
  have hcard_lt : Fintype.card (Fin M₁) < Fintype.card (Fin n → X) := by
    simpa [Fintype.card_fun, Fintype.card_fin] using hM₁_lt
  obtain ⟨x₁, x₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard_lt
  let y₀ : Fin n → Y := fun _ => Classical.arbitrary Y
  have herr : d (f x₁, y₀) ≠ x₁ ∨ d (f x₂, y₀) ≠ x₂ := by
    by_contra h; push Not at h
    exact hne (h.1.symm.trans ((congrArg (fun m => d (m, y₀)) hfeq).trans h.2))
  obtain ⟨x₀, herr0⟩ : ∃ x₀ : Fin n → X, d (f x₀, y₀) ≠ x₀ :=
    herr.elim (fun h => ⟨x₁, h⟩) (fun h => ⟨x₂, h⟩)
  unfold siCodeError
  have hge1 : prodProb P x₀ y₀ ≤
      ∑ y : Fin n → Y, if d (f x₀, y) ≠ x₀ then prodProb P x₀ y else 0 := by
    calc prodProb P x₀ y₀
        = if d (f x₀, y₀) ≠ x₀ then prodProb P x₀ y₀ else 0 := (if_pos herr0).symm
      _ ≤ _ := Finset.single_le_sum
          (f := fun y => if d (f x₀, y) ≠ x₀ then prodProb P x₀ y else 0)
          (fun y _ => by split_ifs; exact prodProb_nonneg _ _ _; exact le_rfl)
          (Finset.mem_univ y₀)
  have hge2 := le_trans hge1 (Finset.single_le_sum
    (f := fun x => ∑ y : Fin n → Y, if d (f x, y) ≠ x then prodProb P x y else 0)
    (fun x _ => Finset.sum_nonneg fun y _ => by split_ifs; exact prodProb_nonneg _ _ _; exact le_rfl)
    (Finset.mem_univ x₀))
  have hprod_ge : pmin ^ n ≤ prodProb P x₀ y₀ := by
    unfold prodProb
    have hpmin_nn : 0 ≤ pmin := by
      dsimp [pmin]; rw [Finset.le_inf'_iff]; intro p _; exact P.nonneg p
    calc pmin ^ n = ∏ _i : Fin n, pmin := by simp
      _ ≤ ∏ i : Fin n, P.pmf (x₀ i, y₀ i) := by
          gcongr with i
          exact Finset.inf'_le (f := fun p : X × Y => P.pmf p) (Finset.mem_univ (x₀ i, y₀ i))
  exact le_trans hprod_ge hge2

/-- If `siMinError P n M₁ ≤ 2^(-n * (E - ε))` eventually for every `ε > 0`, then
    `E ≤ siErrorExponent P R₁` (for `0 ≤ R₁ < log₂ |X|`). -/
lemma siErrorExponent_ge_of_eventually_le [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y))
    {R₁ E : ℝ} (hR₁0 : 0 ≤ R₁) (hR₁lt : R₁ < log2 (Fintype.card X : ℝ))
    (hdecay : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      let M₁ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
      siMinError P n M₁ ≤ (2 : ℝ) ^ (-(n : ℝ) * (E - ε))) :
    E ≤ siErrorExponent P R₁ := by
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hbdd : BddAbove {E' : ℝ | ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N,
      let M₁ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
      siMinError P n M₁ ≤ (2 : ℝ) ^ (-(n : ℝ) * (E' - ε))} := by
    set pmin := Finset.univ.inf' Finset.univ_nonempty (fun p : X × Y => P.pmf p)
    have hpmin_pos : 0 < pmin := by
      rw [Finset.lt_inf'_iff]; intro p _; exact hpos p.1 p.2
    refine ⟨-log2 pmin, fun E' hE' => ?_⟩
    by_contra hgt; push Not at hgt
    set ε := (E' - (-log2 pmin)) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨N₁, hN₁⟩ := hE' ε hε
    have hgap : 0 < log2 (Fintype.card X : ℝ) - R₁ := by linarith
    have ht_gap : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n : ℝ) * (log2 (Fintype.card X : ℝ) - R₁)))
        Filter.atTop (nhds 0) := by
      have hb : (2 : ℝ) ^ (-(log2 (Fintype.card X : ℝ) - R₁)) < 1 := by
        simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : -(log2 (Fintype.card X : ℝ) - R₁) < 0)
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hb).congr fun n => by
        rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; congr 1; ring
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp ht_gap 1 zero_lt_one
    set n := max N₁ (max N₂ 1)
    have hn_pos : 0 < n := by omega
    have h1 := hN₁ n (le_max_left _ _)
    have hgap_lt : (2 : ℝ) ^ (-(n : ℝ) * (log2 (Fintype.card X : ℝ) - R₁)) < 1 := by
      have := hN₂ n (le_trans (le_max_left _ _) (le_max_right _ _))
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    set M₁ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    have hM1_lt : M₁ < (Fintype.card X) ^ n := by
      have hM1_le : (M₁ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := by
        dsimp only [M₁]; rw [Nat.cast_max, Nat.cast_one]
        exact max_le (Real.one_le_rpow one_le_two (by positivity)) (Nat.floor_le (by positivity))
      have hXn : ((Fintype.card X : ℝ) ^ n) = (2 : ℝ) ^ ((n : ℝ) * log2 (Fintype.card X : ℝ)) := by
        conv_lhs => rw [← Real.rpow_natCast, ← two_rpow_log2 hXpos, ← Real.rpow_mul two_pos.le, mul_comm]
      have hlt_r : (M₁ : ℝ) < (Fintype.card X : ℝ) ^ n := by
        rw [hXn]
        calc (M₁ : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := hM1_le
          _ = (2 : ℝ) ^ (-(n : ℝ) * (log2 (Fintype.card X : ℝ) - R₁)) *
                (2 : ℝ) ^ ((n : ℝ) * log2 (Fintype.card X : ℝ)) := by
              rw [← Real.rpow_add two_pos]; congr 1; ring
          _ < 1 * (2 : ℝ) ^ ((n : ℝ) * log2 (Fintype.card X : ℝ)) :=
              mul_lt_mul_of_pos_right hgap_lt (by positivity)
          _ = _ := one_mul _
      exact_mod_cast hlt_r
    have hpe_ge := siMinError_ge_min_pmf_pow P n M₁ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)) hM1_lt
    have hle := le_trans hpe_ge h1
    have hpmin_eq : pmin ^ n = (2 : ℝ) ^ ((n : ℝ) * log2 pmin) := by
      conv_lhs => rw [← Real.rpow_natCast, ← two_rpow_log2 hpmin_pos, ← Real.rpow_mul two_pos.le, mul_comm]
    rw [hpmin_eq] at hle
    have hexp := (Real.rpow_le_rpow_left_iff one_lt_two).mp hle
    have hn_pos_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have : log2 pmin ≤ -(E' - ε) := by nlinarith
    dsimp [ε] at this; linarith
  unfold siErrorExponent
  exact le_csSup hbdd hdecay

/-! ### Columnwise Integer Quantization -/

/-- Columnwise integer quantization: given nonnegative reals `t : Fin K → X → ℝ` whose column sums
    equal integers `c : X → ℕ`, there exist integers `N : Fin K → X → ℕ` with exact column sums
    `∑ a, N a x = c x` and entrywise error `|(N a x : ℝ) - t a x| ≤ 1`. -/
lemma exists_quantized_joint_counts {K : ℕ} (hK : 0 < K)
    (t : Fin K → X → ℝ) (ht_nn : ∀ a x, 0 ≤ t a x)
    (c : X → ℕ) (hsum : ∀ x, ∑ a : Fin K, t a x = (c x : ℝ)) :
    ∃ N : Fin K → X → ℕ,
      (∀ x, ∑ a : Fin K, N a x = c x) ∧
      (∀ a x, |(N a x : ℝ) - t a x| ≤ 1) := by
  let fl : Fin K → X → ℕ := fun a x => Nat.floor (t a x)
  let rem : X → ℕ := fun x => c x - ∑ a : Fin K, fl a x
  have hfl_le : ∀ x, ∑ a : Fin K, fl a x ≤ c x := fun x => by
    have h1 : ((∑ a : Fin K, fl a x : ℕ) : ℝ) ≤ (c x : ℝ) := by
      rw [Nat.cast_sum, ← hsum x]
      exact Finset.sum_le_sum fun a _ => Nat.floor_le (ht_nn a x)
    exact_mod_cast h1
  have hrem_lt : ∀ x, rem x < K := fun x => by
    have h1 : (c x : ℝ) < ((∑ a : Fin K, fl a x : ℕ) : ℝ) + (K : ℝ) := by
      rw [← hsum x, Nat.cast_sum]
      have hlt : ∑ a : Fin K, t a x < ∑ a : Fin K, ((fl a x : ℝ) + 1) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
          fun a _ => Nat.lt_floor_add_one (t a x)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hlt
      exact hlt
    have h2 : c x < (∑ a : Fin K, fl a x) + K := by exact_mod_cast h1
    dsimp [rem]; omega
  refine ⟨fun a x => fl a x + if a.val < rem x then 1 else 0, fun x => ?_, fun a x => ?_⟩
  · rw [Finset.sum_add_distrib]
    have hcard : (∑ a : Fin K, if a.val < rem x then (1 : ℕ) else 0) = rem x := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
      have hbij : (Finset.univ.filter fun a : Fin K => a.val < rem x).card = (Finset.range (rem x)).card := by
        refine Finset.card_bij (fun a _ => a.val) (fun a ha => Finset.mem_range.mpr (Finset.mem_filter.mp ha).2)
          (fun a₁ _ a₂ _ h => Fin.ext h) (fun m hm => ?_)
        have hm_lt : m < rem x := Finset.mem_range.mp hm
        exact ⟨⟨m, lt_trans hm_lt (hrem_lt x)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_lt⟩, rfl⟩
      rw [hbij, Finset.card_range]
    rw [hcard]; dsimp [rem]; exact Nat.add_sub_of_le (hfl_le x)
  · have hlo : (fl a x : ℝ) ≤ t a x := Nat.floor_le (ht_nn a x)
    have hhi : t a x < (fl a x : ℝ) + 1 := Nat.lt_floor_add_one (t a x)
    push_cast; split_ifs
    · rw [abs_le]; constructor <;> linarith
    · rw [add_zero, abs_le]; constructor <;> linarith

/-! ### Deterministic Greedy Set Cover -/

/-- Deterministic greedy set cover: if every `u ∈ U` is covered by at least `c_u ≥ 1` elements of
    `A` (`|A| ≥ 1`), then `M = ⌈(ln |U| + 1) / (c_u / |A|)⌉` elements of `A` cover all of `U`. -/
lemma exists_shell_covering {U A : Type*} [Fintype U] [Fintype A] [DecidableEq U] [DecidableEq A]
    (Uset : Finset U) (Aset : Finset A) (hU : Uset.Nonempty) (hA : Aset.Nonempty)
    (cov : A → U → Prop) (c_u : ℕ) (hc_pos : 0 < c_u)
    (hdeg : ∀ u ∈ Uset, c_u ≤ (Aset.filter fun a => cov a u).card) :
    let p := (c_u : ℝ) / (Aset.card : ℝ)
    let M := Nat.ceil ((Real.log (Uset.card : ℝ) + 1) / p)
    ∃ f : Fin M → A, (∀ k, f k ∈ Aset) ∧ ∀ u ∈ Uset, ∃ k : Fin M, cov (f k) u := by
  intro p M
  have hA_pos : (0 : ℝ) < (Aset.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hU_pos : (0 : ℝ) < (Uset.card : ℝ) := Nat.cast_pos.mpr hU.card_pos
  have hp_pos : 0 < p := div_pos (Nat.cast_pos.mpr hc_pos) hA_pos
  have hp_le1 : p ≤ 1 := by
    obtain ⟨u₀, hu₀⟩ := hU
    have hle : c_u ≤ Aset.card := le_trans (hdeg u₀ hu₀) (Finset.card_filter_le _ _)
    exact (div_le_one hA_pos).mpr (by exact_mod_cast hle)
  -- Inductive greedy step: after `m` picks, there exists a subset of `Uset` uncovered of size `≤ |Uset| * (1 - p)^m`
  have hstep : ∀ S : Finset U, S ⊆ Uset → S.Nonempty →
      ∃ a ∈ Aset, ((S.filter fun u => ¬ cov a u).card : ℝ) ≤ (S.card : ℝ) * (1 - p) := fun S hS hSne => by
    have hsum_ge : S.card * c_u ≤ ∑ a ∈ Aset, (S.filter fun u => cov a u).card := by
      have h1 : ∑ u ∈ S, c_u ≤ ∑ u ∈ S, (Aset.filter fun a => cov a u).card :=
        Finset.sum_le_sum fun u hu => hdeg u (hS hu)
      rw [Finset.sum_const, smul_eq_mul] at h1
      have hswap : ∑ u ∈ S, (Aset.filter fun a => cov a u).card =
          ∑ a ∈ Aset, (S.filter fun u => cov a u).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      linarith
    obtain ⟨a, ha_mem, ha_ge⟩ : ∃ a ∈ Aset, (S.card : ℝ) * p ≤ ((S.filter fun u => cov a u).card : ℝ) := by
      by_contra hall; push Not at hall
      have hlt := Finset.sum_lt_sum_of_nonempty hA hall
      rw [Finset.sum_const, nsmul_eq_mul] at hlt
      have heq : (Aset.card : ℝ) * ((S.card : ℝ) * p) = (S.card : ℝ) * (c_u : ℝ) := by
        dsimp [p]; field_simp
      have hge_r : (S.card : ℝ) * (c_u : ℝ) ≤ ∑ a ∈ Aset, ((S.filter fun u => cov a u).card : ℝ) := by
        exact_mod_cast hsum_ge
      linarith
    refine ⟨a, ha_mem, ?_⟩
    have hpart := Finset.card_filter_add_card_filter_not (s := S) (p := fun u => cov a u)
    have hpart_r : ((S.filter fun u => cov a u).card : ℝ) + ((S.filter fun u => ¬ cov a u).card : ℝ) = (S.card : ℝ) := by
      exact_mod_cast hpart
    linarith
  -- By induction on `m`, pick `m` elements of `Aset` leaving uncovered set of size `≤ |Uset| * (1 - p)^m`
  have hind : ∀ m : ℕ, ∃ f : Fin m → A, (∀ k, f k ∈ Aset) ∧
      ((Uset.filter fun u => ∀ k : Fin m, ¬ cov (f k) u).card : ℝ) ≤ (Uset.card : ℝ) * (1 - p) ^ m := by
    intro m
    induction m with
    | zero =>
      refine ⟨Fin.elim0, fun k => k.elim0, ?_⟩
      simp
    | succ m ih =>
      obtain ⟨f, hfA, hcard⟩ := ih
      set S := Uset.filter fun u => ∀ k : Fin m, ¬ cov (f k) u
      by_cases hSne : S.Nonempty
      · obtain ⟨a, haA, ha_le⟩ := hstep S (Finset.filter_subset _ _) hSne
        let f' : Fin (m + 1) → A := Fin.snoc f a
        refine ⟨f', fun k => by refine Fin.lastCases ?_ (fun j => ?_) k <;> simp [f', haA, hfA], ?_⟩
        have hfilt_eq : (Uset.filter fun u => ∀ k : Fin (m + 1), ¬ cov (f' k) u) =
            S.filter fun u => ¬ cov a u := by
          ext u; simp only [Finset.mem_filter, S, f']
          constructor
          · rintro ⟨hu, hall⟩
            exact ⟨⟨hu, fun j => by simpa [Fin.snoc_castSucc] using hall j.castSucc⟩,
                   by simpa [Fin.snoc_last] using hall (Fin.last m)⟩
          · rintro ⟨⟨hu, hall⟩, ha⟩
            refine ⟨hu, fun k => Fin.lastCases ?_ (fun j => ?_) k⟩
            · simpa [Fin.snoc_last] using ha
            · simpa [Fin.snoc_castSucc] using hall j
        rw [hfilt_eq]
        calc ((S.filter fun u => ¬ cov a u).card : ℝ)
            ≤ (S.card : ℝ) * (1 - p) := ha_le
          _ ≤ ((Uset.card : ℝ) * (1 - p) ^ m) * (1 - p) :=
              mul_le_mul_of_nonneg_right hcard (by linarith)
          _ = (Uset.card : ℝ) * (1 - p) ^ (m + 1) := by rw [pow_succ]; ring
      · rw [Finset.not_nonempty_iff_eq_empty] at hSne
        obtain ⟨a₀, ha₀⟩ := hA
        let f' : Fin (m + 1) → A := Fin.snoc f a₀
        refine ⟨f', fun k => by refine Fin.lastCases ?_ (fun j => ?_) k <;> simp [f', ha₀, hfA], ?_⟩
        have hsub : (Uset.filter fun u => ∀ k : Fin (m + 1), ¬ cov (f' k) u) ⊆ S := by
          intro u hu
          have := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨this.1, fun j => by simpa [f', Fin.snoc_castSucc] using this.2 j.castSucc⟩
        have hempty : (Uset.filter fun u => ∀ k : Fin (m + 1), ¬ cov (f' k) u) = ∅ :=
          Finset.subset_empty.mp (hSne ▸ hsub)
        rw [hempty, Finset.card_empty, Nat.cast_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  obtain ⟨f, hfA, hcardM⟩ := hind M
  refine ⟨f, hfA, fun u hu => ?_⟩
  -- Show `(Uset.card : ℝ) * (1 - p)^M < 1`, so the uncovered set is empty!
  have h1p_le : (1 - p) ^ M ≤ Real.exp (-((M : ℝ) * p)) := by
    have hbase : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    calc (1 - p) ^ M ≤ (Real.exp (-p)) ^ M := pow_le_pow_left₀ (by linarith) hbase M
      _ = Real.exp (-((M : ℝ) * p)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hM_ge : Real.log (Uset.card : ℝ) + 1 ≤ (M : ℝ) * p := by
    have h1 : (Real.log (Uset.card : ℝ) + 1) / p ≤ (M : ℝ) := Nat.le_ceil _
    exact (div_le_iff₀ hp_pos).mp h1
  have hlt1 : (Uset.card : ℝ) * (1 - p) ^ M < 1 := by
    calc (Uset.card : ℝ) * (1 - p) ^ M
        ≤ (Uset.card : ℝ) * Real.exp (-((M : ℝ) * p)) := mul_le_mul_of_nonneg_left h1p_le (by positivity)
      _ ≤ (Uset.card : ℝ) * Real.exp (-(Real.log (Uset.card : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      _ = (Uset.card : ℝ) * (Real.exp (-Real.log (Uset.card : ℝ)) * Real.exp (-1)) := by
          rw [neg_add, Real.exp_add]
      _ = Real.exp (-1) := by
          rw [Real.exp_neg, Real.exp_log hU_pos]; field_simp
      _ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hzero : (Uset.filter fun u => ∀ k : Fin M, ¬ cov (f k) u).card = 0 := by
    have hlt_nat : (Uset.filter fun u => ∀ k : Fin M, ¬ cov (f k) u).card < 1 := by
      exact_mod_cast lt_of_le_of_lt hcardM hlt1
    omega
  by_contra hnot; push Not at hnot
  have hmem : u ∈ Uset.filter fun u => ∀ k : Fin M, ¬ cov (f k) u :=
    Finset.mem_filter.mpr ⟨hu, hnot⟩
  have hpos := Finset.card_pos.mpr ⟨u, hmem⟩
  omega

/-! ### Conditional Type-Class Symmetry and KL–Entropy Identity -/

/-- Two sequences of the same empirical distribution differ by a coordinate permutation. -/
lemma exists_perm_of_empiricalType_eq {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 0 < n) {x x' : Fin n → α}
    (heq : empiricalType hn x = empiricalType hn x') :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, x' (σ i) = x i := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcard : ∀ a : α, (Finset.univ.filter fun i : Fin n => x i = a).card =
      (Finset.univ.filter fun i : Fin n => x' i = a).card := fun a => by
    have hpmf : (empiricalType hn x).pmf a = (empiricalType hn x').pmf a := congrFun (congrArg ProbDist.pmf heq) a
    dsimp [empiricalType, typeCount] at hpmf
    have hmul : ((Finset.univ.filter fun i : Fin n => x i = a).card : ℝ) =
        ((Finset.univ.filter fun i : Fin n => x' i = a).card : ℝ) := by
      have h1 := (div_left_inj₀ hn_pos.ne').mp hpmf
      convert h1 using 2 <;>
        exact Finset.card_bij (fun i _ => i) (fun _ h => by simpa using h)
          (fun _ _ _ _ h => h) (fun i h => ⟨i, by simpa using h, rfl⟩)
    exact_mod_cast hmul
  -- Choose a bijection on each fiber `a`
  let e : ∀ a : α, {i : Fin n // x i = a} ≃ {i : Fin n // x' i = a} := fun a =>
    Fintype.equivOfCardEq (show Fintype.card {i : Fin n // x i = a} = Fintype.card {i : Fin n // x' i = a} by
      simp [Fintype.card_subtype, hcard a])
  let fwd : Fin n → Fin n := fun i => (e (x i) ⟨i, rfl⟩).val
  let bwd : Fin n → Fin n := fun j => ((e (x' j)).symm ⟨j, rfl⟩).val
  have hfwd_val : ∀ i : Fin n, x' (fwd i) = x i := fun i => (e (x i) ⟨i, rfl⟩).property
  have hbwd_val : ∀ j : Fin n, x (bwd j) = x' j := fun j => ((e (x' j)).symm ⟨j, rfl⟩).property
  refine ⟨⟨fwd, bwd, ?_, ?_⟩, hfwd_val⟩
  · intro i
    dsimp [bwd]
    have hsymm : ∀ (a b : α) (_ : a = b) (u : {j : Fin n // x' j = a}) (v : {j : Fin n // x' j = b}),
        u.val = v.val → ((e a).symm u).val = ((e b).symm v).val := by
      rintro a _ rfl u v h; rw [Subtype.ext h]
    have hstep := hsymm (x' (fwd i)) (x i) (hfwd_val i) ⟨fwd i, rfl⟩ (e (x i) ⟨i, rfl⟩) rfl
    rw [Equiv.symm_apply_apply] at hstep
    exact hstep
  · intro j
    dsimp [fwd]
    have hfwd : ∀ (a b : α) (_ : a = b) (u : {i : Fin n // x i = a}) (v : {i : Fin n // x i = b}),
        u.val = v.val → (e a u).val = (e b v).val := by
      rintro a _ rfl u v h; rw [Subtype.ext h]
    have hstep := hfwd (x (bwd j)) (x' j) (hbwd_val j) ⟨bwd j, rfl⟩ ((e (x' j)).symm ⟨j, rfl⟩) rfl
    rw [Equiv.apply_symm_apply] at hstep
    exact hstep

/-- Empirical distribution is invariant under coordinate permutation. -/
lemma empiricalType_comp_perm {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (hn : 0 < n) (x : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    empiricalType hn (x ∘ σ) = empiricalType hn x := by
  apply probDist_eq_of_pmf_eq; intro a
  dsimp [empiricalType, typeCount]
  congr 1
  have hcard : (Finset.univ.filter fun i : Fin n => x (σ i) = a).card =
      (Finset.univ.filter fun i : Fin n => x i = a).card := by
    refine Finset.card_bij (fun i _ => σ i)
      (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun i₁ _ i₂ _ h => σ.injective h)
      (fun j hj => ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.mp hj).2⟩, σ.apply_symm_apply j⟩)
  convert (by exact_mod_cast hcard : ((Finset.univ.filter fun i : Fin n => x (σ i) = a).card : ℝ) =
    ((Finset.univ.filter fun i : Fin n => x i = a).card : ℝ))

/-- First marginal of a pair empirical distribution equals the empirical distribution of the first coordinate. -/
lemma empiricalType_fst {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {n : ℕ} (hn : 0 < n) (x : Fin n → α) (y : Fin n → β) :
    (empiricalType hn (fun i => (x i, y i))).fst = empiricalType hn x := by
  apply probDist_eq_of_pmf_eq; intro a
  dsimp [ProbDist.fst, empiricalType, typeCount]
  rw [← Finset.sum_div]
  congr 1
  have hnat : (∑ b : β, (Finset.univ.filter fun i : Fin n => (x i, y i) = (a, b)).card) =
      (Finset.univ.filter fun i : Fin n => x i = a).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := y) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1; ext i; simp [Prod.mk.injEq]
  convert (by exact_mod_cast hnat : (∑ b : β, ((Finset.univ.filter fun i : Fin n => (x i, y i) = (a, b)).card : ℝ)) =
    ((Finset.univ.filter fun i : Fin n => x i = a).card : ℝ))

/-- Second marginal of a pair empirical distribution equals the empirical distribution of the second coordinate. -/
lemma empiricalType_snd {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {n : ℕ} (hn : 0 < n) (x : Fin n → α) (y : Fin n → β) :
    (empiricalType hn (fun i => (x i, y i))).snd = empiricalType hn y := by
  apply probDist_eq_of_pmf_eq; intro b
  dsimp [ProbDist.snd, empiricalType, typeCount]
  rw [← Finset.sum_div]
  congr 1
  have hnat : (∑ a : α, (Finset.univ.filter fun i : Fin n => (x i, y i) = (a, b)).card) =
      (Finset.univ.filter fun i : Fin n => y i = b).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := x) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1; ext i; simp [Prod.mk.injEq, and_comm]
  convert (by exact_mod_cast hnat : (∑ a : α, ((Finset.univ.filter fun i : Fin n => (x i, y i) = (a, b)).card : ℝ)) =
    ((Finset.univ.filter fun i : Fin n => y i = b).card : ℝ))

/-- Conditional type-class cardinality identity: for any joint type `J` on `α × β` and any
    `x ∈ typeClass hn J.fst`, the fiber `{y | (x, y) ∈ typeClass hn J}` has size
    `|typeClass hn J| / |typeClass hn J.fst|` (exact product identity). -/
lemma card_typeClass_eq_mul_condFiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {n : ℕ} (hn : 0 < n) (J : ProbDist (α × β)) {x₀ : Fin n → α} (hx₀ : x₀ ∈ typeClass hn J.fst) :
    (typeClass hn J).card =
      (typeClass hn J.fst).card *
        (Finset.univ.filter fun y : Fin n → β => empiricalType hn (fun i => (x₀ i, y i)) = J).card := by
  -- Every `x ∈ typeClass hn J.fst` has the same fiber size as `x₀`
  have hfib_eq : ∀ x ∈ typeClass hn J.fst,
      (Finset.univ.filter fun y : Fin n → β => empiricalType hn (fun i => (x i, y i)) = J).card =
      (Finset.univ.filter fun y : Fin n → β => empiricalType hn (fun i => (x₀ i, y i)) = J).card := fun x hx => by
    have heq : empiricalType hn x = empiricalType hn x₀ := by
      have h1 : empiricalType hn x = J.fst := by simpa [typeClass] using hx
      have h2 : empiricalType hn x₀ = J.fst := by simpa [typeClass] using hx₀
      exact h1.trans h2.symm
    obtain ⟨σ, hσ⟩ := exists_perm_of_empiricalType_eq hn heq
    refine Finset.card_bij (fun y _ => y ∘ σ.symm) ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hcomp : (fun i => (x₀ i, (y ∘ σ.symm) i)) = (fun i => (x i, y i)) ∘ σ.symm := by
        funext i; dsimp [Function.comp]
        have := hσ (σ.symm i); rw [Equiv.apply_symm_apply] at this; rw [this]
      rw [hcomp, empiricalType_comp_perm hn _ σ.symm, hy.2]
    · intro y₁ _ y₂ _ h
      funext i; have := congrFun h (σ i); simpa using this
    · intro y' hy'
      rw [Finset.mem_filter] at hy'
      refine ⟨y' ∘ σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by funext i; simp⟩
      have hcomp : (fun i => (x i, (y' ∘ σ) i)) = (fun i => (x₀ i, y' i)) ∘ σ := by
        funext i; dsimp [Function.comp]; rw [hσ i]
      rw [hcomp, empiricalType_comp_perm hn _ σ, hy'.2]
  -- Partition `typeClass hn J` by first coordinate `x`
  have hbij : (typeClass hn J).card =
      ∑ x ∈ typeClass hn J.fst, (Finset.univ.filter fun y : Fin n → β => empiricalType hn (fun i => (x i, y i)) = J).card := by
    let proj : (Fin n → α × β) → (Fin n → α) := fun z i => (z i).1
    rw [Finset.card_eq_sum_card_fiberwise (f := proj) (t := typeClass hn J.fst) (fun z hz => by
      have hzJ : empiricalType hn z = J := by simpa [typeClass] using hz
      have h1 : empiricalType hn (proj z) = J.fst := by
        rw [← hzJ, ← empiricalType_fst hn (fun i => (z i).1) (fun i => (z i).2)]
      simpa [typeClass] using h1)]
    refine Finset.sum_congr rfl fun x hx => ?_
    refine Finset.card_bij (fun z _ i => (z i).2) ?_ ?_ ?_
    · intro z hz
      rw [Finset.mem_filter] at hz ⊢
      have hzJ : empiricalType hn z = J := by simpa [typeClass] using hz.1
      refine ⟨Finset.mem_univ _, ?_⟩
      have heqz : (fun i => (x i, (z i).2)) = z := by
        funext i; ext
        · exact (congrFun hz.2 i).symm
        · rfl
      rw [heqz, hzJ]
    · intro z₁ hz₁ z₂ hz₂ h
      have h1 := (Finset.mem_filter.mp hz₁).2
      have h2 := (Finset.mem_filter.mp hz₂).2
      funext i; ext
      · exact (congrFun h1 i).trans (congrFun h2 i).symm
      · exact congrFun h i
    · intro y hy
      rw [Finset.mem_filter] at hy
      refine ⟨fun i => (x i, y i), Finset.mem_filter.mpr ⟨by simpa [typeClass] using hy.2, rfl⟩, rfl⟩
  rw [hbij, Finset.sum_congr rfl hfib_eq, Finset.sum_const, smul_eq_mul]

/-- Conditional-independence product distribution `(F × V ⊗ V)(a, x, x') = J(a, x) J(a, x') / F(a)`
    associated with a joint distribution `J : ProbDist (A × X)`. -/
noncomputable def condIndepTriple {A : Type*} [Fintype A] [DecidableEq A]
    (J : ProbDist (A × X)) : ProbDist ((A × X) × X) where
  pmf := fun t =>
    if J.fst.pmf t.1.1 = 0 then 0
    else J.pmf t.1 * J.pmf (t.1.1, t.2) / J.fst.pmf t.1.1
  nonneg := fun t => by
    split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (J.nonneg _) (J.nonneg _)) (J.fst.nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hinner : ∀ a : A, ∑ x : X, ∑ x' : X,
        (if J.fst.pmf a = 0 then 0 else J.pmf (a, x) * J.pmf (a, x') / J.fst.pmf a) = J.fst.pmf a := fun a => by
      by_cases ha : J.fst.pmf a = 0
      · simp [ha]
      · simp only [if_neg ha]
        have h1 : ∀ x : X, ∑ x' : X, J.pmf (a, x) * J.pmf (a, x') / J.fst.pmf a = J.pmf (a, x) := fun x => by
          rw [← Finset.sum_div, ← Finset.mul_sum]
          have hsum : ∑ x' : X, J.pmf (a, x') = J.fst.pmf a := rfl
          rw [hsum, mul_div_cancel_right₀ _ ha]
        simp_rw [h1]; rfl
    simp_rw [hinner]; exact J.fst.sum_one

/-- Exact KL-entropy identity: for any triple distribution `T` on `(A × X) × X` whose `(A, X)`-marginal
    and `(A, X')`-marginal both equal `J`,
    `D(T ‖ F × V ⊗ V) = 2 H(J) - H(F) - H(T)`. -/
lemma klDivergence_condIndepTriple {A : Type*} [Fintype A] [DecidableEq A]
    (J : ProbDist (A × X)) (T : ProbDist ((A × X) × X))
    (hax : T.fst = J)
    (hax' : ∀ a x', ∑ x : X, T.pmf ((a, x), x') = J.pmf (a, x')) :
    AbsCont T (condIndepTriple J) ∧
    klDivergence T (condIndepTriple J) = 2 * shannonEntropy J - shannonEntropy J.fst - shannonEntropy T := by
  have hle_ax : ∀ a x x', T.pmf ((a, x), x') ≤ J.pmf (a, x) := fun a x x' => by
    have h1 : J.pmf (a, x) = ∑ x'' : X, T.pmf ((a, x), x'') := by
      rw [← hax]; rfl
    rw [h1]
    exact Finset.single_le_sum (f := fun x'' => T.pmf ((a, x), x'')) (fun _ _ => T.nonneg _) (Finset.mem_univ x')
  have hle_ax' : ∀ a x x', T.pmf ((a, x), x') ≤ J.pmf (a, x') := fun a x x' => by
    rw [← hax' a x']
    exact Finset.single_le_sum (f := fun x'' => T.pmf ((a, x''), x')) (fun _ _ => T.nonneg _) (Finset.mem_univ x)
  have hle_a : ∀ a x, J.pmf (a, x) ≤ J.fst.pmf a := fun a x =>
    Finset.single_le_sum (f := fun x'' => J.pmf (a, x'')) (fun _ _ => J.nonneg _) (Finset.mem_univ x)
  have hac : AbsCont T (condIndepTriple J) := by
    intro ⟨⟨a, x⟩, x'⟩ hq
    dsimp [condIndepTriple] at hq
    by_cases ha : J.fst.pmf a = 0
    · have hj0 : J.pmf (a, x) = 0 := le_antisymm (ha ▸ hle_a a x) (J.nonneg _)
      exact le_antisymm (hj0 ▸ hle_ax a x x') (T.nonneg _)
    · rw [if_neg ha] at hq
      have hmul0 : J.pmf (a, x) * J.pmf (a, x') = 0 := (div_eq_zero_iff.mp hq).resolve_right ha
      rcases mul_eq_zero.mp hmul0 with h1 | h2
      · exact le_antisymm (h1 ▸ hle_ax a x x') (T.nonneg _)
      · exact le_antisymm (h2 ▸ hle_ax' a x x') (T.nonneg _)
  refine ⟨hac, ?_⟩
  rw [klDivergence_eq_ite_zero, shannonEntropy_eq_neg_ite_zero J, shannonEntropy_eq_neg_ite_zero J.fst,
    shannonEntropy_eq_neg_ite_zero T]
  have hterm : ∀ t : (A × X) × X,
      (if T.pmf t = 0 then 0 else T.pmf t * log2 (T.pmf t / (condIndepTriple J).pmf t)) =
      (if T.pmf t = 0 then 0 else T.pmf t * log2 (T.pmf t)) -
      (if J.pmf t.1 = 0 then 0 else T.pmf t * log2 (J.pmf t.1)) -
      (if J.pmf (t.1.1, t.2) = 0 then 0 else T.pmf t * log2 (J.pmf (t.1.1, t.2))) +
      (if J.fst.pmf t.1.1 = 0 then 0 else T.pmf t * log2 (J.fst.pmf t.1.1)) := fun ⟨⟨a, x⟩, x'⟩ => by
    by_cases ht : T.pmf ((a, x), x') = 0
    · simp [ht]
    · have ht_pos : 0 < T.pmf ((a, x), x') := lt_of_le_of_ne (T.nonneg _) (Ne.symm ht)
      have hj1_pos : 0 < J.pmf (a, x) := lt_of_lt_of_le ht_pos (hle_ax a x x')
      have hj2_pos : 0 < J.pmf (a, x') := lt_of_lt_of_le ht_pos (hle_ax' a x x')
      have ha_pos : 0 < J.fst.pmf a := lt_of_lt_of_le hj1_pos (hle_a a x)
      simp only [if_neg ht, if_neg hj1_pos.ne', if_neg hj2_pos.ne', if_neg ha_pos.ne']
      dsimp [condIndepTriple]
      rw [if_neg ha_pos.ne', div_div_eq_mul_div,
        log2_div (mul_pos ht_pos ha_pos) (mul_pos hj1_pos hj2_pos),
        log2_mul ht_pos ha_pos, log2_mul hj1_pos hj2_pos]
      ring
  rw [Finset.sum_congr rfl fun t _ => hterm t]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hS1 : (∑ t : (A × X) × X, if J.pmf t.1 = 0 then 0 else T.pmf t * log2 (J.pmf t.1)) =
      ∑ p : A × X, if J.pmf p = 0 then 0 else J.pmf p * log2 (J.pmf p) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : J.pmf p = 0
    · simp [hp]
    · simp only [if_neg hp, ← Finset.sum_mul]
      have : ∑ x' : X, T.pmf (p, x') = J.pmf p := by rw [← hax]; rfl
      rw [this]
  have hS2 : (∑ t : (A × X) × X, if J.pmf (t.1.1, t.2) = 0 then 0 else T.pmf t * log2 (J.pmf (t.1.1, t.2))) =
      ∑ p : A × X, if J.pmf p = 0 then 0 else J.pmf p * log2 (J.pmf p) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    by_cases hp : J.pmf (a, x') = 0
    · simp [hp]
    · simp only [if_neg hp, ← Finset.sum_mul, hax' a x']
  have hS3 : (∑ t : (A × X) × X, if J.fst.pmf t.1.1 = 0 then 0 else T.pmf t * log2 (J.fst.pmf t.1.1)) =
      ∑ a : A, if J.fst.pmf a = 0 then 0 else J.fst.pmf a * log2 (J.fst.pmf a) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : J.fst.pmf a = 0
    · simp [ha]
    · simp only [if_neg ha, ← Finset.sum_mul]
      have : ∑ x : X, ∑ x' : X, T.pmf ((a, x), x') = J.fst.pmf a := by
        have h1 : ∀ x : X, ∑ x' : X, T.pmf ((a, x), x') = J.pmf (a, x) := fun x => by rw [← hax]; rfl
        simp_rw [h1]; rfl
      rw [this]
  rw [hS1, hS2, hS3]; ring

/-! ### Theorem 1(b): Exact One-Sided Corner Achievability -/

set_option maxHeartbeats 4000000 in
/-- For any finite convex combination `U_X = ∑ a, F(a) V(·|a)` with strictly positive weights `F(a) > 0`,
    `-log₂|X| + ∑ a, F(a) * sourceQuadFormX P (V a) ≤ siCornerLimit P`. -/
lemma siCornerLimit_ge_convex_comb [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y)) (hcardX : 2 ≤ Fintype.card X)
    {K : ℕ} (hK : 0 < K) (F : ProbDist (Fin K)) (hF_pos : ∀ a : Fin K, 0 < F.pmf a)
    (V : Fin K → ProbDist X)
    (havg : ∀ x : X, ∑ a : Fin K, F.pmf a * (V a).pmf x = (ProbDist.uniform : ProbDist X).pmf x) :
    -log2 (Fintype.card X : ℝ) + ∑ a : Fin K, F.pmf a * sourceQuadFormX P (V a) ≤
      siCornerLimit P := by
  haveI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hXpos : (0 : ℝ) < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hXge2 : (2 : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast hcardX
  have hlogX_pos : 0 < log2 (Fintype.card X : ℝ) := by
    unfold log2; exact div_pos (Real.log_pos (by linarith)) (Real.log_pos one_lt_two)
  -- Maximum pairwise Bhattacharyya distance `C_P`
  set C_P := (Finset.univ : Finset (X × X)).sup' Finset.univ_nonempty (fun p => sourceBhattDistX P p.1 p.2)
  have hCP_ge : ∀ x x' : X, sourceBhattDistX P x x' ≤ C_P := fun x x' =>
    Finset.le_sup' (fun p : X × X => sourceBhattDistX P p.1 p.2) (Finset.mem_univ (x, x'))
  have hCP_nn : 0 ≤ C_P := by
    have h0 : sourceBhattDistX P (Classical.arbitrary X) (Classical.arbitrary X) ≤ C_P := hCP_ge _ _
    have hnn : 0 ≤ sourceBhattDistX P (Classical.arbitrary X) (Classical.arbitrary X) := by
      unfold sourceBhattDistX bhattKernelX
      have hsum_le : ∑ y : Y, Real.sqrt (P.pmf (Classical.arbitrary X, y) * P.pmf (Classical.arbitrary X, y)) ≤ 1 := by
        calc ∑ y : Y, Real.sqrt (P.pmf (Classical.arbitrary X, y) * P.pmf (Classical.arbitrary X, y))
            = ∑ y : Y, P.pmf (Classical.arbitrary X, y) :=
              Finset.sum_congr rfl fun y _ => Real.sqrt_mul_self (P.nonneg _)
          _ = P.fst.pmf (Classical.arbitrary X) := rfl
          _ ≤ ∑ x : X, P.fst.pmf x := Finset.single_le_sum (fun _ _ => P.fst.nonneg _) (Finset.mem_univ _)
          _ = 1 := P.fst.sum_one
      have hsum_pos : 0 < ∑ y : Y, Real.sqrt (P.pmf (Classical.arbitrary X, y) * P.pmf (Classical.arbitrary X, y)) :=
        Finset.sum_pos (fun y _ => Real.sqrt_pos.mpr (mul_pos (hpos _ _) (hpos _ _))) Finset.univ_nonempty
      have hlog_le : log2 (∑ y : Y, Real.sqrt (P.pmf (Classical.arbitrary X, y) * P.pmf (Classical.arbitrary X, y))) ≤ 0 := by
        unfold log2; exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hsum_pos.le hsum_le) (Real.log_pos one_lt_two).le
      linarith
    linarith
  set fmin := Finset.univ.inf' Finset.univ_nonempty (fun a : Fin K => F.pmf a)
  have hfmin_pos : 0 < fmin := by rw [Finset.lt_inf'_iff]; intro a _; exact hF_pos a
  -- It suffices to show `-log2 |X| + ∑ F(a) f_P(V a) ≤ siCornerLimit P + η` for every `η > 0`.
  refine le_of_forall_pos_le_add fun η hη => ?_
  -- Choose scale parameter `t ∈ (0, 1/2)` and set `α = t`, `δ = t^2`, `r = t^8`.
  set t := min (min (1 / (8 * (Fintype.card X : ℝ))) (1 / 4))
               (min (η / (2 * (1 + 6 * C_P))) (log2 (Fintype.card X : ℝ) / 2))
  have ht_pos : 0 < t := by
    dsimp [t]
    exact lt_min (lt_min (by positivity) (by norm_num)) (lt_min (div_pos hη (by linarith)) (by linarith))
  have ht_le_8X : t ≤ 1 / (8 * (Fintype.card X : ℝ)) := le_trans (min_le_left _ _) (min_le_left _ _)
  have ht_le_quarter : t ≤ 1 / 4 := le_trans (min_le_left _ _) (min_le_right _ _)
  have ht_le_eta : t ≤ η / (2 * (1 + 6 * C_P)) := le_trans (min_le_right _ _) (min_le_left _ _)
  have ht_le_logX : t ≤ log2 (Fintype.card X : ℝ) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
  set α := t
  set δ := t ^ 2
  set r := t ^ 8
  have hr_pos : 0 < r := pow_pos ht_pos 8
  have hr_le_half : r ≤ log2 (Fintype.card X : ℝ) / 2 := by
    have ht1 : t ≤ 1 := by linarith
    have hpow : t ^ 8 ≤ t := by
      calc t ^ 8 = t * t ^ 7 := by ring
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht_pos.le ht1) ht_pos.le
        _ = t := mul_one _
    linarith
  have hr_lt_logX : r < log2 (Fintype.card X : ℝ) := by linarith
  have hloss_lt : r + C_P * (δ + 4 * α + t) < η := by
    have ht1 : t ≤ 1 := by linarith
    have ht2 : t ^ 2 ≤ t := by nlinarith
    have ht8 : t ^ 8 ≤ t := by
      calc t ^ 8 = t * t ^ 7 := by ring
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht_pos.le ht1) ht_pos.le
        _ = t := mul_one _
    have hmul : (1 + 6 * C_P) * t ≤ η / 2 := by
      have := mul_le_mul_of_nonneg_left ht_le_eta (by linarith : (0 : ℝ) ≤ 1 + 6 * C_P)
      have h2 : (1 + 6 * C_P) * (η / (2 * (1 + 6 * C_P))) = η / 2 := by field_simp [show (1 + 6 * C_P) ≠ 0 by linarith]
      linarith
    nlinarith
  set R₁ := log2 (Fintype.card X : ℝ) - r
  have hR₁0 : 0 ≤ R₁ := by dsimp [R₁]; linarith
  have hR₁lt : R₁ < log2 (Fintype.card X : ℝ) := by dsimp [R₁]; linarith
  set E_tgt := -log2 (Fintype.card X : ℝ) + (∑ a : Fin K, F.pmf a * sourceQuadFormX P (V a)) - r - C_P * (δ + 4 * α + t)
  -- Key exponent achievement at rate `R₁`: `E_tgt ≤ siErrorExponent P R₁`
  have hE_exp : E_tgt ≤ siErrorExponent P R₁ := by
    refine siErrorExponent_ge_of_eventually_le P hpos hR₁0 hR₁lt fun γ hγ => ?_
    have hln2_le1 : Real.log 2 ≤ 1 :=
      (Real.log_le_iff_le_exp two_pos).mpr (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
    have hln2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    -- Gaps for asymptotic thresholds:
    -- (1) Low-entropy singletons: `2 * (n + 1)^|X| * 2^(-n * r) ≤ 1`
    -- (2) Conflict graph degree: `δ^2 / (2 ln 2) > r`, gap `gap_deg = δ^2 / (2 ln 2) - r > 0`
    have hgap_deg_pos : 0 < δ ^ 2 / (2 * Real.log 2) - r := by
      have h1 : r = t ^ 8 := rfl
      have h2 : δ ^ 2 = t ^ 4 := by dsimp [δ]; ring
      have ht4_le : t ^ 4 ≤ 1 / 4 := by
        calc t ^ 4 ≤ (1 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ ht_pos.le ht_le_quarter 4
          _ ≤ 1 / 4 := by norm_num
      have hlt : t ^ 8 < t ^ 4 / 2 := by
        have ht4_pos : 0 < t ^ 4 := pow_pos ht_pos 4
        have : t ^ 8 = t ^ 4 * t ^ 4 := by ring
        nlinarith
      have hdiv : t ^ 4 / 2 ≤ t ^ 4 / (2 * Real.log 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      rw [h1, h2]; linarith
    set h_lo := α / (4 * (Fintype.card X : ℝ))
    have hhlo_gt : 2 * r < h_lo := by
      have ht7 : t ^ 7 ≤ 1 / (8 * (Fintype.card X : ℝ)) := by
        have ht1 : t ≤ 1 := by linarith
        calc t ^ 7 = t * t ^ 6 := by ring
          _ ≤ t * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ht_pos.le ht1) ht_pos.le
          _ = t := mul_one _
          _ ≤ 1 / (8 * (Fintype.card X : ℝ)) := ht_le_8X
      have ht6_lt : t ^ 6 < 1 / 2 := by
        calc t ^ 6 ≤ (1 / 4 : ℝ) ^ 6 := pow_le_pow_left₀ ht_pos.le ht_le_quarter 6
          _ < 1 / 2 := by norm_num
      have hmul_lt : 2 * t ^ 8 < t / (4 * (Fintype.card X : ℝ)) := by
        have h1 : t ^ 7 < t / 2 := by
          calc t ^ 7 = t * t ^ 6 := by ring
            _ < t * (1 / 2) := mul_lt_mul_of_pos_left ht6_lt ht_pos
            _ = t / 2 := by ring
        have h2 : t ^ 8 < t * (1 / (8 * (Fintype.card X : ℝ))) / 2 := by
          calc t ^ 8 = t * t ^ 7 := by ring
            _ < t * (t / 2) := mul_lt_mul_of_pos_left h1 ht_pos
            _ ≤ t * ((1 / (8 * (Fintype.card X : ℝ))) / 2) := by gcongr
            _ = _ := by ring
        have h3 : t * (1 / (8 * (Fintype.card X : ℝ))) / 2 = t / (16 * (Fintype.card X : ℝ)) := by ring
        have hpos16 : 0 < t / (16 * (Fintype.card X : ℝ)) := by positivity
        have h4 : t / (4 * (Fintype.card X : ℝ)) = 4 * (t / (16 * (Fintype.card X : ℝ))) := by ring
        linarith
      exact hmul_lt
    -- Polynomial-vs-exponential helper: for any `c > 0` and `D : ℕ`, `(n + 1)^D * 2^(-n * c) → 0`.
    have hpoly_exp : ∀ (D : ℕ) (c : ℝ), 0 < c →
        Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ D * (2 : ℝ) ^ (-(n : ℝ) * c)) Filter.atTop (nhds 0) := by
      intro D c hc
      have hbase : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ D * Real.exp (-(Real.log 2 * c) * ((n : ℝ) + 1)))
          Filter.atTop (nhds 0) := by
        have ha : 0 < Real.log 2 * c := mul_pos hln2_pos hc
        have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero D).comp
          ((Filter.tendsto_id.const_mul_atTop ha).comp
            ((Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ) tendsto_natCast_atTop_atTop)))
        have hdiv := h1.div_const ((Real.log 2 * c) ^ D)
        rw [zero_div] at hdiv
        refine hdiv.congr fun n => ?_
        dsimp [Function.comp]
        rw [mul_pow, mul_assoc, mul_div_cancel_left₀ _ (pow_ne_zero D ha.ne'), neg_mul]
      have hmul := hbase.const_mul (Real.exp (Real.log 2 * c))
      rw [mul_zero] at hmul
      refine hmul.congr fun n => ?_
      have hexp : (2 : ℝ) ^ (-(n : ℝ) * c) = Real.exp (Real.log 2 * c) * Real.exp (-(Real.log 2 * c) * ((n : ℝ) + 1)) := by
        rw [← Real.exp_add, Real.rpow_def_of_pos two_pos]; congr 1; ring
      rw [hexp]; ring
    -- Collect asymptotic thresholds `N₁ .. N₅`
    let hD_big : ℕ := K * Fintype.card X * Fintype.card X + 3 * K * Fintype.card X + 3 * Fintype.card X + 4
    set c_deg := δ ^ 2 / (2 * Real.log 2) - r
    set c_ent := h_lo - r
    have hc_ent_pos : 0 < c_ent := by dsimp [c_ent]; linarith
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hpoly_exp (Fintype.card X + 1) r hr_pos) (1 / 8) (by norm_num)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hpoly_exp hD_big c_deg hgap_deg_pos) (1 / 16) (by norm_num)
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp (hpoly_exp hD_big c_ent hc_ent_pos) (1 / 16) (by norm_num)
    obtain ⟨N₄, hN₄⟩ := Metric.tendsto_atTop.mp (hpoly_exp hD_big γ hγ) (1 / 16) (by norm_num)
    -- Quantization threshold `N₅`: make `K * |X| / n` tiny compared to `fmin`, `α / |X|`, and `t`
    set N₅ := max (Nat.ceil (8 * (K : ℝ) * (Fintype.card X : ℝ) / (fmin * α)))
                  (max (Nat.ceil (8 * (K : ℝ) * (Fintype.card X : ℝ) * (Fintype.card X : ℝ) * (Fintype.card X : ℝ) / (fmin * t)))
                       (Nat.ceil (8 * (Fintype.card X : ℝ) / r) + 10))
    refine ⟨max N₁ (max N₂ (max N₃ (max N₄ N₅))), fun n hn => ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hn
    have hn4 : N₄ ≤ n := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
    have hn5 : N₅ ≤ n := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hn
    have hn_pos : 0 < n := by omega
    have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hpoly1 : ((n : ℝ) + 1) ^ (Fintype.card X + 1) * (2 : ℝ) ^ (-(n : ℝ) * r) < 1 / 8 := by
      have := hN₁ n hn1; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    have hpoly2 : ((n : ℝ) + 1) ^ hD_big * (2 : ℝ) ^ (-(n : ℝ) * c_deg) < 1 / 16 := by
      have := hN₂ n hn2; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    have hpoly3 : ((n : ℝ) + 1) ^ hD_big * (2 : ℝ) ^ (-(n : ℝ) * c_ent) < 1 / 16 := by
      have := hN₃ n hn3; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    have hpoly4 : ((n : ℝ) + 1) ^ hD_big * (2 : ℝ) ^ (-(n : ℝ) * γ) < 1 / 16 := by
      have := hN₄ n hn4; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    -- Define `M₁`, low-entropy set `Xlo`, and high-entropy types `Thi`
    set M₁ := max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)))
    have h2nR1_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) * R₁ := by
        have hR1_ge : log2 (Fintype.card X : ℝ) / 2 ≤ R₁ := by dsimp [R₁]; linarith
        have hn_ge10 : (10 : ℝ) ≤ (n : ℝ) := by
          have : 10 ≤ N₅ := le_trans (Nat.le_add_left 10 _) (le_trans (le_max_right _ _) (le_max_right _ _))
          exact_mod_cast le_trans this hn5
        have hlog_ge1 : (1 : ℝ) ≤ log2 (Fintype.card X : ℝ) := by
          rw [← log2_two]; exact log2_le_log2 two_pos hXge2
        nlinarith
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := Real.rpow_le_rpow_of_exponent_le one_le_two h1
    have hM1_ge : (2 : ℝ) ^ ((n : ℝ) * R₁) / 2 ≤ (M₁ : ℝ) := by
      have hfl : (2 : ℝ) ^ ((n : ℝ) * R₁) - 1 < (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)) : ℝ) := by
        have := Nat.lt_floor_add_one ((2 : ℝ) ^ ((n : ℝ) * R₁)); linarith
      have hle : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₁)) : ℝ) ≤ (M₁ : ℝ) := by
        exact_mod_cast le_max_right 1 _
      linarith
    set Tlo : Finset (ProbDist X) := (typesSet X hn_pos).filter fun Q => shannonEntropy Q ≤ log2 (Fintype.card X : ℝ) - 2 * r
    set Thi : Finset (ProbDist X) := (typesSet X hn_pos).filter fun Q => log2 (Fintype.card X : ℝ) - 2 * r < shannonEntropy Q
    set Xlo : Finset (Fin n → X) := Finset.univ.filter fun x => empiricalType hn_pos x ∈ Tlo
    -- Bound `|Xlo| ≤ M₁ / 2`
    have hXlo_le : Xlo.card ≤ M₁ / 2 := by
      have hcard_r : (Xlo.card : ℝ) ≤ ((n : ℝ) + 1) ^ (Fintype.card X) * (2 : ℝ) ^ ((n : ℝ) * (log2 (Fintype.card X : ℝ) - 2 * r)) := by
        have hsub : Xlo ⊆ Tlo.biUnion (fun Q => typeClass hn_pos Q) := fun x hx => by
          have hmem := (Finset.mem_filter.mp hx).2
          exact Finset.mem_biUnion.mpr ⟨empiricalType hn_pos x, hmem, by simp [typeClass]⟩
        calc (Xlo.card : ℝ)
            ≤ ((Tlo.biUnion (fun Q => typeClass hn_pos Q)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
          _ ≤ ∑ Q ∈ Tlo, ((typeClass hn_pos Q).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ _Q ∈ Tlo, (2 : ℝ) ^ ((n : ℝ) * (log2 (Fintype.card X : ℝ) - 2 * r)) :=
              Finset.sum_le_sum fun Q hQ => le_trans (typeClass_card_le hn_pos Q)
                (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hQ).2 hn_pos_r.le))
          _ = (Tlo.card : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (log2 (Fintype.card X : ℝ) - 2 * r)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((n : ℝ) + 1) ^ (Fintype.card X) * (2 : ℝ) ^ ((n : ℝ) * (log2 (Fintype.card X : ℝ) - 2 * r)) := by
              gcongr
              have h1 : Tlo.card ≤ (typesSet X hn_pos).card := Finset.card_filter_le _ _
              have h2 := card_typesSet_le X hn_pos
              exact_mod_cast le_trans h1 h2
      have hM1_half : (Xlo.card : ℝ) ≤ (M₁ : ℝ) / 2 - 1 := by
        have hprod : ((n : ℝ) + 1) ^ (Fintype.card X) * (2 : ℝ) ^ (-(n : ℝ) * r) < 1 / 8 := by
          have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
          calc ((n : ℝ) + 1) ^ (Fintype.card X) * (2 : ℝ) ^ (-(n : ℝ) * r)
              ≤ ((n : ℝ) + 1) ^ (Fintype.card X + 1) * (2 : ℝ) ^ (-(n : ℝ) * r) := by
                gcongr; omega
            _ < 1 / 8 := hpoly1
        have h2n : (2 : ℝ) ^ ((n : ℝ) * (log2 (Fintype.card X : ℝ) - 2 * r)) =
            (2 : ℝ) ^ (-(n : ℝ) * r) * (2 : ℝ) ^ ((n : ℝ) * R₁) := by
          rw [← Real.rpow_add two_pos]; congr 1; dsimp [R₁]; ring
        have h1 : (Xlo.card : ℝ) < (1 / 8 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * R₁) := by
          rw [h2n] at hcard_r
          calc (Xlo.card : ℝ) ≤ (((n : ℝ) + 1) ^ (Fintype.card X) * (2 : ℝ) ^ (-(n : ℝ) * r)) * (2 : ℝ) ^ ((n : ℝ) * R₁) := by linarith
            _ < (1 / 8 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * R₁) := mul_lt_mul_of_pos_right hprod (by positivity)
        have hM1_ge8 : (8 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := by
          have hlog_ge1 : (1 : ℝ) ≤ log2 (Fintype.card X : ℝ) := by
            rw [← log2_two]; exact log2_le_log2 two_pos hXge2
          have hR1_ge : (1 / 2 : ℝ) ≤ R₁ := by dsimp [R₁]; linarith
          have hn_ge10 : (10 : ℝ) ≤ (n : ℝ) := by
            have : 10 ≤ N₅ := le_trans (Nat.le_add_left 10 _) (le_trans (le_max_right _ _) (le_max_right _ _))
            exact_mod_cast le_trans this hn5
          calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
            _ ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
        linarith
      have : (Xlo.card : ℝ) + 1 ≤ (M₁ : ℝ) / 2 := by linarith
      have hnat : 2 * Xlo.card ≤ M₁ := by
        have : (2 * Xlo.card : ℝ) ≤ (M₁ : ℝ) := by linarith
        exact_mod_cast this
      omega
    -- Allocate `B₁ = (M₁ - M₁ / 2) / (n + 1)^|X|` bins to each high-entropy type `Q ∈ Thi`
    set B₁ := (M₁ - M₁ / 2) / ((n + 1) ^ (Fintype.card X))
    have hB1_ge : (2 : ℝ) ^ ((n : ℝ) * R₁) / (8 * ((n : ℝ) + 1) ^ (Fintype.card X)) ≤ (B₁ : ℝ) := by
      have hden_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ (Fintype.card X) := by positivity
      have hrem : (M₁ : ℝ) / 2 ≤ ((M₁ - M₁ / 2 : ℕ) : ℝ) := by
        have : M₁ / 2 ≤ M₁ - M₁ / 2 := by omega
        have h1 : (M₁ : ℝ) ≤ 2 * ((M₁ - M₁ / 2 : ℕ) : ℝ) := by
          have hnat : M₁ ≤ 2 * (M₁ - M₁ / 2) := by omega
          exact_mod_cast hnat
        linarith
      have hdiv_ge : (2 : ℝ) ^ ((n : ℝ) * R₁) / (4 * ((n : ℝ) + 1) ^ (Fintype.card X)) ≤
          ((M₁ - M₁ / 2 : ℕ) : ℝ) / ((n : ℝ) + 1) ^ (Fintype.card X) := by
        rw [div_le_div_iff₀ (by positivity) hden_pos]
        nlinarith [hM1_ge, hrem]
      have hB1_fl : ((M₁ - M₁ / 2 : ℕ) : ℝ) / ((n : ℝ) + 1) ^ (Fintype.card X) - 1 < (B₁ : ℝ) := by
        have h1 : (M₁ - M₁ / 2) < (B₁ + 1) * ((n + 1) ^ (Fintype.card X)) := by
          rw [mul_comm]; exact Nat.lt_mul_div_succ (M₁ - M₁ / 2) (Nat.pow_pos (Nat.succ_pos n))
        have h1r : ((M₁ - M₁ / 2 : ℕ) : ℝ) < ((B₁ : ℝ) + 1) * ((n : ℝ) + 1) ^ (Fintype.card X) := by
          exact_mod_cast h1
        have h2 := (div_lt_iff₀ hden_pos).mpr h1r
        linarith
      have hbig : (8 : ℝ) * ((n : ℝ) + 1) ^ (Fintype.card X) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) := by
        have h1 : ((n : ℝ) + 1) ^ (Fintype.card X) * (2 : ℝ) ^ (-(n : ℝ) * r) < 1 / 8 := by
          have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
          calc ((n : ℝ) + 1) ^ (Fintype.card X) * (2 : ℝ) ^ (-(n : ℝ) * r)
              ≤ ((n : ℝ) + 1) ^ (Fintype.card X + 1) * (2 : ℝ) ^ (-(n : ℝ) * r) := by
                gcongr; omega
            _ < 1 / 8 := hpoly1
        have h2 : (2 : ℝ) ^ ((n : ℝ) * r) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by dsimp [R₁]; nlinarith [hr_lt_logX, ht_le_logX])
        have hmul := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * r))
        rw [mul_assoc, ← Real.rpow_add two_pos, show -(n : ℝ) * r + (n : ℝ) * r = 0 by ring,
          Real.rpow_zero, mul_one] at hmul
        linarith
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₁) / (8 * ((n : ℝ) + 1) ^ (Fintype.card X)) :=
        (one_le_div (by positivity)).mpr hbig
      have hdouble : (2 : ℝ) ^ ((n : ℝ) * R₁) / (4 * ((n : ℝ) + 1) ^ (Fintype.card X)) =
          2 * ((2 : ℝ) ^ ((n : ℝ) * R₁) / (8 * ((n : ℝ) + 1) ^ (Fintype.card X))) := by ring
      linarith
    -- For each `Q ∈ Thi`, construct a per-type coloring `col_Q : typeClass hn_pos Q → Fin B₁`
    -- with every bin of size `≤ S_max` and every same-bin pair having empirical pair type close to `∑ F(a) V(a)⊗V(a)`.
    set S_max_bound := (128 : ℝ) * ((n : ℝ) + 1) ^ (K * Fintype.card X + K + Fintype.card X + 2) * (2 : ℝ) ^ ((n : ℝ) * r)
    have htype_bins : ∀ Q ∈ Thi,
        ∃ (col : (Fin n → X) → Fin B₁),
          (∀ b : Fin B₁, (((typeClass hn_pos Q).filter fun x => col x = b).card : ℝ) ≤ S_max_bound) ∧
          (∀ x ∈ typeClass hn_pos Q, ∀ x' ∈ typeClass hn_pos Q,
            x ≠ x' → col x = col x' →
            ∑ y : Fin n → Y, Real.sqrt (prodProb P x y * prodProb P x' y) ≤
              (2 : ℝ) ^ (-(n : ℝ) * ((∑ a : Fin K, F.pmf a * sourceQuadFormX P (V a)) - C_P * (δ + 4 * α + t)))) := by
      intro Q hQ
      have hQ_mem : Q ∈ typesSet X hn_pos := (Finset.mem_filter.mp hQ).1
      have hQ_ent : log2 (Fintype.card X : ℝ) - 2 * r < shannonEntropy Q := (Finset.mem_filter.mp hQ).2
      -- Step 1: Pinsker gives `|Q(x) - 1/|X|| ≤ 2 * √r ≤ α / (2 |X|)`
      have hQ_unif : ∀ x : X, |Q.pmf x - 1 / (Fintype.card X : ℝ)| ≤ α / (2 * (Fintype.card X : ℝ)) := by
        have hkl : klDivergence Q (ProbDist.uniform : ProbDist X) = log2 (Fintype.card X : ℝ) - shannonEntropy Q := by
          rw [klDivergence_eq_ite_zero, shannonEntropy_eq_neg_ite_zero Q]
          dsimp [ProbDist.uniform]
          have hterm : ∀ x : X, (if Q.pmf x = 0 then 0 else Q.pmf x * log2 (Q.pmf x / (1 / (Fintype.card X : ℝ)))) =
              (if Q.pmf x = 0 then 0 else Q.pmf x * log2 (Q.pmf x)) + Q.pmf x * log2 (Fintype.card X : ℝ) := fun x => by
            by_cases hx : Q.pmf x = 0
            · simp [hx]
            · have hx_pos : 0 < Q.pmf x := lt_of_le_of_ne (Q.nonneg x) (Ne.symm hx)
              rw [if_neg hx, if_neg hx, show Q.pmf x / (1 / (Fintype.card X : ℝ)) = Q.pmf x * (Fintype.card X : ℝ) by field_simp,
                log2_mul hx_pos hXpos]; ring
          rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_add_distrib, ← Finset.sum_mul, Q.sum_one, one_mul]; ring
        have hac : AbsCont Q (ProbDist.uniform : ProbDist X) := fun x h => by
          dsimp [ProbDist.uniform] at h; exact absurd h (by positivity)
        have hpin := pinsker_inequality Q (ProbDist.uniform : ProbDist X) hac
        rw [hkl] at hpin
        have htv_sq : (tvDistance Q (ProbDist.uniform : ProbDist X)) ^ 2 ≤ r := by
          nlinarith [hln2_le1, hQ_ent]
        have htv_le : tvDistance Q (ProbDist.uniform : ProbDist X) ≤ t ^ 4 := by
          have : (tvDistance Q (ProbDist.uniform : ProbDist X)) ^ 2 ≤ (t ^ 4) ^ 2 := by
            calc (tvDistance Q (ProbDist.uniform : ProbDist X)) ^ 2 ≤ r := htv_sq
              _ = (t ^ 4) ^ 2 := by dsimp [r]; ring
          exact le_of_sq_le_sq this (by positivity)
        intro x
        have hle_2tv : |Q.pmf x - 1 / (Fintype.card X : ℝ)| ≤ 2 * tvDistance Q (ProbDist.uniform : ProbDist X) := by
          unfold tvDistance ProbDist.uniform
          have h1 := Finset.single_le_sum (f := fun a : X => |Q.pmf a - 1 / (Fintype.card X : ℝ)|)
            (fun a _ => abs_nonneg _) (Finset.mem_univ x)
          linarith
        have h2t4 : 2 * t ^ 4 ≤ α / (2 * (Fintype.card X : ℝ)) := by
          have ht3 : t ^ 3 ≤ 1 / (4 * (Fintype.card X : ℝ)) := by
            have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith [ht_le_quarter, ht_pos]
            calc t ^ 3 = t ^ 2 * t := by ring
              _ ≤ (1 / 4) * (1 / (8 * (Fintype.card X : ℝ))) := mul_le_mul ht2 ht_le_8X ht_pos.le (by norm_num)
              _ ≤ 1 / (4 * (Fintype.card X : ℝ)) := by
                  rw [show (1 / 4 : ℝ) * (1 / (8 * (Fintype.card X : ℝ))) = 1 / (32 * (Fintype.card X : ℝ)) by ring]
                  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
          have hmul := mul_le_mul_of_nonneg_left ht3 (by linarith : (0 : ℝ) ≤ 2 * t)
          have h2 : 2 * t * (1 / (4 * (Fintype.card X : ℝ))) = t / (2 * (Fintype.card X : ℝ)) := by ring
          linarith
        linarith
      -- Step 2: Smoothed auxiliary channel `W(x|a) = (1 - α) V(x|a) + α Q̃(x)`
      let Qtilde : X → ℝ := fun x => (Q.pmf x - (1 - α) / (Fintype.card X : ℝ)) / α
      have hQt_ge : ∀ x : X, 1 / (2 * (Fintype.card X : ℝ)) ≤ Qtilde x := fun x => by
        have h1 := (abs_le.mp (hQ_unif x)).1
        dsimp [Qtilde]
        rw [le_div_iff₀ ht_pos]
        have heq : Q.pmf x - (1 - α) / (Fintype.card X : ℝ) = (Q.pmf x - 1 / (Fintype.card X : ℝ)) + α / (Fintype.card X : ℝ) := by ring
        rw [heq]
        have hhalf : α / (Fintype.card X : ℝ) = 2 * (α / (2 * (Fintype.card X : ℝ))) := by ring
        linarith [show 1 / (2 * (Fintype.card X : ℝ)) * α = α / (2 * (Fintype.card X : ℝ)) by ring]
      have hQt_sum : ∑ x : X, Qtilde x = 1 := by
        dsimp [Qtilde]; rw [← Finset.sum_div, Finset.sum_sub_distrib, Q.sum_one,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hXpos.ne', ht_pos.ne']; ring
      let W : Fin K → X → ℝ := fun a x => (1 - α) * (V a).pmf x + α * Qtilde x
      have hW_ge : ∀ a x, α / (2 * (Fintype.card X : ℝ)) ≤ W a x := fun a x => by
        have h1 := hQt_ge x
        have h2 : 0 ≤ (1 - α) * (V a).pmf x := mul_nonneg (by linarith [ht_le_quarter]) ((V a).nonneg x)
        have h3 : α / (2 * (Fintype.card X : ℝ)) = α * (1 / (2 * (Fintype.card X : ℝ))) := by ring
        nlinarith
      have hW_sum_x : ∀ a, ∑ x : X, W a x = 1 := fun a => by
        dsimp [W]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (V a).sum_one, hQt_sum]; ring
      have hW_avg : ∀ x, ∑ a : Fin K, F.pmf a * W a x = Q.pmf x := fun x => by
        dsimp [W]
        simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm (F.pmf _) (1 - α), mul_assoc,
          ← Finset.mul_sum, ← Finset.sum_mul, F.sum_one, one_mul, havg x]
        dsimp [ProbDist.uniform, Qtilde]
        field_simp [ht_pos.ne']; ring
      -- Step 3: Columnwise integer quantization `N(a, x)` with `∑_a N(a, x) = n * Q(x)`
      obtain ⟨x_rep, _, hx_rep⟩ := Finset.mem_image.mp hQ_mem
      let c_col : X → ℕ := fun x => (Finset.univ.filter fun i : Fin n => x_rep i = x).card
      have hc_eq : ∀ x, (c_col x : ℝ) = (n : ℝ) * Q.pmf x := fun x => by
        rw [← hx_rep]; dsimp [empiricalType, typeCount, c_col]
        rw [mul_div_cancel₀ _ hn_pos_r.ne']
        congr 2; ext i; simp
      obtain ⟨N, hN_col, hN_err⟩ := exists_quantized_joint_counts hK
        (fun a x => (n : ℝ) * F.pmf a * W a x)
        (fun a x => mul_nonneg (mul_nonneg hn_pos_r.le (F.nonneg a)) (le_trans (by positivity) (hW_ge a x)))
        c_col
        (fun x => by simp_rw [mul_assoc, ← Finset.mul_sum, hW_avg x, hc_eq x])
      have hN_tot : ∑ a : Fin K, ∑ x : X, N a x = n := by
        rw [Finset.sum_comm]; simp_rw [hN_col]
        have hsum_r : ((∑ x : X, c_col x : ℕ) : ℝ) = (n : ℝ) := by
          rw [Nat.cast_sum]; simp_rw [hc_eq, ← Finset.mul_sum, Q.sum_one, mul_one]
        exact_mod_cast hsum_r
      -- Build joint type `J_n` on `Fin K × X` with `J_n.snd = Q`
      let Jn : ProbDist (Fin K × X) :=
        { pmf := fun p => (N p.1 p.2 : ℝ) / (n : ℝ)
          nonneg := fun p => by positivity
          sum_one := by
            rw [Fintype.sum_prod_type]
            have : (∑ a : Fin K, ∑ x : X, (N a x : ℝ)) = (n : ℝ) := by
              simp_rw [← Nat.cast_sum]; exact_mod_cast hN_tot
            have h1 : ∑ a : Fin K, ∑ x : X, (N a x : ℝ) / (n : ℝ) = (∑ a : Fin K, ∑ x : X, (N a x : ℝ)) / (n : ℝ) := by
              simp_rw [← Finset.sum_div]
            rw [h1, this, div_self hn_pos_r.ne'] }
      have hJn_snd : Jn.snd = Q := by
        apply probDist_eq_of_pmf_eq; intro x; unfold ProbDist.snd; dsimp [Jn]
        rw [← Finset.sum_div, ← Nat.cast_sum, hN_col x, hc_eq x, mul_div_cancel_left₀ _ hn_pos_r.ne']
      -- `Jn ∈ typesSet (Fin K × X) hn_pos` (construct an explicit sequence of type `Jn`)
      have hJn_type : Jn ∈ typesSet (Fin K × X) hn_pos := by
        -- Build a sequence `z : Fin n → Fin K × X` with exact counts `N a x` via `Finset.sigma`
        let S := (Finset.univ : Finset (Fin K × X)).sigma (fun p => Finset.range (N p.1 p.2))
        have hS_card : S.card = n := by
          rw [Finset.card_sigma]; simp_rw [Finset.card_range]
          rw [Fintype.sum_prod_type]; exact hN_tot
        let eS : Fin n ≃ S := Fintype.equivOfCardEq (by simp [hS_card])
        let z : Fin n → Fin K × X := fun i => (eS i).val.1
        have hz_emp : empiricalType hn_pos z = Jn := by
          apply probDist_eq_of_pmf_eq; intro p; dsimp [empiricalType, typeCount, Jn]; congr 1
          have hcard : (Finset.univ.filter fun i : Fin n => z i = p).card = N p.1 p.2 := by
            rw [← Finset.card_range (N p.1 p.2)]
            refine Finset.card_bij (fun i _ => (eS i).val.2) ?_ ?_ ?_
            · intro i hi
              have hp : (eS i).val.1 = p := (Finset.mem_filter.mp hi).2
              have hmem := (Finset.mem_sigma.mp (eS i).property).2
              rw [hp] at hmem; exact hmem
            · intro i₁ hi₁ i₂ hi₂ h
              apply eS.injective; apply Subtype.ext
              exact Sigma.ext ((Finset.mem_filter.mp hi₁).2.trans (Finset.mem_filter.mp hi₂).2.symm) (heq_of_eq h)
            · intro m hm
              have hmemS : ⟨p, m⟩ ∈ S := Finset.mem_sigma.mpr ⟨Finset.mem_univ p, hm⟩
              refine ⟨eS.symm ⟨⟨p, m⟩, hmemS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · dsimp [z]; rw [Equiv.apply_symm_apply]
              · rw [Equiv.apply_symm_apply]
          convert (by exact_mod_cast hcard : ((Finset.univ.filter fun i : Fin n => z i = p).card : ℝ) = (N p.1 p.2 : ℝ))
        exact Finset.mem_image.mpr ⟨z, Finset.mem_univ z, hz_emp⟩
      have hFn_type : Jn.fst ∈ typesSet (Fin K) hn_pos := by
        obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hJn_type
        exact Finset.mem_image.mpr ⟨fun i => (z i).1, Finset.mem_univ _, by
          rw [← hz, ← empiricalType_fst hn_pos (fun i => (z i).1) (fun i => (z i).2)]⟩
      -- Entrywise accuracy of `Jn` and `Jn.fst`
      have hJn_err : ∀ a x, |Jn.pmf (a, x) - F.pmf a * W a x| ≤ 1 / (n : ℝ) := fun a x => by
        dsimp [Jn]
        have h1 : (N a x : ℝ) / (n : ℝ) - F.pmf a * W a x = ((N a x : ℝ) - (n : ℝ) * F.pmf a * W a x) / (n : ℝ) := by
          field_simp [hn_pos_r.ne']
        rw [h1, abs_div, abs_of_pos hn_pos_r]
        exact div_le_div_of_nonneg_right (hN_err a x) hn_pos_r.le
      have hFn_err : ∀ a, |Jn.fst.pmf a - F.pmf a| ≤ (Fintype.card X : ℝ) / (n : ℝ) := fun a => by
        unfold ProbDist.fst
        have hsum : F.pmf a = ∑ x : X, F.pmf a * W a x := by rw [← Finset.mul_sum, hW_sum_x a, mul_one]
        rw [hsum, ← Finset.sum_sub_distrib]
        calc |∑ x : X, (Jn.pmf (a, x) - F.pmf a * W a x)|
            ≤ ∑ x : X, |Jn.pmf (a, x) - F.pmf a * W a x| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _x : X, (1 / (n : ℝ)) := Finset.sum_le_sum fun x _ => hJn_err a x
          _ = (Fintype.card X : ℝ) / (n : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      -- Uniform lower bound on `shannonEntropy Jn - shannonEntropy Jn.fst ≥ h_lo`
      have hFn_ge : ∀ a, fmin / 2 ≤ Jn.fst.pmf a := fun a => by
        have h1 := (abs_le.mp (hFn_err a)).1
        have h2 : fmin ≤ F.pmf a := Finset.inf'_le (fun b : Fin K => F.pmf b) (Finset.mem_univ a)
        have h3 : (Fintype.card X : ℝ) / (n : ℝ) ≤ fmin / 2 := by
          have hn_ge : 8 * (K : ℝ) * (Fintype.card X : ℝ) / (fmin * α) ≤ (n : ℝ) :=
            le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_left _ _) hn5)
          have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
          have hmul := (div_le_iff₀ (by positivity : 0 < fmin * α)).mp hn_ge
          rw [div_le_iff₀ hn_pos_r]
          nlinarith [ht_le_quarter, hfmin_pos, hXpos]
        linarith
      have hVn_le : ∀ a x, Jn.pmf (a, x) / Jn.fst.pmf a ≤ 1 - α / (4 * (Fintype.card X : ℝ)) := fun a x => by
        have hFa_pos : 0 < Jn.fst.pmf a := lt_of_lt_of_le (by positivity) (hFn_ge a)
        -- Pick `x' ≠ x` (since `|X| ≥ 2`) and lower-bound `Jn.pmf (a, x') / Jn.fst.pmf a ≥ α / (4 |X|)`
        have hex : ∃ x' : X, x' ≠ x := by
          haveI : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
          exact exists_ne x
        obtain ⟨x', hx'⟩ := hex
        have hge_x' : α / (4 * (Fintype.card X : ℝ)) ≤ Jn.pmf (a, x') / Jn.fst.pmf a := by
          have h1 := (abs_le.mp (hJn_err a x')).1
          have h2 := hW_ge a x'
          have h3 : 1 / (n : ℝ) ≤ fmin * α / (8 * (Fintype.card X : ℝ)) := by
            have hn_ge : 8 * (K : ℝ) * (Fintype.card X : ℝ) / (fmin * α) ≤ (n : ℝ) :=
              le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_left _ _) hn5)
            have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
            rw [div_le_div_iff₀ hn_pos_r (by positivity)]
            have hmul := (div_le_iff₀ (by positivity : 0 < fmin * α)).mp hn_ge
            nlinarith
          have hFa_le : Jn.fst.pmf a ≤ 3 / 2 * F.pmf a := by
            have h4 := (abs_le.mp (hFn_err a)).2
            have h5 : fmin ≤ F.pmf a := Finset.inf'_le (fun b : Fin K => F.pmf b) (Finset.mem_univ a)
            have h6 : (Fintype.card X : ℝ) / (n : ℝ) ≤ fmin / 2 := by
              have hn_ge : 8 * (K : ℝ) * (Fintype.card X : ℝ) / (fmin * α) ≤ (n : ℝ) :=
                le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_left _ _) hn5)
              have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
              have hmul := (div_le_iff₀ (by positivity : 0 < fmin * α)).mp hn_ge
              rw [div_le_iff₀ hn_pos_r]; nlinarith [ht_le_quarter, hfmin_pos, hXpos]
            linarith
          have hnum : (3 / 8 : ℝ) * F.pmf a * (α / (Fintype.card X : ℝ)) ≤ Jn.pmf (a, x') := by
            have hf_ge : fmin ≤ F.pmf a := Finset.inf'_le (fun b : Fin K => F.pmf b) (Finset.mem_univ a)
            have hprod : F.pmf a * (α / (2 * (Fintype.card X : ℝ))) ≤ F.pmf a * W a x' :=
              mul_le_mul_of_nonneg_left h2 (F.nonneg a)
            have hring1 : F.pmf a * (α / (2 * (Fintype.card X : ℝ))) - F.pmf a * α / (8 * (Fintype.card X : ℝ)) =
                (3 / 8 : ℝ) * F.pmf a * (α / (Fintype.card X : ℝ)) := by ring
            have hle_f : fmin * α / (8 * (Fintype.card X : ℝ)) ≤ F.pmf a * α / (8 * (Fintype.card X : ℝ)) := by gcongr
            linarith
          rw [le_div_iff₀ hFa_pos]
          have hring2 : α / (4 * (Fintype.card X : ℝ)) * (3 / 2 * F.pmf a) =
              (3 / 8 : ℝ) * F.pmf a * (α / (Fintype.card X : ℝ)) := by ring
          have hmul_fa : α / (4 * (Fintype.card X : ℝ)) * Jn.fst.pmf a ≤
              α / (4 * (Fintype.card X : ℝ)) * (3 / 2 * F.pmf a) :=
            mul_le_mul_of_nonneg_left hFa_le (by positivity)
          linarith
        have hsum_le1 : Jn.pmf (a, x) + Jn.pmf (a, x') ≤ Jn.fst.pmf a := by
          have hpair : Jn.pmf (a, x) + Jn.pmf (a, x') = ∑ z ∈ ({x, x'} : Finset X), Jn.pmf (a, z) := by
            rw [Finset.sum_pair hx'.symm]
          rw [hpair]
          exact Finset.sum_le_univ_sum_of_nonneg fun z => Jn.nonneg (a, z)
        rw [div_le_iff₀ hFa_pos]
        have h4 := (le_div_iff₀ hFa_pos).mp hge_x'
        linarith
      have hcondEnt_ge : h_lo ≤ shannonEntropy Jn - shannonEntropy Jn.fst := by
        have hident : shannonEntropy Jn - shannonEntropy Jn.fst =
            ∑ p : Fin K × X, if Jn.pmf p = 0 then 0 else Jn.pmf p * (-log2 (Jn.pmf p / Jn.fst.pmf p.1)) := by
          rw [shannonEntropy_eq_neg_ite_zero Jn, shannonEntropy_eq_neg_ite_zero Jn.fst]
          have hterm : ∀ p : Fin K × X,
              (if Jn.pmf p = 0 then 0 else Jn.pmf p * (-log2 (Jn.pmf p / Jn.fst.pmf p.1))) =
              -(if Jn.pmf p = 0 then 0 else Jn.pmf p * log2 (Jn.pmf p)) +
              Jn.pmf p * log2 (Jn.fst.pmf p.1) := fun p => by
            have hFa_pos : 0 < Jn.fst.pmf p.1 := lt_of_lt_of_le (by positivity) (hFn_ge p.1)
            by_cases hp : Jn.pmf p = 0
            · simp [hp]
            · have hp_pos : 0 < Jn.pmf p := lt_of_le_of_ne (Jn.nonneg p) (Ne.symm hp)
              rw [if_neg hp, if_neg hp, log2_div hp_pos hFa_pos]; ring
          simp_rw [hterm]
          rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
          have hS2 : ∑ p : Fin K × X, Jn.pmf p * log2 (Jn.fst.pmf p.1) =
              ∑ a : Fin K, if Jn.fst.pmf a = 0 then 0 else Jn.fst.pmf a * log2 (Jn.fst.pmf a) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a _ => ?_
            have hFa_pos : 0 < Jn.fst.pmf a := lt_of_lt_of_le (by positivity) (hFn_ge a)
            simp only [if_neg hFa_pos.ne', ← Finset.sum_mul]; rfl
          rw [hS2]; ring
        rw [hident]
        have hlog_ge : h_lo ≤ -log2 (1 - h_lo) := by
          have hhlo_lt1 : h_lo < 1 := by
            dsimp [h_lo]; rw [div_lt_one (by positivity)]; linarith [ht_le_quarter, hXge2]
          have hln_le : Real.log (1 - h_lo) ≤ -h_lo := by
            have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - h_lo); linarith
          unfold log2
          have h1 : h_lo ≤ -Real.log (1 - h_lo) := by linarith
          have h2 : -Real.log (1 - h_lo) ≤ (-Real.log (1 - h_lo)) / Real.log 2 :=
            le_div_iff₀ hln2_pos |>.mpr (by nlinarith)
          linarith [show -(Real.log (1 - h_lo) / Real.log 2) = (-Real.log (1 - h_lo)) / Real.log 2 by ring]
        calc h_lo = ∑ p : Fin K × X, Jn.pmf p * h_lo := by rw [← Finset.sum_mul, Jn.sum_one, one_mul]
          _ ≤ ∑ p : Fin K × X, if Jn.pmf p = 0 then 0 else Jn.pmf p * (-log2 (Jn.pmf p / Jn.fst.pmf p.1)) := by
              refine Finset.sum_le_sum fun p _ => ?_
              by_cases hp : Jn.pmf p = 0
              · simp [hp]
              · have hp_pos : 0 < Jn.pmf p := lt_of_le_of_ne (Jn.nonneg p) (Ne.symm hp)
                have hFa_pos : 0 < Jn.fst.pmf p.1 := lt_of_lt_of_le (by positivity) (hFn_ge p.1)
                rw [if_neg hp]
                refine mul_le_mul_of_nonneg_left (le_trans hlog_ge ?_) hp_pos.le
                have hle := log2_le_log2 (div_pos hp_pos hFa_pos) (hVn_le p.1 p.2)
                linarith
      -- Step 4: Shell covering of `typeClass hn_pos Q` by `typeClass hn_pos Jn.fst`
      have hU_ne : (typeClass hn_pos Q).Nonempty := ⟨x_rep, by simpa [typeClass] using hx_rep⟩
      obtain ⟨z_rep, _, hz_rep⟩ := Finset.mem_image.mp hJn_type
      let a_rep : Fin n → Fin K := fun i => (z_rep i).1
      have ha_rep : a_rep ∈ typeClass hn_pos Jn.fst := by
        have h1 : empiricalType hn_pos a_rep = Jn.fst := by
          rw [← hz_rep, ← empiricalType_fst hn_pos (fun i => (z_rep i).1) (fun i => (z_rep i).2)]
        simpa [typeClass] using h1
      have hA_ne : (typeClass hn_pos Jn.fst).Nonempty := ⟨a_rep, ha_rep⟩
      -- Every `x ∈ typeClass hn_pos Q` is covered by `c_u = |typeClass hn_pos Jn| / |typeClass hn_pos Q|` sequences `a ∈ typeClass hn_pos Jn.fst`
      let cov : (Fin n → Fin K) → (Fin n → X) → Prop := fun a x =>
        empiricalType hn_pos (fun i => (a i, x i)) = Jn
      -- Compute `c_u` via swapped joint type `swapDist Jn`
      let Jn_sw := swapDist Jn
      have hJn_sw_fst : Jn_sw.fst = Q := by
        rw [← hJn_snd]; apply probDist_eq_of_pmf_eq; intro x; rfl
      have hcov_card : ∀ x ∈ typeClass hn_pos Q,
          (typeClass hn_pos Jn).card =
            (typeClass hn_pos Q).card * ((typeClass hn_pos Jn.fst).filter fun a => cov a x).card := fun x hx => by
        have hsw_card : (typeClass hn_pos Jn_sw).card = (typeClass hn_pos Jn).card := by
          refine Finset.card_bij (fun z _ i => ((z i).2, (z i).1)) ?_ ?_ ?_
          · intro z hz
            have h1 : empiricalType hn_pos z = Jn_sw := by simpa [typeClass] using hz
            have h2 : empiricalType hn_pos (fun i => ((z i).2, (z i).1)) = Jn := by
              apply probDist_eq_of_pmf_eq; rintro ⟨a, x'⟩; unfold empiricalType
              have h3 := congrFun (congrArg ProbDist.pmf h1) (x', a)
              dsimp [Jn_sw, swapDist, empiricalType, typeCount] at h3 ⊢
              rw [← h3]; congr 1; congr 1
              exact Finset.card_bij (fun i _ => i)
                (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hi ⊢; exact ⟨hi.2, hi.1⟩)
                (fun _ _ _ _ h => h)
                (fun i hi => ⟨i, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hi ⊢; exact ⟨hi.2, hi.1⟩, rfl⟩)
            simpa [typeClass] using h2
          · intro z₁ _ z₂ _ h; funext i
            exact Prod.ext (congrArg Prod.snd (congrFun h i)) (congrArg Prod.fst (congrFun h i))
          · intro z hz
            have h1 : empiricalType hn_pos z = Jn := by simpa [typeClass] using hz
            refine ⟨fun i => ((z i).2, (z i).1), ?_, by funext i; ext <;> rfl⟩
            have h2 : empiricalType hn_pos (fun i => ((z i).2, (z i).1)) = Jn_sw := by
              apply probDist_eq_of_pmf_eq; rintro ⟨x', a⟩; unfold empiricalType
              have h3 := congrFun (congrArg ProbDist.pmf h1) (a, x')
              dsimp [Jn_sw, swapDist, empiricalType, typeCount] at h3 ⊢
              rw [← h3]; congr 1; congr 1
              exact Finset.card_bij (fun i _ => i)
                (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hi ⊢; exact ⟨hi.2, hi.1⟩)
                (fun _ _ _ _ h => h)
                (fun i hi => ⟨i, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hi ⊢; exact ⟨hi.2, hi.1⟩, rfl⟩)
            simpa [typeClass] using h2
        rw [← hsw_card, card_typeClass_eq_mul_condFiber hn_pos Jn_sw (by rwa [hJn_sw_fst]), hJn_sw_fst]
        congr 1; congr 1; ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, cov]
        constructor
        · intro hsw
          have hcov_ax : empiricalType hn_pos (fun i => (a i, x i)) = Jn := by
            apply probDist_eq_of_pmf_eq; rintro ⟨a', x'⟩
            have h3 := congrFun (congrArg ProbDist.pmf hsw) (x', a')
            dsimp [Jn_sw, swapDist, empiricalType, typeCount] at h3 ⊢
            rw [← h3]; congr 1; congr 1; exact Finset.card_bij (fun i _ => i) (fun i hi => by simpa [Prod.mk.injEq, and_comm] using hi) (fun _ _ _ _ h => h) (fun i hi => ⟨i, by simpa [Prod.mk.injEq, and_comm] using hi, rfl⟩)
          have ha_mem : a ∈ typeClass hn_pos Jn.fst := by
            have h1 : empiricalType hn_pos a = Jn.fst := by rw [← hcov_ax, ← empiricalType_fst hn_pos a x]
            simpa [typeClass] using h1
          exact ⟨ha_mem, hcov_ax⟩
        · rintro ⟨_, hcov_ax⟩
          apply probDist_eq_of_pmf_eq; rintro ⟨x', a'⟩
          have h3 := congrFun (congrArg ProbDist.pmf hcov_ax) (a', x')
          dsimp [Jn_sw, swapDist, empiricalType, typeCount] at h3 ⊢
          rw [← h3]; congr 1; congr 1; exact Finset.card_bij (fun i _ => i) (fun i hi => by simpa [Prod.mk.injEq, and_comm] using hi) (fun _ _ _ _ h => h) (fun i hi => ⟨i, by simpa [Prod.mk.injEq, and_comm] using hi, rfl⟩)
      set c_u := ((typeClass hn_pos Jn.fst).filter fun a => cov a x_rep).card
      have hc_u_eq : (typeClass hn_pos Jn).card = (typeClass hn_pos Q).card * c_u :=
        hcov_card x_rep (by simpa [typeClass] using hx_rep)
      have hc_u_pos : 0 < c_u := by
        have hJn_pos : 0 < (typeClass hn_pos Jn).card := Finset.card_pos.mpr ⟨z_rep, by simpa [typeClass] using hz_rep⟩
        by_contra h0; push Not at h0
        have : c_u = 0 := by omega
        rw [this, mul_zero] at hc_u_eq; omega
      have hdeg_cov : ∀ x ∈ typeClass hn_pos Q, c_u ≤ ((typeClass hn_pos Jn.fst).filter fun a => cov a x).card := fun x hx => by
        have h1 := hcov_card x hx
        have hQ_pos : 0 < (typeClass hn_pos Q).card := hU_ne.card_pos
        have : ((typeClass hn_pos Jn.fst).filter fun a => cov a x).card = c_u :=
          Nat.eq_of_mul_eq_mul_left hQ_pos (h1.symm.trans hc_u_eq)
        omega
      -- Apply deterministic greedy covering `exists_shell_covering`
      set p_cov := (c_u : ℝ) / ((typeClass hn_pos Jn.fst).card : ℝ)
      set M_a := Nat.ceil ((Real.log ((typeClass hn_pos Q).card : ℝ) + 1) / p_cov)
      obtain ⟨a_cov, ha_cov_mem, ha_cov_all⟩ :=
        exists_shell_covering (typeClass hn_pos Q) (typeClass hn_pos Jn.fst) hU_ne hA_ne cov c_u hc_u_pos hdeg_cov
      -- Lower-bound `p_cov` and upper-bound `M_a`
      have hp_cov_ge : ((n : ℝ) + 1) ^ (-(K * Fintype.card X : ℤ)) *
          (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - shannonEntropy Q)) ≤ p_cov := by
        have hprod_eq : p_cov = ((typeClass hn_pos Jn).card : ℝ) /
            (((typeClass hn_pos Q).card : ℝ) * ((typeClass hn_pos Jn.fst).card : ℝ)) := by
          dsimp [p_cov]
          have hcr : ((typeClass hn_pos Jn).card : ℝ) = ((typeClass hn_pos Q).card : ℝ) * (c_u : ℝ) := by exact_mod_cast hc_u_eq
          have hQpos : (0 : ℝ) < ((typeClass hn_pos Q).card : ℝ) := Nat.cast_pos.mpr hU_ne.card_pos
          have hApos : (0 : ℝ) < ((typeClass hn_pos Jn.fst).card : ℝ) := Nat.cast_pos.mpr hA_ne.card_pos
          rw [hcr]; field_simp
        rw [hprod_eq]
        have hJn_ge := typeClass_card_ge hn_pos hJn_type
        have hQ_le := typeClass_card_le hn_pos Q
        have hF_le := typeClass_card_le hn_pos Jn.fst
        have hcard_prod : Fintype.card (Fin K × X) = K * Fintype.card X := by
          rw [Fintype.card_prod, Fintype.card_fin]
        rw [hcard_prod] at hJn_ge
        have hden_le : ((typeClass hn_pos Q).card : ℝ) * ((typeClass hn_pos Jn.fst).card : ℝ) ≤
            (2 : ℝ) ^ ((n : ℝ) * shannonEntropy Q) * (2 : ℝ) ^ ((n : ℝ) * shannonEntropy Jn.fst) :=
          mul_le_mul hQ_le hF_le (Nat.cast_nonneg _) (by positivity)
        have hden_pos : 0 < ((typeClass hn_pos Q).card : ℝ) * ((typeClass hn_pos Jn.fst).card : ℝ) :=
          mul_pos (Nat.cast_pos.mpr hU_ne.card_pos) (Nat.cast_pos.mpr hA_ne.card_pos)
        calc ((n : ℝ) + 1) ^ (-(K * Fintype.card X : ℤ)) *
              (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - shannonEntropy Q))
            = (((n : ℝ) + 1) ^ (K * Fintype.card X))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * shannonEntropy Jn) /
              ((2 : ℝ) ^ ((n : ℝ) * shannonEntropy Q) * (2 : ℝ) ^ ((n : ℝ) * shannonEntropy Jn.fst)) := by
                rw [show ((n : ℝ) + 1) ^ (-(K * Fintype.card X : ℤ)) = (((n : ℝ) + 1) ^ (K * Fintype.card X))⁻¹ by
                  rw [zpow_neg, ← Nat.cast_mul, zpow_natCast]]
                rw [mul_div_assoc, ← Real.rpow_add two_pos, ← Real.rpow_sub two_pos]
                congr 2; ring
          _ ≤ ((typeClass hn_pos Jn).card : ℝ) /
              (((typeClass hn_pos Q).card : ℝ) * ((typeClass hn_pos Jn.fst).card : ℝ)) :=
              div_le_div₀ (by positivity) hJn_ge hden_pos hden_le
      have hp_cov_pos : 0 < p_cov := div_pos (Nat.cast_pos.mpr hc_u_pos) (Nat.cast_pos.mpr hA_ne.card_pos)
      have hMa_pos : 0 < M_a := Nat.ceil_pos.mpr (div_pos (by
        have h1 : (1 : ℝ) ≤ ((typeClass hn_pos Q).card : ℝ) := Nat.one_le_cast.mpr hU_ne.card_pos
        linarith [Real.log_nonneg h1]) hp_cov_pos)
      have hMa_le : (M_a : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ (K * Fintype.card X + 2) *
          (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Q - (shannonEntropy Jn - shannonEntropy Jn.fst))) := by
        have hlogU : Real.log ((typeClass hn_pos Q).card : ℝ) + 1 ≤ (n : ℝ) * log2 (Fintype.card X : ℝ) + 1 := by
          have hle : ((typeClass hn_pos Q).card : ℝ) ≤ (Fintype.card X : ℝ) ^ n := by
            have : (typeClass hn_pos Q).card ≤ Fintype.card (Fin n → X) := Finset.card_le_univ _
            rw [Fintype.card_fun, Fintype.card_fin] at this; exact_mod_cast this
          have h1 : Real.log ((typeClass hn_pos Q).card : ℝ) ≤ (n : ℝ) * Real.log (Fintype.card X : ℝ) := by
            calc Real.log ((typeClass hn_pos Q).card : ℝ) ≤ Real.log ((Fintype.card X : ℝ) ^ n) :=
                  Real.log_le_log (Nat.cast_pos.mpr hU_ne.card_pos) hle
              _ = (n : ℝ) * Real.log (Fintype.card X : ℝ) := Real.log_pow _ _
          have h2 : Real.log (Fintype.card X : ℝ) ≤ log2 (Fintype.card X : ℝ) := by
            unfold log2; exact (le_div_iff₀ hln2_pos).mpr (by nlinarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Fintype.card X)])
          nlinarith
        have hlogU_le_n : Real.log ((typeClass hn_pos Q).card : ℝ) + 1 ≤ ((n : ℝ) + 1) * (Fintype.card X : ℝ) := by
          have hlogX_le : log2 (Fintype.card X : ℝ) ≤ (Fintype.card X : ℝ) := by
            have hx_lt : (Fintype.card X : ℝ) < (2 : ℝ) ^ (Fintype.card X : ℝ) := by
              rw [Real.rpow_natCast]; exact_mod_cast Nat.lt_two_pow_self
            have := log2_lt_log2 hXpos hx_lt
            rw [log2_two_rpow] at this; exact this.le
          nlinarith [hXge2]
        have hceil_le : (M_a : ℝ) < (Real.log ((typeClass hn_pos Q).card : ℝ) + 1) / p_cov + 1 :=
          Nat.ceil_lt_add_one (by positivity)
        have hinv_p : 1 / p_cov ≤ ((n : ℝ) + 1) ^ (K * Fintype.card X) *
            (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Q - (shannonEntropy Jn - shannonEntropy Jn.fst))) := by
          rw [one_div_le hp_cov_pos (by positivity), one_div]
          have h1 : (((n : ℝ) + 1) ^ (K * Fintype.card X) *
              (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Q - (shannonEntropy Jn - shannonEntropy Jn.fst))))⁻¹ =
              ((n : ℝ) + 1) ^ (-(K * Fintype.card X : ℤ)) *
              (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - shannonEntropy Q)) := by
            rw [mul_inv, show ((n : ℝ) + 1) ^ (-(K * Fintype.card X : ℤ)) = (((n : ℝ) + 1) ^ (K * Fintype.card X))⁻¹ by
              rw [zpow_neg, ← Nat.cast_mul, zpow_natCast], ← Real.rpow_neg two_pos.le]
            congr 2; ring
          rw [h1]; exact hp_cov_ge
        have hterm1 : (Real.log ((typeClass hn_pos Q).card : ℝ) + 1) / p_cov ≤
            ((n : ℝ) + 1) * (Fintype.card X : ℝ) * (((n : ℝ) + 1) ^ (K * Fintype.card X) *
              (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Q - (shannonEntropy Jn - shannonEntropy Jn.fst)))) := by
          rw [div_eq_mul_one_div]
          exact mul_le_mul hlogU_le_n hinv_p (by positivity) (by positivity)
        -- Use `|X| ≤ (n + 1)`? Wait: `|X| ≤ n` since `N₅ ≥ 8 * |X| / r` and `r < 1`!
        have hX_le_n : (Fintype.card X : ℝ) ≤ (n : ℝ) + 1 := by
          have hn_ge : 8 * (Fintype.card X : ℝ) / r ≤ (n : ℝ) :=
            le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_add_right _ 10) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn5)))
          have hr_lt1 : r < 1 := by
            have : t ≤ 1 / 4 := ht_le_quarter
            calc r = t ^ 8 := rfl
              _ ≤ (1 / 4 : ℝ) ^ 8 := pow_le_pow_left₀ ht_pos.le this 8
              _ < 1 := by norm_num
          have h1 := (div_le_iff₀ hr_pos).mp hn_ge
          nlinarith
        -- Actually we want `M_a ≤ 2 * (n + 1)^(K*|X| + 1) * ...`? Let's use `|X| * (n+1) ≤ (n+1)^2` -> wait, we wrote `K*|X| + 1`, let's check if `log U + 1 ≤ (n+1)`? No, `log U ≤ n * ln |X|`. Let's bound `M_a ≤ 2 * |X| * (n+1)^(K*|X|+1) * 2^(...)` -> no, we can just use `(Fintype.card X : ℝ) ≤ n + 1` and change `K * Fintype.card X + 1` to `K * Fintype.card X + 2`!
        -- Wait: `1 ≤ 2^(n * (H(Q) - H(Jn) + H(Jn.fst)))` since `H(Jn) - H(Jn.fst) = H(X|A) ≤ H(X) = H(Q)`!
        have hcond_le_H : shannonEntropy Jn - shannonEntropy Jn.fst ≤ shannonEntropy Q := by
          -- `I(A; X) = D(Jn ‖ Jn.fst × Q) ≥ 0` -> `H(Jn) ≤ H(Jn.fst) + H(Q)`!
          have hkl_ac : AbsCont Jn (ProbDist.prod Jn.fst Q) := fun p hp => by
            dsimp [ProbDist.prod] at hp
            by_contra hne
            have hFa_pos : 0 < Jn.fst.pmf p.1 := lt_of_lt_of_le (by positivity) (hFn_ge p.1)
            have hQx_pos : 0 < Q.pmf p.2 := by
              rw [← hJn_snd]; exact lt_of_lt_of_le (lt_of_le_of_ne (Jn.nonneg p) (Ne.symm hne))
                (Finset.single_le_sum (f := fun a => Jn.pmf (a, p.2)) (fun _ _ => Jn.nonneg _) (Finset.mem_univ p.1))
            exact absurd hp (mul_pos hFa_pos hQx_pos).ne'
          have hkl_nn := klDivergence_nonneg Jn (ProbDist.prod Jn.fst Q) hkl_ac
          have hkl_eq : klDivergence Jn (ProbDist.prod Jn.fst Q) =
              shannonEntropy Jn.fst + shannonEntropy Q - shannonEntropy Jn := by
            rw [klDivergence_eq_ite_zero, shannonEntropy_eq_neg_ite_zero Jn.fst,
              shannonEntropy_eq_neg_ite_zero Q, shannonEntropy_eq_neg_ite_zero Jn]
            dsimp [ProbDist.prod]
            have hterm : ∀ p : Fin K × X,
                (if Jn.pmf p = 0 then 0 else Jn.pmf p * log2 (Jn.pmf p / (Jn.fst.pmf p.1 * Q.pmf p.2))) =
                (if Jn.pmf p = 0 then 0 else Jn.pmf p * log2 (Jn.pmf p)) -
                (if Jn.fst.pmf p.1 = 0 then 0 else Jn.pmf p * log2 (Jn.fst.pmf p.1)) -
                (if Q.pmf p.2 = 0 then 0 else Jn.pmf p * log2 (Q.pmf p.2)) := fun p => by
              by_cases hp : Jn.pmf p = 0
              · simp [hp]
              · have hp_pos : 0 < Jn.pmf p := lt_of_le_of_ne (Jn.nonneg p) (Ne.symm hp)
                have hFa_pos : 0 < Jn.fst.pmf p.1 := lt_of_lt_of_le (by positivity) (hFn_ge p.1)
                have hQx_pos : 0 < Q.pmf p.2 := by
                  rw [← hJn_snd]; exact lt_of_lt_of_le hp_pos
                    (Finset.single_le_sum (f := fun a => Jn.pmf (a, p.2)) (fun _ _ => Jn.nonneg _) (Finset.mem_univ p.1))
                simp only [if_neg hp, if_neg hFa_pos.ne', if_neg hQx_pos.ne']
                rw [log2_div hp_pos (mul_pos hFa_pos hQx_pos), log2_mul hFa_pos hQx_pos]; ring
            rw [Finset.sum_congr rfl fun p _ => hterm p, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
            have hS1 : (∑ p : Fin K × X, if Jn.fst.pmf p.1 = 0 then 0 else Jn.pmf p * log2 (Jn.fst.pmf p.1)) =
                ∑ a : Fin K, if Jn.fst.pmf a = 0 then 0 else Jn.fst.pmf a * log2 (Jn.fst.pmf a) := by
              rw [Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun a _ => ?_
              by_cases ha : Jn.fst.pmf a = 0
              · simp [ha]
              · simp only [if_neg ha, ← Finset.sum_mul]; rfl
            have hS2 : (∑ p : Fin K × X, if Q.pmf p.2 = 0 then 0 else Jn.pmf p * log2 (Q.pmf p.2)) =
                ∑ x : X, if Q.pmf x = 0 then 0 else Q.pmf x * log2 (Q.pmf x) := by
              rw [Fintype.sum_prod_type, Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hx : Q.pmf x = 0
              · simp [hx]
              · simp only [if_neg hx, ← Finset.sum_mul]
                have : ∑ a : Fin K, Jn.pmf (a, x) = Q.pmf x := by rw [← hJn_snd]; rfl
                rw [this]
            rw [hS1, hS2]; ring
          linarith
        have hexp_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Q - (shannonEntropy Jn - shannonEntropy Jn.fst))) :=
          Real.one_le_rpow one_le_two (mul_nonneg hn_pos_r.le (by linarith))
        have hpoly_ge1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (K * Fintype.card X + 2) := one_le_pow₀ (by linarith)
        have h1 : (Real.log ((typeClass hn_pos Q).card : ℝ) + 1) / p_cov ≤
            ((n : ℝ) + 1) ^ (K * Fintype.card X + 2) *
              (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Q - (shannonEntropy Jn - shannonEntropy Jn.fst))) := by
          calc (Real.log ((typeClass hn_pos Q).card : ℝ) + 1) / p_cov
              ≤ ((n : ℝ) + 1) * (Fintype.card X : ℝ) * (((n : ℝ) + 1) ^ (K * Fintype.card X) *
                  (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Q - (shannonEntropy Jn - shannonEntropy Jn.fst)))) := hterm1
            _ ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) * (((n : ℝ) + 1) ^ (K * Fintype.card X) *
                  (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Q - (shannonEntropy Jn - shannonEntropy Jn.fst)))) := by gcongr
            _ = ((n : ℝ) + 1) ^ (K * Fintype.card X + 2) *
                  (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Q - (shannonEntropy Jn - shannonEntropy Jn.fst))) := by
                rw [pow_add, pow_two]; ring
        have h1_ge : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (K * Fintype.card X + 2) *
            (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Q - (shannonEntropy Jn - shannonEntropy Jn.fst))) :=
          one_le_mul_of_one_le_of_one_le hpoly_ge1 hexp_ge1
        linarith
      -- Step 5: Partition `typeClass hn_pos Q` into shells `S_k ⊆ condFiber(a_cov k)`, color & balance each shell!
      set B_k := B₁ / M_a
      have hBk_ge : (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - r)) /
          (32 * ((n : ℝ) + 1) ^ (K * Fintype.card X + Fintype.card X + 2)) ≤ (B_k : ℝ) := by
        have hQ_le_logX : shannonEntropy Q ≤ log2 (Fintype.card X : ℝ) := shannonEntropy_le_log2_card Q
        have hdiv_ge : (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - r)) /
            (16 * ((n : ℝ) + 1) ^ (K * Fintype.card X + Fintype.card X + 2)) ≤ (B₁ : ℝ) / (M_a : ℝ) := by
          have hnum : (2 : ℝ) ^ ((n : ℝ) * R₁) / (8 * ((n : ℝ) + 1) ^ (Fintype.card X)) /
              (2 * ((n : ℝ) + 1) ^ (K * Fintype.card X + 2) *
                (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Q - (shannonEntropy Jn - shannonEntropy Jn.fst)))) ≤
              (B₁ : ℝ) / (M_a : ℝ) :=
            div_le_div₀ (by positivity) hB1_ge (Nat.cast_pos.mpr hMa_pos) hMa_le
          refine le_trans ?_ hnum
          rw [div_div, show 8 * ((n : ℝ) + 1) ^ (Fintype.card X) *
              (2 * ((n : ℝ) + 1) ^ (K * Fintype.card X + 2) *
                (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Q - (shannonEntropy Jn - shannonEntropy Jn.fst)))) =
              (16 * ((n : ℝ) + 1) ^ (K * Fintype.card X + Fintype.card X + 2)) *
                (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Q - (shannonEntropy Jn - shannonEntropy Jn.fst))) by
              rw [show K * Fintype.card X + Fintype.card X + 2 = Fintype.card X + (K * Fintype.card X + 2) by omega,
                pow_add]; ring]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hlhs : (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - r)) *
              (16 * ((n : ℝ) + 1) ^ (K * Fintype.card X + Fintype.card X + 2) *
                (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Q - (shannonEntropy Jn - shannonEntropy Jn.fst)))) =
              (16 * ((n : ℝ) + 1) ^ (K * Fintype.card X + Fintype.card X + 2)) *
              ((2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - r)) *
                (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Q - (shannonEntropy Jn - shannonEntropy Jn.fst)))) := by ring
          rw [hlhs, mul_comm ((2 : ℝ) ^ ((n : ℝ) * R₁))]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.rpow_add two_pos, ← mul_add]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two
            (mul_le_mul_of_nonneg_left (by dsimp [R₁]; linarith [hQ_le_logX]) hn_pos_r.le)
        have hfl_Bk : (B₁ : ℝ) / (M_a : ℝ) - 1 < (B_k : ℝ) := by
          have h1 : B₁ < (B_k + 1) * M_a := by rw [mul_comm]; exact Nat.lt_mul_div_succ B₁ hMa_pos
          have h1r : (B₁ : ℝ) < ((B_k : ℝ) + 1) * (M_a : ℝ) := by exact_mod_cast h1
          have h2 := (div_lt_iff₀ (Nat.cast_pos.mpr hMa_pos)).mpr h1r
          linarith
        have hn2_r : (2 : ℝ) ≤ (n : ℝ) + 1 := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
          linarith
        have hD_ge : K * Fintype.card X + Fintype.card X + 5 ≤ hD_big := by
          dsimp [hD_big]
          have h1 : 1 ≤ K * Fintype.card X * Fintype.card X := Nat.mul_pos (Nat.mul_pos hK (by omega)) (by omega)
          have h2 : K * Fintype.card X ≤ 3 * K * Fintype.card X := by
            rw [show 3 * K * Fintype.card X = 3 * (K * Fintype.card X) by ring]; omega
          omega
        have hcancel_ent : (2 : ℝ) ^ (-(n : ℝ) * c_ent) * (2 : ℝ) ^ ((n : ℝ) * c_ent) = 1 := by
          rw [← Real.rpow_add two_pos, show -(n : ℝ) * c_ent + (n : ℝ) * c_ent = 0 by ring, Real.rpow_zero]
        have hbig_Bk : (32 : ℝ) * ((n : ℝ) + 1) ^ (K * Fintype.card X + Fintype.card X + 2) ≤
            (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - r)) := by
          have h2 : (2 : ℝ) ^ ((n : ℝ) * c_ent) ≤ (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - r)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two
              (mul_le_mul_of_nonneg_left (by dsimp [c_ent]; linarith [hcondEnt_ge]) hn_pos_r.le)
          have h1' : 2 * ((n : ℝ) + 1) ^ (K * Fintype.card X + Fintype.card X + 2) * (2 : ℝ) ^ (-(n : ℝ) * c_ent) < 1 / 16 := by
            have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
            calc 2 * ((n : ℝ) + 1) ^ (K * Fintype.card X + Fintype.card X + 2) * (2 : ℝ) ^ (-(n : ℝ) * c_ent)
                ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (K * Fintype.card X + Fintype.card X + 2) * (2 : ℝ) ^ (-(n : ℝ) * c_ent) := by gcongr
              _ = ((n : ℝ) + 1) ^ (K * Fintype.card X + Fintype.card X + 3) * (2 : ℝ) ^ (-(n : ℝ) * c_ent) := by rw [pow_succ']; ring
              _ ≤ ((n : ℝ) + 1) ^ hD_big * (2 : ℝ) ^ (-(n : ℝ) * c_ent) := by
                  gcongr; omega
              _ < 1 / 16 := hpoly3
          have hmul' := mul_lt_mul_of_pos_right h1' (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * c_ent))
          rw [mul_assoc, hcancel_ent, mul_one] at hmul'
          linarith
        have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - r)) /
            (32 * ((n : ℝ) + 1) ^ (K * Fintype.card X + Fintype.card X + 2)) :=
          (one_le_div (by positivity)).mpr hbig_Bk
        have hdouble : (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - r)) /
            (16 * ((n : ℝ) + 1) ^ (K * Fintype.card X + Fintype.card X + 2)) =
            2 * ((2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - r)) /
              (32 * ((n : ℝ) + 1) ^ (K * Fintype.card X + Fintype.card X + 2))) := by
          field_simp; ring
        linarith
      -- `B_k ≥ 4` (in fact exponentially large!)
      have hBk_ge4 : 4 ≤ B_k := by
        have hge2 : (4 : ℝ) ≤ (B_k : ℝ) := by
          have hn2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
            linarith
          have hD_ge : K * Fintype.card X + Fintype.card X + 5 ≤ hD_big := by
            dsimp [hD_big]
            have h1 : 1 ≤ K * Fintype.card X * Fintype.card X := Nat.mul_pos (Nat.mul_pos hK (by omega)) (by omega)
            have h2 : K * Fintype.card X ≤ 3 * K * Fintype.card X := by
              rw [show 3 * K * Fintype.card X = 3 * (K * Fintype.card X) by ring]; omega
            omega
          have hcancel_ent : (2 : ℝ) ^ (-(n : ℝ) * c_ent) * (2 : ℝ) ^ ((n : ℝ) * c_ent) = 1 := by
            rw [← Real.rpow_add two_pos, show -(n : ℝ) * c_ent + (n : ℝ) * c_ent = 0 by ring, Real.rpow_zero]
          have h1 : (8 : ℝ) * ((n : ℝ) + 1) ^ (K * Fintype.card X + Fintype.card X + 2) * (2 : ℝ) ^ (-(n : ℝ) * c_ent) < 1 / 16 := by
            have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
            calc (8 : ℝ) * ((n : ℝ) + 1) ^ (K * Fintype.card X + Fintype.card X + 2) * (2 : ℝ) ^ (-(n : ℝ) * c_ent)
                ≤ ((n : ℝ) + 1) ^ 3 * ((n : ℝ) + 1) ^ (K * Fintype.card X + Fintype.card X + 2) * (2 : ℝ) ^ (-(n : ℝ) * c_ent) := by
                  gcongr; calc (8 : ℝ) = 2 ^ 3 := by norm_num
                    _ ≤ ((n : ℝ) + 1) ^ 3 := pow_le_pow_left₀ (by norm_num) hn2 3
              _ = ((n : ℝ) + 1) ^ (K * Fintype.card X + Fintype.card X + 5) * (2 : ℝ) ^ (-(n : ℝ) * c_ent) := by
                  rw [← pow_add, show 3 + (K * Fintype.card X + Fintype.card X + 2) = K * Fintype.card X + Fintype.card X + 5 by omega]
              _ ≤ ((n : ℝ) + 1) ^ hD_big * (2 : ℝ) ^ (-(n : ℝ) * c_ent) := by
                  gcongr
              _ < 1 / 16 := hpoly3
          have h2 : (2 : ℝ) ^ ((n : ℝ) * c_ent) ≤ (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - r)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two
              (mul_le_mul_of_nonneg_left (by dsimp [c_ent]; linarith [hcondEnt_ge]) hn_pos_r.le)
          have hmul := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * c_ent))
          rw [mul_assoc, hcancel_ent, mul_one] at hmul
          have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - r)) /
              (32 * ((n : ℝ) + 1) ^ (K * Fintype.card X + Fintype.card X + 2)) :=
            (le_div_iff₀ (by positivity)).mpr (by linarith)
          linarith
        exact_mod_cast hge2
      -- Assign each `x ∈ typeClass hn_pos Q` to a covering shell index `shellIdx x : Fin M_a`
      choose shellIdx hshellIdx using fun x : {x : Fin n → X // x ∈ typeClass hn_pos Q} => ha_cov_all x.1 x.2
      -- For each shell `k : Fin M_a`, color & balance `S_k = {x ∈ typeClass Q | shellIdx x = k}` using `B_k` bins
      have hshell_color : ∀ k : Fin M_a,
          ∃ (c_k : (Fin n → X) → Fin B_k),
            (∀ b : Fin B_k, (((typeClass hn_pos Q).filter fun x =>
                ∃ hx : x ∈ typeClass hn_pos Q, shellIdx ⟨x, hx⟩ = k ∧ c_k x = b).card : ℝ) ≤ S_max_bound) ∧
            (∀ x ∈ typeClass hn_pos Q, ∀ x' ∈ typeClass hn_pos Q,
              ∀ (hx : x ∈ typeClass hn_pos Q) (hx' : x' ∈ typeClass hn_pos Q),
              shellIdx ⟨x, hx⟩ = k → shellIdx ⟨x', hx'⟩ = k →
              x ≠ x' → c_k x = c_k x' →
              2 * tvDistance (empiricalType hn_pos (fun i => ((a_cov k i, x i), x' i))) (condIndepTriple Jn) ≤ δ) := by
        intro k
        let Sk : Finset (Fin n → X) := (typeClass hn_pos Q).filter fun x =>
          ∃ hx : x ∈ typeClass hn_pos Q, shellIdx ⟨x, hx⟩ = k
        let adj : (Fin n → X) → (Fin n → X) → Prop := fun x x' =>
          x ≠ x' ∧ δ < 2 * tvDistance (empiricalType hn_pos (fun i => ((a_cov k i, x i), x' i))) (condIndepTriple Jn)
        -- Bound the max degree of `adj` on `Sk`
        have hdeg_le : ∀ x ∈ Sk, (Sk.filter fun x' => adj x x').card < B_k / 2 := fun x hx => by
          have hx_cov : empiricalType hn_pos (fun i => (a_cov k i, x i)) = Jn := by
            obtain ⟨hxQ, heq⟩ := (Finset.mem_filter.mp hx).2
            change cov (a_cov k) x; rw [← heq]; exact hshellIdx ⟨x, hxQ⟩
          -- Every neighbor `x' ∈ Sk` has triple type `T` with `D(T ‖ condIndepTriple Jn) > δ^2 / (2 ln 2)`
          set Tbad : Finset (ProbDist ((Fin K × X) × X)) :=
            (typesSet ((Fin K × X) × X) hn_pos).filter fun T =>
              T.fst = Jn ∧ (∀ a x'', ∑ x₁ : X, T.pmf ((a, x₁), x'') = Jn.pmf (a, x'')) ∧
              δ < 2 * tvDistance T (condIndepTriple Jn)
          have hsub_nbr : (Sk.filter fun x' => adj x x') ⊆
              Tbad.biUnion (fun T => Finset.univ.filter fun x' : Fin n → X =>
                empiricalType hn_pos (fun i => ((a_cov k i, x i), x' i)) = T) := by
            intro x' hx'
            have hx'Sk := (Finset.mem_filter.mp hx').1
            have hadj := (Finset.mem_filter.mp hx').2
            have hx'_cov : empiricalType hn_pos (fun i => (a_cov k i, x' i)) = Jn := by
              obtain ⟨hx'Q, heq⟩ := (Finset.mem_filter.mp hx'Sk).2
              change cov (a_cov k) x'; rw [← heq]; exact hshellIdx ⟨x', hx'Q⟩
            let T := empiricalType hn_pos (fun i => ((a_cov k i, x i), x' i))
            have hT_mem : T ∈ Tbad := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_, ?_, hadj.2⟩
              · rw [empiricalType_fst hn_pos (fun i => (a_cov k i, x i)) x', hx_cov]
              · intro a x''
                rw [← hx'_cov]
                dsimp [T, empiricalType, typeCount]; rw [← Finset.sum_div]; congr 1
                have hnat : (∑ x₁ : X, (Finset.univ.filter fun i : Fin n => ((a_cov k i, x i), x' i) = ((a, x₁), x'')).card) =
                    (Finset.univ.filter fun i : Fin n => (a_cov k i, x' i) = (a, x'')).card := by
                  rw [Finset.card_eq_sum_card_fiberwise (f := x) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
                  refine Finset.sum_congr rfl fun x₁ _ => ?_
                  congr 1; ext i; simp [Prod.mk.injEq]; tauto
                convert (by exact_mod_cast hnat :
                  (∑ x₁ : X, ((Finset.univ.filter fun i : Fin n => ((a_cov k i, x i), x' i) = ((a, x₁), x'')).card : ℝ)) =
                    ((Finset.univ.filter fun i : Fin n => (a_cov k i, x' i) = (a, x'')).card : ℝ))
            exact Finset.mem_biUnion.mpr ⟨T, hT_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          -- Bound each fiber size `|{x' | emp(a_cov k, x, x') = T}| = |typeClass T| / |typeClass Jn|`
          have hfib_le : ∀ T ∈ Tbad,
              ((Finset.univ.filter fun x' : Fin n → X =>
                empiricalType hn_pos (fun i => ((a_cov k i, x i), x' i)) = T).card : ℝ) ≤
                ((n : ℝ) + 1) ^ (K * Fintype.card X) *
                  (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - δ ^ 2 / (2 * Real.log 2))) := by
            intro T hT
            have hT_props := (Finset.mem_filter.mp hT).2
            have hprod_card := card_typeClass_eq_mul_condFiber hn_pos T (x₀ := fun i => (a_cov k i, x i))
              (by simpa [typeClass, hT_props.1] using hx_cov)
            rw [hT_props.1] at hprod_card
            have hJn_pos : (0 : ℝ) < ((typeClass hn_pos Jn).card : ℝ) :=
              Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_, by simpa [typeClass] using hx_cov⟩)
            have hdiv_eq : ((Finset.univ.filter fun x' : Fin n → X =>
                empiricalType hn_pos (fun i => ((a_cov k i, x i), x' i)) = T).card : ℝ) =
                ((typeClass hn_pos T).card : ℝ) / ((typeClass hn_pos Jn).card : ℝ) := by
              have hcr : ((typeClass hn_pos T).card : ℝ) = ((typeClass hn_pos Jn).card : ℝ) *
                  ((Finset.univ.filter fun x' : Fin n → X =>
                    empiricalType hn_pos (fun i => ((a_cov k i, x i), x' i)) = T).card : ℝ) := by
                exact_mod_cast hprod_card
              rw [hcr, mul_div_cancel_left₀ _ hJn_pos.ne']
            rw [hdiv_eq]
            have hT_le := typeClass_card_le hn_pos T
            have hJn_ge := typeClass_card_ge hn_pos hJn_type
            have hcard_prod : Fintype.card (Fin K × X) = K * Fintype.card X := by
              rw [Fintype.card_prod, Fintype.card_fin]
            rw [hcard_prod] at hJn_ge
            -- KL–entropy identity + Pinsker
            obtain ⟨hac, hkl_eq⟩ := klDivergence_condIndepTriple Jn T hT_props.1 hT_props.2.1
            have hpin := pinsker_inequality T (condIndepTriple Jn) hac
            have hkl_ge : δ ^ 2 / (2 * Real.log 2) ≤ klDivergence T (condIndepTriple Jn) := by
              have htv_sq : (δ / 2) ^ 2 ≤ (tvDistance T (condIndepTriple Jn)) ^ 2 := by
                have hlt : δ / 2 < tvDistance T (condIndepTriple Jn) := by linarith [hT_props.2.2]
                have hδ_nn : 0 ≤ δ / 2 := by positivity
                nlinarith
              have h1 : δ ^ 2 / 2 ≤ Real.log 2 * klDivergence T (condIndepTriple Jn) := by nlinarith
              exact (div_le_iff₀ (by positivity)).mpr (by linarith)
            have hHT_le : shannonEntropy T - shannonEntropy Jn ≤
                shannonEntropy Jn - shannonEntropy Jn.fst - δ ^ 2 / (2 * Real.log 2) := by linarith
            calc ((typeClass hn_pos T).card : ℝ) / ((typeClass hn_pos Jn).card : ℝ)
                ≤ (2 : ℝ) ^ ((n : ℝ) * shannonEntropy T) /
                    ((((n : ℝ) + 1) ^ (K * Fintype.card X))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * shannonEntropy Jn)) :=
                  div_le_div₀ (by positivity) hT_le (by positivity) hJn_ge
              _ = ((n : ℝ) + 1) ^ (K * Fintype.card X) *
                    (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy T - shannonEntropy Jn)) := by
                  rw [div_mul_eq_div_div, div_inv_eq_mul, mul_comm _ (((n : ℝ) + 1) ^ _), mul_div_assoc,
                    ← Real.rpow_sub two_pos]; congr 2; ring
              _ ≤ ((n : ℝ) + 1) ^ (K * Fintype.card X) *
                    (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - δ ^ 2 / (2 * Real.log 2))) :=
                  mul_le_mul_of_nonneg_left
                    (Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left hHT_le hn_pos_r.le))
                    (by positivity)
          -- Sum over `Tbad` (at most `(n + 1)^(K * |X|^2)` triple types)
          have hdeg_r : ((Sk.filter fun x' => adj x x').card : ℝ) ≤
              ((n : ℝ) + 1) ^ (K * Fintype.card X * Fintype.card X + K * Fintype.card X) *
                (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - δ ^ 2 / (2 * Real.log 2))) := by
            calc ((Sk.filter fun x' => adj x x').card : ℝ)
                ≤ ((Tbad.biUnion (fun T => Finset.univ.filter fun x' : Fin n → X =>
                      empiricalType hn_pos (fun i => ((a_cov k i, x i), x' i)) = T)).card : ℝ) := by
                    exact_mod_cast Finset.card_le_card hsub_nbr
              _ ≤ ∑ T ∈ Tbad, ((Finset.univ.filter fun x' : Fin n → X =>
                    empiricalType hn_pos (fun i => ((a_cov k i, x i), x' i)) = T).card : ℝ) := by
                    exact_mod_cast Finset.card_biUnion_le
              _ ≤ ∑ _T ∈ Tbad, ((n : ℝ) + 1) ^ (K * Fintype.card X) *
                    (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - δ ^ 2 / (2 * Real.log 2))) :=
                    Finset.sum_le_sum hfib_le
              _ = (Tbad.card : ℝ) * (((n : ℝ) + 1) ^ (K * Fintype.card X) *
                    (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - δ ^ 2 / (2 * Real.log 2)))) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ((n : ℝ) + 1) ^ (K * Fintype.card X * Fintype.card X) *
                    (((n : ℝ) + 1) ^ (K * Fintype.card X) *
                      (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - δ ^ 2 / (2 * Real.log 2)))) := by
                    gcongr
                    have h1 : Tbad.card ≤ (typesSet ((Fin K × X) × X) hn_pos).card := Finset.card_filter_le _ _
                    have h2 := card_typesSet_le ((Fin K × X) × X) hn_pos
                    have hcard3 : Fintype.card ((Fin K × X) × X) = K * Fintype.card X * Fintype.card X := by
                      simp [Fintype.card_prod, Fintype.card_fin]
                    rw [hcard3] at h2
                    exact_mod_cast le_trans h1 h2
              _ = _ := by rw [← mul_assoc, ← pow_add]
          -- Compare `hdeg_r` with `(B_k / 2 : ℝ)` using `hpoly2`!
          have hlt_Bk2 : ((Sk.filter fun x' => adj x x').card : ℝ) < ((B_k / 2 : ℕ) : ℝ) := by
            have hBk2_ge : (B_k : ℝ) / 2 - 1 ≤ ((B_k / 2 : ℕ) : ℝ) := by
              have : B_k ≤ 2 * (B_k / 2) + 1 := by omega
              have h1 : (B_k : ℝ) ≤ 2 * ((B_k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
              linarith
            have hBk2_ge' : (B_k : ℝ) / 4 ≤ ((B_k / 2 : ℕ) : ℝ) := by
              have : (4 : ℝ) ≤ (B_k : ℝ) := by exact_mod_cast hBk_ge4
              linarith
            have hratio : ((n : ℝ) + 1) ^ (K * Fintype.card X * Fintype.card X + K * Fintype.card X) *
                (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - δ ^ 2 / (2 * Real.log 2))) <
                (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - r)) /
                  (128 * ((n : ℝ) + 1) ^ (K * Fintype.card X + Fintype.card X + 2)) := by
              rw [lt_div_iff₀ (by positivity)]
              have h1 : (128 : ℝ) * ((n : ℝ) + 1) ^ (K * Fintype.card X * Fintype.card X + 2 * K * Fintype.card X + Fintype.card X + 2) *
                  (2 : ℝ) ^ (-(n : ℝ) * c_deg) < 1 := by
                have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
                have hn10 : (8 : ℝ) ≤ (n : ℝ) + 1 := by
                  have : 10 ≤ N₅ := le_trans (Nat.le_add_left 10 _) (le_trans (le_max_right _ _) (le_max_right _ _))
                  have : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans this hn5
                  linarith
                have h8 : (8 : ℝ) * ((n : ℝ) + 1) ^ (K * Fintype.card X * Fintype.card X + 2 * K * Fintype.card X + Fintype.card X + 2) ≤
                    ((n : ℝ) + 1) ^ hD_big := by
                  calc (8 : ℝ) * ((n : ℝ) + 1) ^ (K * Fintype.card X * Fintype.card X + 2 * K * Fintype.card X + Fintype.card X + 2)
                      ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (K * Fintype.card X * Fintype.card X + 2 * K * Fintype.card X + Fintype.card X + 2) := by gcongr
                    _ = ((n : ℝ) + 1) ^ (K * Fintype.card X * Fintype.card X + 2 * K * Fintype.card X + Fintype.card X + 3) := by rw [← pow_succ']
                    _ ≤ ((n : ℝ) + 1) ^ hD_big := pow_le_pow_right₀ hge1 (by
                        dsimp [hD_big]
                        rw [show 2 * K * Fintype.card X = 2 * (K * Fintype.card X) by ring,
                            show 3 * K * Fintype.card X = 3 * (K * Fintype.card X) by ring]
                        omega)
                have h16 := mul_lt_mul_of_pos_left hpoly2 (by norm_num : (0 : ℝ) < 16)
                have h128 : (128 : ℝ) * ((n : ℝ) + 1) ^ (K * Fintype.card X * Fintype.card X + 2 * K * Fintype.card X + Fintype.card X + 2) *
                    (2 : ℝ) ^ (-(n : ℝ) * c_deg) ≤ 16 * (((n : ℝ) + 1) ^ hD_big * (2 : ℝ) ^ (-(n : ℝ) * c_deg)) := by
                  nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) * c_deg) by positivity]
                linarith
              have hmul := mul_lt_mul_of_pos_right h1 (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - r)))
              rw [one_mul] at hmul
              have hlhs : ((n : ℝ) + 1) ^ (K * Fintype.card X * Fintype.card X + K * Fintype.card X) *
                  (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - δ ^ 2 / (2 * Real.log 2))) *
                  (128 * ((n : ℝ) + 1) ^ (K * Fintype.card X + Fintype.card X + 2)) =
                  (128 : ℝ) * ((n : ℝ) + 1) ^ (K * Fintype.card X * Fintype.card X + 2 * K * Fintype.card X + Fintype.card X + 2) *
                  (2 : ℝ) ^ (-(n : ℝ) * c_deg) * (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - r)) := by
                rw [show K * Fintype.card X * Fintype.card X + 2 * K * Fintype.card X + Fintype.card X + 2 =
                  (K * Fintype.card X * Fintype.card X + K * Fintype.card X) + (K * Fintype.card X + Fintype.card X + 2) by ring,
                  pow_add, mul_assoc _ ((2 : ℝ) ^ (-(n : ℝ) * c_deg)), ← Real.rpow_add two_pos]
                have hexp : -(n : ℝ) * c_deg + (n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - r) =
                    (n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - δ ^ 2 / (2 * Real.log 2)) := by
                  dsimp [c_deg]; ring
                rw [hexp]; ring
              linarith
            have hBk4 : (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - r)) /
                (128 * ((n : ℝ) + 1) ^ (K * Fintype.card X + Fintype.card X + 2)) ≤ (B_k : ℝ) / 4 := by
              have := div_le_div_of_nonneg_right hBk_ge (by norm_num : (0 : ℝ) ≤ 4)
              rw [div_div, show 32 * ((n : ℝ) + 1) ^ (K * Fintype.card X + Fintype.card X + 2) * 4 =
                128 * ((n : ℝ) + 1) ^ (K * Fintype.card X + Fintype.card X + 2) by ring] at this
              exact this
            linarith
          exact_mod_cast hlt_Bk2
        -- Apply `exists_proper_coloring_of_maxDeg` with `C = B_k / 2` colors
        have hC_pos : 0 < B_k / 2 := by omega
        have hadj_sym : ∀ u v : Fin n → X, adj u v → adj v u := by
          intro u v huv
          refine ⟨huv.1.symm, ?_⟩
          have htv_eq : tvDistance (empiricalType hn_pos (fun i => ((a_cov k i, v i), u i))) (condIndepTriple Jn) =
              tvDistance (empiricalType hn_pos (fun i => ((a_cov k i, u i), v i))) (condIndepTriple Jn) := by
            unfold tvDistance; congr 1
            let sw : (Fin K × X) × X ≃ (Fin K × X) × X :=
              ⟨fun t => ((t.1.1, t.2), t.1.2), fun t => ((t.1.1, t.2), t.1.2), fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨⟨_, _⟩, _⟩ => rfl⟩
            refine Fintype.sum_equiv sw
              (fun t => |(empiricalType hn_pos (fun i => ((a_cov k i, v i), u i))).pmf t - (condIndepTriple Jn).pmf t|)
              (fun t => |(empiricalType hn_pos (fun i => ((a_cov k i, u i), v i))).pmf t - (condIndepTriple Jn).pmf t|)
              fun ⟨⟨a, x₁⟩, x₂⟩ => ?_
            have h1 : (empiricalType hn_pos (fun i => ((a_cov k i, v i), u i))).pmf ((a, x₁), x₂) =
                (empiricalType hn_pos (fun i => ((a_cov k i, u i), v i))).pmf ((a, x₂), x₁) := by
              dsimp [empiricalType, typeCount]; congr 1; congr 1
              exact Finset.card_bij (fun i _ => i)
                (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hi ⊢; exact ⟨⟨hi.1.1, hi.2⟩, hi.1.2⟩)
                (fun _ _ _ _ h => h)
                (fun i hi => ⟨i, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff] at hi ⊢; exact ⟨⟨hi.1.1, hi.2⟩, hi.1.2⟩, rfl⟩)
            have h2 : (condIndepTriple Jn).pmf ((a, x₁), x₂) = (condIndepTriple Jn).pmf ((a, x₂), x₁) := by
              dsimp [condIndepTriple]; split_ifs <;> ring
            dsimp [sw]; rw [h1, h2]
          rw [htv_eq]; exact huv.2
        have hadj_irr : ∀ v : Fin n → X, ¬ adj v v := fun v h => h.1 rfl
        obtain ⟨col0, hcol0⟩ := exists_proper_coloring_of_maxDeg Sk adj (B_k / 2) hC_pos hdeg_le hadj_sym hadj_irr
        -- Balance color classes with `exists_balanced_refinement` using `B_k` bins and cap `S_cap = 2 * |Sk| / B_k + 1`
        set S_cap := 2 * Sk.card / B_k + 1
        obtain ⟨col1, hcol1_ref, hcol1_cap⟩ :=
          exists_balanced_refinement Sk hC_pos (by omega : 2 * (B_k / 2) ≤ B_k) col0
        -- Bound `S_cap ≤ S_max_bound`
        have hScap_le : (S_cap : ℝ) ≤ S_max_bound := by
          -- `|Sk| ≤ |condFiber Jn (a_cov k)| = |typeClass Jn| / |typeClass Jn.fst| ≤ (n+1)^K * 2^(n * (H(Jn) - H(Jn.fst)))`
          have hSk_le : (Sk.card : ℝ) ≤ ((n : ℝ) + 1) ^ K * (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst)) := by
            have hsub : Sk ⊆ Finset.univ.filter fun x : Fin n → X => empiricalType hn_pos (fun i => (a_cov k i, x i)) = Jn := by
              intro x hx
              obtain ⟨hxQ, heq⟩ := (Finset.mem_filter.mp hx).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change cov (a_cov k) x; rw [← heq]; exact hshellIdx ⟨x, hxQ⟩⟩
            have hprod_card := card_typeClass_eq_mul_condFiber hn_pos Jn (ha_cov_mem k)
            have hFn_pos : (0 : ℝ) < ((typeClass hn_pos Jn.fst).card : ℝ) :=
              Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a_cov k, ha_cov_mem k⟩)
            have hfib_eq : ((Finset.univ.filter fun x : Fin n → X =>
                empiricalType hn_pos (fun i => (a_cov k i, x i)) = Jn).card : ℝ) =
                ((typeClass hn_pos Jn).card : ℝ) / ((typeClass hn_pos Jn.fst).card : ℝ) := by
              have hcr : ((typeClass hn_pos Jn).card : ℝ) = ((typeClass hn_pos Jn.fst).card : ℝ) *
                  ((Finset.univ.filter fun x : Fin n → X =>
                    empiricalType hn_pos (fun i => (a_cov k i, x i)) = Jn).card : ℝ) := by
                exact_mod_cast hprod_card
              rw [hcr, mul_div_cancel_left₀ _ hFn_pos.ne']
            have hJn_le := typeClass_card_le hn_pos Jn
            have hFn_ge_c := typeClass_card_ge hn_pos hFn_type
            rw [Fintype.card_fin] at hFn_ge_c
            calc (Sk.card : ℝ)
                ≤ ((Finset.univ.filter fun x : Fin n → X =>
                    empiricalType hn_pos (fun i => (a_cov k i, x i)) = Jn).card : ℝ) := by
                  exact_mod_cast Finset.card_le_card hsub
              _ = ((typeClass hn_pos Jn).card : ℝ) / ((typeClass hn_pos Jn.fst).card : ℝ) := hfib_eq
              _ ≤ (2 : ℝ) ^ ((n : ℝ) * shannonEntropy Jn) /
                    ((((n : ℝ) + 1) ^ K)⁻¹ * (2 : ℝ) ^ ((n : ℝ) * shannonEntropy Jn.fst)) :=
                  div_le_div₀ (by positivity) hJn_le (by positivity) hFn_ge_c
              _ = ((n : ℝ) + 1) ^ K * (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst)) := by
                  rw [div_mul_eq_div_div, div_inv_eq_mul, mul_comm _ (((n : ℝ) + 1) ^ K), mul_div_assoc,
                    ← Real.rpow_sub two_pos]; congr 2; ring
          have hdiv_le : (2 * (Sk.card : ℝ)) / (B_k : ℝ) ≤
              64 * ((n : ℝ) + 1) ^ (K * Fintype.card X + K + Fintype.card X + 2) * (2 : ℝ) ^ ((n : ℝ) * r) := by
            calc (2 * (Sk.card : ℝ)) / (B_k : ℝ)
                ≤ (2 * (((n : ℝ) + 1) ^ K * (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst)))) /
                    ((2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - r)) /
                      (32 * ((n : ℝ) + 1) ^ (K * Fintype.card X + Fintype.card X + 2))) :=
                  div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hSk_le (by norm_num)) (by positivity) hBk_ge
              _ = 64 * ((n : ℝ) + 1) ^ (K * Fintype.card X + K + Fintype.card X + 2) * (2 : ℝ) ^ ((n : ℝ) * r) := by
                  rw [div_div_eq_mul_div, show K * Fintype.card X + K + Fintype.card X + 2 =
                    K + (K * Fintype.card X + Fintype.card X + 2) by omega, pow_add]
                  have hexp : (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst)) /
                      (2 : ℝ) ^ ((n : ℝ) * (shannonEntropy Jn - shannonEntropy Jn.fst - r)) = (2 : ℝ) ^ ((n : ℝ) * r) := by
                    rw [← Real.rpow_sub two_pos]; congr 1; ring
                  rw [← hexp]; ring
          -- Note `S_max_bound` has coefficient 32 vs 64 + 1; let's check: we'll bump `S_max_bound` coefficient to `128` below!
          have hScap_r : (S_cap : ℝ) ≤ 2 * (Sk.card : ℝ) / (B_k : ℝ) + 1 := by
            have h1 : ((2 * Sk.card / B_k : ℕ) : ℝ) ≤ 2 * (Sk.card : ℝ) / (B_k : ℝ) := by
              rw [le_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < B_k))]
              exact_mod_cast Nat.div_mul_le_self (2 * Sk.card) B_k
            dsimp [S_cap]; push_cast; linarith
          have h1_le : (1 : ℝ) ≤ 64 * ((n : ℝ) + 1) ^ (K * Fintype.card X + K + Fintype.card X + 2) * (2 : ℝ) ^ ((n : ℝ) * r) := by
            have hge1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (K * Fintype.card X + K + Fintype.card X + 2) := one_le_pow₀ (by linarith)
            have hge2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * r) := Real.one_le_rpow one_le_two (by positivity)
            nlinarith
          linarith
        refine ⟨col1, fun b => ?_, fun x hxQ x' hx'Q hx hx' hsk hsk' hne heq => ?_⟩
        · have hfilt : ((typeClass hn_pos Q).filter fun x =>
              ∃ hx : x ∈ typeClass hn_pos Q, shellIdx ⟨x, hx⟩ = k ∧ col1 x = b) =
              Sk.filter fun x => col1 x = b := by
            ext x; simp only [Finset.mem_filter, Sk]
            constructor
            · rintro ⟨hxQ, hx', hsk, hcb⟩; exact ⟨⟨hxQ, hx', hsk⟩, hcb⟩
            · rintro ⟨⟨hxQ, hx', hsk⟩, hcb⟩; exact ⟨hxQ, hx', hsk, hcb⟩
          rw [hfilt]
          exact le_trans (by exact_mod_cast hcol1_cap b) hScap_le
        · have hxSk : x ∈ Sk := Finset.mem_filter.mpr ⟨hxQ, hx, hsk⟩
          have hx'Sk : x' ∈ Sk := Finset.mem_filter.mpr ⟨hx'Q, hx', hsk'⟩
          have hcol0_eq : col0 x = col0 x' := hcol1_ref x hxSk x' hx'Sk heq
          by_contra hgt; push Not at hgt
          exact hcol0 x hxSk x' hx'Sk ⟨hne, hgt⟩ hcol0_eq
      -- Combine per-shell colorings `c_k : Fin n → X → Fin B_k` into a single per-type coloring `col : Fin n → X → Fin B₁`
      choose c_shell hc_cap hc_tv using hshell_color
      have hMB_le : M_a * B_k ≤ B₁ := Nat.mul_div_le B₁ M_a
      let col : (Fin n → X) → Fin B₁ := fun x =>
        if hx : x ∈ typeClass hn_pos Q then
          let k := shellIdx ⟨x, hx⟩
          let b := c_shell k x
          ⟨k.val * B_k + b.val, by
            have hk_lt : k.val < M_a := k.isLt
            have hb_lt : b.val < B_k := b.isLt
            have h1 : k.val * B_k + b.val < (k.val + 1) * B_k := by
              rw [add_mul, one_mul]; omega
            have h2 : (k.val + 1) * B_k ≤ M_a * B_k := Nat.mul_le_mul_right B_k hk_lt
            omega⟩
        else ⟨0, by
          have : 0 < M_a * B_k := Nat.mul_pos hMa_pos (by omega)
          omega⟩
      refine ⟨col, fun b => ?_, fun x hxQ x' hx'Q hne hcoleq => ?_⟩
      · -- Bin size bound: if `b.val < M_a * B_k`, every `x` with `col x = b` lies in shell `k = b.val / B_k` and sub-bin `b.val % B_k`
        by_cases hb : b.val < M_a * B_k
        · let k : Fin M_a := ⟨b.val / B_k, (Nat.div_lt_iff_lt_mul (by omega : 0 < B_k)).mpr hb⟩
          let b' : Fin B_k := ⟨b.val % B_k, Nat.mod_lt _ (by omega : 0 < B_k)⟩
          have hsub : ((typeClass hn_pos Q).filter fun x => col x = b) ⊆
              ((typeClass hn_pos Q).filter fun x =>
                ∃ hx : x ∈ typeClass hn_pos Q, shellIdx ⟨x, hx⟩ = k ∧ c_shell k x = b') := by
            intro x hx
            have hxQ := (Finset.mem_filter.mp hx).1
            have hcb := (Finset.mem_filter.mp hx).2
            dsimp only [col] at hcb
            rw [dif_pos hxQ] at hcb
            have hval : (shellIdx ⟨x, hxQ⟩).val * B_k + (c_shell (shellIdx ⟨x, hxQ⟩) x).val = b.val :=
              congrArg Fin.val hcb
            have hk_eq : shellIdx ⟨x, hxQ⟩ = k := Fin.ext (by
              dsimp [k]; rw [← hval, mul_comm, Nat.mul_add_div (by omega : 0 < B_k),
                Nat.div_eq_of_lt (c_shell (shellIdx ⟨x, hxQ⟩) x).isLt, add_zero])
            have hb_eq : c_shell k x = b' := Fin.ext (by
              dsimp [b']; rw [← hk_eq, ← hval, mul_comm, Nat.mul_add_mod,
                Nat.mod_eq_of_lt (c_shell (shellIdx ⟨x, hxQ⟩) x).isLt])
            exact Finset.mem_filter.mpr ⟨hxQ, hxQ, hk_eq, hb_eq⟩
          exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (hc_cap k b')
        · have hempty : ((typeClass hn_pos Q).filter fun x => col x = b) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro x hx
            have hxQ := (Finset.mem_filter.mp hx).1
            have hcb := (Finset.mem_filter.mp hx).2
            dsimp only [col] at hcb; rw [dif_pos hxQ] at hcb
            have hval : (shellIdx ⟨x, hxQ⟩).val * B_k + (c_shell (shellIdx ⟨x, hxQ⟩) x).val = b.val :=
              congrArg Fin.val hcb
            have hk_lt : (shellIdx ⟨x, hxQ⟩).val < M_a := (shellIdx ⟨x, hxQ⟩).isLt
            have hb_lt : (c_shell (shellIdx ⟨x, hxQ⟩) x).val < B_k := (c_shell (shellIdx ⟨x, hxQ⟩) x).isLt
            have hlt : b.val < M_a * B_k := by
              have h1 : (shellIdx ⟨x, hxQ⟩).val * B_k + (c_shell (shellIdx ⟨x, hxQ⟩) x).val < ((shellIdx ⟨x, hxQ⟩).val + 1) * B_k := by
                rw [add_mul, one_mul]; omega
              have h2 : ((shellIdx ⟨x, hxQ⟩).val + 1) * B_k ≤ M_a * B_k := Nat.mul_le_mul_right B_k hk_lt
              omega
            exact hb hlt
          rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
      · -- Pairwise Bhattacharyya bound for same-bin pair `(x, x')`
        dsimp only [col] at hcoleq
        rw [dif_pos hxQ, dif_pos hx'Q] at hcoleq
        have hval := congrArg Fin.val hcoleq
        dsimp only at hval
        set k := shellIdx ⟨x, hxQ⟩
        have hk_eq : shellIdx ⟨x', hx'Q⟩ = k := Fin.ext (by
          have h1 : (k.val * B_k + (c_shell k x).val) / B_k = k.val := by
            rw [mul_comm, Nat.mul_add_div (by omega : 0 < B_k), Nat.div_eq_of_lt (c_shell k x).isLt, add_zero]
          have h2 : ((shellIdx ⟨x', hx'Q⟩).val * B_k + (c_shell (shellIdx ⟨x', hx'Q⟩) x').val) / B_k = (shellIdx ⟨x', hx'Q⟩).val := by
            rw [mul_comm, Nat.mul_add_div (by omega : 0 < B_k), Nat.div_eq_of_lt (c_shell (shellIdx ⟨x', hx'Q⟩) x').isLt, add_zero]
          rw [← h2, ← hval, h1])
        have hcb_eq : c_shell k x = c_shell k x' := Fin.ext (by
          have h1 : (k.val * B_k + (c_shell k x).val) % B_k = (c_shell k x).val := by
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (c_shell k x).isLt]
          have h2 : (k.val * B_k + (c_shell k x').val) % B_k = (c_shell k x').val := by
            rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (c_shell k x').isLt]
          rw [← h1, ← h2]; rw [hk_eq] at hval; exact congrArg (· % B_k) hval)
        have htv := hc_tv k x hxQ x' hx'Q hxQ hx'Q rfl hk_eq hne hcb_eq
        -- Marginalize out `a` to get L1 distance between `P_{x, x'}` and `∑ a, F(a) V(a) ⊗ V(a)`
        let Pxx := empiricalType hn_pos (fun i => (x i, x' i))
        let target : X × X → ℝ := fun p => ∑ a : Fin K, F.pmf a * (V a).pmf p.1 * (V a).pmf p.2
        have hL1_le : ∑ p : X × X, |Pxx.pmf p - target p| ≤ δ + 4 * α + t := by
          let T := empiricalType hn_pos (fun i => ((a_cov k i, x i), x' i))
          let Q1 : X × X → ℝ := fun p => ∑ a : Fin K, (condIndepTriple Jn).pmf ((a, p.1), p.2)
          let Q2 : X × X → ℝ := fun p => ∑ a : Fin K, F.pmf a * W a p.1 * W a p.2
          have hPxx_eq : ∀ p : X × X, Pxx.pmf p = ∑ a : Fin K, T.pmf ((a, p.1), p.2) := fun ⟨x₁, x₂⟩ => by
            dsimp [Pxx, T, empiricalType, typeCount]; rw [← Finset.sum_div]; congr 1
            have hnat : (Finset.univ.filter fun i : Fin n => (x i, x' i) = (x₁, x₂)).card =
                ∑ a : Fin K, (Finset.univ.filter fun i : Fin n => ((a_cov k i, x i), x' i) = ((a, x₁), x₂)).card := by
              rw [Finset.card_eq_sum_card_fiberwise (f := a_cov k) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
              refine Finset.sum_congr rfl fun a _ => ?_
              congr 1; ext i; simp [Prod.mk.injEq]; tauto
            convert (by exact_mod_cast hnat :
              ((Finset.univ.filter fun i : Fin n => (x i, x' i) = (x₁, x₂)).card : ℝ) =
                ∑ a : Fin K, ((Finset.univ.filter fun i : Fin n => ((a_cov k i, x i), x' i) = ((a, x₁), x₂)).card : ℝ))
          -- (A) `∑ |Pxx - Q1| ≤ 2 * tvDistance T (condIndepTriple Jn) ≤ δ`
          have hA : ∑ p : X × X, |Pxx.pmf p - Q1 p| ≤ δ := by
            calc ∑ p : X × X, |Pxx.pmf p - Q1 p|
                = ∑ p : X × X, |∑ a : Fin K, (T.pmf ((a, p.1), p.2) - (condIndepTriple Jn).pmf ((a, p.1), p.2))| :=
                  Finset.sum_congr rfl fun p _ => by rw [hPxx_eq p, ← Finset.sum_sub_distrib]
              _ ≤ ∑ p : X × X, ∑ a : Fin K, |T.pmf ((a, p.1), p.2) - (condIndepTriple Jn).pmf ((a, p.1), p.2)| :=
                  Finset.sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _
              _ = 2 * tvDistance T (condIndepTriple Jn) := by
                  unfold tvDistance
                  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
                  have h1 : (∑ x₁ : X, ∑ x₂ : X, ∑ a : Fin K, |T.pmf ((a, x₁), x₂) - (condIndepTriple Jn).pmf ((a, x₁), x₂)|) =
                      ∑ a : Fin K, ∑ x₁ : X, ∑ x₂ : X, |T.pmf ((a, x₁), x₂) - (condIndepTriple Jn).pmf ((a, x₁), x₂)| := by
                    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset X)) (t := (Finset.univ : Finset (Fin K)))]
                  rw [h1]; ring
              _ ≤ δ := htv
          -- (B) `∑ |Q1 - Q2| ≤ t` (by `N₅ ≥ 8 K |X|^2 / (fmin * t)`)
          have hB : ∑ p : X × X, |Q1 p - Q2 p| ≤ t := by
            have htermB : ∀ a : Fin K, ∀ x₁ x₂ : X,
                |(condIndepTriple Jn).pmf ((a, x₁), x₂) - F.pmf a * W a x₁ * W a x₂| ≤
                  (4 * (Fintype.card X : ℝ)) / (fmin * (n : ℝ)) := fun a x₁ x₂ => by
              have hFa_pos : 0 < Jn.fst.pmf a := lt_of_lt_of_le (by positivity) (hFn_ge a)
              dsimp [condIndepTriple]; rw [if_neg hFa_pos.ne']
              set j1 := Jn.pmf (a, x₁); set j2 := Jn.pmf (a, x₂); set fn := Jn.fst.pmf a
              set f := F.pmf a; set w1 := W a x₁; set w2 := W a x₂
              have hW_le1 : ∀ z, W a z ≤ 1 := fun z => by
                calc W a z ≤ ∑ z' : X, W a z' := Finset.single_le_sum (fun z' _ => le_trans (by positivity) (hW_ge a z')) (Finset.mem_univ z)
                  _ = 1 := hW_sum_x a
              have hW_nn : ∀ z, 0 ≤ W a z := fun z => le_trans (by positivity) (hW_ge a z)
              have hj2_le_fn : j2 ≤ fn := Finset.single_le_sum (f := fun z => Jn.pmf (a, z)) (fun _ _ => Jn.nonneg _) (Finset.mem_univ x₂)
              have hj1_le_fn : j1 ≤ fn := Finset.single_le_sum (f := fun z => Jn.pmf (a, z)) (fun _ _ => Jn.nonneg _) (Finset.mem_univ x₁)
              have htel : j1 * j2 / fn - f * w1 * w2 =
                  (j1 - f * w1) * (j2 / fn) + (f * w1 / fn) * (j2 - f * w2) + (f * w1 * w2 / fn) * (f - fn) := by
                field_simp [hFa_pos.ne']; ring
              rw [htel]
              have hf_le1 : f ≤ 1 := le_trans (Finset.single_le_sum (f := F.pmf) (fun _ _ => F.nonneg _) (Finset.mem_univ a)) F.sum_one.le
              have hfw1 : f * w1 ≤ 1 := mul_le_one₀ hf_le1 (hW_nn x₁) (hW_le1 x₁)
              have hfw12 : f * w1 * w2 ≤ 1 := mul_le_one₀ hfw1 (hW_nn x₂) (hW_le1 x₂)
              have h1 : |(j1 - f * w1) * (j2 / fn)| ≤ 1 / (n : ℝ) := by
                rw [abs_mul, abs_of_nonneg (div_nonneg (Jn.nonneg _) hFa_pos.le)]
                have : j2 / fn ≤ 1 := (div_le_one hFa_pos).mpr hj2_le_fn
                calc |j1 - f * w1| * (j2 / fn) ≤ (1 / (n : ℝ)) * 1 :=
                      mul_le_mul (hJn_err a x₁) this (div_nonneg (Jn.nonneg _) hFa_pos.le) (by positivity)
                  _ = 1 / (n : ℝ) := mul_one _
              have h2 : |(f * w1 / fn) * (j2 - f * w2)| ≤ (2 / fmin) * (1 / (n : ℝ)) := by
                rw [abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg (F.nonneg a) (hW_nn x₁)) hFa_pos.le)]
                have hfw : f * w1 / fn ≤ 2 / fmin := by
                  rw [div_le_div_iff₀ hFa_pos hfmin_pos]
                  calc f * w1 * fmin ≤ 1 * fmin := mul_le_mul_of_nonneg_right hfw1 hfmin_pos.le
                    _ ≤ 2 * fn := by linarith [hFn_ge a]
                exact mul_le_mul hfw (hJn_err a x₂) (abs_nonneg _) (by positivity)
              have h3 : |(f * w1 * w2 / fn) * (f - fn)| ≤ (2 / fmin) * ((Fintype.card X : ℝ) / (n : ℝ)) := by
                rw [abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg (F.nonneg a) (hW_nn x₁)) (hW_nn x₂)) hFa_pos.le),
                  abs_sub_comm]
                have hfw : f * w1 * w2 / fn ≤ 2 / fmin := by
                  rw [div_le_div_iff₀ hFa_pos hfmin_pos]
                  calc f * w1 * w2 * fmin ≤ 1 * fmin := mul_le_mul_of_nonneg_right hfw12 hfmin_pos.le
                    _ ≤ 2 * fn := by linarith [hFn_ge a]
                exact mul_le_mul hfw (hFn_err a) (abs_nonneg _) (by positivity)
              have hfmin_le1 : fmin ≤ 1 := le_trans (Finset.inf'_le (fun b => F.pmf b) (Finset.mem_univ a)) hf_le1
              have h1_le : 1 / (n : ℝ) ≤ 1 / (fmin * (n : ℝ)) :=
                div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
              have hcomb : 1 / (fmin * (n : ℝ)) + 2 / fmin * (1 / (n : ℝ)) + 2 / fmin * ((Fintype.card X : ℝ) / (n : ℝ)) ≤
                  (4 * (Fintype.card X : ℝ)) / (fmin * (n : ℝ)) := by
                have heq : 1 / (fmin * (n : ℝ)) + 2 / fmin * (1 / (n : ℝ)) + 2 / fmin * ((Fintype.card X : ℝ) / (n : ℝ)) =
                    (3 + 2 * (Fintype.card X : ℝ)) / (fmin * (n : ℝ)) := by field_simp [hfmin_pos.ne', hn_pos_r.ne']; ring
                rw [heq]; exact div_le_div_of_nonneg_right (by linarith [hXge2]) (by positivity)
              calc |(j1 - f * w1) * (j2 / fn) + f * w1 / fn * (j2 - f * w2) + f * w1 * w2 / fn * (f - fn)|
                  ≤ |(j1 - f * w1) * (j2 / fn) + f * w1 / fn * (j2 - f * w2)| + |f * w1 * w2 / fn * (f - fn)| := abs_add_le _ _
                _ ≤ |(j1 - f * w1) * (j2 / fn)| + |f * w1 / fn * (j2 - f * w2)| + |f * w1 * w2 / fn * (f - fn)| :=
                    add_le_add (abs_add_le _ _) le_rfl
                _ ≤ (4 * (Fintype.card X : ℝ)) / (fmin * (n : ℝ)) := by linarith
            calc ∑ p : X × X, |Q1 p - Q2 p|
                = ∑ p : X × X, |∑ a : Fin K, ((condIndepTriple Jn).pmf ((a, p.1), p.2) - F.pmf a * W a p.1 * W a p.2)| :=
                  Finset.sum_congr rfl fun p _ => by dsimp [Q1, Q2]; rw [← Finset.sum_sub_distrib]
              _ ≤ ∑ p : X × X, ∑ a : Fin K, |(condIndepTriple Jn).pmf ((a, p.1), p.2) - F.pmf a * W a p.1 * W a p.2| :=
                  Finset.sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _p : X × X, ∑ _a : Fin K, (4 * (Fintype.card X : ℝ)) / (fmin * (n : ℝ)) :=
                  Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun a _ => htermB a p.1 p.2
              _ = (4 * (K : ℝ) * (Fintype.card X : ℝ) * (Fintype.card X : ℝ) * (Fintype.card X : ℝ)) / (fmin * (n : ℝ)) := by
                  simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
                  push_cast; ring
              _ ≤ t := by
                  have hn_ge : 8 * (K : ℝ) * (Fintype.card X : ℝ) * (Fintype.card X : ℝ) * (Fintype.card X : ℝ) / (fmin * t) ≤ (n : ℝ) :=
                    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn5))
                  have hmul := (div_le_iff₀ (by positivity : 0 < fmin * t)).mp hn_ge
                  rw [div_le_iff₀ (by positivity)]
                  have hnn4 : (0 : ℝ) ≤ 4 * (K : ℝ) * (Fintype.card X : ℝ) * (Fintype.card X : ℝ) * (Fintype.card X : ℝ) := by positivity
                  linarith [show t * (fmin * (n : ℝ)) = (n : ℝ) * (fmin * t) by ring]
          -- (C) `∑ |Q2 - target| ≤ 4 * α`
          have hC : ∑ p : X × X, |Q2 p - target p| ≤ 4 * α := by
            have hL1_W : ∀ a : Fin K, ∑ x₁ : X, |W a x₁ - (V a).pmf x₁| ≤ 2 * α := fun a => by
              have hterm : ∀ x₁ : X, |W a x₁ - (V a).pmf x₁| ≤ α * ((V a).pmf x₁ + Qtilde x₁) := fun x₁ => by
                have heq : W a x₁ - (V a).pmf x₁ = α * (Qtilde x₁ - (V a).pmf x₁) := by dsimp [W]; ring
                rw [heq, abs_mul, abs_of_pos ht_pos]
                refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
                have hqnn : 0 ≤ Qtilde x₁ := le_trans (by positivity) (hQt_ge x₁)
                have hvnn : 0 ≤ (V a).pmf x₁ := (V a).nonneg x₁
                rw [abs_le]; constructor <;> linarith
              calc ∑ x₁ : X, |W a x₁ - (V a).pmf x₁|
                  ≤ ∑ x₁ : X, α * ((V a).pmf x₁ + Qtilde x₁) := Finset.sum_le_sum fun x₁ _ => hterm x₁
                _ = α * ((∑ x₁ : X, (V a).pmf x₁) + ∑ x₁ : X, Qtilde x₁) := by
                    rw [← Finset.mul_sum, Finset.sum_add_distrib]
                _ = 2 * α := by rw [(V a).sum_one, hQt_sum]; ring
            calc ∑ p : X × X, |Q2 p - target p|
                = ∑ p : X × X, |∑ a : Fin K, F.pmf a * (W a p.1 * W a p.2 - (V a).pmf p.1 * (V a).pmf p.2)| :=
                  Finset.sum_congr rfl fun p _ => by
                    dsimp [Q2, target]; rw [← Finset.sum_sub_distrib]
                    congr 1; refine Finset.sum_congr rfl fun a _ => by ring
              _ ≤ ∑ p : X × X, ∑ a : Fin K, F.pmf a * |W a p.1 * W a p.2 - (V a).pmf p.1 * (V a).pmf p.2| :=
                  Finset.sum_le_sum fun p _ => le_trans (Finset.abs_sum_le_sum_abs _ _)
                    (Finset.sum_le_sum fun a _ => by rw [abs_mul, abs_of_nonneg (F.nonneg a)])
              _ = ∑ a : Fin K, F.pmf a * ∑ x₁ : X, ∑ x₂ : X, |W a x₁ * W a x₂ - (V a).pmf x₁ * (V a).pmf x₂| := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum, Fintype.sum_prod_type]
              _ ≤ ∑ a : Fin K, F.pmf a * (4 * α) := by
                  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (F.nonneg a)
                  have htri : ∀ x₁ x₂ : X,
                      |W a x₁ * W a x₂ - (V a).pmf x₁ * (V a).pmf x₂| ≤
                        |W a x₁ - (V a).pmf x₁| * W a x₂ + (V a).pmf x₁ * |W a x₂ - (V a).pmf x₂| := fun x₁ x₂ => by
                    have hsplit : W a x₁ * W a x₂ - (V a).pmf x₁ * (V a).pmf x₂ =
                        (W a x₁ - (V a).pmf x₁) * W a x₂ + (V a).pmf x₁ * (W a x₂ - (V a).pmf x₂) := by ring
                    rw [hsplit]
                    refine le_trans (abs_add_le _ _) ?_
                    rw [abs_mul, abs_mul, abs_of_nonneg (le_trans (by positivity) (hW_ge a x₂)),
                      abs_of_nonneg ((V a).nonneg x₁)]
                  calc ∑ x₁ : X, ∑ x₂ : X, |W a x₁ * W a x₂ - (V a).pmf x₁ * (V a).pmf x₂|
                      ≤ ∑ x₁ : X, ∑ x₂ : X, (|W a x₁ - (V a).pmf x₁| * W a x₂ + (V a).pmf x₁ * |W a x₂ - (V a).pmf x₂|) :=
                        Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ => htri x₁ x₂
                    _ = (∑ x₁ : X, |W a x₁ - (V a).pmf x₁|) * (∑ x₂ : X, W a x₂) +
                        (∑ x₁ : X, (V a).pmf x₁) * (∑ x₂ : X, |W a x₂ - (V a).pmf x₂|) := by
                        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
                    _ ≤ (2 * α) * 1 + 1 * (2 * α) := by
                        rw [hW_sum_x a, (V a).sum_one]; linarith [hL1_W a]
                    _ = 4 * α := by ring
              _ = 4 * α := by rw [← Finset.sum_mul, F.sum_one, one_mul]
          calc ∑ p : X × X, |Pxx.pmf p - target p|
              ≤ ∑ p : X × X, (|Pxx.pmf p - Q1 p| + |Q1 p - Q2 p| + |Q2 p - target p|) :=
                Finset.sum_le_sum fun p _ => by
                  have h1 : Pxx.pmf p - target p = (Pxx.pmf p - Q1 p) + (Q1 p - Q2 p) + (Q2 p - target p) := by ring
                  rw [h1]; exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
            _ = (∑ p : X × X, |Pxx.pmf p - Q1 p|) + (∑ p : X × X, |Q1 p - Q2 p|) + (∑ p : X × X, |Q2 p - target p|) := by
                simp_rw [Finset.sum_add_distrib]
            _ ≤ δ + 4 * α + t := by linarith
        -- Evaluate `∑ y, √(P^n(x, y) P^n(x', y)) = 2^(-n * ∑ Pxx(a, b) d_P(a, b))`
        have hsum_y : ∑ y : Fin n → Y, Real.sqrt (prodProb P x y * prodProb P x' y) =
            (2 : ℝ) ^ (-(n : ℝ) * ∑ p : X × X, Pxx.pmf p * sourceBhattDistX P p.1 p.2) := by
          have hprod_y : ∀ y : Fin n → Y, Real.sqrt (prodProb P x y * prodProb P x' y) =
              ∏ i : Fin n, Real.sqrt (P.pmf (x i, y i) * P.pmf (x' i, y i)) := fun y => by
            unfold prodProb
            rw [← Finset.prod_mul_distrib, Real.sqrt_prod Finset.univ (fun i _ => mul_nonneg (P.nonneg _) (P.nonneg _))]
          simp_rw [hprod_y]
          rw [(Fintype.prod_sum (fun i (yi : Y) => Real.sqrt (P.pmf (x i, yi) * P.pmf (x' i, yi)))).symm]
          have hterm_i : ∀ i : Fin n, (∑ yi : Y, Real.sqrt (P.pmf (x i, yi) * P.pmf (x' i, yi))) =
              (2 : ℝ) ^ (-sourceBhattDistX P (x i) (x' i)) := fun i => by
            unfold sourceBhattDistX bhattKernelX
            have hpos_s : 0 < ∑ yi : Y, Real.sqrt (P.pmf (x i, yi) * P.pmf (x' i, yi)) :=
              Finset.sum_pos (fun yi _ => Real.sqrt_pos.mpr (mul_pos (hpos _ _) (hpos _ _))) Finset.univ_nonempty
            rw [neg_neg, two_rpow_log2 hpos_s]
          simp_rw [hterm_i, ← Real.rpow_sum_of_pos two_pos, Finset.sum_neg_distrib]
          congr 1; rw [neg_mul]; congr 1
          have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n)))
            (t := (Finset.univ : Finset (X × X))) (g := fun i => (x i, x' i))
            (fun _ _ => Finset.mem_univ _) (fun i => sourceBhattDistX P (x i) (x' i))
          rw [← hfib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => (x i, x' i) = p), sourceBhattDistX P (x i) (x' i) =
              ((Finset.univ.filter (fun i : Fin n => (x i, x' i) = p)).card : ℝ) * sourceBhattDistX P p.1 p.2 := by
            calc ∑ i ∈ Finset.univ.filter (fun i : Fin n => (x i, x' i) = p), sourceBhattDistX P (x i) (x' i)
                = ∑ _i ∈ Finset.univ.filter (fun i : Fin n => (x i, x' i) = p), sourceBhattDistX P p.1 p.2 :=
                  Finset.sum_congr rfl fun i hi => by
                    have hp := (Finset.mem_filter.mp hi).2
                    have hp1 : x i = p.1 := congrArg Prod.fst hp
                    have hp2 : x' i = p.2 := congrArg Prod.snd hp
                    rw [hp1, hp2]
              _ = ((Finset.univ.filter (fun i : Fin n => (x i, x' i) = p)).card : ℝ) * sourceBhattDistX P p.1 p.2 := by
                  rw [Finset.sum_const, nsmul_eq_mul]
          rw [h1]; dsimp [Pxx, empiricalType, typeCount]
          rw [← mul_assoc, mul_div_cancel₀ _ hn_pos_r.ne']
          congr 2; exact Finset.card_bij (fun i _ => i) (fun _ h => by simpa using h)
            (fun _ _ _ _ h => h) (fun i h => ⟨i, by simpa using h, rfl⟩)
        rw [hsum_y]
        apply Real.rpow_le_rpow_of_exponent_le one_le_two
        have htarget_eq : ∑ p : X × X, target p * sourceBhattDistX P p.1 p.2 =
            ∑ a : Fin K, F.pmf a * sourceQuadFormX P (V a) := by
          unfold sourceQuadFormX; dsimp [target]
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₂ _ => by ring
        have hdiff_d : ∑ p : X × X, target p * sourceBhattDistX P p.1 p.2 -
            ∑ p : X × X, Pxx.pmf p * sourceBhattDistX P p.1 p.2 ≤ C_P * (δ + 4 * α + t) := by
          rw [← Finset.sum_sub_distrib]
          calc ∑ p : X × X, (target p * sourceBhattDistX P p.1 p.2 - Pxx.pmf p * sourceBhattDistX P p.1 p.2)
              ≤ ∑ p : X × X, |Pxx.pmf p - target p| * C_P := by
                refine Finset.sum_le_sum fun p _ => ?_
                have hnn_d : 0 ≤ sourceBhattDistX P p.1 p.2 := by
                  unfold sourceBhattDistX bhattKernelX
                  have hpos_s : 0 < ∑ yi : Y, Real.sqrt (P.pmf (p.1, yi) * P.pmf (p.2, yi)) :=
                    Finset.sum_pos (fun yi _ => Real.sqrt_pos.mpr (mul_pos (hpos _ _) (hpos _ _))) Finset.univ_nonempty
                  have hle1 : ∑ yi : Y, Real.sqrt (P.pmf (p.1, yi) * P.pmf (p.2, yi)) ≤ 1 := by
                    calc ∑ yi : Y, Real.sqrt (P.pmf (p.1, yi) * P.pmf (p.2, yi))
                        ≤ ∑ yi : Y, (P.pmf (p.1, yi) + P.pmf (p.2, yi)) / 2 :=
                          Finset.sum_le_sum fun yi _ => by
                            have hsq : 0 ≤ (Real.sqrt (P.pmf (p.1, yi)) - Real.sqrt (P.pmf (p.2, yi))) ^ 2 := sq_nonneg _
                            rw [Real.sqrt_mul (P.nonneg _)]
                            have h1 := Real.sq_sqrt (P.nonneg (p.1, yi))
                            have h2 := Real.sq_sqrt (P.nonneg (p.2, yi))
                            nlinarith
                      _ = (P.fst.pmf p.1 + P.fst.pmf p.2) / 2 := by
                          rw [← Finset.sum_div, Finset.sum_add_distrib]; rfl
                      _ ≤ (1 + 1) / 2 := by
                          have hle_p1 : P.fst.pmf p.1 ≤ 1 := le_trans (Finset.single_le_sum (f := P.fst.pmf) (fun _ _ => P.fst.nonneg _) (Finset.mem_univ p.1)) P.fst.sum_one.le
                          have hle_p2 : P.fst.pmf p.2 ≤ 1 := le_trans (Finset.single_le_sum (f := P.fst.pmf) (fun _ _ => P.fst.nonneg _) (Finset.mem_univ p.2)) P.fst.sum_one.le
                          linarith
                      _ = 1 := by norm_num
                  have hlog_le : log2 (∑ yi : Y, Real.sqrt (P.pmf (p.1, yi) * P.pmf (p.2, yi))) ≤ 0 := by
                    unfold log2; exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hpos_s.le hle1) (Real.log_pos one_lt_two).le
                  linarith
                calc target p * sourceBhattDistX P p.1 p.2 - Pxx.pmf p * sourceBhattDistX P p.1 p.2
                    = (target p - Pxx.pmf p) * sourceBhattDistX P p.1 p.2 := by ring
                  _ ≤ |Pxx.pmf p - target p| * sourceBhattDistX P p.1 p.2 := by
                      rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hnn_d
                  _ ≤ |Pxx.pmf p - target p| * C_P := mul_le_mul_of_nonneg_left (hCP_ge p.1 p.2) (abs_nonneg _)
            _ = (∑ p : X × X, |Pxx.pmf p - target p|) * C_P := (Finset.sum_mul _ _ _).symm
            _ ≤ (δ + 4 * α + t) * C_P := mul_le_mul_of_nonneg_right hL1_le hCP_nn
            _ = C_P * (δ + 4 * α + t) := mul_comm _ _
        rw [htarget_eq] at hdiff_d
        nlinarith
    -- Step 6: Assemble global encoder `f : (Fin n → X) → Fin M₁` and bound MAP error via `siCodeError_mapDecoder_le`
    choose colQ hcolQ_cap hcolQ_bhatt using htype_bins
    let eLo : Xlo ≃ Fin Xlo.card := Fintype.equivFinOfCardEq (Fintype.card_coe Xlo)
    let eThi : Thi ≃ Fin Thi.card := Fintype.equivFinOfCardEq (Fintype.card_coe Thi)
    have hThi_le : Thi.card ≤ (n + 1) ^ (Fintype.card X) :=
      le_trans (Finset.card_filter_le _ _) (card_typesSet_le X hn_pos)
    have hThiB_le : Thi.card * B₁ ≤ M₁ - M₁ / 2 :=
      le_trans (Nat.mul_le_mul_right B₁ hThi_le) (Nat.mul_div_le (M₁ - M₁ / 2) _)
    let f : (Fin n → X) → Fin M₁ := fun x =>
      if hx : x ∈ Xlo then
        ⟨(eLo ⟨x, hx⟩).val, lt_of_lt_of_le (eLo ⟨x, hx⟩).isLt (le_trans hXlo_le (Nat.div_le_self M₁ 2))⟩
      else
        have hQhi : empiricalType hn_pos x ∈ Thi := by
          have hmem : empiricalType hn_pos x ∈ typesSet X hn_pos := Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
          refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
          by_contra hle; push Not at hle
          exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, Finset.mem_filter.mpr ⟨hmem, hle⟩⟩)
        let qIdx := eThi ⟨empiricalType hn_pos x, hQhi⟩
        let bIdx := colQ (empiricalType hn_pos x) hQhi x
        ⟨M₁ / 2 + qIdx.val * B₁ + bIdx.val, by
          have h1 : qIdx.val * B₁ + bIdx.val < (qIdx.val + 1) * B₁ := by rw [add_mul, one_mul]; omega
          have h2 : (qIdx.val + 1) * B₁ ≤ Thi.card * B₁ := Nat.mul_le_mul_right B₁ qIdx.isLt
          omega⟩
    have hM₁_pos : 0 < M₁ := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
    haveI : Nonempty (Fin M₁) := ⟨⟨0, hM₁_pos⟩⟩
    have hinf_le : siMinError P n M₁ ≤ siCodeError P n M₁ f (siMapDecoder P f) :=
      csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact siCodeError_nonneg P n M₁ _ _⟩ ⟨f, siMapDecoder P f, rfl⟩
    have hmap_raw := siCodeError_mapDecoder_le P f
    have hmap : siCodeError P n M₁ f (siMapDecoder P f) ≤
        ∑ x : Fin n → X, ∑ x' ∈ Finset.univ.filter (fun x' => f x' = f x),
          if x' ≠ x then ∑ y : Fin n → Y, Real.sqrt (prodProb P x y * prodProb P x' y) else 0 := by
      refine le_trans hmap_raw (le_of_eq ?_)
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hfilt : (Finset.univ.filter fun x' => x' ≠ x ∧ f x' = f x) =
          (Finset.univ.filter fun x' => f x' = f x).filter fun x' => x' ≠ x := by
        ext x'; simp [and_comm]
      rw [hfilt]
      refine Finset.sum_congr rfl fun x' _ => ?_
      unfold bhattKernelX
      rw [Fintype.prod_sum (fun i (yi : Y) => Real.sqrt (P.pmf (x i, yi) * P.pmf (x' i, yi)))]
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold prodProb
      rw [← Finset.prod_mul_distrib, Real.sqrt_prod Finset.univ (fun i _ => mul_nonneg (P.nonneg _) (P.nonneg _))]
    -- Same-bin pairs `(x, x')` (`x ≠ x'`) must both lie in `typeClass Q` for some `Q ∈ Thi` and share `colQ Q x = colQ Q x'`
    have hpair_zero_lo : ∀ x ∈ Xlo, ∀ x' : Fin n → X, f x' = f x → x' = x := fun x hx x' hfeq => by
      dsimp only [f] at hfeq
      rw [dif_pos hx] at hfeq
      by_cases hx' : x' ∈ Xlo
      · rw [dif_pos hx'] at hfeq
        have hv := congrArg Fin.val hfeq; dsimp only at hv
        exact congrArg Subtype.val (eLo.injective (Fin.ext hv))
      · rw [dif_neg hx'] at hfeq
        have hv := congrArg Fin.val hfeq; dsimp only at hv
        have hlt : (eLo ⟨x, hx⟩).val < M₁ / 2 := lt_of_lt_of_le (eLo ⟨x, hx⟩).isLt hXlo_le
        omega
    have hsum_bound :
        (∑ x : Fin n → X, ∑ x' ∈ Finset.univ.filter (fun x' => f x' = f x),
          if x' ≠ x then ∑ y : Fin n → Y, Real.sqrt (prodProb P x y * prodProb P x' y) else 0) ≤
        ((Fintype.card X : ℝ) ^ n * S_max_bound) *
          (2 : ℝ) ^ (-(n : ℝ) * ((∑ a : Fin K, F.pmf a * sourceQuadFormX P (V a)) - C_P * (δ + 4 * α + t))) := by
      have hterm_x : ∀ x : Fin n → X,
          (∑ x' ∈ Finset.univ.filter (fun x' => f x' = f x),
            if x' ≠ x then ∑ y : Fin n → Y, Real.sqrt (prodProb P x y * prodProb P x' y) else 0) ≤
          S_max_bound * (2 : ℝ) ^ (-(n : ℝ) * ((∑ a : Fin K, F.pmf a * sourceQuadFormX P (V a)) - C_P * (δ + 4 * α + t))) := fun x => by
        by_cases hx : x ∈ Xlo
        · have h0 : (∑ x' ∈ Finset.univ.filter (fun x' => f x' = f x),
              if x' ≠ x then ∑ y : Fin n → Y, Real.sqrt (prodProb P x y * prodProb P x' y) else 0) = 0 :=
            Finset.sum_eq_zero fun x' hx' => by
              have := hpair_zero_lo x hx x' (Finset.mem_filter.mp hx').2
              simp [this]
          rw [h0]; positivity
        · have hQhi : empiricalType hn_pos x ∈ Thi := by
            have hmem : empiricalType hn_pos x ∈ typesSet X hn_pos := Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
            refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
            by_contra hle; push Not at hle
            exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, Finset.mem_filter.mpr ⟨hmem, hle⟩⟩)
          set Q := empiricalType hn_pos x
          set b := colQ Q hQhi x
          have hsub_bin : (Finset.univ.filter fun x' : Fin n → X => f x' = f x) ⊆
              (typeClass hn_pos Q).filter fun x' => colQ Q hQhi x' = b := by
            intro x' hx'
            have hfeq := (Finset.mem_filter.mp hx').2
            have hx'_not_lo : x' ∉ Xlo := fun hlo => by
              have := hpair_zero_lo x' hlo x hfeq.symm
              exact hx (this ▸ hlo)
            dsimp only [f] at hfeq
            rw [dif_neg hx'_not_lo, dif_neg hx] at hfeq
            have hv := congrArg Fin.val hfeq; dsimp only at hv
            have hQhi' : empiricalType hn_pos x' ∈ Thi := by
              have hmem : empiricalType hn_pos x' ∈ typesSet X hn_pos := Finset.mem_image.mpr ⟨x', Finset.mem_univ x', rfl⟩
              refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
              by_contra hle; push Not at hle
              exact hx'_not_lo (Finset.mem_filter.mpr ⟨Finset.mem_univ x', Finset.mem_filter.mpr ⟨hmem, hle⟩⟩)
            have hB1_pos : 0 < B₁ := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hB1_ge)
            have hsub_eq : (eThi ⟨empiricalType hn_pos x', hQhi'⟩).val * B₁ + (colQ (empiricalType hn_pos x') hQhi' x').val =
                (eThi ⟨Q, hQhi⟩).val * B₁ + b.val := by
              change M₁ / 2 + (eThi ⟨empiricalType hn_pos x', hQhi'⟩).val * B₁ + (colQ (empiricalType hn_pos x') hQhi' x').val =
                  M₁ / 2 + (eThi ⟨Q, hQhi⟩).val * B₁ + b.val at hv
              omega
            have hQ_eq : empiricalType hn_pos x' = Q := by
              have hdiv : (eThi ⟨empiricalType hn_pos x', hQhi'⟩).val = (eThi ⟨Q, hQhi⟩).val := by
                have h1 : ((eThi ⟨empiricalType hn_pos x', hQhi'⟩).val * B₁ + (colQ (empiricalType hn_pos x') hQhi' x').val) / B₁ =
                    (eThi ⟨empiricalType hn_pos x', hQhi'⟩).val := by
                  rw [mul_comm, Nat.mul_add_div hB1_pos, Nat.div_eq_of_lt (colQ _ _ _).isLt, add_zero]
                have h2 : ((eThi ⟨Q, hQhi⟩).val * B₁ + b.val) / B₁ = (eThi ⟨Q, hQhi⟩).val := by
                  rw [mul_comm, Nat.mul_add_div hB1_pos, Nat.div_eq_of_lt b.isLt, add_zero]
                rw [← h1, hsub_eq, h2]
              exact congrArg Subtype.val (eThi.injective (Fin.ext hdiv))
            have hb_eq : colQ Q hQhi x' = b := Fin.ext (by
              have hmod : ((eThi ⟨empiricalType hn_pos x', hQhi'⟩).val * B₁ + (colQ (empiricalType hn_pos x') hQhi' x').val) % B₁ =
                  ((eThi ⟨Q, hQhi⟩).val * B₁ + b.val) % B₁ := congrArg (· % B₁) hsub_eq
              rw [mul_comm _ B₁, Nat.mul_add_mod, Nat.mod_eq_of_lt (colQ _ _ _).isLt,
                mul_comm _ B₁, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt] at hmod
              have heq_col : ∀ (Q₁ Q₂ : ProbDist X) (h1 : Q₁ ∈ Thi) (h2 : Q₂ ∈ Thi),
                  Q₁ = Q₂ → colQ Q₁ h1 x' = colQ Q₂ h2 x' := by rintro Q₁ _ h1 h2 rfl; rfl
              rw [heq_col _ _ hQhi' hQhi hQ_eq] at hmod; exact hmod)
            exact Finset.mem_filter.mpr ⟨by simpa [typeClass] using hQ_eq, hb_eq⟩
          calc (∑ x' ∈ Finset.univ.filter (fun x' => f x' = f x),
                if x' ≠ x then ∑ y : Fin n → Y, Real.sqrt (prodProb P x y * prodProb P x' y) else 0)
              ≤ ∑ x' ∈ Finset.univ.filter (fun x' => f x' = f x),
                  (2 : ℝ) ^ (-(n : ℝ) * ((∑ a : Fin K, F.pmf a * sourceQuadFormX P (V a)) - C_P * (δ + 4 * α + t))) := by
                refine Finset.sum_le_sum fun x' hx' => ?_
                split_ifs with hne
                · have hx'mem := Finset.mem_filter.mp (hsub_bin hx')
                  exact hcolQ_bhatt Q hQhi x (by simp [typeClass, Q]) x' hx'mem.1 (Ne.symm hne) hx'mem.2.symm
                · positivity
            _ = (((Finset.univ.filter fun x' => f x' = f x).card : ℝ)) *
                  (2 : ℝ) ^ (-(n : ℝ) * ((∑ a : Fin K, F.pmf a * sourceQuadFormX P (V a)) - C_P * (δ + 4 * α + t))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ S_max_bound * (2 : ℝ) ^ (-(n : ℝ) * ((∑ a : Fin K, F.pmf a * sourceQuadFormX P (V a)) - C_P * (δ + 4 * α + t))) :=
                mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast Finset.card_le_card hsub_bin) (hcolQ_cap Q hQhi b)) (by positivity)
      calc (∑ x : Fin n → X, ∑ x' ∈ Finset.univ.filter (fun x' => f x' = f x),
              if x' ≠ x then ∑ y : Fin n → Y, Real.sqrt (prodProb P x y * prodProb P x' y) else 0)
          ≤ ∑ _x : Fin n → X, S_max_bound *
              (2 : ℝ) ^ (-(n : ℝ) * ((∑ a : Fin K, F.pmf a * sourceQuadFormX P (V a)) - C_P * (δ + 4 * α + t))) :=
            Finset.sum_le_sum fun x _ => hterm_x x
        _ = ((Fintype.card X : ℝ) ^ n * S_max_bound) *
              (2 : ℝ) ^ (-(n : ℝ) * ((∑ a : Fin K, F.pmf a * sourceQuadFormX P (V a)) - C_P * (δ + 4 * α + t))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    -- Combine with `hpoly4` to conclude `siMinError P n M₁ ≤ 2^(-n * (E_tgt - γ))`
    have hXn : (Fintype.card X : ℝ) ^ n = (2 : ℝ) ^ ((n : ℝ) * log2 (Fintype.card X : ℝ)) := by
      conv_lhs => rw [← Real.rpow_natCast, ← two_rpow_log2 hXpos, ← Real.rpow_mul two_pos.le, mul_comm]
    have hpref_le1 : (128 : ℝ) * ((n : ℝ) + 1) ^ (K * Fintype.card X + K + Fintype.card X + 2) * (2 : ℝ) ^ (-(n : ℝ) * γ) ≤ 1 := by
      have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      have hn10 : (8 : ℝ) ≤ (n : ℝ) + 1 := by
        have : 10 ≤ N₅ := le_trans (Nat.le_add_left 10 _) (le_trans (le_max_right _ _) (le_max_right _ _))
        have : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans this hn5
        linarith
      have h8 : (8 : ℝ) * ((n : ℝ) + 1) ^ (K * Fintype.card X + K + Fintype.card X + 2) ≤ ((n : ℝ) + 1) ^ hD_big := by
        calc (8 : ℝ) * ((n : ℝ) + 1) ^ (K * Fintype.card X + K + Fintype.card X + 2)
            ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (K * Fintype.card X + K + Fintype.card X + 2) := by gcongr
          _ = ((n : ℝ) + 1) ^ (K * Fintype.card X + K + Fintype.card X + 3) := by rw [← pow_succ']
          _ ≤ ((n : ℝ) + 1) ^ hD_big := pow_le_pow_right₀ hge1 (by
              dsimp [hD_big]
              have hK_le : K ≤ K * Fintype.card X := Nat.le_mul_of_pos_right K (by omega)
              have h3K : K * Fintype.card X + K ≤ 3 * K * Fintype.card X := by
                rw [show 3 * K * Fintype.card X = 3 * (K * Fintype.card X) by ring]; omega
              omega)
      have h16 := mul_lt_mul_of_pos_left hpoly4 (by norm_num : (0 : ℝ) < 16)
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) * γ) by positivity]
    calc siMinError P n M₁
        ≤ ((Fintype.card X : ℝ) ^ n * S_max_bound) *
            (2 : ℝ) ^ (-(n : ℝ) * ((∑ a : Fin K, F.pmf a * sourceQuadFormX P (V a)) - C_P * (δ + 4 * α + t))) :=
          le_trans hinf_le (le_trans hmap hsum_bound)
      _ = ((128 : ℝ) * ((n : ℝ) + 1) ^ (K * Fintype.card X + K + Fintype.card X + 2) * (2 : ℝ) ^ (-(n : ℝ) * γ)) *
            (2 : ℝ) ^ (-(n : ℝ) * (E_tgt - γ)) := by
          rw [hXn]; dsimp only [S_max_bound, E_tgt]
          have h1 : (2 : ℝ) ^ ((n : ℝ) * log2 (Fintype.card X : ℝ)) *
              ((128 : ℝ) * ((n : ℝ) + 1) ^ (K * Fintype.card X + K + Fintype.card X + 2) * (2 : ℝ) ^ ((n : ℝ) * r)) *
              (2 : ℝ) ^ (-(n : ℝ) * ((∑ a : Fin K, F.pmf a * sourceQuadFormX P (V a)) - C_P * (δ + 4 * α + t))) =
              ((128 : ℝ) * ((n : ℝ) + 1) ^ (K * Fintype.card X + K + Fintype.card X + 2)) *
              (((2 : ℝ) ^ ((n : ℝ) * log2 (Fintype.card X : ℝ)) * (2 : ℝ) ^ ((n : ℝ) * r)) *
                (2 : ℝ) ^ (-(n : ℝ) * ((∑ a : Fin K, F.pmf a * sourceQuadFormX P (V a)) - C_P * (δ + 4 * α + t)))) := by ring
          rw [h1, mul_assoc ((128 : ℝ) * _)]
          congr 1
          rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
          congr 1; ring
      _ ≤ 1 * (2 : ℝ) ^ (-(n : ℝ) * (E_tgt - γ)) := mul_le_mul_of_nonneg_right hpref_le1 (by positivity)
      _ = (2 : ℝ) ^ (-(n : ℝ) * (E_tgt - γ)) := one_mul _
  -- Conclude via `siCornerLimit P = sSup {siErrorExponent P R | R ∈ [0, log2 |X|)}`
  have hle_cor : siErrorExponent P R₁ ≤ siCornerLimit P := by
    unfold siCornerLimit
    have hbdd : BddAbove {v : ℝ | ∃ r₁ : ℝ, 0 ≤ r₁ ∧ r₁ < log2 (Fintype.card X : ℝ) ∧ v = siErrorExponent P r₁} := by
      set pmin := Finset.univ.inf' Finset.univ_nonempty (fun p : X × Y => P.pmf p)
      refine ⟨-log2 pmin, ?_⟩
      rintro _ ⟨r₁, hr₁0, hr₁lt, rfl⟩
      exact siErrorExponent_le_neg_log_min P hpos hr₁0 hr₁lt
    exact le_csSup hbdd ⟨R₁, hR₁0, hR₁lt, rfl⟩
  dsimp only [E_tgt] at hE_exp
  linarith

/-- **Theorem 1(b) (Exact One-Sided Corner Achievability):**
    For every strictly positive source `P : ProbDist (X × Y)` with `2 ≤ |X|`,
    `hatE1 P ≤ siCornerLimit P`. -/
theorem thm1b_si_achievability [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y)) (hcardX : 2 ≤ Fintype.card X) :
    hatE1 P ≤ siCornerLimit P := by
  unfold hatE1 concaveEnvelope
  have hne : {v : ℝ | ∃ (K : ℕ) (lam : Fin K → ℝ) (qs : Fin K → ProbDist X),
      0 < K ∧ (∀ j, 0 ≤ lam j) ∧ (∑ j, lam j = 1) ∧
      (∀ x, ∑ j, lam j * (qs j).pmf x = (ProbDist.uniform : ProbDist X).pmf x) ∧
      v = ∑ j, lam j * sourceQuadFormX P (qs j)}.Nonempty :=
    ⟨sourceQuadFormX P ProbDist.uniform, 1, fun _ => 1, fun _ => ProbDist.uniform,
      Nat.one_pos, fun _ => zero_le_one, by simp, fun x => by simp, by simp⟩
  have hle : sSup {v : ℝ | ∃ (K : ℕ) (lam : Fin K → ℝ) (qs : Fin K → ProbDist X),
      0 < K ∧ (∀ j, 0 ≤ lam j) ∧ (∑ j, lam j = 1) ∧
      (∀ x, ∑ j, lam j * (qs j).pmf x = (ProbDist.uniform : ProbDist X).pmf x) ∧
      v = ∑ j, lam j * sourceQuadFormX P (qs j)} ≤
      siCornerLimit P + log2 (Fintype.card X : ℝ) := by
    refine csSup_le hne ?_
    rintro v ⟨K, lam, qs, _, hlam_nn, hlam_sum, havg, rfl⟩
    -- Filter to strictly positive weights `S = {j : Fin K | 0 < lam j}`
    let S : Finset (Fin K) := Finset.univ.filter fun j => 0 < lam j
    have hS_ne : S.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have h0 : ∑ j : Fin K, lam j = 0 := Finset.sum_eq_zero fun j _ => by
        have hnot : ¬ (0 < lam j) := fun hp => by
          have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩
          rw [h] at this; exact Finset.notMem_empty j this
        linarith [hlam_nn j]
      linarith
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let F : ProbDist (Fin S.card) :=
      { pmf := fun i => lam (eS i).val
        nonneg := fun i => hlam_nn _
        sum_one := by
          rw [Fintype.sum_equiv eS _ (fun s : S => lam s.val) (fun _ => rfl), Finset.sum_coe_sort S lam]
          rw [← hlam_sum]
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
          have hnot : ¬ (0 < lam j) := fun hp => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩)
          linarith [hlam_nn j] }
    have hF_pos : ∀ i : Fin S.card, 0 < F.pmf i := fun i => (Finset.mem_filter.mp (eS i).property).2
    let V : Fin S.card → ProbDist X := fun i => qs (eS i).val
    have havg' : ∀ x : X, ∑ i : Fin S.card, F.pmf i * (V i).pmf x = (ProbDist.uniform : ProbDist X).pmf x := fun x => by
      rw [Fintype.sum_equiv eS _ (fun s : S => lam s.val * (qs s.val).pmf x) (fun _ => rfl),
        Finset.sum_coe_sort S (fun j => lam j * (qs j).pmf x), ← havg x]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      have hnot : ¬ (0 < lam j) := fun hp => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩)
      have : lam j = 0 := by linarith [hlam_nn j]
      simp [this]
    have hval_eq : ∑ j : Fin K, lam j * sourceQuadFormX P (qs j) =
        ∑ i : Fin S.card, F.pmf i * sourceQuadFormX P (V i) := by
      rw [Fintype.sum_equiv eS _ (fun s : S => lam s.val * sourceQuadFormX P (qs s.val)) (fun _ => rfl),
        Finset.sum_coe_sort S (fun j => lam j * sourceQuadFormX P (qs j))]
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      have hnot : ¬ (0 < lam j) := fun hp => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩)
      have : lam j = 0 := by linarith [hlam_nn j]
      simp [this]
    have hmain := siCornerLimit_ge_convex_comb P hpos hcardX hS_ne.card_pos F hF_pos V havg'
    linarith
  linarith

/-- **Theorem 1 (Exact One-Sided Corner Characterization):**
    For every strictly positive source `P : ProbDist (X × Y)` with `2 ≤ |X|`, conditional on
    `ZeroRateCCConverse` (which is proved unconditionally for `|X| = 2` in `zeroRateCCConverse_of_card_two`),
    `siCornerLimit P = hatE1 P`. -/
theorem thm1b_exact_si_corner [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y)) (hcardX : 2 ≤ Fintype.card X)
    (hcc : ZeroRateCCConverse (condChannelYgivenX P hpos) ProbDist.uniform) :
    siCornerLimit P = hatE1 P := by
  have hub : siCornerLimit P ≤ hatE1 P := by
    unfold siCornerLimit
    have hlogX_pos : 0 < log2 (Fintype.card X : ℝ) := by
      have hXge2 : (2 : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast hcardX
      unfold log2; exact div_pos (Real.log_pos (by linarith)) (Real.log_pos one_lt_two)
    refine csSup_le ⟨siErrorExponent P 0, 0, le_rfl, hlogX_pos, rfl⟩ ?_
    rintro _ ⟨R₁, hR₁0, hR₁lt, rfl⟩
    exact thm1a_general_si P hpos hcc hR₁0 hR₁lt
  exact le_antisymm hub (thm1b_si_achievability P hpos hcardX)

/-- Unconditional exact one-sided corner for binary `X`: `siCornerLimit P = hatE1 P = E1Star P`. -/
theorem thm1b_exact_si_corner_binary [Nonempty X] [Nonempty Y] (P : ProbDist (X × Y))
    (hpos : ∀ x y, 0 < P.pmf (x, y)) (hcardX : Fintype.card X = 2) :
    siCornerLimit P = hatE1 P ∧ siCornerLimit P = E1Star P := by
  have h1 := thm1b_exact_si_corner P hpos (by omega)
    (zeroRateCCConverse_of_card_two (condChannelYgivenX P hpos)
      (fun x y => div_pos (hpos x y) (probDist_fst_pos P hpos x)) hcardX ProbDist.uniform)
  exact ⟨h1, h1.trans (hatE1_eq_E1Star_of_card_two P hpos hcardX)⟩

end InfoTheory.PaperProofs.SlepianWolfHighRateCorner
