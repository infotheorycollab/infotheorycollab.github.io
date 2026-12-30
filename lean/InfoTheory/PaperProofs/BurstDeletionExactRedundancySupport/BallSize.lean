import InfoTheory.PaperProofs.BurstDeletionExactRedundancySupport.Defs

/-!
# Exact Burst-Deletion Ball Size and Uniform $q$-ary Converse

Formalizes:
- Lemma 1 (`lem:ball-size`): `card_burstDelBall`, for all `1 ≤ s ≤ n`.
- Proposition 1 (`prop:qary-converse`):
  1. `exactBurst_prefix_bound` (`B_{q,b}(n) ≤ q^{n-b}` for `n ≥ b`) and
     `exactBurst_short_regime` (`B_{q,b}(n) = q^{n-b}` and `r_{q,b}^{exact}(n) = b log₂ q`
     for `b ≤ n ≤ 2b`).
  2. `exactBurst_fractional_cover` (`B_{q,b}(n) ≤ (q^{n-b+1} - q^b) / ((q-1)(n-2b+1))`
     for `n ≥ 2b`), plus the redundancy lower bounds `exactBurst_redundancy_lower` and
     `exactBurst_redundancy_lower_ge_4b`.
-/

namespace InfoTheory.PaperProofs.BurstDeletionExactRedundancy

open scoped BigOperators

section BallSize

/-- Adjacent burst deletions agree iff `x p = x (p + s)`. -/
lemma burstDelete_eq_succ_iff {q n s : ℕ} (x : Word q n) (p : ℕ) (hp : p + 1 + s ≤ n) :
    burstDelete s x p (by omega) = burstDelete s x (p + 1) hp ↔
      x ⟨p, by omega⟩ = x ⟨p + s, by omega⟩ := by
  constructor
  · intro h
    have hval := congr_fun h ⟨p, by omega⟩
    simp only [burstDelete, Nat.lt_irrefl, ↓reduceDIte, Nat.lt_succ_self] at hval
    exact hval.symm
  · intro h
    funext i
    simp only [burstDelete]
    by_cases hi : i.val < p
    · have hi' : i.val < p + 1 := by omega
      simp [hi, hi']
    · by_cases hi' : i.val < p + 1
      · have hpi : i.val = p := by omega
        subst hpi
        simp only [Nat.lt_irrefl, ↓reduceDIte, Nat.lt_succ_self]
        exact h.symm
      · simp [hi, hi']

/-- If two burst deletions at `p < r` produce the same string, then all intermediate
    steps agree (`x_i = x_{i+s}` for `p ≤ i < r`). -/
lemma burstDelete_eq_of_eq_between {q n s : ℕ} (x : Word q n) {p r : ℕ}
    (hpr : p ≤ r) (hr : r + s ≤ n)
    (heq : burstDelete s x p (by omega) = burstDelete s x r hr) :
    ∀ (i : ℕ) (_ : p ≤ i) (_ : i < r), x ⟨i, by omega⟩ = x ⟨i + s, by omega⟩ := by
  intro i hpi hir
  have hval := congr_fun heq ⟨i, by omega⟩
  simp only [burstDelete, show ¬ (i < p) by omega, ↓reduceDIte, hir] at hval
  exact hval.symm

/-- Prefix ball size by induction on the maximum deletion index `m ≤ n - s`. -/
lemma card_burstDelBall_prefix {q n s : ℕ} (hs : s ≤ n) (x : Word q n) :
    ∀ (m : ℕ) (hm : m + s ≤ n),
      ((Finset.range (m + 1)).attach.image
        (fun p => burstDelete s x p.val (by have := Finset.mem_range.mp p.2; omega))).card =
      1 + ((Finset.range m).filter (fun i =>
        ∃ h : i + s < n, x ⟨i, by omega⟩ ≠ x ⟨i + s, h⟩)).card := by
  intro m
  induction m with
  | zero =>
    intro hm
    simp only [Nat.zero_add, Finset.range_one, Finset.range_zero, Finset.filter_empty,
      Finset.card_empty, Nat.add_zero]
    rw [Finset.card_eq_one]
    refine ⟨burstDelete s x 0 hm, ?_⟩
    ext y
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_singleton]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha0 : a = 0 := by simpa using ha
      subst ha0; rfl
    · rintro rfl
      exact ⟨0, by simp, rfl⟩
  | succ m ih =>
    intro hm
    let S : ℕ → Finset (Word q (n - s)) := fun k =>
      if hk : k + s ≤ n then
        (Finset.range (k + 1)).attach.image
          (fun p => burstDelete s x p.val (by have := Finset.mem_range.mp p.2; omega))
      else ∅
    have hS_succ : S (m + 1) = insert (burstDelete s x (m + 1) hm) (S m) := by
      ext y
      simp only [S, dif_pos hm, dif_pos (show m + s ≤ n by omega), Finset.mem_insert,
        Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
      constructor
      · rintro ⟨a, ha, rfl⟩
        by_cases ham : a = m + 1
        · subst ham; left; rfl
        · right; exact ⟨a, by omega, rfl⟩
      · rintro (rfl | ⟨a, ha, rfl⟩)
        · exact ⟨m + 1, by omega, rfl⟩
        · exact ⟨a, by omega, rfl⟩
    have hmem : burstDelete s x (m + 1) hm ∈ S m ↔ x ⟨m, by omega⟩ = x ⟨m + s, by omega⟩ := by
      simp only [S, dif_pos (show m + s ≤ n by omega), Finset.mem_image, Finset.mem_attach,
        true_and, Subtype.exists, Finset.mem_range]
      constructor
      · rintro ⟨a, ha, hEq⟩
        have hstep := burstDelete_eq_of_eq_between x (show a ≤ m + 1 by omega) hm hEq m
          (by omega) (by omega)
        exact hstep
      · intro hEq
        refine ⟨m, by omega, ?_⟩
        exact (burstDelete_eq_succ_iff x m hm).mpr hEq
    have hS_m : (S m).card = 1 + ((Finset.range m).filter (fun i =>
        ∃ h : i + s < n, x ⟨i, by omega⟩ ≠ x ⟨i + s, h⟩)).card := by
      simpa [S, dif_pos (show m + s ≤ n by omega)] using ih (by omega)
    have hfilt : ((Finset.range (m + 1)).filter (fun i =>
        ∃ h : i + s < n, x ⟨i, by omega⟩ ≠ x ⟨i + s, h⟩)).card =
      ((Finset.range m).filter (fun i =>
        ∃ h : i + s < n, x ⟨i, by omega⟩ ≠ x ⟨i + s, h⟩)).card +
      if x ⟨m, by omega⟩ ≠ x ⟨m + s, by omega⟩ then 1 else 0 := by
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases hneq : x ⟨m, by omega⟩ ≠ x ⟨m + s, by omega⟩
      · have hex : ∃ h : m + s < n, x ⟨m, by omega⟩ ≠ x ⟨m + s, h⟩ := ⟨by omega, hneq⟩
        rw [if_pos hex, if_pos hneq, Finset.card_insert_of_notMem]
        simp
      · have hnex : ¬ ∃ h : m + s < n, x ⟨m, by omega⟩ ≠ x ⟨m + s, h⟩ := by
          rintro ⟨_, h⟩; exact hneq h
        rw [if_neg hnex, if_neg hneq, Nat.add_zero]
    have hgoal : (S (m + 1)).card = 1 + ((Finset.range (m + 1)).filter (fun i =>
        ∃ h : i + s < n, x ⟨i, by omega⟩ ≠ x ⟨i + s, h⟩)).card := by
      rw [hS_succ, hfilt]
      by_cases hneq : x ⟨m, by omega⟩ ≠ x ⟨m + s, by omega⟩
      · have hnot : burstDelete s x (m + 1) hm ∉ S m := fun hc => hneq (hmem.mp hc)
        rw [Finset.card_insert_of_notMem hnot, if_pos hneq, hS_m]
        omega
      · push_neg at hneq
        have hin : burstDelete s x (m + 1) hm ∈ S m := hmem.mpr hneq
        rw [Finset.insert_eq_of_mem hin, if_neg (not_not.mpr hneq), hS_m]
        omega
    simpa [S, dif_pos hm] using hgoal

/-- **Lemma 1 (Exact Burst-Deletion Ball Size).**
    For every `q ≥ 2`, `1 ≤ s ≤ n`, and `x ∈ Σ_q^n`,
    `d_s(x) = 1 + ∑_{i=0}^{n-s-1} 1{x_i ≠ x_{i+s}}`. -/
theorem card_burstDelBall {q n s : ℕ} (hs : s ≤ n) (x : Word q n) :
    dBallSize s x = 1 + distNeqCount s x := by
  have h1 := card_burstDelBall_prefix hs x (n - s) (by omega)
  have hball : burstDelBall s x =
      (Finset.range (n - s + 1)).attach.image
        (fun p => burstDelete s x p.val (by have := Finset.mem_range.mp p.2; omega)) := by
    ext y
    simp only [burstDelBall, dif_pos hs, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.val, p.isLt, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
  have hcount : distNeqCount s x =
      ((Finset.range (n - s)).filter (fun i =>
        ∃ h : i + s < n, x ⟨i, by omega⟩ ≠ x ⟨i + s, h⟩)).card := by
    unfold distNeqCount
    refine Finset.card_bij (fun (i : Fin (n - s)) _ => i.val) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨i.isLt, ⟨by omega, hi⟩⟩
    · intro i _ j _ hij
      exact Fin.ext hij
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      rcases hi with ⟨hlt, _, hneq⟩
      exact ⟨⟨i, hlt⟩, by simp [hneq], rfl⟩
  rw [dBallSize, hball, h1, hcount]

end BallSize

section QaryConverse

/-- Prefix deletion bound: `B_{q,b}(n) ≤ q^{n-b}` for all `n ≥ b`. -/
theorem exactBurst_prefix_bound {q b n : ℕ} (hbn : b ≤ n) :
    maxExactBurstCodeSize q b n ≤ q ^ (n - b) := by
  obtain ⟨C, hC, hcard⟩ := exists_maxExactBurstCode q b n
  rw [← hcard]
  have hinj : Set.InjOn (fun x : Word q n => burstDelete b x 0 (by omega)) (C : Set (Word q n)) := by
    intro x hx z hz hEq
    by_contra hxz
    have hdisj := hC x hx z hz hxz
    have hx_mem : burstDelete b x 0 (by omega) ∈ burstDelBall b x :=
      burstDelete_mem_burstDelBall x 0 (by omega)
    have hz_mem : burstDelete b x 0 (by omega) ∈ burstDelBall b z := by
      dsimp at hEq
      rw [hEq]
      exact burstDelete_mem_burstDelBall z 0 (by omega)
    exact Finset.disjoint_left.mp hdisj hx_mem hz_mem
  calc C.card = (C.image (fun x => burstDelete b x 0 (by omega))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Word q (n - b)) := Finset.card_le_univ _
    _ = q ^ (n - b) := by simp [Word]

/-- Redundancy form of prefix deletion bound: `r_{q,b}^{exact}(n) ≥ b log₂ q` for `n ≥ b`. -/
theorem exactBurst_redundancy_prefix_lower {q b n : ℕ} (hq : 2 ≤ q) (hbn : b ≤ n) :
    (b : ℝ) * Real.logb 2 q ≤ exactBurstRedundancy q b n := by
  unfold exactBurstRedundancy
  have hpos : (0 : ℝ) < (maxExactBurstCodeSize q b n : ℝ) := by
    exact_mod_cast maxExactBurstCodeSize_pos (by omega : 1 ≤ q)
  have hle : (maxExactBurstCodeSize q b n : ℝ) ≤ (q : ℝ) ^ (n - b) := by
    exact_mod_cast exactBurst_prefix_bound hbn
  have hlog : Real.logb 2 (maxExactBurstCodeSize q b n) ≤ ((n - b : ℕ) : ℝ) * Real.logb 2 q := by
    calc Real.logb 2 (maxExactBurstCodeSize q b n)
        ≤ Real.logb 2 ((q : ℝ) ^ (n - b)) :=
          Real.logb_le_logb_of_le (by norm_num) hpos hle
      _ = ((n - b : ℕ) : ℝ) * Real.logb 2 q := by rw [Real.logb_pow]
  have hnb : ((n - b : ℕ) : ℝ) = (n : ℝ) - (b : ℝ) := Nat.cast_sub hbn
  rw [hnb] at hlog
  linarith

/-- **Proposition 1(1) (Short-Length Exact Value).**
    For `q ≥ 1` and `b ≤ n ≤ 2b`, `B_{q,b}(n) = q^{n-b}`, and for `q ≥ 2`,
    `r_{q,b}^{exact}(n) = b log₂ q`. -/
theorem exactBurst_short_regime {q b n : ℕ} (hq : 1 ≤ q) (hbn : b ≤ n) (hn2b : n ≤ 2 * b) :
    maxExactBurstCodeSize q b n = q ^ (n - b) := by
  apply le_antisymm (exactBurst_prefix_bound hbn)
  let enc : Word q (n - b) → Word q n := fun u i =>
    if h1 : i.val < n - b then u ⟨i.val, h1⟩
    else if h2 : i.val < b then ⟨0, by omega⟩
    else u ⟨i.val - b, by omega⟩
  have henc_del0 : ∀ u, burstDelete b (enc u) 0 (by omega) = u := by
    intro u
    funext i
    simp only [burstDelete, enc, Nat.not_lt_zero, ↓reduceDIte]
    have h1 : ¬ (i.val + b < n - b) := by omega
    have h2 : ¬ (i.val + b < b) := by omega
    simp only [h1, h2, ↓reduceDIte]
    congr 1
    ext; dsimp; omega
  have henc_inj : Function.Injective enc := by
    intro u v huv
    have := congr_arg (fun w => burstDelete b w 0 (by omega)) huv
    simpa [henc_del0] using this
  have henc_ball : ∀ u, burstDelBall b (enc u) = {u} := by
    intro u
    have hzero : distNeqCount b (enc u) = 0 := by
      unfold distNeqCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      push_neg
      simp only [enc, i.isLt, ↓reduceDIte]
      have h1 : ¬ (i.val + b < n - b) := by omega
      have h2 : ¬ (i.val + b < b) := by omega
      simp only [h1, h2, ↓reduceDIte]
      congr 1
      ext; dsimp; omega
    have hcard1 : (burstDelBall b (enc u)).card = 1 := by
      have := card_burstDelBall hbn (enc u)
      rw [dBallSize, hzero] at this
      exact this
    have hmem : u ∈ burstDelBall b (enc u) := by
      have h0 : 0 + b ≤ n := by omega
      have hmem0 := burstDelete_mem_burstDelBall (enc u) 0 h0
      rwa [henc_del0 u] at hmem0
    exact Finset.card_eq_one.mp hcard1 |>.elim fun y hy => by
      rw [hy] at hmem ⊢
      have : u = y := Finset.mem_singleton.mp hmem
      rw [this]
  let C : Finset (Word q n) := Finset.univ.image enc
  have hC : IsExactBurstCode b C := by
    intro x hx z hz hxz
    simp only [C, Finset.mem_image, Finset.mem_univ, true_and] at hx hz
    rcases hx with ⟨u, rfl⟩
    rcases hz with ⟨v, rfl⟩
    have huv : u ≠ v := fun h => hxz (congr_arg enc h)
    rw [henc_ball u, henc_ball v]
    exact Finset.disjoint_singleton.mpr huv
  have hC_card : C.card = q ^ (n - b) := by
    rw [Finset.card_image_of_injective _ henc_inj]
    simp [Word]
  rw [← hC_card]
  exact card_le_maxExactBurstCodeSize hC

theorem exactBurst_short_regime_redundancy {q b n : ℕ} (hq : 2 ≤ q) (hbn : b ≤ n)
    (hn2b : n ≤ 2 * b) :
    exactBurstRedundancy q b n = (b : ℝ) * Real.logb 2 q := by
  unfold exactBurstRedundancy
  rw [exactBurst_short_regime (by omega) hbn hn2b]
  rw [Nat.cast_pow, Real.logb_pow, Nat.cast_sub hbn]
  ring

/-- Deleting a `b`-burst cannot increase `distNeqCount b`:
    for `2b ≤ n` and `y ∈ D_b(x)`, `distNeqCount b y ≤ distNeqCount b x`. -/
lemma distNeqCount_le_of_mem_burstDelBall {q b n : ℕ} (h2b : 2 * b ≤ n)
    {x : Word q n} {y : Word q (n - b)} (hy : y ∈ burstDelBall b x) :
    distNeqCount b y ≤ distNeqCount b x := by
  rw [mem_burstDelBall (by omega)] at hy
  rcases hy with ⟨p, hp, rfl⟩
  let f : ℕ → ℕ := fun i =>
    if h : i + b < n then (if x ⟨i, by omega⟩ ≠ x ⟨i + b, h⟩ then 1 else 0) else 0
  have hdist_x : distNeqCount b x = ∑ i ∈ Finset.range (n - b), f i := by
    unfold distNeqCount
    rw [Finset.card_filter]
    symm
    refine Finset.sum_bij (fun (i : ℕ) hi => (⟨i, Finset.mem_range.mp hi⟩ : Fin (n - b)))
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ c _ h; exact congr_arg Fin.val h
    · intro i _; exact ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩
    · intro i hi
      have hlt : i < n - b := Finset.mem_range.mp hi
      simp [f, show i + b < n by omega]
  have hdist_y : distNeqCount b (burstDelete b x p hp) =
      ∑ i ∈ Finset.range (n - 2 * b),
        (if h : i + 2 * b < n then
          (if burstDelete b x p hp ⟨i, by omega⟩ ≠ burstDelete b x p hp ⟨i + b, by omega⟩
           then 1 else 0)
         else 0) := by
    unfold distNeqCount
    rw [Finset.card_filter]
    symm
    refine Finset.sum_bij (fun (i : ℕ) hi => (⟨i, by have := Finset.mem_range.mp hi; omega⟩ : Fin (n - b - b)))
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro a _ c _ h; exact congr_arg Fin.val h
    · intro i _; exact ⟨i.val, Finset.mem_range.mpr (by omega), rfl⟩
    · intro i hi
      have hlt : i < n - 2 * b := Finset.mem_range.mp hi
      simp [show i + 2 * b < n by omega]
  rw [hdist_y, hdist_x]
  -- Partition `range (n - 2b)` into three disjoint pieces:
  -- A = {i < n - 2b | i + b < p}         -> uses f i          (i < p - b)
  -- B = {i < n - 2b | i < p ∧ p ≤ i + b} -> uses f i + f(i+b) (p - b ≤ i < p, p ≤ i + b < p + b)
  -- C = {i < n - 2b | p ≤ i}             -> uses f (i + b)    (p + b ≤ i + b < n - b)
  let R := Finset.range (n - 2 * b)
  let A := R.filter (fun i => i + b < p)
  let B := R.filter (fun i => i < p ∧ p ≤ i + b)
  let C := R.filter (fun i => p ≤ i)
  let g : ℕ → ℕ := fun i =>
    if h : i + 2 * b < n then
      (if burstDelete b x p hp ⟨i, by omega⟩ ≠ burstDelete b x p hp ⟨i + b, by omega⟩
       then 1 else 0)
    else 0
  have hR_eq : R = A ∪ B ∪ C := by
    ext i
    simp only [R, A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    constructor
    · intro hi; by_cases h1 : p ≤ i
      · right; exact ⟨hi, h1⟩
      · left; by_cases h2 : i + b < p
        · left; exact ⟨hi, h2⟩
        · right; exact ⟨hi, by omega, by omega⟩
    · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
  have hAB : Disjoint A B := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_union_left]
    exact ⟨Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega),
           Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)⟩
  have hsum_split : ∑ i ∈ R, g i = (∑ i ∈ A, g i) + (∑ i ∈ B, g i) + (∑ i ∈ C, g i) := by
    conv_lhs => rw [hR_eq]
    rw [Finset.sum_union hABC, Finset.sum_union hAB]
  have hA_le : ∑ i ∈ A, g i ≤ ∑ i ∈ A, f i := by
    refine Finset.sum_le_sum fun i hi => ?_
    simp only [A, R, Finset.mem_filter, Finset.mem_range] at hi
    simp only [g, f, burstDelete, show i + 2 * b < n by omega, show i + b < n by omega,
      show i < p by omega, hi.2, ↓reduceDIte, le_rfl]
  have hB_le : ∑ i ∈ B, g i ≤ (∑ i ∈ B, f i) + (∑ i ∈ B, f (i + b)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    simp only [B, R, Finset.mem_filter, Finset.mem_range] at hi
    simp only [g, f, burstDelete, show i + 2 * b < n by omega, show i + b < n by omega,
      show i + b + b < n by omega, hi.2.1, show ¬ (i + b < p) by omega, ↓reduceDIte]
    have htri : x ⟨i, by omega⟩ ≠ x ⟨i + b + b, by omega⟩ →
        x ⟨i, by omega⟩ ≠ x ⟨i + b, by omega⟩ ∨ x ⟨i + b, by omega⟩ ≠ x ⟨i + b + b, by omega⟩ := by
      intro hne
      by_contra h
      push_neg at h
      exact hne (h.1.trans h.2)
    split_ifs with h1 h2 h3
    · omega
    · omega
    · omega
    · exfalso; rcases htri h1 with h | h <;> contradiction
    · omega
    · omega
    · omega
    · omega
  have hC_le : ∑ i ∈ C, g i ≤ ∑ i ∈ C, f (i + b) := by
    refine Finset.sum_le_sum fun i hi => ?_
    simp only [C, R, Finset.mem_filter, Finset.mem_range] at hi
    simp only [g, f, burstDelete, show i + 2 * b < n by omega, show i + b + b < n by omega,
      show ¬ (i < p) by omega, show ¬ (i + b < p) by omega, ↓reduceDIte, le_rfl]
  let B' := B.image (· + b)
  let C' := C.image (· + b)
  have hB'_sum : ∑ i ∈ B, f (i + b) = ∑ j ∈ B', f j :=
    (Finset.sum_image (fun _ _ _ _ h => by omega)).symm
  have hC'_sum : ∑ i ∈ C, f (i + b) = ∑ j ∈ C', f j :=
    (Finset.sum_image (fun _ _ _ _ h => by omega)).symm
  have hsub : A ∪ B ∪ B' ∪ C' ⊆ Finset.range (n - b) := by
    intro j hj
    simp only [Finset.mem_union, A, B, C, B', C', R, Finset.mem_filter, Finset.mem_range,
      Finset.mem_image] at hj ⊢
    rcases hj with ((⟨h1, _⟩ | ⟨h1, _⟩) | ⟨i, ⟨h1, _⟩, rfl⟩) | ⟨i, ⟨h1, _⟩, rfl⟩ <;> omega
  have hdisj1 : Disjoint (A ∪ B) B' := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_union, A, B, B', R, Finset.mem_filter, Finset.mem_range,
      Finset.mem_image] at hj1 hj2
    rcases hj2 with ⟨i, ⟨_, _, hpi⟩, rfl⟩
    rcases hj1 with ⟨_, hlt⟩ | ⟨_, hlt, _⟩ <;> omega
  have hdisj2 : Disjoint (A ∪ B ∪ B') C' := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_union, A, B, B', C, C', R, Finset.mem_filter, Finset.mem_range,
      Finset.mem_image] at hj1 hj2
    rcases hj2 with ⟨i, ⟨_, hpi⟩, rfl⟩
    rcases hj1 with (⟨_, hlt⟩ | ⟨_, hlt, _⟩) | ⟨k, ⟨_, hlt, _⟩, hEq⟩ <;> omega
  have htotal : (∑ i ∈ A, f i) + (∑ i ∈ B, f i) + (∑ j ∈ B', f j) + (∑ j ∈ C', f j) ≤
      ∑ j ∈ Finset.range (n - b), f j := by
    calc (∑ i ∈ A, f i) + (∑ i ∈ B, f i) + (∑ j ∈ B', f j) + (∑ j ∈ C', f j)
        = ∑ j ∈ A ∪ B ∪ B' ∪ C', f j := by
          rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_union hAB]
      _ ≤ ∑ j ∈ Finset.range (n - b), f j :=
          Finset.sum_le_sum_of_subset hsub
  change ∑ i ∈ R, g i ≤ ∑ j ∈ Finset.range (n - b), f j
  rw [hsum_split]
  omega

lemma dBallSize_le_of_mem_burstDelBall {q b n : ℕ} (h2b : 2 * b ≤ n)
    {x : Word q n} {y : Word q (n - b)} (hy : y ∈ burstDelBall b x) :
    dBallSize b y ≤ dBallSize b x := by
  rw [card_burstDelBall (by omega), card_burstDelBall (by omega)]
  have := distNeqCount_le_of_mem_burstDelBall h2b hy
  omega

lemma add_one_mul_choose_eq (N j : ℕ) :
    (N + 1) * N.choose j = (j + 1) * (N + 1).choose (j + 1) := by
  induction N generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  | succ n ih =>
    cases j with
    | zero => simp
    | succ k =>
      have h1 := ih k
      have h2 := ih (k + 1)
      simp only [Nat.choose_succ_succ] at h1 h2 ⊢
      linarith

/-- Key binomial identity:
    `∑_{j=0}^{N} C(N, j) * (q - 1)^j / (j + 1) = (q^{N+1} - 1) / ((q - 1) * (N + 1))`. -/
lemma sum_choose_mul_pow_div (q N : ℕ) (hq : 2 ≤ q) :
    ∑ j ∈ Finset.range (N + 1),
      ((N.choose j : ℝ) * ((q - 1 : ℕ) : ℝ) ^ j) / ((j + 1 : ℕ) : ℝ) =
    (((q : ℝ) ^ (N + 1) - 1) / (((q - 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ))) := by
  have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
    have : 1 ≤ q - 1 := by omega
    exact_mod_cast this
  have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hmul : (((q - 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ)) *
      (∑ j ∈ Finset.range (N + 1),
        ((N.choose j : ℝ) * ((q - 1 : ℕ) : ℝ) ^ j) / ((j + 1 : ℕ) : ℝ)) =
      (q : ℝ) ^ (N + 1) - 1 := by
    rw [Finset.mul_sum]
    have hterm : ∀ j ∈ Finset.range (N + 1),
        (((q - 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ)) *
          (((N.choose j : ℝ) * ((q - 1 : ℕ) : ℝ) ^ j) / ((j + 1 : ℕ) : ℝ)) =
        (((N + 1).choose (j + 1) : ℝ) * ((q - 1 : ℕ) : ℝ) ^ (j + 1)) := by
      intro j _
      have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hch : (N + 1) * N.choose j = (j + 1) * (N + 1).choose (j + 1) :=
        add_one_mul_choose_eq N j
      have hchR : ((N + 1 : ℕ) : ℝ) * (N.choose j : ℝ) =
          ((j + 1 : ℕ) : ℝ) * ((N + 1).choose (j + 1) : ℝ) := by exact_mod_cast hch
      rw [pow_succ']
      field_simp [hj1]
      nlinarith
    rw [Finset.sum_congr rfl hterm]
    have hbinom : ((q : ℝ)) ^ (N + 1) =
        ∑ k ∈ Finset.range (N + 2), ((N + 1).choose k : ℝ) * ((q - 1 : ℕ) : ℝ) ^ k := by
      have hqeq : (q : ℝ) = ((q - 1 : ℕ) : ℝ) + 1 := by
        have : q = (q - 1) + 1 := by omega
        exact_mod_cast this
      rw [hqeq, add_pow]
      refine Finset.sum_congr rfl fun k _ => by ring
    conv_rhs => rw [hbinom, Finset.sum_range_succ']
    simp
  rw [eq_div_iff (mul_ne_zero hq1_pos.ne' hN1_pos.ne')]
  linarith

/-- Sum of `1 / (1 + #{i : Fin N | d i ≠ 0})` over all `d : Word q N`. -/
lemma sum_inv_one_add_support_card (q N : ℕ) (hq : 2 ≤ q) :
    ∑ d : Word q N, (1 : ℝ) / ((1 + (Finset.univ.filter (fun i : Fin N => d i ≠ ⟨0, by omega⟩)).card : ℕ) : ℝ) =
    (((q : ℝ) ^ (N + 1) - 1) / (((q - 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ))) := by
  let supp : Word q N → Finset (Fin N) := fun d =>
    Finset.univ.filter (fun i : Fin N => d i ≠ ⟨0, by omega⟩)
  -- Group by `S = supp d`
  have hgroup : ∑ d : Word q N, (1 : ℝ) / ((1 + (supp d).card : ℕ) : ℝ) =
      ∑ S : Finset (Fin N), ∑ d ∈ Finset.univ.filter (fun d : Word q N => supp d = S),
        (1 : ℝ) / ((1 + S.card : ℕ) : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := supp) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun d hd => ?_
    rw [(Finset.mem_filter.mp hd).2]
  rw [hgroup]
  have hfiber_card : ∀ S : Finset (Fin N),
      (Finset.univ.filter (fun d : Word q N => supp d = S)).card = (q - 1) ^ S.card := by
    intro S
    let e : { d : Word q N // supp d = S } ≃ (S → { a : Fin q // a ≠ ⟨0, by omega⟩ }) :=
      { toFun := fun d i => ⟨d.1 i.1, by
          have hi : i.1 ∈ supp d.1 := d.2.symm ▸ i.2
          exact (Finset.mem_filter.mp hi).2⟩
        invFun := fun f => ⟨fun i => if h : i ∈ S then (f ⟨i, h⟩).1 else ⟨0, by omega⟩, by
          ext i
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h : i ∈ S
          · simp [h, (f ⟨i, h⟩).2]
          · simp [h]⟩
        left_inv := fun d => Subtype.ext (funext fun i => by
          by_cases h : i ∈ S
          · simp [h]
          · simp only [h, ↓reduceDIte]
            have hni : i ∉ supp d.1 := d.2.symm ▸ h
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hni
            exact hni.symm)
        right_inv := fun f => funext fun i => Subtype.ext (by simp [i.2]) }
    have hcard_eq : (Finset.univ.filter (fun d : Word q N => supp d = S)).card =
        Fintype.card { d : Word q N // supp d = S } := by
      rw [Fintype.card_subtype]
    rw [hcard_eq, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe]
    have hne0 : Fintype.card { a : Fin q // a ≠ ⟨0, by omega⟩ } = q - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    rw [hne0]
  have hsumS : ∑ S : Finset (Fin N),
      ∑ _d ∈ Finset.univ.filter (fun d : Word q N => supp d = S),
        (1 : ℝ) / ((1 + S.card : ℕ) : ℝ) =
      ∑ S : Finset (Fin N), ((q - 1 : ℕ) : ℝ) ^ S.card / ((S.card + 1 : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_const, hfiber_card S, nsmul_eq_mul, Nat.cast_pow, add_comm 1 S.card]
    ring
  rw [hsumS]
  -- Group by `j = S.card`
  have hgroupJ : ∑ S : Finset (Fin N), ((q - 1 : ℕ) : ℝ) ^ S.card / ((S.card + 1 : ℕ) : ℝ) =
      ∑ j ∈ Finset.range (N + 1),
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card = j),
          ((q - 1 : ℕ) : ℝ) ^ j / ((j + 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (N + 1))
      (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ)))]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun S hS => ?_
    rw [(Finset.mem_filter.mp hS).2]
  rw [hgroupJ]
  have hcardJ : ∀ j ∈ Finset.range (N + 1),
      (Finset.univ.filter (fun S : Finset (Fin N) => S.card = j)).card = N.choose j := by
    intro j _
    have hpow : Finset.univ.filter (fun S : Finset (Fin N) => S.card = j) =
        Finset.powersetCard j (Finset.univ : Finset (Fin N)) := by
      ext S; simp [Finset.mem_powersetCard]
    rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hsumJ : ∑ j ∈ Finset.range (N + 1),
      ∑ _S ∈ Finset.univ.filter (fun S : Finset (Fin N) => S.card = j),
        ((q - 1 : ℕ) : ℝ) ^ j / ((j + 1 : ℕ) : ℝ) =
      ∑ j ∈ Finset.range (N + 1),
        ((N.choose j : ℝ) * ((q - 1 : ℕ) : ℝ) ^ j) / ((j + 1 : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_const, hcardJ j hj, nsmul_eq_mul]
    ring
  rw [hsumJ]
  exact sum_choose_mul_pow_div q N hq

/-- Helper recursive reconstruction of a word from its length-`b` prefix and modular
    distance-`b` differences. -/
private def buildWord {q b m : ℕ} (hq0 : 0 < q) (hb : 1 ≤ b) (hbm : b ≤ m)
    (pref : Word q b) (d : Word q (m - b)) : ∀ i : ℕ, i < m → Fin q
  | i, hi =>
    if h : i < b then pref ⟨i, h⟩
    else
      let prev := buildWord hq0 hb hbm pref d (i - b) (by omega)
      ⟨(prev.val + (d ⟨i - b, by omega⟩).val) % q, Nat.mod_lt _ hq0⟩
  termination_by i => i
  decreasing_by omega

/-- Key exact sum identity: for `q ≥ 2`, `1 ≤ b`, `b ≤ m`:
    `∑_{y ∈ Σ_q^m} 1 / (1 + distNeqCount b y) = (q^{m + 1} - q^b) / ((q - 1) * (m - b + 1))`. -/
theorem sum_inv_one_add_distNeqCount {q b m : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) (hbm : b ≤ m) :
    ∑ y : Word q m, (1 : ℝ) / ((1 + distNeqCount b y : ℕ) : ℝ) =
    ((q : ℝ) ^ (m + 1) - (q : ℝ) ^ b) / (((q - 1 : ℕ) : ℝ) * ((m - b + 1 : ℕ) : ℝ)) := by
  let N := m - b
  have hm : b + N = m := by omega
  have hq0 : 0 < q := by omega
  let subMod : Fin q → Fin q → Fin q := fun a c =>
    ⟨(a.val + q - c.val) % q, Nat.mod_lt _ hq0⟩
  let addMod : Fin q → Fin q → Fin q := fun c d =>
    ⟨(c.val + d.val) % q, Nat.mod_lt _ hq0⟩
  have hadd_sub : ∀ a c : Fin q, addMod c (subMod a c) = a := by
    intro a c
    ext
    dsimp [addMod, subMod]
    have ha := a.isLt
    have hc := c.isLt
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : c.val + (a.val + q - c.val) = a.val + q := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  have hsub_add : ∀ c d : Fin q, subMod (addMod c d) c = d := by
    intro c d
    ext
    dsimp [addMod, subMod]
    have hc := c.isLt
    have hd := d.isLt
    by_cases h : c.val + d.val < q
    · rw [Nat.mod_eq_of_lt h]
      have : c.val + d.val + q - c.val = d.val + q := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
    · have hlt : c.val + d.val - q < q := by omega
      have hmod : (c.val + d.val) % q = c.val + d.val - q := by
        have h1 : c.val + d.val = (c.val + d.val - q) + q := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
      rw [hmod]
      have : c.val + d.val - q + q - c.val = d.val := by omega
      rw [this, Nat.mod_eq_of_lt hd]
  have hsub_ne_zero : ∀ a c : Fin q, subMod a c ≠ ⟨0, hq0⟩ ↔ c ≠ a := by
    intro a c
    constructor
    · intro hne heq
      rcases heq with rfl
      apply hne
      ext
      dsimp [subMod]
      have : c.val + q - c.val = q := by omega
      rw [this, Nat.mod_self]
    · intro hne heq
      apply hne
      have := hadd_sub a c
      rw [heq] at this
      have h0 : addMod c ⟨0, hq0⟩ = c := by
        ext; simp [addMod, Nat.mod_eq_of_lt c.isLt]
      rw [h0] at this
      exact this
  have hbuild_lt : ∀ pref d i (hi : i < m) (h : i < b),
      buildWord hq0 hb hbm pref d i hi = pref ⟨i, h⟩ := by
    intro pref d i hi h
    rw [buildWord]; simp [h]
  have hbuild_ge : ∀ pref d i (hi : i < m) (h : b ≤ i),
      buildWord hq0 hb hbm pref d i hi =
        addMod (buildWord hq0 hb hbm pref d (i - b) (by omega)) (d ⟨i - b, by omega⟩) := by
    intro pref d i hi h
    rw [buildWord]; simp [show ¬ (i < b) by omega, addMod]
  let e : Word q m ≃ Word q b × Word q N :=
    { toFun := fun y =>
        (fun i => y ⟨i.val, by omega⟩,
         fun i => subMod (y ⟨i.val + b, by omega⟩) (y ⟨i.val, by omega⟩))
      invFun := fun p => fun i => buildWord hq0 hb hbm p.1 p.2 i.val i.isLt
      left_inv := fun y => by
        funext ⟨i, hi⟩
        induction i using Nat.strong_induction_on with
        | ind i ih =>
          dsimp only
          by_cases h : i < b
          · rw [hbuild_lt _ _ i hi h]
          · rw [hbuild_ge _ _ i hi (by omega)]
            have hrec := ih (i - b) (by omega) (by omega)
            dsimp only at hrec
            rw [hrec]
            have hidx : i - b + b = i := by omega
            have harg : (⟨i - b + b, by omega⟩ : Fin m) = ⟨i, hi⟩ := by ext; exact hidx
            rw [harg]
            exact hadd_sub (y ⟨i, hi⟩) (y ⟨i - b, by omega⟩)
      right_inv := fun ⟨pref, d⟩ => Prod.ext
        (funext fun i => hbuild_lt pref d i.val (by omega) i.isLt)
        (funext fun i => by
          dsimp only
          rw [hbuild_ge pref d (i.val + b) (by omega) (by omega)]
          have hsub : i.val + b - b = i.val := by omega
          have h1 : buildWord hq0 hb hbm pref d (i.val + b - b) (by omega) =
              buildWord hq0 hb hbm pref d i.val (by omega) := by
            congr 1
          have h2 : (⟨i.val + b - b, by omega⟩ : Fin N) = i := by ext; exact hsub
          rw [h1, h2]
          exact hsub_add _ _) }
  have hdist_eq : ∀ y : Word q m,
      distNeqCount b y = (Finset.univ.filter (fun i : Fin N => (e y).2 i ≠ ⟨0, hq0⟩)).card := by
    intro y
    unfold distNeqCount
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e]
    exact (hsub_ne_zero _ _).symm
  calc ∑ y : Word q m, (1 : ℝ) / ((1 + distNeqCount b y : ℕ) : ℝ)
      = ∑ y : Word q m, (1 : ℝ) / ((1 + (Finset.univ.filter (fun i : Fin N => (e y).2 i ≠ ⟨0, hq0⟩)).card : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun y _ => by rw [hdist_eq y]
    _ = ∑ p : Word q b × Word q N,
          (1 : ℝ) / ((1 + (Finset.univ.filter (fun i : Fin N => p.2 i ≠ ⟨0, hq0⟩)).card : ℕ) : ℝ) :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ _pref : Word q b, ∑ d : Word q N,
          (1 : ℝ) / ((1 + (Finset.univ.filter (fun i : Fin N => d i ≠ ⟨0, hq0⟩)).card : ℕ) : ℝ) :=
        Fintype.sum_prod_type _
    _ = (q : ℝ) ^ b *
          (((q : ℝ) ^ (N + 1) - 1) / (((q - 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, sum_inv_one_add_support_card q N hq]
    _ = ((q : ℝ) ^ (m + 1) - (q : ℝ) ^ b) / (((q - 1 : ℕ) : ℝ) * ((m - b + 1 : ℕ) : ℝ)) := by
        have hpow : (q : ℝ) ^ b * (q : ℝ) ^ (N + 1) = (q : ℝ) ^ (m + 1) := by
          rw [← pow_add]
          congr 1; omega
        rw [← mul_div_assoc, mul_sub, hpow, mul_one]

/-- **Proposition 1(2) (Uniform $q$-ary Fractional-Cover Converse).**
    For `q ≥ 2`, `b ≥ 1`, `n ≥ 2b`,
    `B_{q,b}(n) ≤ (q^{n-b+1} - q^b) / ((q - 1)(n - 2b + 1))`. -/
theorem exactBurst_fractional_cover {q b n : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) (h2b : 2 * b ≤ n) :
    (maxExactBurstCodeSize q b n : ℝ) ≤
      ((q : ℝ) ^ (n - b + 1) - (q : ℝ) ^ b) / (((q - 1 : ℕ) : ℝ) * ((n - 2 * b + 1 : ℕ) : ℝ)) := by
  obtain ⟨C, hC, hcard⟩ := exists_maxExactBurstCode q b n
  rw [← hcard]
  have hball_wt : ∀ x ∈ C, (1 : ℝ) ≤ ∑ y ∈ burstDelBall b x, (1 : ℝ) / (dBallSize b y : ℝ) := by
    intro x _
    have hd_pos : 0 < dBallSize b x := by
      rw [card_burstDelBall (by omega)]; omega
    have hle : ∑ y ∈ burstDelBall b x, (1 : ℝ) / (dBallSize b x : ℝ) ≤
        ∑ y ∈ burstDelBall b x, (1 : ℝ) / (dBallSize b y : ℝ) := by
      refine Finset.sum_le_sum fun y hy => ?_
      have hdy_pos : (0 : ℝ) < (dBallSize b y : ℝ) := by
        have : 0 < dBallSize b y := by rw [card_burstDelBall (by omega)]; omega
        exact_mod_cast this
      have hdy_le : (dBallSize b y : ℝ) ≤ (dBallSize b x : ℝ) := by
        exact_mod_cast dBallSize_le_of_mem_burstDelBall h2b hy
      exact one_div_le_one_div_of_le hdy_pos hdy_le
    have hsum1 : ∑ _y ∈ burstDelBall b x, (1 : ℝ) / (dBallSize b x : ℝ) = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      change (dBallSize b x : ℝ) * (1 / (dBallSize b x : ℝ)) = 1
      have hne : (dBallSize b x : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      field_simp [hne]
    linarith
  have hsum_C : (C.card : ℝ) ≤
      ∑ y : Word q (n - b), (1 : ℝ) / (dBallSize b y : ℝ) := by
    calc (C.card : ℝ) = ∑ _x ∈ C, (1 : ℝ) := by simp
      _ ≤ ∑ x ∈ C, ∑ y ∈ burstDelBall b x, (1 : ℝ) / (dBallSize b y : ℝ) :=
          Finset.sum_le_sum hball_wt
      _ = ∑ y ∈ C.biUnion (burstDelBall b), (1 : ℝ) / (dBallSize b y : ℝ) := by
          rw [Finset.sum_biUnion]
          intro x hx z hz hxz
          exact hC x hx z hz hxz
      _ ≤ ∑ y : Word q (n - b), (1 : ℝ) / (dBallSize b y : ℝ) := by
          refine Finset.sum_le_univ_sum_of_nonneg fun y => by positivity
  have heval : ∑ y : Word q (n - b), (1 : ℝ) / (dBallSize b y : ℝ) =
      ((q : ℝ) ^ (n - b + 1) - (q : ℝ) ^ b) / (((q - 1 : ℕ) : ℝ) * ((n - 2 * b + 1 : ℕ) : ℝ)) := by
    have hcongr : ∑ y : Word q (n - b), (1 : ℝ) / (dBallSize b y : ℝ) =
        ∑ y : Word q (n - b), (1 : ℝ) / ((1 + distNeqCount b y : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun y _ => by rw [card_burstDelBall (by omega)]
    rw [hcongr, sum_inv_one_add_distNeqCount hq hb (by omega)]
    have hsub : n - b - b = n - 2 * b := by omega
    rw [hsub]
  linarith

/-- Redundancy consequence of Proposition 1(2):
    for `q ≥ 2`, `b ≥ 1`, `n ≥ 2b`,
    `r_{q,b}^{exact}(n) > b log₂ q + log₂(n - 2b + 1) + log₂(1 - 1/q)`. -/
theorem exactBurst_redundancy_lower {q b n : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) (h2b : 2 * b ≤ n) :
    (b : ℝ) * Real.logb 2 q + Real.logb 2 ((n - 2 * b + 1 : ℕ) : ℝ) +
      Real.logb 2 (1 - 1 / (q : ℝ)) < exactBurstRedundancy q b n := by
  unfold exactBurstRedundancy
  have hB_pos : (0 : ℝ) < (maxExactBurstCodeSize q b n : ℝ) := by
    exact_mod_cast maxExactBurstCodeSize_pos (by omega : 1 ≤ q)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
    have : 1 ≤ q - 1 := by omega
    exact_mod_cast this
  have hN_pos : (0 : ℝ) < ((n - 2 * b + 1 : ℕ) : ℝ) := by positivity
  have hstrict : (maxExactBurstCodeSize q b n : ℝ) <
      (q : ℝ) ^ (n - b + 1) / (((q - 1 : ℕ) : ℝ) * ((n - 2 * b + 1 : ℕ) : ℝ)) := by
    calc (maxExactBurstCodeSize q b n : ℝ)
        ≤ ((q : ℝ) ^ (n - b + 1) - (q : ℝ) ^ b) / (((q - 1 : ℕ) : ℝ) * ((n - 2 * b + 1 : ℕ) : ℝ)) :=
          exactBurst_fractional_cover hq hb h2b
      _ < (q : ℝ) ^ (n - b + 1) / (((q - 1 : ℕ) : ℝ) * ((n - 2 * b + 1 : ℕ) : ℝ)) := by
          apply div_lt_div_of_pos_right _ (mul_pos hq1_pos hN_pos)
          have hqb : (0 : ℝ) < (q : ℝ) ^ b := by positivity
          linarith
  have hlog_lt : Real.logb 2 (maxExactBurstCodeSize q b n) <
      Real.logb 2 ((q : ℝ) ^ (n - b + 1) / (((q - 1 : ℕ) : ℝ) * ((n - 2 * b + 1 : ℕ) : ℝ))) :=
    Real.logb_lt_logb (by norm_num) hB_pos hstrict
  have hq_sub : ((q - 1 : ℕ) : ℝ) / (q : ℝ) = 1 - 1 / (q : ℝ) := by
    have hqcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := Nat.cast_sub (by omega)
    rw [hqcast]
    field_simp [hq_pos.ne']
  have h1q_pos : (0 : ℝ) < 1 - 1 / (q : ℝ) := by
    rw [← hq_sub]; positivity
  have hrew : (q : ℝ) ^ (n - b + 1) / (((q - 1 : ℕ) : ℝ) * ((n - 2 * b + 1 : ℕ) : ℝ)) =
      (q : ℝ) ^ (n - b) / ((1 - 1 / (q : ℝ)) * ((n - 2 * b + 1 : ℕ) : ℝ)) := by
    rw [← hq_sub, pow_succ]
    field_simp [hq_pos.ne', hq1_pos.ne', hN_pos.ne']
  rw [hrew, Real.logb_div (by positivity) (by positivity),
    Real.logb_mul h1q_pos.ne' hN_pos.ne', Real.logb_pow, Nat.cast_sub (by omega)] at hlog_lt
  linarith

/-- For `n ≥ 4b`, `r_{q,b}^{exact}(n) > b log₂ q + log₂ n - 2`. -/
theorem exactBurst_redundancy_lower_ge_4b {q b n : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) (h4b : 4 * b ≤ n) :
    (b : ℝ) * Real.logb 2 q + Real.logb 2 n - 2 < exactBurstRedundancy q b n := by
  have h1 := exactBurst_redundancy_lower (n := n) hq hb (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hN_gt : (n : ℝ) / 2 < ((n - 2 * b + 1 : ℕ) : ℝ) := by
    have hcast : ((n - 2 * b + 1 : ℕ) : ℝ) = (n : ℝ) - 2 * (b : ℝ) + 1 := by
      have : 2 * b ≤ n := by omega
      push_cast [Nat.cast_sub this]
      ring
    have hb_le : (4 : ℝ) * (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4b
    linarith
  have hlogN : Real.logb 2 n - 1 < Real.logb 2 ((n - 2 * b + 1 : ℕ) : ℝ) := by
    have hlt := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hN_gt
    rw [Real.logb_div hn_pos.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)] at hlt
    exact hlt
  have hq_ge : (1 : ℝ) / 2 ≤ 1 - 1 / (q : ℝ) := by
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hinv : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq2
    linarith
  have hlogq : (-1 : ℝ) ≤ Real.logb 2 (1 - 1 / (q : ℝ)) := by
    have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) hq_ge
    have hhalf : Real.logb 2 ((1 : ℝ) / 2) = -1 := by
      rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
    linarith
  linarith

end QaryConverse

end InfoTheory.PaperProofs.BurstDeletionExactRedundancy
