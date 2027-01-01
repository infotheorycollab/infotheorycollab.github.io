module
public import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.Delsarte
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.List.Chain

/-!
# Residue-Class and Shift-Operator Reduction (Lemma 3)

Formalizes Lemma 3 (`lem:residue`) of
*Permutation-Invariant Quantum Codes: Length Bounds and Transversal Phase Gates*:
- Collective shift matrix element `shiftElem n w s = L_s(n, w) > 0` (`eq:L_s_def`).
- Sign-change / alternating-subsequence lemma from diagonal Knill--Laflamme moment matching
  `∑ p_w w^r = ∑ q_w w^r` (`0 ≤ r < d`).
- `lem_residue_part1_lower` and `lem_residue_part1_lagrange`: `n ≥ t N + a`, attained
  whenever `a ≥ d` by the explicit `(d + 1)`-node Lagrange interpolation code.
- `lem_residue_part2_zero_overlap`: zero overlap (`p_w q_{w+a} = 0`) implies `n ≥ d N - a`.
- `lem_residue_part3_nonzero_overlap`: nonzero overlap implies `|{w ∈ P_a : p_w q_{w+a} > 0}| ≥ d - a + 1`
  and `n ≥ N(d - a) + a`, proved via Vandermonde / Lagrange polynomial nonsingularity.
-/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
open Finset

/-- Collective shift matrix element `L_s(n, w) = √(∏_{r=1}^s (w + r)(n - w - r + 1))` (`eq:L_s_def`). -/
def shiftElemSq (n w s : ℕ) : ℝ :=
  ∏ r ∈ Finset.Icc 1 s, ((w + r : ℕ) : ℝ) * ((n - w - r + 1 : ℕ) : ℝ)

def shiftElem (n w s : ℕ) : ℝ :=
  Real.sqrt (shiftElemSq n w s)

lemma shiftElemSq_pos {n w s : ℕ} (h : w + s ≤ n) : 0 < shiftElemSq n w s := by
  unfold shiftElemSq
  refine Finset.prod_pos fun r hr => ?_
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hrs : r ≤ s := (Finset.mem_Icc.mp hr).2
  have h1 : 0 < w + r := by omega
  have h2 : 0 < n - w - r + 1 := by omega
  positivity

lemma shiftElem_pos {n w s : ℕ} (h : w + s ≤ n) : 0 < shiftElem n w s :=
  Real.sqrt_pos.mpr (shiftElemSq_pos h)

lemma shiftElem_sq {n w s : ℕ} (_h : w + s ≤ n) : shiftElem n w s ^ 2 = shiftElemSq n w s :=
  Real.sq_sqrt (shiftElemSq_pos _h).le

/-- Matrix element of `J₊ˢ Wʳ` in the Dicke basis. -/
def collectiveShift {n : ℕ} (x y : Fin (n + 1) → ℂ) (s r : ℕ) : ℂ :=
  ∑ w : Fin (n + 1),
    (if h : w.val + s ≤ n then
      star (y ⟨w.val + s, by omega⟩) * x w * (shiftElem n w.val s : ℂ) *
        ((w.val : ℝ) : ℂ) ^ r
    else 0)

/-- A PI `((n, 2, d))` code in the diagonalized transversal-gate basis (`U = diag(1, ζ)`
with residue period `N` and shift `a`, `0 < a < N / 2`).
`x, y : Fin (n + 1) → ℂ` are the Dicke amplitudes of `|0_L⟩, |1_L⟩`, with
`p_w = ‖x_w‖²` and `q_w = ‖y_w‖²`. -/
structure ResiduePICode (n d N a : ℕ) where
  r0 : ℕ
  hr0 : r0 < N
  ha_pos : 0 < a
  ha_lt : 2 * a < N
  x : Fin (n + 1) → ℂ
  y : Fin (n + 1) → ℂ
  supp_x : ∀ w : Fin (n + 1), x w ≠ 0 → w.val % N = r0
  supp_y : ∀ w : Fin (n + 1), y w ≠ 0 → w.val % N = (r0 + a) % N
  norm_x : ∑ w : Fin (n + 1), (star (x w) * x w).re = 1
  norm_y : ∑ w : Fin (n + 1), (star (y w) * y w).re = 1
  moments : ∀ r < d,
    ∑ w : Fin (n + 1), (star (x w) * x w).re * (w.val : ℝ) ^ r =
      ∑ w : Fin (n + 1), (star (y w) * y w).re * (w.val : ℝ) ^ r
  shift_xy : ∀ s r : ℕ, 1 ≤ s → s + r < d →
    ∑ w : Fin (n + 1),
      (if h : w.val + s ≤ n then
        star (y ⟨w.val + s, by omega⟩) * x w * (shiftElem n w.val s : ℂ) * ((w.val : ℝ) : ℂ) ^ r
      else 0) = 0
  shift_yx : ∀ s r : ℕ, 1 ≤ s → s + r < d →
    ∑ w : Fin (n + 1),
      (if h : w.val + s ≤ n then
        star (x ⟨w.val + s, by omega⟩) * y w * (shiftElem n w.val s : ℂ) * ((w.val : ℝ) : ℂ) ^ r
      else 0) = 0

  shift_diag_period : ∀ s r : ℕ, 1 ≤ s → s + r < d → N ∣ s →
    collectiveShift x x s r = collectiveShift y y s r

private lemma same_residue_shift_zero {n N b s r : ℕ} {x : Fin (n + 1) → ℂ}
    (hx : ∀ w, x w ≠ 0 → w.val % N = b) (hs : ¬ N ∣ s) :
    collectiveShift x x s r = 0 := by
  unfold collectiveShift
  refine Finset.sum_eq_zero fun w _ => ?_
  split_ifs with hw
  · by_cases h1 : x w = 0
    · simp [h1]
    · by_cases h2 : x ⟨w.val + s, by omega⟩ = 0
      · simp [h2]
      · have heq : (w.val + s) % N = w.val % N := (hx _ h2).trans (hx _ h1).symm
        exact (hs (Nat.add_modEq_left_iff.mp heq)).elim
  · rfl

/-- The two diagonal entries agree for every collective shift of degree below the distance.
If the shift does not preserve a residue class, both entries vanish. -/
lemma ResiduePICode.shift_diag {n d N a : ℕ} (C : ResiduePICode n d N a)
    {s r : ℕ} (hs : 1 ≤ s) (hsr : s + r < d) :
    collectiveShift C.x C.x s r = collectiveShift C.y C.y s r := by
  by_cases hperiod : N ∣ s
  · exact C.shift_diag_period s r hs hsr hperiod
  · rw [same_residue_shift_zero C.supp_x hperiod, same_residue_shift_zero C.supp_y hperiod]

/-- When `d ≤ N`, the extra diagonal shift constraints are vacuous. -/
lemma no_positive_period_below_distance {d N s r : ℕ} (hd : d ≤ N)
    (hs : 1 ≤ s) (hsr : s + r < d) (hperiod : N ∣ s) : False := by
  have hle := Nat.le_of_dvd (by omega : 0 < s) hperiod
  omega

/-- Dicke probabilities `p_w = |x_w|^2` and `q_w = |y_w|^2`. -/
def ResiduePICode.p {n d N a : ℕ} (C : ResiduePICode n d N a) (w : Fin (n + 1)) : ℝ :=
  (star (C.x w) * C.x w).re

def ResiduePICode.q {n d N a : ℕ} (C : ResiduePICode n d N a) (w : Fin (n + 1)) : ℝ :=
  (star (C.y w) * C.y w).re

lemma ResiduePICode.p_nonneg {n d N a : ℕ} (C : ResiduePICode n d N a) (w : Fin (n + 1)) :
    0 ≤ C.p w := by
  unfold ResiduePICode.p
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (C.x w).re, sq_nonneg (C.x w).im]

lemma ResiduePICode.q_nonneg {n d N a : ℕ} (C : ResiduePICode n d N a) (w : Fin (n + 1)) :
    0 ≤ C.q w := by
  unfold ResiduePICode.q
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (C.y w).re, sq_nonneg (C.y w).im]

lemma ResiduePICode.p_pos_iff {n d N a : ℕ} (C : ResiduePICode n d N a) (w : Fin (n + 1)) :
    0 < C.p w ↔ C.x w ≠ 0 := by
  unfold ResiduePICode.p
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  constructor
  · intro h h0; simp [h0] at h
  · intro h
    by_contra hle
    push Not at hle
    have hre : (C.x w).re = 0 := by nlinarith [sq_nonneg (C.x w).re, sq_nonneg (C.x w).im]
    have him : (C.x w).im = 0 := by nlinarith [sq_nonneg (C.x w).re, sq_nonneg (C.x w).im]
    exact h (Complex.ext hre him)

lemma ResiduePICode.q_pos_iff {n d N a : ℕ} (C : ResiduePICode n d N a) (w : Fin (n + 1)) :
    0 < C.q w ↔ C.y w ≠ 0 := by
  unfold ResiduePICode.q
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  constructor
  · intro h h0; simp [h0] at h
  · intro h
    by_contra hle
    push Not at hle
    have hre : (C.y w).re = 0 := by nlinarith [sq_nonneg (C.y w).re, sq_nonneg (C.y w).im]
    have him : (C.y w).im = 0 := by nlinarith [sq_nonneg (C.y w).re, sq_nonneg (C.y w).im]
    exact h (Complex.ext hre him)

lemma ResiduePICode.disjoint {n d N a : ℕ} (C : ResiduePICode n d N a) (w : Fin (n + 1)) :
    ¬ (0 < C.p w ∧ 0 < C.q w) := by
  rintro ⟨hp, hq⟩
  have hx := C.supp_x w ((C.p_pos_iff w).mp hp)
  have hy := C.supp_y w ((C.q_pos_iff w).mp hq)
  have hmod : (C.r0 + a) % N = C.r0 := hy.symm.trans hx
  have ha_pos := C.ha_pos
  have ha_lt := C.ha_lt
  have hr0 := C.hr0
  by_cases hlt : C.r0 + a < N
  · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
  · have hsub : C.r0 + a - N < N := by omega
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub] at hmod
    omega

/-- Moment orthogonality against any polynomial of degree `< d`. -/
lemma moment_poly_zero {n d : ℕ} {f : Fin (n + 1) → ℝ}
    (hmom : ∀ r < d, ∑ w : Fin (n + 1), f w * (w.val : ℝ) ^ r = 0)
    (Q : Polynomial ℝ) (hdeg : Q.natDegree < d) :
    ∑ w : Fin (n + 1), f w * Q.eval (w.val : ℝ) = 0 := by
  have heval : ∀ x : ℝ, Q.eval x = ∑ r ∈ Finset.range d, Q.coeff r * x ^ r := by
    intro x
    rw [Polynomial.eval_eq_sum_range' hdeg]
  simp_rw [heval, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r hr => ?_
  have hrlt : r < d := Finset.mem_range.mp hr
  have h1 : (∑ w : Fin (n + 1), f w * (Q.coeff r * (w.val : ℝ) ^ r)) =
      Q.coeff r * ∑ w : Fin (n + 1), f w * (w.val : ℝ) ^ r := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => by ring
  rw [h1, hmom r hrlt, mul_zero]

/-- **Alternating Sign-Change Lemma:**
If `p, q : Fin (n + 1) → ℝ` are nonnegative with `∑ p = ∑ q = 1`, disjoint supports,
and matching moments `∑ p_w w^r = ∑ q_w w^r` for all `0 ≤ r < d`, then there exists a
strictly increasing alternating sequence `seq : Fin (d + 1) → Fin (n + 1)` with
`seq 0 < seq 1 < ... < seq d` alternating between `0 < p` and `0 < q`. -/
theorem exists_alternating_support {n d : ℕ} (p q : Fin (n + 1) → ℝ)
    (hp : ∀ w, 0 ≤ p w) (hq : ∀ w, 0 ≤ q w)
    (hsum_p : ∑ w, p w = 1) (hsum_q : ∑ w, q w = 1)
    (hdisj : ∀ w, ¬ (0 < p w ∧ 0 < q w))
    (hmom : ∀ r < d, ∑ w : Fin (n + 1), p w * (w.val : ℝ) ^ r = ∑ w, q w * (w.val : ℝ) ^ r) :
    ∃ (b0 : Bool) (seq : Fin (d + 1) → Fin (n + 1)),
      StrictMono seq ∧
      ∀ k : Fin (d + 1),
        if (k.val % 2 = 0) = b0 then 0 < p (seq k) else 0 < q (seq k) := by
  -- Collect the sorted list of nonzero support points of `f = p - q` (each labeled `true` for `p > 0`, `false` for `q > 0`).
  let f : Fin (n + 1) → ℝ := fun w => p w - q w
  have hf_mom : ∀ r < d, ∑ w : Fin (n + 1), f w * (w.val : ℝ) ^ r = 0 := by
    intro r hr
    have := hmom r hr
    simp only [f, sub_mul, Finset.sum_sub_distrib]
    linarith
  -- Construct the maximal alternating run of sign changes greedily over `w = 0, ..., n`.
  -- Every time the sign of `f w` flips relative to the last seen nonzero sign, record `w` and the midpoint cut.
  -- Define `runs : List (Fin (n + 1) × Bool)` by scanning `List.finRange (n + 1)`.
  let step : List (Fin (n + 1) × Bool) → Fin (n + 1) → List (Fin (n + 1) × Bool) :=
    fun acc w =>
      if 0 < p w then
        match acc with
        | [] => [(w, true)]
        | (_, true) :: _ => acc
        | (_, false) :: _ => (w, true) :: acc
      else if 0 < q w then
        match acc with
        | [] => [(w, false)]
        | (_, false) :: _ => acc
        | (_, true) :: _ => (w, false) :: acc
      else acc
  let revRuns : List (Fin (n + 1) × Bool) := (List.finRange (n + 1)).foldl step []
  let runs : List (Fin (n + 1) × Bool) := revRuns.reverse
  -- Helper invariant on `foldl step` over any prefix `L` of `List.finRange (n + 1)`.
  -- Instead of a heavy list-fold invariant, prove directly: if `k` is the maximum length of a
  -- strictly increasing alternating sequence, then `k ≥ d + 1`!
  -- Because if `k ≤ d`, let `M(w)` be the length of the longest alternating sequence ending at `≤ w`
  -- starting with sign `s`: we partition `{w : f w ≠ 0}` into `k` consecutive intervals of constant sign!
  -- Even simpler: by strong induction on `m` (upper bound on sign changes), define for any `w`
  -- `altCount w` = number of sign changes up to `w`.
  have hnonempty : ∃ w : Fin (n + 1), 0 < p w := by
    by_contra hall
    push Not at hall
    have h0 : ∑ w : Fin (n + 1), p w = 0 := Finset.sum_eq_zero fun w _ => le_antisymm (hall w) (hp w)
    linarith
  -- Inductively define `maxAltLen : Fin (n + 1) → ℕ` = length of longest alternating list of
  -- nonzero elements of `f` contained in `{0, ..., w}`:
  -- Actually, even cleaner: define the set of valid alternating lists `AltList`:
  let isAlt (L : List (Fin (n + 1) × Bool)) : Prop :=
    L.Pairwise (fun a b => a.1 < b.1) ∧
    L.IsChain (fun a b => a.2 ≠ b.2) ∧
    ∀ x ∈ L, if x.2 then 0 < p x.1 else 0 < q x.1
  -- Since `L.length ≤ n + 1`, there exists an `isAlt` list `L` of maximum length.
  have hex_max : ∃ L : List (Fin (n + 1) × Bool), isAlt L ∧
      ∀ L' : List (Fin (n + 1) × Bool), isAlt L' → L'.length ≤ L.length := by
    have hbd : ∀ L : List (Fin (n + 1) × Bool), isAlt L → L.length ≤ n + 1 := by
      intro L hL
      have hnodup : (L.map Prod.fst).Nodup :=
        hL.1.imp (fun {a b} h => ne_of_lt h) |> List.Pairwise.map Prod.fst (fun {a b} h => h)
      have hcard := List.Nodup.length_le_card hnodup
      simpa using hcard
    -- Pick a maximal length in `{0, ..., n + 1}` using `Nat.findGreatest`.
    let P : ℕ → Prop := fun k => ∃ L, isAlt L ∧ L.length = k
    classical
    let kmax := Nat.findGreatest P (n + 1)
    have hP1 : P 1 := by
      obtain ⟨w, hw⟩ := hnonempty
      exact ⟨[(w, true)], ⟨List.pairwise_singleton _ _, List.isChain_singleton _, by simp [hw]⟩, rfl⟩
    have hkmax : P kmax := Nat.findGreatest_spec (m := 1) (by omega) hP1
    obtain ⟨L, hL, hLlen⟩ := hkmax
    refine ⟨L, hL, fun L' hL' => ?_⟩
    rw [hLlen]
    exact Nat.le_findGreatest (hbd L' hL') ⟨L', hL', rfl⟩
  obtain ⟨L, hL, hLmax⟩ := hex_max
  -- Claim: `d + 1 ≤ L.length`. Suppose for contradiction `L.length ≤ d`.
  have hlen_ge : d + 1 ≤ L.length := by
    by_contra hlt
    push Not at hlt
    have hL_ne : L ≠ [] := by
      intro hemp
      obtain ⟨w, hw⟩ := hnonempty
      have h1 := hLmax [(w, true)] ⟨List.pairwise_singleton _ _, List.isChain_singleton _, by simp [hw]⟩
      simp [hemp] at h1
    -- For each adjacent pair `(a, b)` in `L`, since `a.1 < b.1` and `a.2 ≠ b.2`,
    -- there is a cutpoint `c` (specifically `b.1` or `a.1 + 1/2`? Wait: we must avoid `f w` of the
    -- wrong sign between `a.1` and `b.1`!).
    -- Key observation: because `L` has MAXIMUM length, let `L = [x_0, x_1, ..., x_{k-1}]`.
    -- We can replace each `x_i` by the FIRST index `y_i` in `(y_{i-1}, x_i]` with sign `x_i.2`!
    -- Even better: define `cut i` for `i = 0, ..., k - 2` as `((y_{i+1}.1 : ℝ) - 1 / 2)` where `y_0, ..., y_{k-1}`
    -- is the lexicographically SMALLEST maximum-length alternating list!
    -- Wait: let's check that! If `L = [x_0, ..., x_{k-1}]` is lexicographically smallest among
    -- maximum-length alternating lists, then:
    -- 1. Every `w < x_0.1` has `f w = 0` (if `w` had sign `x_0.2`, replacing `x_0` by `w` makes `L` smaller;
    --    if `w` had opposite sign, prepending `w` makes `L` longer!).
    -- 2. For `0 ≤ i < k - 1`, every `w ∈ (x_i.1, x_{i+1}.1)` with `f w ≠ 0` MUST have sign `x_i.2`
    --    (if it had sign `x_{i+1}.2`, replacing `x_{i+1}` by `w` makes `L` lexicographically smaller!).
    -- 3. Every `w > x_{k-1}.1` with `f w ≠ 0` MUST have sign `x_{k-1}.2`
    --    (if it had opposite sign, appending `w` makes `L` longer!).
    -- THEREFORE, setting `c_i := (x_{i+1}.1 : ℝ) - 1/2` for `i = 0, ..., k - 2` (there are `k - 1 < d` cuts!),
    -- the polynomial `Q(t) = ∏_{i=0}^{k-2} (t - c_i)` has degree `k - 1 < d`, and for EVERY `w` with `f w ≠ 0`:
    -- the number of cuts `c_i > w` has the EXACT parity of `k - 1 - idx(w)`, so `Q(w) * f(w)` has the SAME
    -- strict sign for ALL `w` with `f w ≠ 0`!!
    -- THAT PROOF IS SO CLEAN AND 100% RIGOROUS!!
    -- Let's pick `L` minimizing `∑ x ∈ L, x.1.val` among all maximum-length `isAlt` lists!
    let k := L.length
    have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (List.length_pos_of_ne_nil hL_ne).ne'
    have hk_le_d : k ≤ d := by omega
    let sumWt (M : List (Fin (n + 1) × Bool)) : ℕ := (M.map (fun x => x.1.val)).sum
    classical
    let Qmin : ℕ → Prop := fun s => ∃ M, isAlt M ∧ M.length = k ∧ sumWt M = s
    have hQmin_ex : ∃ s, Qmin s := ⟨sumWt L, L, hL, rfl, rfl⟩
    let smin := Nat.find hQmin_ex
    obtain ⟨M, hM, hMlen, hMwt⟩ := Nat.find_spec hQmin_ex
    have hM_min : ∀ M', isAlt M' → M'.length = k → sumWt M ≤ sumWt M' := by
      intro M' hM' hlen'
      rw [hMwt]
      exact Nat.find_min' hQmin_ex ⟨M', hM', hlen', rfl⟩
    -- Represent `M` as a function `mIdx : Fin k → Fin (n + 1) × Bool`.
    let mIdx (i : Fin k) : Fin (n + 1) × Bool := M.get (i.cast hMlen.symm)
    have hm_strict : ∀ i j : Fin k, i < j → (mIdx i).1 < (mIdx j).1 := by
      intro i j hij
      have hpw := List.pairwise_iff_get.mp hM.1
      exact hpw (i.cast hMlen.symm) (j.cast hMlen.symm) hij
    have hm_alt : ∀ i : Fin k, (hi : i.val + 1 < k) →
        (mIdx i).2 ≠ (mIdx ⟨i.val + 1, hi⟩).2 := by
      intro i hi
      have hch := List.isChain_iff_getElem.mp hM.2.1
      exact hch i.val (by omega)
    have hm_sign : ∀ i : Fin k, if (mIdx i).2 then 0 < p (mIdx i).1 else 0 < q (mIdx i).1 := by
      intro i
      exact hM.2.2 (mIdx i) (List.get_mem _ _)
    -- Key sign property of `M`: for any `w` with `f w ≠ 0`, `w` has the sign of the interval it falls in!
    -- Define `c (j : Fin (k - 1)) : ℝ := ((mIdx ⟨j.val + 1, by omega⟩).1.val : ℝ) - 1 / 2`.
    let c (j : Fin (k - 1)) : ℝ := ((mIdx ⟨j.val + 1, by omega⟩).1.val : ℝ) - 1 / 2
    let Q : Polynomial ℝ := ∏ j : Fin (k - 1), (Polynomial.X - Polynomial.C (c j))
    have hQ_deg : Q.natDegree < d := by
      have hle : Q.natDegree ≤ ∑ _j : Fin (k - 1), (Polynomial.X - Polynomial.C (c _j)).natDegree :=
        Polynomial.natDegree_prod_le _ _
      have h1 : ∀ j : Fin (k - 1), (Polynomial.X - Polynomial.C (c j)).natDegree ≤ 1 := fun j =>
        (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
      have h2 : (∑ j : Fin (k - 1), (Polynomial.X - Polynomial.C (c j)).natDegree) ≤ k - 1 :=
        (Finset.sum_le_sum fun j _ => h1 j).trans (by simp)
      omega
    -- Sign parity of `mIdx i`: `(mIdx i).2 = ((i.val % 2 = 0) = (mIdx ⟨0, hk_pos⟩).2)`?
    -- Actually easier: `(-1)^i` times `(if (mIdx 0).2 then 1 else -1)` has the same sign as `f (mIdx i).1`!
    let s0 : ℝ := if (mIdx ⟨0, hk_pos⟩).2 then 1 else -1
    have hsgn_mIdx : ∀ i : Fin k,
        (if (mIdx i).2 then (1 : ℝ) else -1) = ((-1 : ℝ) ^ i.val) * s0 := by
      intro ⟨iv, hiv⟩
      induction iv with
      | zero => simp [s0]
      | succ r ih =>
        have hprev := ih (by omega)
        have hne := hm_alt ⟨r, by omega⟩ hiv
        cases h1 : (mIdx ⟨r, by omega⟩).2 <;> cases h2 : (mIdx ⟨r + 1, hiv⟩).2
        · exfalso; exact hne (h1.trans h2.symm)
        · simp [h1] at hprev; simp [pow_succ, ← hprev]
        · simp [h1] at hprev; simp [pow_succ, ← hprev]
        · exfalso; exact hne (h1.trans h2.symm)
    -- Show that for every `w : Fin (n + 1)`:
    -- `((-1)^(k - 1) * s0) * (f w * Q.eval w) ≥ 0`, and strictly `> 0` at `w = (mIdx 0).1`.
    have hsign_all : ∀ w : Fin (n + 1),
        0 ≤ (((-1 : ℝ) ^ (k - 1)) * s0) * (f w * Q.eval (w.val : ℝ)) := by
      intro w
      by_cases hfw : f w = 0
      · simp [hfw]
      · -- Since `f w ≠ 0`, either `0 < p w` (sign `true`) or `0 < q w` (sign `false`).
        let sw : Bool := decide (0 < p w)
        have hsw_val : if sw then 0 < p w else 0 < q w := by
          by_cases hp_pos : 0 < p w
          · simp [sw, hp_pos]
          · simp only [sw, decide_eq_false hp_pos, Bool.false_eq_true, ↓reduceIte]
            have hp0 : p w = 0 := le_antisymm (not_lt.mp hp_pos) (hp w)
            have hq_ne : q w ≠ 0 := by intro hq0; exact hfw (by simp [f, hp0, hq0])
            exact lt_of_le_of_ne (hq w) hq_ne.symm
        have hfw_sign : 0 < (if sw then (1 : ℝ) else -1) * f w := by
          by_cases h : sw = true
          · simp only [h, ↓reduceIte, one_mul]
            have hp_pos : 0 < p w := by simpa [h] using hsw_val
            have hq0 : q w = 0 := le_antisymm (not_lt.mp fun hq_pos => hdisj w ⟨hp_pos, hq_pos⟩) (hq w)
            simp [f, hq0, hp_pos]
          · simp only [h, ↓reduceIte]
            have hq_pos : 0 < q w := by simpa [h] using hsw_val
            have hp0 : p w = 0 := le_antisymm (not_lt.mp fun hp_pos => hdisj w ⟨hp_pos, hq_pos⟩) (hp w)
            simp [f, hp0, hq_pos]
        -- Helper: modifying entry `idx` of `M` to `(w, sw)` preserves `isAlt` if `w` sits in the right slot
        -- and has `sw = (mIdx idx).2`.
        -- First: `w ≥ (mIdx 0).1`.
        have hw_ge0 : (mIdx ⟨0, hk_pos⟩).1 ≤ w := by
          by_contra hlt0
          push Not at hlt0
          by_cases hsame : sw = (mIdx ⟨0, hk_pos⟩).2
          · -- Replace head of `M` by `(w, sw)`: strictly decreases `sumWt`!
            cases M with
            | nil => simp at hMlen; omega
            | cons hd tl =>
              let M' := (w, sw) :: tl
              have hM'_alt : isAlt M' := by
                refine ⟨?_, ?_, ?_⟩
                · rw [List.pairwise_cons]
                  refine ⟨fun b hb => hlt0.trans ((List.pairwise_cons.mp hM.1).1 b hb),
                    (List.pairwise_cons.mp hM.1).2⟩
                · cases tl with
                  | nil => exact List.isChain_singleton _
                  | cons hd2 tl2 =>
                    have hch := List.isChain_cons_cons.mp hM.2.1
                    rw [List.isChain_cons_cons]
                    refine ⟨?_, hch.2⟩
                    simpa [mIdx, hsame] using hch.1
                · intro x hx
                  rcases List.mem_cons.mp hx with rfl | htl
                  · exact hsw_val
                  · exact hM.2.2 x (List.mem_cons_of_mem _ htl)
              have hlen' : M'.length = k := by simpa [M'] using hMlen
              have hle := hM_min M' hM'_alt hlen'
              have hlt_wt : sumWt M' < sumWt (hd :: tl) := by
                simp only [sumWt, M', List.map_cons, List.sum_cons]
                have hhd : hd = mIdx ⟨0, hk_pos⟩ := rfl
                rw [hhd]
                exact Nat.add_lt_add_right hlt0 _
              omega
          · -- Prepend `(w, sw)` to `M`: strictly increases length!
            let M' := (w, sw) :: M
            have hM'_alt : isAlt M' := by
              refine ⟨?_, ?_, ?_⟩
              · rw [List.pairwise_cons]
                refine ⟨fun b hb => ?_, hM.1⟩
                obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hb
                exact hlt0.trans_le (if h0 : i.val = 0 then by
                  have : M.get i = mIdx ⟨0, hk_pos⟩ := congrArg M.get (Fin.ext (by simp [h0]))
                  rw [this]
                else (hm_strict ⟨0, hk_pos⟩ (i.cast hMlen) (by show 0 < i.val; omega)).le)
              · cases hMeq : M with
                | nil => simp [hMeq] at hMlen; omega
                | cons hd tl =>
                  dsimp [M']
                  rw [hMeq, List.isChain_cons_cons]
                  refine ⟨?_, by rw [← hMeq]; exact hM.2.1⟩
                  have hhd : hd = mIdx ⟨0, hk_pos⟩ := by simp [mIdx, hMeq]
                  rwa [hhd]
              · intro x hx
                rcases List.mem_cons.mp hx with rfl | htl
                · exact hsw_val
                · exact hM.2.2 x htl
            have hle := hLmax M' hM'_alt
            simp [M', hMlen, k] at hle
        -- Find the largest index `r : Fin k` such that `(mIdx r).1 ≤ w`.
        let S_le : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => (mIdx i).1 ≤ w)
        have hS_ne : S_le.Nonempty := ⟨⟨0, hk_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_ge0⟩⟩
        let r : Fin k := S_le.max' hS_ne
        have hr_le : (mIdx r).1 ≤ w := (Finset.mem_filter.mp (Finset.max'_mem S_le hS_ne)).2
        have hr_next : ∀ (hnext : r.val + 1 < k), w < (mIdx ⟨r.val + 1, hnext⟩).1 := by
          intro hnext
          by_contra hge
          push Not at hge
          have hmem : (⟨r.val + 1, hnext⟩ : Fin k) ∈ S_le :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩
          have hle := Finset.le_max' S_le ⟨r.val + 1, hnext⟩ hmem
          have : r.val + 1 ≤ r.val := hle
          omega
        -- Prove `sw = (mIdx r).2`!
        have hsw_eq : sw = (mIdx r).2 := by
          by_cases heq : (mIdx r).1 = w
          · have hr_sign := hm_sign r
            rw [heq] at hr_sign
            cases h1 : sw <;> cases h2 : (mIdx r).2
            · rfl
            · exfalso; rw [h1] at hsw_val; rw [h2] at hr_sign; exact hdisj w ⟨hr_sign, hsw_val⟩
            · exfalso; rw [h1] at hsw_val; rw [h2] at hr_sign; exact hdisj w ⟨hsw_val, hr_sign⟩
            · rfl
          · have hlt_r : (mIdx r).1 < w := lt_of_le_of_ne hr_le heq
            by_contra hne_s
            by_cases hlast : r.val + 1 < k
            · -- `w` lies strictly between `mIdx r` and `mIdx (r + 1)` and has sign `(mIdx (r + 1)).2`:
              -- replacing index `r + 1` of `M` by `(w, sw)` strictly decreases `sumWt`!
              have hlt_next : w < (mIdx ⟨r.val + 1, hlast⟩).1 := hr_next hlast
              have hsw_next : sw = (mIdx ⟨r.val + 1, hlast⟩).2 := by
                have halt := hm_alt r hlast
                cases h1 : sw <;> cases h2 : (mIdx r).2 <;> cases h3 : (mIdx ⟨r.val + 1, hlast⟩).2 <;>
                  simp_all
              let M' := M.set (r.val + 1) (w, sw)
              have hM'_len : M'.length = k := by simp [M', hMlen]
              have hM'_get : ∀ i : Fin k,
                  M'.get (i.cast hM'_len.symm) = if i.val = r.val + 1 then (w, sw) else mIdx i := by
                intro i
                simp only [M', List.get_eq_getElem, Fin.val_cast, List.getElem_set]
                by_cases hi : r.val + 1 = i.val
                · rw [ite_eq_left hi, ite_eq_left hi.symm]
                · rw [ite_eq_right hi, ite_eq_right (Ne.symm hi)]
                  rfl
              have hM'_alt : isAlt M' := by
                refine ⟨?_, ?_, ?_⟩
                · rw [List.pairwise_iff_get]
                  intro i j hij
                  let i' : Fin k := i.cast hM'_len
                  let j' : Fin k := j.cast hM'_len
                  have hij' : i' < j' := hij
                  have hgi : M'.get i = if i'.val = r.val + 1 then (w, sw) else mIdx i' := by
                    simpa [i'] using hM'_get i'
                  have hgj : M'.get j = if j'.val = r.val + 1 then (w, sw) else mIdx j' := by
                    simpa [j'] using hM'_get j'
                  rw [hgi, hgj]
                  split_ifs with hi hj hj
                  · omega
                  · exact hlt_next.trans (hm_strict ⟨r.val + 1, hlast⟩ j' (by show r.val + 1 < j'.val; omega))
                  · by_cases hir : i'.val = r.val
                    · have : mIdx i' = mIdx r := by congr 1; exact Fin.ext hir
                      rw [this]; exact hlt_r
                    · exact (hm_strict i' r (by show i'.val < r.val; omega)).trans hlt_r
                  · exact hm_strict i' j' hij'
                · rw [List.isChain_iff_getElem]
                  intro i hi
                  have hi' : i + 1 < k := by omega
                  have h1 := hM'_get ⟨i, by omega⟩
                  have h2 := hM'_get ⟨i + 1, hi'⟩
                  simp only [List.get_eq_getElem, Fin.val_cast] at h1 h2
                  rw [h1, h2]
                  split_ifs with h_a h_b h_b
                  · omega
                  · rw [hsw_next]
                    have hne : i + 1 = (r.val + 1) + 1 := by omega
                    have heq : (⟨i + 1, hi'⟩ : Fin k) = ⟨(r.val + 1) + 1, by omega⟩ := Fin.ext (by simp [hne])
                    rw [heq]
                    exact hm_alt ⟨r.val + 1, hlast⟩ (by show (r.val + 1) + 1 < k; omega)
                  · rw [hsw_next]
                    have heq : (⟨i + 1, hi'⟩ : Fin k) = ⟨r.val + 1, hlast⟩ := Fin.ext (by simp [h_b])
                    rw [← heq]
                    exact hm_alt ⟨i, by omega⟩ hi'
                  · exact hm_alt ⟨i, by omega⟩ hi'
                · intro x hx
                  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
                  have hgi : M'.get i = if (i.cast hM'_len).val = r.val + 1 then (w, sw) else mIdx (i.cast hM'_len) := by
                    simpa using hM'_get (i.cast hM'_len)
                  rw [hgi]
                  by_cases hcond : (i.cast hM'_len).val = r.val + 1
                  · rw [ite_eq_left hcond]; exact hsw_val
                  · rw [ite_eq_right hcond]; exact hm_sign _
              have hle := hM_min M' hM'_alt hM'_len
              have hsum_set_lt : ∀ (A : List (Fin (n + 1) × Bool)) (idx : ℕ) (hidx : idx < A.length)
                  (v : Fin (n + 1) × Bool), v.1.val < (A[idx]'hidx).1.val →
                  sumWt (A.set idx v) < sumWt A := by
                intro A
                induction A with
                | nil => intro idx hidx; simp at hidx
                | cons a t ih =>
                  intro idx hidx v hv
                  cases idx with
                  | zero =>
                    simp only [List.set_cons_zero, sumWt, List.map_cons, List.sum_cons]
                    simp only [List.getElem_cons_zero] at hv
                    omega
                  | succ j =>
                    simp only [List.set_cons_succ, sumWt, List.map_cons, List.sum_cons]
                    simp only [List.getElem_cons_succ] at hv
                    have hih := ih j (by simp at hidx; omega) v hv
                    unfold sumWt at hih
                    omega
              have hlt_wt : sumWt M' < sumWt M :=
                hsum_set_lt M (r.val + 1) (by omega) (w, sw) (by simpa [mIdx] using hlt_next)
              omega
            · -- `r` is the last index of `M`, and `sw ≠ (mIdx r).2`: appending `(w, sw)` increases length!
              have hr_last : r.val = k - 1 := by omega
              let M' := M ++ [(w, sw)]
              have hM'_alt : isAlt M' := by
                refine ⟨?_, ?_, ?_⟩
                · rw [List.pairwise_append]
                  refine ⟨hM.1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
                  rw [List.mem_singleton.mp hb]
                  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp ha
                  have hle_r : (M.get i).1 ≤ (mIdx r).1 := by
                    by_cases hir : i.val = r.val
                    · have : M.get i = mIdx r := congrArg M.get (Fin.ext (by simp [hir]))
                      rw [this]
                    · exact (hm_strict (i.cast hMlen) r (by show i.val < r.val; omega)).le
                  exact hle_r.trans_lt hlt_r
                · rw [List.isChain_iff_getElem]
                  intro i hi
                  have hM'_len : M'.length = k + 1 := by simp [M', hMlen]
                  by_cases hik : i + 1 < k
                  · have h1 : M'[i]'(by omega) = M[i]'(by omega) := List.getElem_append_left (by omega)
                    have h2 : M'[i + 1]'(by omega) = M[i + 1]'(by omega) := List.getElem_append_left (by omega)
                    rw [h1, h2]
                    exact (List.isChain_iff_getElem.mp hM.2.1) i (by omega)
                  · have hir : i = k - 1 := by omega
                    have h1 : M'[i]'(by omega) = mIdx r := by
                      rw [List.getElem_append_left (by omega)]
                      dsimp [mIdx]; simp [List.get_eq_getElem, hir, hr_last]
                    have h2 : M'[i + 1]'(by omega) = (w, sw) := by
                      have : i + 1 = M.length := by omega
                      simp [M', List.getElem_append_right (by omega : M.length ≤ i + 1), this]
                    rw [h1, h2]
                    exact Ne.symm hne_s
                · intro x hx
                  rcases List.mem_append.mp hx with h1 | h2
                  · exact hM.2.2 x h1
                  · rw [List.mem_singleton.mp h2]; exact hsw_val
              have hle := hLmax M' hM'_alt
              simp [M', hMlen, k] at hle
        -- Now compute the sign of `Q.eval (w.val : ℝ) = ∏ j : Fin (k - 1), (w - c j)`.
        -- For `j < r`: `c j = (mIdx (j + 1)).1 - 1/2 < (mIdx r).1 ≤ w`, so `w - c j > 0`.
        -- For `j ≥ r`: `w < (mIdx (r + 1)).1 ≤ (mIdx (j + 1)).1`, so `w ≤ (mIdx (j + 1)).1 - 1 < c j`, so `w - c j < 0`.
        -- There are `(k - 1) - r` negative factors, so `(-1)^((k - 1) - r) * Q.eval w > 0`!
        have hQ_sign : 0 < ((-1 : ℝ) ^ ((k - 1) - r.val)) * Q.eval (w.val : ℝ) := by
          have hevalQ : Q.eval (w.val : ℝ) = ∏ j : Fin (k - 1), ((w.val : ℝ) - c j) := by
            dsimp [Q]
            rw [Polynomial.eval_prod]
            refine Finset.prod_congr rfl fun j _ => by simp
          rw [hevalQ]
          have hcard : (Finset.univ.filter (fun j : Fin (k - 1) => r.val ≤ j.val)).card = (k - 1) - r.val := by
            have hbij : Finset.univ.filter (fun j : Fin (k - 1) => r.val ≤ j.val) =
                (Finset.Ico r.val (k - 1)).attach.image (fun x => ⟨x.1, (Finset.mem_Ico.mp x.2).2⟩) := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
              constructor
              · intro h; exact ⟨j.val, ⟨h, j.isLt⟩, rfl⟩
              · rintro ⟨a, ⟨ha1, ha2⟩, hja⟩; rw [← hja]; exact ha1
            rw [hbij, Finset.card_image_of_injective]
            · simp
            · intro a b hab
              apply Subtype.ext
              exact congrArg Fin.val hab
          have hprod_pos : 0 < ∏ j : Fin (k - 1),
              (if r.val ≤ j.val then -1 else 1) * ((w.val : ℝ) - c j) := by
            refine Finset.prod_pos fun j _ => ?_
            by_cases hj : r.val ≤ j.val
            · rw [ite_eq_left hj]
              have hnext : r.val + 1 < k := by omega
              have hwlt : w < (mIdx ⟨j.val + 1, by omega⟩).1 := by
                by_cases hjeq : r.val = j.val
                · have : (⟨j.val + 1, by omega⟩ : Fin k) = ⟨r.val + 1, hnext⟩ := Fin.ext (by simp [hjeq])
                  rw [this]; exact hr_next hnext
                · exact (hr_next hnext).trans (hm_strict ⟨r.val + 1, hnext⟩ ⟨j.val + 1, by omega⟩
                    (by show r.val + 1 < j.val + 1; omega))
              have hw_nat : w.val + 1 ≤ (mIdx ⟨j.val + 1, by omega⟩).1.val := hwlt
              have hw_r : (w.val : ℝ) + 1 ≤ ((mIdx ⟨j.val + 1, by omega⟩).1.val : ℝ) := by exact_mod_cast hw_nat
              dsimp [c]; linarith
            · rw [ite_eq_right hj]
              have hle : (mIdx ⟨j.val + 1, by omega⟩).1 ≤ w := by
                by_cases hjeq : j.val + 1 = r.val
                · have : (⟨j.val + 1, by omega⟩ : Fin k) = r := Fin.ext hjeq
                  rw [this]; exact hr_le
                · exact (hm_strict ⟨j.val + 1, by omega⟩ r (by simp [Fin.lt_def]; omega)).le.trans hr_le
              have hw_r : ((mIdx ⟨j.val + 1, by omega⟩).1.val : ℝ) ≤ (w.val : ℝ) := by exact_mod_cast hle
              dsimp [c]; linarith
          have hfac : (∏ j : Fin (k - 1), (if r.val ≤ j.val then (-1 : ℝ) else 1)) =
              (-1 : ℝ) ^ ((k - 1) - r.val) := by
            rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hcard]
          rw [Finset.prod_mul_distrib, hfac] at hprod_pos
          exact hprod_pos
        -- Combine signs: `((-1)^(k-1) * s0) * (f w * Q w) = ((-1)^((k-1) - r) * Q w) * ((if sw then 1 else -1) * f w) > 0`!
        have hcomb : (((-1 : ℝ) ^ (k - 1)) * s0) * (f w * Q.eval (w.val : ℝ)) =
            (((-1 : ℝ) ^ ((k - 1) - r.val)) * Q.eval (w.val : ℝ)) *
              ((if sw then (1 : ℝ) else -1) * f w) := by
          rw [hsw_eq, hsgn_mIdx r]
          have hpow : (-1 : ℝ) ^ (k - 1) = (-1 : ℝ) ^ ((k - 1) - r.val) * (-1 : ℝ) ^ r.val := by
            rw [← pow_add, Nat.sub_add_cancel (by omega)]
          rw [hpow]
          ring
        rw [hcomb]
        exact (mul_pos hQ_sign hfw_sign).le
    -- At `w₀ = (mIdx 0).1`, the term is strictly positive!
    have hstrict0 : 0 < (((-1 : ℝ) ^ (k - 1)) * s0) * (f (mIdx ⟨0, hk_pos⟩).1 * Q.eval ((mIdx ⟨0, hk_pos⟩).1.val : ℝ)) := by
      let w0 := (mIdx ⟨0, hk_pos⟩).1
      have h0sign := hm_sign ⟨0, hk_pos⟩
      have hfw0 : 0 < s0 * f w0 := by
        cases h : (mIdx ⟨0, hk_pos⟩).2
        · simp only [s0, h, ↓reduceIte]
          rw [h] at h0sign
          have hq_pos : 0 < q w0 := h0sign
          have hp0 : p w0 = 0 := le_antisymm (not_lt.mp fun hp_pos => hdisj w0 ⟨hp_pos, hq_pos⟩) (hp w0)
          simp [f, hp0, hq_pos]
        · simp only [s0, h, ↓reduceIte, one_mul]
          rw [h] at h0sign
          have hp_pos : 0 < p w0 := h0sign
          have hq0 : q w0 = 0 := le_antisymm (not_lt.mp fun hq_pos => hdisj w0 ⟨hp_pos, hq_pos⟩) (hq w0)
          simp [f, hq0, hp_pos]
      have hQ0 : 0 < ((-1 : ℝ) ^ (k - 1)) * Q.eval (w0.val : ℝ) := by
        have hevalQ : Q.eval (w0.val : ℝ) = ∏ j : Fin (k - 1), ((w0.val : ℝ) - c j) := by
          dsimp [Q]; rw [Polynomial.eval_prod]; refine Finset.prod_congr rfl fun j _ => by simp
        rw [hevalQ]
        have hprod_pos : 0 < ∏ j : Fin (k - 1), (-1 : ℝ) * ((w0.val : ℝ) - c j) := by
          refine Finset.prod_pos fun j _ => ?_
          have hlt : w0 < (mIdx ⟨j.val + 1, by omega⟩).1 := hm_strict ⟨0, hk_pos⟩ ⟨j.val + 1, by omega⟩ (by simp [Fin.lt_def])
          have hnat : w0.val + 1 ≤ (mIdx ⟨j.val + 1, by omega⟩).1.val := hlt
          have hr : (w0.val : ℝ) + 1 ≤ ((mIdx ⟨j.val + 1, by omega⟩).1.val : ℝ) := by exact_mod_cast hnat
          dsimp [c]; linarith
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hprod_pos
        exact hprod_pos
      have hrew : (((-1 : ℝ) ^ (k - 1)) * s0) * (f w0 * Q.eval (w0.val : ℝ)) =
          (((-1 : ℝ) ^ (k - 1)) * Q.eval (w0.val : ℝ)) * (s0 * f w0) := by ring
      rw [hrew]
      exact mul_pos hQ0 hfw0
    have hsum_pos : 0 < ∑ w : Fin (n + 1), (((-1 : ℝ) ^ (k - 1)) * s0) * (f w * Q.eval (w.val : ℝ)) :=
      Finset.sum_pos' (fun w _ => hsign_all w) ⟨(mIdx ⟨0, hk_pos⟩).1, Finset.mem_univ _, hstrict0⟩
    rw [← Finset.mul_sum, moment_poly_zero hf_mom Q hQ_deg, mul_zero] at hsum_pos
    exact lt_irrefl 0 hsum_pos
  -- Extract the first `d + 1` elements of `L` as `seq : Fin (d + 1) → Fin (n + 1)`.
  let seq : Fin (d + 1) → Fin (n + 1) := fun i => (L.get ⟨i.val, by omega⟩).1
  let b0 : Bool := (L.get ⟨0, by omega⟩).2
  refine ⟨b0, seq, ?_, ?_⟩
  · intro i j hij
    exact (List.pairwise_iff_get.mp hL.1) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
  · intro i
    have hbool : (L.get ⟨i.val, by omega⟩).2 = decide ((i.val % 2 = 0) = (b0 = true)) := by
      have hch := List.isChain_iff_getElem.mp hL.2.1
      obtain ⟨iv, hiv⟩ := i
      induction iv with
      | zero =>
        cases hb : b0
        · simp [hb]; exact hb
        · simp [hb]; exact hb
      | succ r ih =>
        have hprev := ih (by omega)
        have hne : (L.get ⟨r, by omega⟩).2 ≠ (L.get ⟨r + 1, by omega⟩).2 := hch r (by omega)
        have hpar_flip : (r % 2 = 0) ↔ ¬ ((r + 1) % 2 = 0) := by omega
        cases hb : b0 <;> cases h1 : (L.get ⟨r, by omega⟩).2 <;>
          cases h2 : (L.get ⟨r + 1, by omega⟩).2 <;>
          simp_all [hpar_flip]
    have hsign := hL.2.2 (L.get ⟨i.val, by omega⟩) (List.get_mem _ _)
    rw [hbool] at hsign
    by_cases hcond : (i.val % 2 = 0) = (b0 = true)
    · rw [ite_eq_left hcond]
      simpa [seq, hcond] using hsign
    · rw [ite_eq_right hcond]
      simpa [seq, hcond] using hsign

/-- **Lemma 3, Part 1 (Lower Bound):**
For any `ResiduePICode n (2 * t + 1) N a`, we have `t * N + a ≤ n`. -/
theorem lem_residue_part1_lower {n t N a : ℕ} (C : ResiduePICode n (2 * t + 1) N a) :
    t * N + a ≤ n := by
  obtain ⟨b0, seq, hmono, hsign⟩ := exists_alternating_support C.p C.q
    C.p_nonneg C.q_nonneg C.norm_x C.norm_y C.disjoint C.moments
  -- Gap lower bounds: if `u < v` with `u ∈ S₀, v ∈ S₁`, then `v - u ≥ a`;
  -- if `u ∈ S₁, v ∈ S₀`, then `v - u ≥ N - a`.
  have hgap01 : ∀ u v : Fin (n + 1), u < v → 0 < C.p u → 0 < C.q v → a ≤ v.val - u.val := by
    intro u v huv hp hq
    have hu := C.supp_x u ((C.p_pos_iff u).mp hp)
    have hv := C.supp_y v ((C.q_pos_iff v).mp hq)
    have hlt : u.val < v.val := huv
    have ha_lt := C.ha_lt
    have hr0 := C.hr0
    have hmod : (v.val - u.val) % N = a := by
      have h1 : (u.val + (v.val - u.val)) % N = (C.r0 + a) % N := by
        rw [Nat.add_sub_of_le hlt.le]; exact hv
      have h2 : (C.r0 + (v.val - u.val) % N) % N = (C.r0 + a) % N :=
        calc (C.r0 + (v.val - u.val) % N) % N
            = (u.val % N + (v.val - u.val) % N) % N := by rw [hu]
          _ = (u.val + (v.val - u.val)) % N := (Nat.add_mod _ _ _).symm
          _ = (C.r0 + a) % N := h1
      have hm_lt : (v.val - u.val) % N < N := Nat.mod_lt _ (by omega)
      have ha_ltN : a < N := by omega
      by_cases hA : C.r0 + (v.val - u.val) % N < N <;> by_cases hB : C.r0 + a < N
      · rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at h2; omega
      · have hB1 : N ≤ C.r0 + a := by omega
        have hB2 : C.r0 + a - N < N := by omega
        rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_sub_mod hB1, Nat.mod_eq_of_lt hB2] at h2; omega
      · have hA1 : N ≤ C.r0 + (v.val - u.val) % N := by omega
        have hA2 : C.r0 + (v.val - u.val) % N - N < N := by omega
        rw [Nat.mod_eq_sub_mod hA1, Nat.mod_eq_of_lt hA2, Nat.mod_eq_of_lt hB] at h2; omega
      · have hA1 : N ≤ C.r0 + (v.val - u.val) % N := by omega
        have hA2 : C.r0 + (v.val - u.val) % N - N < N := by omega
        have hB1 : N ≤ C.r0 + a := by omega
        have hB2 : C.r0 + a - N < N := by omega
        rw [Nat.mod_eq_sub_mod hA1, Nat.mod_eq_of_lt hA2,
          Nat.mod_eq_sub_mod hB1, Nat.mod_eq_of_lt hB2] at h2; omega
    have hle : (v.val - u.val) % N ≤ v.val - u.val := Nat.mod_le _ _
    omega
  have hgap10 : ∀ u v : Fin (n + 1), u < v → 0 < C.q u → 0 < C.p v → N - a ≤ v.val - u.val := by
    intro u v huv hq hp
    have hu := C.supp_y u ((C.q_pos_iff u).mp hq)
    have hv := C.supp_x v ((C.p_pos_iff v).mp hp)
    have hlt : u.val < v.val := huv
    have ha_lt := C.ha_lt
    have hr0 := C.hr0
    have hmod : (v.val - u.val) % N = N - a := by
      have h1 : (u.val + (v.val - u.val)) % N = C.r0 % N := by
        rw [Nat.add_sub_of_le hlt.le, hv, Nat.mod_eq_of_lt C.hr0]
      have h2 : ((C.r0 + a) % N + (v.val - u.val) % N) % N = C.r0 := by
        rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← hu, ← Nat.add_mod, h1, Nat.mod_eq_of_lt C.hr0]
      have h3 : (C.r0 + (a + (v.val - u.val) % N)) % N = C.r0 := by
        have : (C.r0 + (a + (v.val - u.val) % N)) % N = ((C.r0 + a) % N + (v.val - u.val) % N) % N := by
          rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [this, h2]
      have hm_lt : (v.val - u.val) % N < N := Nat.mod_lt _ (by omega)
      have ha_pos := C.ha_pos
      have hsum_mod : (a + (v.val - u.val) % N) % N = 0 := by
        have h4 : (C.r0 + (a + (v.val - u.val) % N) % N) % N = C.r0 := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h3
        have hltm : (a + (v.val - u.val) % N) % N < N := Nat.mod_lt _ (by omega)
        by_cases hA : C.r0 + (a + (v.val - u.val) % N) % N < N
        · rw [Nat.mod_eq_of_lt hA] at h4; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h4; omega
      by_cases hB : a + (v.val - u.val) % N < N
      · rw [Nat.mod_eq_of_lt hB] at hsum_mod; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hsum_mod; omega
    have hle : (v.val - u.val) % N ≤ v.val - u.val := Nat.mod_le _ _
    omega
  -- Sum the `2 * t + 1` consecutive gaps: `seq (2t + 1) - seq 0 = ∑_{j=0}^{2t} (seq (j+1) - seq j)`.
  have hpair : ∀ j : ℕ, (hj : 2 * j + 2 ≤ 2 * t + 1) →
      N ≤ (seq ⟨2 * j + 2, by omega⟩).val - (seq ⟨2 * j, by omega⟩).val := by
    intro j hj
    have h01 := hmono (show (⟨2 * j, by omega⟩ : Fin (2 * t + 2)) < ⟨2 * j + 1, by omega⟩ by simp [Fin.lt_def])
    have h12 := hmono (show (⟨2 * j + 1, by omega⟩ : Fin (2 * t + 2)) < ⟨2 * j + 2, by omega⟩ by simp [Fin.lt_def])
    have hs0 := hsign ⟨2 * j, by omega⟩
    have hs1 := hsign ⟨2 * j + 1, by omega⟩
    have hs2 := hsign ⟨2 * j + 2, by omega⟩
    have hev0 : (2 * j) % 2 = 0 := by omega
    have hod1 : ¬ ((2 * j + 1) % 2 = 0) := by omega
    have hev2 : (2 * j + 2) % 2 = 0 := by omega
    cases b0
    · simp only [hev0, hod1, hev2, decide_true, decide_false, Bool.true_eq_false, ↓reduceIte] at hs0 hs1 hs2
      have g1 := hgap10 _ _ h01 hs0 hs1
      have g2 := hgap01 _ _ h12 hs1 hs2
      have hle01 : (seq ⟨2 * j, by omega⟩).val ≤ (seq ⟨2 * j + 1, by omega⟩).val := h01.le
      have hle12 : (seq ⟨2 * j + 1, by omega⟩).val ≤ (seq ⟨2 * j + 2, by omega⟩).val := h12.le
      omega
    · simp only [hev0, hod1, hev2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hs0 hs1 hs2
      have g1 := hgap01 _ _ h01 hs0 hs1
      have g2 := hgap10 _ _ h12 hs1 hs2
      have hle01 : (seq ⟨2 * j, by omega⟩).val ≤ (seq ⟨2 * j + 1, by omega⟩).val := h01.le
      have hle12 : (seq ⟨2 * j + 1, by omega⟩).val ≤ (seq ⟨2 * j + 2, by omega⟩).val := h12.le
      omega
  have hind : ∀ (m : ℕ) (hm : m ≤ t), m * N ≤ (seq ⟨2 * m, by omega⟩).val - (seq ⟨0, by omega⟩).val := by
    intro m hm
    induction m with
    | zero => simp
    | succ r ih =>
      have h1 := ih (by omega)
      have h2 := hpair r (by omega)
      have hle1 : (seq ⟨0, by omega⟩).val ≤ (seq ⟨2 * r, by omega⟩).val :=
        hmono.monotone (show (⟨0, by omega⟩ : Fin (2 * t + 2)) ≤ ⟨2 * r, by omega⟩ by simp)
      have hle2 : (seq ⟨2 * r, by omega⟩).val ≤ (seq ⟨2 * r + 2, by omega⟩).val :=
        hmono.monotone (show (⟨2 * r, by omega⟩ : Fin (2 * t + 2)) ≤ ⟨2 * r + 2, by omega⟩ by simp)
      have hmul_eq : (r + 1) * N = r * N + N := by ring
      have hseq_eq : seq ⟨2 * (r + 1), by omega⟩ = seq ⟨2 * r + 2, by omega⟩ :=
        congrArg seq (Fin.ext (by simp; omega))
      rw [hmul_eq, hseq_eq]
      omega
  have hlast_gap : a ≤ (seq ⟨2 * t + 1, by omega⟩).val - (seq ⟨2 * t, by omega⟩).val := by
    have hlt := hmono (show (⟨2 * t, by omega⟩ : Fin (2 * t + 2)) < ⟨2 * t + 1, by omega⟩ by simp [Fin.lt_def])
    have hs0 := hsign ⟨2 * t, by omega⟩
    have hs1 := hsign ⟨2 * t + 1, by omega⟩
    have hev : (2 * t) % 2 = 0 := by omega
    have hod : ¬ ((2 * t + 1) % 2 = 0) := by omega
    cases b0
    · simp only [hev, hod, decide_true, decide_false, Bool.true_eq_false, ↓reduceIte] at hs0 hs1
      have g := hgap10 _ _ hlt hs0 hs1
      have : a < N - a := by have := C.ha_lt; omega
      omega
    · simp only [hev, hod, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hs0 hs1
      exact hgap01 _ _ hlt hs0 hs1
  have htN := hind t le_rfl
  have hle1 : (seq ⟨0, by omega⟩).val ≤ (seq ⟨2 * t, by omega⟩).val :=
    hmono.monotone (show (⟨0, by omega⟩ : Fin (2 * t + 2)) ≤ ⟨2 * t, by omega⟩ by simp [Fin.le_def])
  have hle2 : (seq ⟨2 * t, by omega⟩).val ≤ (seq ⟨2 * t + 1, by omega⟩).val :=
    hmono.monotone (show (⟨2 * t, by omega⟩ : Fin (2 * t + 2)) ≤ ⟨2 * t + 1, by omega⟩ by simp [Fin.le_def])
  have hle_n : (seq ⟨2 * t + 1, by omega⟩).val ≤ n := Nat.le_of_lt_succ (seq ⟨2 * t + 1, by omega⟩).isLt
  omega

/-- **Lemma 3, Part 2 (Zero-Overlap Lower Bound):**
If `a < 2 * t + 1` and `p_w * q_{w+a} = 0` for all `w` with `w + a ≤ n`, then
`(2 * t + 1) * N - a ≤ n`. -/
theorem lem_residue_part2_zero_overlap {n t N a : ℕ} (C : ResiduePICode n (2 * t + 1) N a)
    (hzero : ∀ w : Fin (n + 1), (hw : w.val + a ≤ n) → C.p w * C.q ⟨w.val + a, by omega⟩ = 0) :
    (2 * t + 1) * N - a ≤ n := by
  obtain ⟨b0, seq, hmono, hsign⟩ := exists_alternating_support C.p C.q
    C.p_nonneg C.q_nonneg C.norm_x C.norm_y C.disjoint C.moments
  have hgap01 : ∀ u v : Fin (n + 1), u < v → 0 < C.p u → 0 < C.q v → N + a ≤ v.val - u.val := by
    intro u v huv hp hq
    have hu := C.supp_x u ((C.p_pos_iff u).mp hp)
    have hv := C.supp_y v ((C.q_pos_iff v).mp hq)
    have hlt : u.val < v.val := huv
    have ha_lt := C.ha_lt
    have hr0 := C.hr0
    have hmod : (v.val - u.val) % N = a := by
      have h1 : (u.val + (v.val - u.val)) % N = (C.r0 + a) % N := by
        rw [Nat.add_sub_of_le hlt.le]; exact hv
      have h2 : (C.r0 + (v.val - u.val) % N) % N = (C.r0 + a) % N :=
        calc (C.r0 + (v.val - u.val) % N) % N
            = (u.val % N + (v.val - u.val) % N) % N := by rw [hu]
          _ = (u.val + (v.val - u.val)) % N := (Nat.add_mod _ _ _).symm
          _ = (C.r0 + a) % N := h1
      have hm_lt : (v.val - u.val) % N < N := Nat.mod_lt _ (by omega)
      have ha_ltN : a < N := by omega
      by_cases hA : C.r0 + (v.val - u.val) % N < N <;> by_cases hB : C.r0 + a < N
      · rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_of_lt hB] at h2; omega
      · have hB1 : N ≤ C.r0 + a := by omega
        have hB2 : C.r0 + a - N < N := by omega
        rw [Nat.mod_eq_of_lt hA, Nat.mod_eq_sub_mod hB1, Nat.mod_eq_of_lt hB2] at h2; omega
      · have hA1 : N ≤ C.r0 + (v.val - u.val) % N := by omega
        have hA2 : C.r0 + (v.val - u.val) % N - N < N := by omega
        rw [Nat.mod_eq_sub_mod hA1, Nat.mod_eq_of_lt hA2, Nat.mod_eq_of_lt hB] at h2; omega
      · have hA1 : N ≤ C.r0 + (v.val - u.val) % N := by omega
        have hA2 : C.r0 + (v.val - u.val) % N - N < N := by omega
        have hB1 : N ≤ C.r0 + a := by omega
        have hB2 : C.r0 + a - N < N := by omega
        rw [Nat.mod_eq_sub_mod hA1, Nat.mod_eq_of_lt hA2,
          Nat.mod_eq_sub_mod hB1, Nat.mod_eq_of_lt hB2] at h2; omega
    have hne : v.val - u.val ≠ a := by
      intro heq
      have hwa : u.val + a ≤ n := by
        have := Nat.le_of_lt_succ v.isLt; omega
      have hveq : v = ⟨u.val + a, by omega⟩ := Fin.ext (by simp; omega)
      have hz := hzero u hwa
      rw [← hveq] at hz
      nlinarith
    have hdiv := Nat.div_add_mod (v.val - u.val) N
    rw [hmod] at hdiv
    have hq_pos : 1 ≤ (v.val - u.val) / N := by
      refine Nat.one_le_iff_ne_zero.mpr fun h0 => ?_
      rw [h0, mul_zero, zero_add] at hdiv
      exact hne hdiv.symm
    have hNle : N ≤ N * ((v.val - u.val) / N) := Nat.le_mul_of_pos_right N hq_pos
    omega
  have hgap10 : ∀ u v : Fin (n + 1), u < v → 0 < C.q u → 0 < C.p v → N - a ≤ v.val - u.val := by
    intro u v huv hq hp
    have hu := C.supp_y u ((C.q_pos_iff u).mp hq)
    have hv := C.supp_x v ((C.p_pos_iff v).mp hp)
    have hlt : u.val < v.val := huv
    have ha_lt := C.ha_lt
    have hr0 := C.hr0
    have hmod : (v.val - u.val) % N = N - a := by
      have h1 : (u.val + (v.val - u.val)) % N = C.r0 % N := by
        rw [Nat.add_sub_of_le hlt.le, hv, Nat.mod_eq_of_lt C.hr0]
      have h2 : ((C.r0 + a) % N + (v.val - u.val) % N) % N = C.r0 := by
        rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← hu, ← Nat.add_mod, h1, Nat.mod_eq_of_lt C.hr0]
      have h3 : (C.r0 + (a + (v.val - u.val) % N)) % N = C.r0 := by
        have : (C.r0 + (a + (v.val - u.val) % N)) % N = ((C.r0 + a) % N + (v.val - u.val) % N) % N := by
          rw [← Nat.add_assoc, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [this, h2]
      have hm_lt : (v.val - u.val) % N < N := Nat.mod_lt _ (by omega)
      have ha_pos := C.ha_pos
      have hsum_mod : (a + (v.val - u.val) % N) % N = 0 := by
        have h4 : (C.r0 + (a + (v.val - u.val) % N) % N) % N = C.r0 := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h3
        have hltm : (a + (v.val - u.val) % N) % N < N := Nat.mod_lt _ (by omega)
        by_cases hA : C.r0 + (a + (v.val - u.val) % N) % N < N
        · rw [Nat.mod_eq_of_lt hA] at h4; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h4; omega
      by_cases hB : a + (v.val - u.val) % N < N
      · rw [Nat.mod_eq_of_lt hB] at hsum_mod; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hsum_mod; omega
    have hle : (v.val - u.val) % N ≤ v.val - u.val := Nat.mod_le _ _
    omega
  have hpair : ∀ j : ℕ, (hj : 2 * j + 2 ≤ 2 * t + 1) →
      2 * N ≤ (seq ⟨2 * j + 2, by omega⟩).val - (seq ⟨2 * j, by omega⟩).val := by
    intro j hj
    have h01 := hmono (show (⟨2 * j, by omega⟩ : Fin (2 * t + 2)) < ⟨2 * j + 1, by omega⟩ by simp [Fin.lt_def])
    have h12 := hmono (show (⟨2 * j + 1, by omega⟩ : Fin (2 * t + 2)) < ⟨2 * j + 2, by omega⟩ by simp [Fin.lt_def])
    have hs0 := hsign ⟨2 * j, by omega⟩
    have hs1 := hsign ⟨2 * j + 1, by omega⟩
    have hs2 := hsign ⟨2 * j + 2, by omega⟩
    have hev0 : (2 * j) % 2 = 0 := by omega
    have hod1 : ¬ ((2 * j + 1) % 2 = 0) := by omega
    have hev2 : (2 * j + 2) % 2 = 0 := by omega
    have haN : a < N := by have := C.ha_lt; omega
    cases b0
    · simp only [hev0, hod1, hev2, decide_true, decide_false, Bool.true_eq_false, ↓reduceIte] at hs0 hs1 hs2
      have g1 := hgap10 _ _ h01 hs0 hs1
      have g2 := hgap01 _ _ h12 hs1 hs2
      have hle01 : (seq ⟨2 * j, by omega⟩).val ≤ (seq ⟨2 * j + 1, by omega⟩).val := h01.le
      have hle12 : (seq ⟨2 * j + 1, by omega⟩).val ≤ (seq ⟨2 * j + 2, by omega⟩).val := h12.le
      omega
    · simp only [hev0, hod1, hev2, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hs0 hs1 hs2
      have g1 := hgap01 _ _ h01 hs0 hs1
      have g2 := hgap10 _ _ h12 hs1 hs2
      have hle01 : (seq ⟨2 * j, by omega⟩).val ≤ (seq ⟨2 * j + 1, by omega⟩).val := h01.le
      have hle12 : (seq ⟨2 * j + 1, by omega⟩).val ≤ (seq ⟨2 * j + 2, by omega⟩).val := h12.le
      omega
  have hind : ∀ (m : ℕ) (hm : m ≤ t), 2 * m * N ≤ (seq ⟨2 * m, by omega⟩).val - (seq ⟨0, by omega⟩).val := by
    intro m hm
    induction m with
    | zero => simp
    | succ r ih =>
      have h1 := ih (by omega)
      have h2 := hpair r (by omega)
      have hle1 : (seq ⟨0, by omega⟩).val ≤ (seq ⟨2 * r, by omega⟩).val :=
        hmono.monotone (show (⟨0, by omega⟩ : Fin (2 * t + 2)) ≤ ⟨2 * r, by omega⟩ by simp)
      have hle2 : (seq ⟨2 * r, by omega⟩).val ≤ (seq ⟨2 * r + 2, by omega⟩).val :=
        hmono.monotone (show (⟨2 * r, by omega⟩ : Fin (2 * t + 2)) ≤ ⟨2 * r + 2, by omega⟩ by simp)
      have hmul_eq : 2 * (r + 1) * N = 2 * r * N + 2 * N := by ring
      have hseq_eq : seq ⟨2 * (r + 1), by omega⟩ = seq ⟨2 * r + 2, by omega⟩ :=
        congrArg seq (Fin.ext (by simp; omega))
      rw [hmul_eq, hseq_eq]
      omega
  have hlast_gap : N - a ≤ (seq ⟨2 * t + 1, by omega⟩).val - (seq ⟨2 * t, by omega⟩).val := by
    have hlt := hmono (show (⟨2 * t, by omega⟩ : Fin (2 * t + 2)) < ⟨2 * t + 1, by omega⟩ by simp [Fin.lt_def])
    have hs0 := hsign ⟨2 * t, by omega⟩
    have hs1 := hsign ⟨2 * t + 1, by omega⟩
    have hev : (2 * t) % 2 = 0 := by omega
    have hod : ¬ ((2 * t + 1) % 2 = 0) := by omega
    cases b0
    · simp only [hev, hod, decide_true, decide_false, Bool.true_eq_false, ↓reduceIte] at hs0 hs1
      exact hgap10 _ _ hlt hs0 hs1
    · simp only [hev, hod, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hs0 hs1
      have g := hgap01 _ _ hlt hs0 hs1
      omega
  have h2tN := hind t le_rfl
  have hle1 : (seq ⟨0, by omega⟩).val ≤ (seq ⟨2 * t, by omega⟩).val :=
    hmono.monotone (show (⟨0, by omega⟩ : Fin (2 * t + 2)) ≤ ⟨2 * t, by omega⟩ by simp [Fin.le_def])
  have hle2 : (seq ⟨2 * t, by omega⟩).val ≤ (seq ⟨2 * t + 1, by omega⟩).val :=
    hmono.monotone (show (⟨2 * t, by omega⟩ : Fin (2 * t + 2)) ≤ ⟨2 * t + 1, by omega⟩ by simp [Fin.le_def])
  have hle_n : (seq ⟨2 * t + 1, by omega⟩).val ≤ n := Nat.le_of_lt_succ (seq ⟨2 * t + 1, by omega⟩).isLt
  have haN : a < N := by have := C.ha_lt; omega
  have hgoal : (2 * t + 1) * N - a = 2 * t * N + (N - a) := by
    rw [add_mul, one_mul]; omega
  omega

/-- **Lemma 3, Part 3 (Nonzero-Overlap Vandermonde Lower Bound):**
If `a < d` and there exists `w₀` with `w₀ + a ≤ n` and `p_{w₀} q_{w₀ + a} > 0`, then
`S_overlap := {w : Fin (n + 1) | ∃ hw : w.val + a ≤ n, 0 < C.p w * C.q ⟨w.val + a, ...⟩}`
has cardinality `≥ d - a + 1`, and consequently `N * (d - a) + a ≤ n`. -/
theorem lem_residue_part3_nonzero_overlap {n d N a : ℕ} (C : ResiduePICode n d N a)
    (ha_lt_d : a < d)
    (hnonempty : ∃ w₀ : Fin (n + 1), ∃ hw : w₀.val + a ≤ n,
      0 < C.p w₀ * C.q ⟨w₀.val + a, by omega⟩) :
    let S_ov : Finset (Fin (n + 1)) :=
      Finset.univ.filter fun w : Fin (n + 1) =>
        if hw : w.val + a ≤ n then 0 < C.p w * C.q ⟨w.val + a, by omega⟩ else False
    d - a + 1 ≤ S_ov.card ∧ N * (d - a) + a ≤ n := by
  classical
  intro S_ov
  let z : Fin (n + 1) → ℂ := fun w =>
    if hw : w.val + a ≤ n then
      star (C.y ⟨w.val + a, by omega⟩) * C.x w * (shiftElem n w.val a : ℂ)
    else 0
  have hz_ne_iff : ∀ w : Fin (n + 1), z w ≠ 0 ↔ w ∈ S_ov := by
    intro w
    simp only [S_ov, Finset.mem_filter, Finset.mem_univ, true_and, z]
    split_ifs with hw
    · have hL : (shiftElem n w.val a : ℂ) ≠ 0 := by exact_mod_cast (shiftElem_pos hw).ne'
      constructor
      · intro hne
        have hy : C.y ⟨w.val + a, by omega⟩ ≠ 0 := by
          intro h0; exact hne (by simp [h0])
        have hx : C.x w ≠ 0 := by
          intro h0; exact hne (by simp [h0])
        exact mul_pos ((C.p_pos_iff w).mpr hx) ((C.q_pos_iff _).mpr hy)
      · intro hpos
        have hp : 0 < C.p w := by
          by_contra hle; push Not at hle
          have : C.p w = 0 := le_antisymm hle (C.p_nonneg w)
          rw [this, zero_mul] at hpos; exact lt_irrefl 0 hpos
        have hq : 0 < C.q ⟨w.val + a, by omega⟩ := by
          by_contra hle; push Not at hle
          have : C.q ⟨w.val + a, by omega⟩ = 0 := le_antisymm hle (C.q_nonneg _)
          rw [this, mul_zero] at hpos; exact lt_irrefl 0 hpos
        have hx : C.x w ≠ 0 := (C.p_pos_iff w).mp hp
        have hy : star (C.y ⟨w.val + a, by omega⟩) ≠ 0 := by
          intro h0; exact ((C.q_pos_iff _).mp hq) (star_eq_zero.mp h0)
        exact mul_ne_zero (mul_ne_zero hy hx) hL
    · simp
  have hS_ne : S_ov.Nonempty := by
    obtain ⟨w₀, hw₀, hpos⟩ := hnonempty
    exact ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [dite_eq_left hw₀]; exact hpos⟩⟩
  -- Step 1: `d - a + 1 ≤ S_ov.card` via Lagrange interpolation polynomial!
  -- If `S_ov.card ≤ d - a`, pick `w₀ ∈ S_ov` and form `Q(t) = ∏_{v ∈ S_ov.erase w₀} (t - v)`.
  -- Then `deg(Q) = S_ov.card - 1 ≤ d - a - 1`, so `∑_{w ∈ S_ov} z w * Q(w) = 0`,
  -- yet `∑_{w ∈ S_ov} z w * Q(w) = z w₀ * ∏_{v ≠ w₀} (w₀ - v) ≠ 0`, contradiction!
  have hcard : d - a + 1 ≤ S_ov.card := by
    by_contra hlt
    push Not at hlt
    obtain ⟨w₀, hw₀⟩ := hS_ne
    let Q : Polynomial ℂ := ∏ v ∈ S_ov.erase w₀, (Polynomial.X - Polynomial.C ((v.val : ℝ) : ℂ))
    have hQ_deg : Q.natDegree < d - a := by
      have h1 : Q.natDegree ≤ ∑ v ∈ S_ov.erase w₀, (Polynomial.X - Polynomial.C ((v.val : ℝ) : ℂ)).natDegree :=
        Polynomial.natDegree_prod_le _ _
      have h2 : ∑ v ∈ S_ov.erase w₀, (Polynomial.X - Polynomial.C ((v.val : ℝ) : ℂ)).natDegree ≤
          (S_ov.erase w₀).card :=
        (Finset.sum_le_sum fun v _ =>
          (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))).trans (by simp)
      have h3 : (S_ov.erase w₀).card = S_ov.card - 1 := Finset.card_erase_of_mem hw₀
      have h4 : 1 ≤ S_ov.card := Finset.card_pos.mpr ⟨w₀, hw₀⟩
      omega
    have hsum_zero : ∑ w : Fin (n + 1), z w * Q.eval ((w.val : ℝ) : ℂ) = 0 := by
      have heval : ∀ t : ℂ, Q.eval t = ∑ r ∈ Finset.range (d - a), Q.coeff r * t ^ r := fun t =>
        Polynomial.eval_eq_sum_range' hQ_deg t
      simp_rw [heval, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun r hr => ?_
      have hrlt : r < d - a := Finset.mem_range.mp hr
      have hshift := C.shift_xy a r C.ha_pos (by omega)
      have hrew : (∑ w : Fin (n + 1), z w * (Q.coeff r * ((w.val : ℝ) : ℂ) ^ r)) =
          Q.coeff r * ∑ w : Fin (n + 1),
            (if h : w.val + a ≤ n then
              star (C.y ⟨w.val + a, by omega⟩) * C.x w * (shiftElem n w.val a : ℂ) * ((w.val : ℝ) : ℂ) ^ r
            else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        dsimp [z]
        split_ifs <;> ring
      rw [hrew, hshift, mul_zero]
    have hsum_single : ∑ w : Fin (n + 1), z w * Q.eval ((w.val : ℝ) : ℂ) =
        z w₀ * Q.eval ((w₀.val : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single w₀]
      · intro w _ hne
        by_cases hw : w ∈ S_ov
        · have hmem : w ∈ S_ov.erase w₀ := Finset.mem_erase.mpr ⟨hne, hw⟩
          have hQ0 : Q.eval ((w.val : ℝ) : ℂ) = 0 := by
            dsimp [Q]
            rw [Polynomial.eval_prod]
            exact Finset.prod_eq_zero hmem (by simp)
          rw [hQ0, mul_zero]
        · have hz0 : z w = 0 := not_not.mp fun h => hw ((hz_ne_iff w).mp h)
          rw [hz0, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsum_single] at hsum_zero
    have hz0 : z w₀ ≠ 0 := (hz_ne_iff w₀).mpr hw₀
    have hQ0 : Q.eval ((w₀.val : ℝ) : ℂ) ≠ 0 := by
      dsimp [Q]
      rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun v hv => ?_
      have hne : v ≠ w₀ := (Finset.mem_erase.mp hv).1
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      intro hsub
      have hcast : ((w₀.val : ℝ) : ℂ) = ((v.val : ℝ) : ℂ) := sub_eq_zero.mp hsub
      have hval : w₀.val = v.val := by exact_mod_cast hcast
      exact hne (Fin.ext hval.symm)
    exact mul_ne_zero hz0 hQ0 hsum_zero
  -- Step 2: All elements of `S_ov` are `≡ r0 (mod N)` and satisfy `w + a ≤ n`, so `N * (d - a) + a ≤ n`.
  refine ⟨hcard, ?_⟩
  let wmax := S_ov.max' hS_ne
  let wmin := S_ov.min' hS_ne
  have hmax_mem : wmax ∈ S_ov := Finset.max'_mem S_ov hS_ne
  have hmax_le : wmax.val + a ≤ n := by
    have hm := (Finset.mem_filter.mp hmax_mem).2
    by_contra h
    rw [dite_eq_right h] at hm
    exact hm
  -- Map `S_ov` injectively into `Finset.Icc (wmin.val / N) (wmax.val / N)` via `w ↦ w.val / N`.
  have hmod_eq : ∀ w ∈ S_ov, w.val % N = C.r0 := by
    intro w hw
    have hzw : z w ≠ 0 := (hz_ne_iff w).mpr hw
    have hx : C.x w ≠ 0 := by
      dsimp [z] at hzw
      split_ifs at hzw with h
      · intro h0; exact hzw (by simp [h0])
      · exact (hzw rfl).elim
    exact C.supp_x w hx
  have hinj : Set.InjOn (fun w : Fin (n + 1) => w.val / N) (S_ov : Set (Fin (n + 1))) := by
    intro u hu v hv heq
    have hu_mod := hmod_eq u hu
    have hv_mod := hmod_eq v hv
    have hu_div := Nat.div_add_mod u.val N
    have hv_div := Nat.div_add_mod v.val N
    have hqeq : u.val / N = v.val / N := heq
    apply Fin.ext
    rw [← hu_div, ← hv_div, hqeq, hu_mod, hv_mod]
  have hsub : S_ov.image (fun w : Fin (n + 1) => w.val / N) ⊆ Finset.Icc (wmin.val / N) (wmax.val / N) := by
    intro q hq
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_Icc.mpr ⟨Nat.div_le_div_right (Finset.min'_le S_ov w hw),
      Nat.div_le_div_right (Finset.le_max' S_ov w hw)⟩
  have hmin_le_max : wmin.val ≤ wmax.val := Finset.min'_le S_ov wmax hmax_mem
  have hq_le : wmin.val / N ≤ wmax.val / N := Nat.div_le_div_right hmin_le_max
  have hcard_le : S_ov.card ≤ wmax.val / N - wmin.val / N + 1 := by
    calc S_ov.card = (S_ov.image (fun w : Fin (n + 1) => w.val / N)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc (wmin.val / N) (wmax.val / N)).card := Finset.card_le_card hsub
      _ = wmax.val / N + 1 - wmin.val / N := Nat.card_Icc _ _
      _ = wmax.val / N - wmin.val / N + 1 := by omega
  have hq_diff : d - a ≤ wmax.val / N - wmin.val / N := by omega
  have hdiv_max := Nat.div_add_mod wmax.val N
  have hdiv_min := Nat.div_add_mod wmin.val N
  have hmod_max := hmod_eq wmax hmax_mem
  have hmod_min := hmod_eq wmin (Finset.min'_mem S_ov hS_ne)
  have hmul_le : N * (d - a) ≤ N * (wmax.val / N - wmin.val / N) := Nat.mul_le_mul_left N hq_diff
  have hspan : N * (wmax.val / N - wmin.val / N) = wmax.val - wmin.val := by
    rw [Nat.mul_sub_left_distrib]
    omega
  omega

/-- **Lemma 3, Part 1 (Attainment via Explicit `(d + 1)`-Node Lagrange Interpolation Code):**
Whenever `a ≥ d = 2t + 1` and `2a < N`, there exists an explicit `ResiduePICode (t * N + a) (2 * t + 1) N a`
supported on the `2t + 2` nodes `{0, a, N, N+a, ..., tN, tN+a}` with reciprocal Lagrange weights
`p_w ∝ 1 / ∏_{v ≠ w} |w - v|`. -/
theorem lem_residue_part1_lagrange {t N a : ℕ} (ht : 1 ≤ t) (ha_ge : 2 * t + 1 ≤ a) (ha_lt : 2 * a < N) :
    Nonempty (ResiduePICode (t * N + a) (2 * t + 1) N a) := by
  let n : ℕ := t * N + a
  let d : ℕ := 2 * t + 1
  -- The `d + 1 = 2t + 2` nodes: `node (2k) = k * N`, `node (2k + 1) = k * N + a`.
  let node : Fin (2 * t + 2) → ℕ := fun i => (i.val / 2) * N + (i.val % 2) * a
  have hnode_le : ∀ i : Fin (2 * t + 2), node i ≤ n := by
    intro i
    dsimp [node, n]
    have h1 : i.val / 2 ≤ t := by omega
    have h2 : i.val % 2 ≤ 1 := by omega
    have h3 : (i.val / 2) * N ≤ t * N := Nat.mul_le_mul_right N h1
    have h4 : (i.val % 2) * a ≤ a := by
      rcases Nat.mod_two_eq_zero_or_one i.val with h | h <;> simp [h]
    omega
  have hnode_strict : StrictMono node := by
    intro i j hij
    dsimp [node]
    by_cases hq : i.val / 2 = j.val / 2
    · have : i.val % 2 = 0 ∧ j.val % 2 = 1 := by omega
      rw [hq, this.1, this.2]; omega
    · have hlt : i.val / 2 + 1 ≤ j.val / 2 := by omega
      have hmul : (i.val / 2 + 1) * N ≤ (j.val / 2) * N := Nat.mul_le_mul_right N hlt
      have hmod : (i.val % 2) * a ≤ a := by
        rcases Nat.mod_two_eq_zero_or_one i.val with h | h <;> simp [h]
      have haN : a < N := by omega
      have hexp : (i.val / 2 + 1) * N = (i.val / 2) * N + N := by ring
      omega
  -- Pairwise gap between distinct nodes is at least `a ≥ d`!
  have hnode_gap : ∀ i j : Fin (2 * t + 2), i < j → a ≤ node j - node i := by
    intro i j hij
    dsimp [node]
    by_cases hq : i.val / 2 = j.val / 2
    · have : i.val % 2 = 0 ∧ j.val % 2 = 1 := by omega
      rw [hq, this.1, this.2]; omega
    · have hlt : i.val / 2 + 1 ≤ j.val / 2 := by omega
      have hmul : (i.val / 2 + 1) * N ≤ (j.val / 2) * N := Nat.mul_le_mul_right N hlt
      have hmod : (i.val % 2) * a ≤ a := by
        rcases Nat.mod_two_eq_zero_or_one i.val with h | h <;> simp [h]
      have hexp : (i.val / 2 + 1) * N = (i.val / 2) * N + N := by ring
      omega
  -- Signed Lagrange denominators `D_i = ∏_{j ≠ i} (node i - node j)`:
  -- Notice `sign(D_i) = (-1)^(2t + 1 - i) = - (-1)^i`, so `(-1)^i / D_i < 0`,
  -- i.e. `(-1)^(i + 1) / D_i > 0`!
  let D : Fin (2 * t + 2) → ℝ := fun i =>
    ∏ j ∈ Finset.univ.erase i, ((node i : ℝ) - (node j : ℝ))
  have hD_sign : ∀ i : Fin (2 * t + 2), 0 < ((-1 : ℝ) ^ (2 * t + 1 - i.val)) * D i := by
    intro i
    dsimp [D]
    have hcard : (Finset.univ.filter (fun j : Fin (2 * t + 2) => i < j)).card = 2 * t + 1 - i.val := by
      have hbij : Finset.univ.filter (fun j : Fin (2 * t + 2) => i < j) =
          (Finset.Ioo i.val (2 * t + 2)).attach.image (fun x => ⟨x.1, (Finset.mem_Ioo.mp x.2).2⟩) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ioo]
        constructor
        · intro h; exact ⟨j.val, ⟨h, j.isLt⟩, rfl⟩
        · rintro ⟨v, ⟨hv1, hv2⟩, hjv⟩; rw [← hjv]; exact hv1
      rw [hbij, Finset.card_image_of_injective]
      · simp; omega
      · intro u v huv; apply Subtype.ext; exact congrArg Fin.val huv
    have hprod_pos : 0 < ∏ j ∈ Finset.univ.erase i,
        (if i < j then (-1 : ℝ) else 1) * ((node i : ℝ) - (node j : ℝ)) := by
      refine Finset.prod_pos fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.mp hj).1
      by_cases hlt : i < j
      · rw [ite_eq_left hlt]
        have : (node i : ℝ) < (node j : ℝ) := by exact_mod_cast hnode_strict hlt
        linarith
      · rw [ite_eq_right hlt]
        have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) hne
        have : (node j : ℝ) < (node i : ℝ) := by exact_mod_cast hnode_strict hgt
        linarith
    have hfac : (∏ j ∈ Finset.univ.erase i, (if i < j then (-1 : ℝ) else 1)) =
        (-1 : ℝ) ^ (2 * t + 1 - i.val) := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      have hfilt : (Finset.univ.erase i).filter (fun j => i < j) =
          Finset.univ.filter (fun j => i < j) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨fun h => h.2, fun h => ⟨ne_of_gt h, h⟩⟩
      rw [hfilt, hcard]
    rw [Finset.prod_mul_distrib, hfac] at hprod_pos
    exact hprod_pos
  -- Lagrange interpolation identity: `∑ i, (node i)^r / D i = 0` for all `0 ≤ r < 2 * t + 1`!
  -- Proof: for `r < 2t + 1`, the polynomial `P(X) = X^r - ∑_i (node i)^r ∏_{j ≠ i} (X - node j) / D i`
  -- has degree `≤ 2t + 1` and vanishes at all `2t + 2` distinct points `node i`, so `P = 0`,
  -- and its `X^{2t + 1}` coefficient is `0 - ∑_i (node i)^r / D i = 0`!
  have hlagrange : ∀ r < 2 * t + 1, ∑ i : Fin (2 * t + 2), (node i : ℝ) ^ r / D i = 0 := by
    intro r hr
    let Lpoly (i : Fin (2 * t + 2)) : Polynomial ℝ :=
      Polynomial.C (1 / D i) * ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (node j : ℝ))
    let P : Polynomial ℝ :=
      Polynomial.X ^ r - ∑ i : Fin (2 * t + 2), Polynomial.C ((node i : ℝ) ^ r) * Lpoly i
    have hD_ne : ∀ i, D i ≠ 0 := fun i => by
      have h := hD_sign i
      intro h0; rw [h0, mul_zero] at h; exact lt_irrefl 0 h
    have hLpoly_eval : ∀ i k : Fin (2 * t + 2), (Lpoly i).eval (node k : ℝ) = if k = i then 1 else 0 := by
      intro i k
      dsimp [Lpoly]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      by_cases hki : k = i
      · subst hki
        have hprod : (∏ j ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (node j : ℝ)).eval (node k : ℝ)) = D k := by
          dsimp [D]; refine Finset.prod_congr rfl fun j _ => by simp
        rw [hprod, ite_eq_left rfl, one_div_mul_cancel (hD_ne k)]
      · rw [ite_eq_right hki]
        have h0 : (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (node j : ℝ)).eval (node k : ℝ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki, Finset.mem_univ _⟩) (by simp)
        rw [h0, mul_zero]
    have hP_root : ∀ k : Fin (2 * t + 2), P.eval (node k : ℝ) = 0 := by
      intro k
      dsimp [P]
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
      have hsum_eval : (∑ i : Fin (2 * t + 2), Polynomial.C ((node i : ℝ) ^ r) * Lpoly i).eval (node k : ℝ) =
          ∑ i : Fin (2 * t + 2), (Polynomial.C ((node i : ℝ) ^ r) * Lpoly i).eval (node k : ℝ) :=
        map_sum (Polynomial.evalRingHom (node k : ℝ)) _ _
      rw [hsum_eval]
      have hterm : ∀ i : Fin (2 * t + 2),
          (Polynomial.C ((node i : ℝ) ^ r) * Lpoly i).eval (node k : ℝ) =
          if k = i then (node k : ℝ) ^ r else 0 := by
        intro i
        rw [Polynomial.eval_mul, Polynomial.eval_C, hLpoly_eval i k]
        split_ifs with h
        · subst h; ring
        · ring
      simp_rw [hterm]
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hne; simp [Ne.symm hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    -- `P` has `natDegree ≤ 2 * t + 1` and `2 * t + 2` distinct roots, hence `P = 0`!
    have hLpoly_deg : ∀ i : Fin (2 * t + 2), (Lpoly i).natDegree ≤ 2 * t + 1 := by
      intro i
      dsimp [Lpoly]
      refine (Polynomial.natDegree_mul_le).trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      exact (Finset.sum_le_sum fun j _ =>
        (Polynomial.natDegree_sub_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))).trans (by simp)
    have hP_deg : P.natDegree ≤ 2 * t + 1 := by
      dsimp [P]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_X_pow_le r).trans (by omega)
      · refine (Polynomial.natDegree_sum_le _ _).trans ?_
        rw [Finset.fold_max_le]
        refine ⟨by omega, fun i _ => ?_⟩
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_C, zero_add]
        exact hLpoly_deg i
    have hP_zero : P = 0 := by
      by_contra hne
      have hroots_card : (Finset.univ.image (fun k : Fin (2 * t + 2) => (node k : ℝ))).card ≤ P.roots.card := by
        have hsub : (Finset.univ.image (fun k : Fin (2 * t + 2) => (node k : ℝ))).val ⊆ P.roots := by
          intro x hx
          rw [Finset.mem_val, Finset.mem_image] at hx
          obtain ⟨k, _, rfl⟩ := hx
          exact (Polynomial.mem_roots hne).mpr (hP_root k)
        exact Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)
      have himg_card : (Finset.univ.image (fun k : Fin (2 * t + 2) => (node k : ℝ))).card = 2 * t + 2 := by
        rw [Finset.card_image_of_injective]
        · simp
        · intro i j hij
          have : node i = node j := Nat.cast_injective hij
          exact hnode_strict.injective this
      have hcard_le_deg := Polynomial.card_roots' P
      omega
    -- Extract the coefficient of `X^(2t + 1)` in `P = 0`!
    have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff (2 * t + 1)) hP_zero
    simp only [P, Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      ite_eq_right (show 2 * t + 1 ≠ r by omega), zero_sub, neg_eq_zero] at hcoeff
    have hsum_coeff : ∀ (s : Finset (Fin (2 * t + 2))) (f : Fin (2 * t + 2) → Polynomial ℝ),
        (∑ i ∈ s, f i).coeff (2 * t + 1) = ∑ i ∈ s, (f i).coeff (2 * t + 1) := by
      classical
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
    rw [hsum_coeff] at hcoeff
    have hLcoeff : ∀ i : Fin (2 * t + 2), (Lpoly i).coeff (2 * t + 1) = 1 / D i := by
      intro i
      dsimp [Lpoly]
      rw [Polynomial.coeff_C_mul]
      have hmonic : (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (node j : ℝ))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
      have hdeg : (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (node j : ℝ))).natDegree = 2 * t + 1 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
        have h1 : ∀ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (node j : ℝ)).natDegree = 1 :=
          fun j _ => Polynomial.natDegree_X_sub_C _
        rw [Finset.sum_congr rfl h1, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, mul_one]
        omega
      have hlc : (∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (node j : ℝ))).coeff (2 * t + 1) = 1 := by
        rw [← hdeg]; exact hmonic.leadingCoeff
      rw [hlc, mul_one]
    simp_rw [Polynomial.coeff_C_mul, hLcoeff, mul_one_div] at hcoeff
    exact hcoeff
  -- Define unnormalized positive weights `u_i = 1 / |D i| = (-1)^(2t + 1 - i) / D i > 0`.
  let u : Fin (2 * t + 2) → ℝ := fun i => ((-1 : ℝ) ^ (2 * t + 1 - i.val)) / D i
  have hu_pos : ∀ i, 0 < u i := fun i => by
    have h := hD_sign i
    dsimp [u]
    have hsq : ((-1 : ℝ) ^ (2 * t + 1 - i.val)) ^ 2 = 1 := by rw [← pow_mul]; norm_num
    have hrew : ((-1 : ℝ) ^ (2 * t + 1 - i.val)) / D i =
        (((-1 : ℝ) ^ (2 * t + 1 - i.val)) * D i) / (D i) ^ 2 := by
      have hDne : D i ≠ 0 := by intro h0; rw [h0, mul_zero] at h; exact lt_irrefl 0 h
      field_simp
    rw [hrew]
    exact div_pos h (sq_pos_of_ne_zero (by intro h0; rw [h0, mul_zero] at h; exact lt_irrefl 0 h))
  -- Total mass on even indices `Z = ∑_{k=0}^t u_{2k} > 0`, and `∑_{k=0}^t u_{2k+1} = Z` (from `r = 0` of `hlagrange`)!
  let Z : ℝ := ∑ k : Fin (t + 1), u ⟨2 * k.val, by omega⟩
  have hZ_pos : 0 < Z := Finset.sum_pos (fun k _ => hu_pos _) Finset.univ_nonempty
  have hsplit_sum : ∀ f : Fin (2 * t + 2) → ℝ,
      ∑ i : Fin (2 * t + 2), f i =
        (∑ k : Fin (t + 1), f ⟨2 * k.val, by omega⟩) +
        (∑ k : Fin (t + 1), f ⟨2 * k.val + 1, by omega⟩) := by
    intro f
    have h1 : (Finset.univ : Finset (Fin (2 * t + 2))) =
        (Finset.univ.image (fun k : Fin (t + 1) => (⟨2 * k.val, by omega⟩ : Fin (2 * t + 2)))) ∪
        (Finset.univ.image (fun k : Fin (t + 1) => (⟨2 * k.val + 1, by omega⟩ : Fin (2 * t + 2)))) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
      rcases Nat.mod_two_eq_zero_or_one i.val with h | h
      · left; exact ⟨⟨i.val / 2, by omega⟩, Fin.ext (by simp; omega)⟩
      · right; exact ⟨⟨i.val / 2, by omega⟩, Fin.ext (by simp; omega)⟩
    have hdisj : Disjoint
        (Finset.univ.image (fun k : Fin (t + 1) => (⟨2 * k.val, by omega⟩ : Fin (2 * t + 2))))
        (Finset.univ.image (fun k : Fin (t + 1) => (⟨2 * k.val + 1, by omega⟩ : Fin (2 * t + 2)))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hx2
      have := congrArg Fin.val hb; dsimp at this; omega
    rw [h1, Finset.sum_union hdisj, Finset.sum_image, Finset.sum_image]
    · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    · intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  have hmom_u : ∀ r < 2 * t + 1,
      ∑ k : Fin (t + 1), u ⟨2 * k.val, by omega⟩ * (node ⟨2 * k.val, by omega⟩ : ℝ) ^ r =
      ∑ k : Fin (t + 1), u ⟨2 * k.val + 1, by omega⟩ * (node ⟨2 * k.val + 1, by omega⟩ : ℝ) ^ r := by
    intro r hr
    have h0 := hlagrange r hr
    rw [hsplit_sum] at h0
    have hev : ∀ k : Fin (t + 1),
        (node ⟨2 * k.val, by omega⟩ : ℝ) ^ r / D ⟨2 * k.val, by omega⟩ =
        -(u ⟨2 * k.val, by omega⟩ * (node ⟨2 * k.val, by omega⟩ : ℝ) ^ r) := by
      intro k
      dsimp [u]
      have hodd : (-1 : ℝ) ^ (2 * t + 1 - 2 * k.val) = -1 := by
        have : 2 * t + 1 - 2 * k.val = 2 * (t - k.val) + 1 := by omega
        rw [this, pow_succ, pow_mul]; norm_num
      rw [hodd]; ring
    have hod : ∀ k : Fin (t + 1),
        (node ⟨2 * k.val + 1, by omega⟩ : ℝ) ^ r / D ⟨2 * k.val + 1, by omega⟩ =
        u ⟨2 * k.val + 1, by omega⟩ * (node ⟨2 * k.val + 1, by omega⟩ : ℝ) ^ r := by
      intro k
      dsimp [u]
      have heven : (-1 : ℝ) ^ (2 * t + 1 - (2 * k.val + 1)) = 1 := by
        have : 2 * t + 1 - (2 * k.val + 1) = 2 * (t - k.val) := by omega
        rw [this, pow_mul]; norm_num
      rw [heven]; ring
    simp_rw [hev, hod, Finset.sum_neg_distrib] at h0
    linarith
  -- Construct `x` supported on `{node (2k)}` and `y` supported on `{node (2k+1)}`.
  classical
  let x : Fin (n + 1) → ℂ := fun w =>
    if h : ∃ k : Fin (t + 1), w.val = k.val * N then
      (Real.sqrt (u ⟨2 * h.choose.val, by omega⟩ / Z) : ℂ)
    else 0
  let y : Fin (n + 1) → ℂ := fun w =>
    if h : ∃ k : Fin (t + 1), w.val = k.val * N + a then
      (Real.sqrt (u ⟨2 * h.choose.val + 1, by omega⟩ / Z) : ℂ)
    else 0
  have hx_sq : ∀ w : Fin (n + 1), (star (x w) * x w).re =
      if h : ∃ k : Fin (t + 1), w.val = k.val * N then
        u ⟨2 * h.choose.val, by omega⟩ / Z
      else 0 := by
    intro w
    dsimp [x]
    split_ifs with h
    · simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact Real.mul_self_sqrt (div_nonneg (hu_pos _).le hZ_pos.le)
    · simp
  have hy_sq : ∀ w : Fin (n + 1), (star (y w) * y w).re =
      if h : ∃ k : Fin (t + 1), w.val = k.val * N + a then
        u ⟨2 * h.choose.val + 1, by omega⟩ / Z
      else 0 := by
    intro w
    dsimp [y]
    split_ifs with h
    · simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact Real.mul_self_sqrt (div_nonneg (hu_pos _).le hZ_pos.le)
    · simp
  have hsum_x : ∀ g : ℕ → ℝ,
      ∑ w : Fin (n + 1), (star (x w) * x w).re * g w.val =
      (∑ k : Fin (t + 1), u ⟨2 * k.val, by omega⟩ * g (node ⟨2 * k.val, by omega⟩)) / Z := by
    intro g
    simp_rw [hx_sq]
    let fFin : Fin (t + 1) → Fin (n + 1) := fun k => ⟨k.val * N, by
      have : k.val * N ≤ t * N := Nat.mul_le_mul_right N (Nat.le_of_lt_succ k.isLt)
      dsimp [n]; omega⟩
    have hf_inj : Function.Injective fFin := by
      intro a1 a2 h
      have hv := congrArg Fin.val h; dsimp [fFin] at hv
      have hN : 0 < N := by omega
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hN hv)
    have hsum_img :
        (∑ w : Fin (n + 1), (if h : ∃ k : Fin (t + 1), w.val = k.val * N then
          u ⟨2 * h.choose.val, by omega⟩ / Z else 0) * g w.val) =
        ∑ w ∈ Finset.univ.image fFin, (if h : ∃ k : Fin (t + 1), w.val = k.val * N then
          u ⟨2 * h.choose.val, by omega⟩ / Z else 0) * g w.val := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
      have hno : ¬ ∃ k : Fin (t + 1), w.val = k.val * N := by
        rintro ⟨k, hk⟩
        apply hw
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, Fin.ext hk.symm⟩
      rw [dite_eq_right hno, zero_mul]
    rw [hsum_img, Finset.sum_image (fun a1 _ a2 _ h => hf_inj h), Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hex : ∃ k' : Fin (t + 1), (fFin k).val = k'.val * N := ⟨k, rfl⟩
    rw [dite_eq_left hex]
    have hch : hex.choose = k := by
      have h1 := hex.choose_spec
      dsimp [fFin] at h1
      have hN : 0 < N := by omega
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hN h1.symm)
    have hu_eq : u ⟨2 * hex.choose.val, by omega⟩ = u ⟨2 * k.val, by omega⟩ := by
      congr 1; exact Fin.ext (by simp [hch])
    rw [hu_eq]
    have hnode_ev : node ⟨2 * k.val, by omega⟩ = (fFin k).val := by
      dsimp [node, fFin]; simp
    rw [hnode_ev]; ring
  have hsum_y : ∀ g : ℕ → ℝ,
      ∑ w : Fin (n + 1), (star (y w) * y w).re * g w.val =
      (∑ k : Fin (t + 1), u ⟨2 * k.val + 1, by omega⟩ * g (node ⟨2 * k.val + 1, by omega⟩)) / Z := by
    intro g
    simp_rw [hy_sq]
    let fFin : Fin (t + 1) → Fin (n + 1) := fun k => ⟨k.val * N + a, by
      have : k.val * N ≤ t * N := Nat.mul_le_mul_right N (Nat.le_of_lt_succ k.isLt)
      dsimp [n]; omega⟩
    have hf_inj : Function.Injective fFin := by
      intro a1 a2 h
      have hv := congrArg Fin.val h; dsimp [fFin] at hv
      have hN : 0 < N := by omega
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hN (by omega))
    have hsum_img :
        (∑ w : Fin (n + 1), (if h : ∃ k : Fin (t + 1), w.val = k.val * N + a then
          u ⟨2 * h.choose.val + 1, by omega⟩ / Z else 0) * g w.val) =
        ∑ w ∈ Finset.univ.image fFin, (if h : ∃ k : Fin (t + 1), w.val = k.val * N + a then
          u ⟨2 * h.choose.val + 1, by omega⟩ / Z else 0) * g w.val := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
      have hno : ¬ ∃ k : Fin (t + 1), w.val = k.val * N + a := by
        rintro ⟨k, hk⟩
        apply hw
        exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, Fin.ext hk.symm⟩
      rw [dite_eq_right hno, zero_mul]
    rw [hsum_img, Finset.sum_image (fun a1 _ a2 _ h => hf_inj h), Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hex : ∃ k' : Fin (t + 1), (fFin k).val = k'.val * N + a := ⟨k, rfl⟩
    rw [dite_eq_left hex]
    have hch : hex.choose = k := by
      have h1 := hex.choose_spec
      dsimp [fFin] at h1
      have hN : 0 < N := by omega
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hN (by omega))
    have hu_eq : u ⟨2 * hex.choose.val + 1, by omega⟩ = u ⟨2 * k.val + 1, by omega⟩ := by
      congr 1; exact Fin.ext (by simp [hch])
    rw [hu_eq]
    have hnode_od : node ⟨2 * k.val + 1, by omega⟩ = (fFin k).val := by
      dsimp [node, fFin]
      have h1 : (2 * k.val + 1) / 2 = k.val := by omega
      have h2 : (2 * k.val + 1) % 2 = 1 := by omega
      rw [h1, h2, one_mul]
    rw [hnode_od]; ring
  -- Package into `ResiduePICode (t * N + a) (2 * t + 1) N a`.
  refine ⟨{
    r0 := 0
    hr0 := by omega
    ha_pos := by omega
    ha_lt := ha_lt
    x := x
    y := y
    supp_x := fun w hw => by
      dsimp [x] at hw
      split_ifs at hw with h
      · obtain ⟨k, hk⟩ := h
        rw [hk, Nat.mul_mod_left]
      · exact (hw rfl).elim
    supp_y := fun w hw => by
      dsimp [y] at hw
      split_ifs at hw with h
      · obtain ⟨k, hk⟩ := h
        rw [hk, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
        simp
      · exact (hw rfl).elim
    norm_x := by
      have h := hsum_x (fun _ => 1)
      simp only [mul_one] at h
      rw [h, div_self hZ_pos.ne']
    norm_y := by
      have h := hsum_y (fun _ => 1)
      simp only [mul_one] at h
      rw [h]
      have h0 := hmom_u 0 (by omega)
      simp only [pow_zero, mul_one] at h0
      rw [← h0, div_self hZ_pos.ne']
    moments := fun r hr => by
      rw [hsum_x (fun w => (w : ℝ) ^ r), hsum_y (fun w => (w : ℝ) ^ r), hmom_u r hr]
    shift_diag_period := fun s r hs hsr hperiod =>
      (no_positive_period_below_distance (by omega : 2 * t + 1 ≤ N)
        hs hsr hperiod).elim
    shift_xy := fun s r hs hsr => by
      refine Finset.sum_eq_zero fun w _ => ?_
      split_ifs with hw
      · by_cases hx0 : x w = 0
        · simp [hx0]
        · by_cases hy0 : y ⟨w.val + s, by omega⟩ = 0
          · simp [hy0]
          · -- Impossible: `w = k₁ N` and `w + s = k₂ N + a`, so `s ≡ a (mod N)` or `s ≥ a ≥ 2t+1`, contradicting `s < 2t+1`!
            exfalso
            dsimp [x] at hx0; dsimp [y] at hy0
            have h1 : ∃ k : Fin (t + 1), w.val = k.val * N := by
              by_contra h; rw [dite_eq_right h] at hx0; exact hx0 rfl
            have h2 : ∃ k : Fin (t + 1), w.val + s = k.val * N + a := by
              by_contra h; rw [dite_eq_right h] at hy0; exact hy0 rfl
            obtain ⟨k1, hk1⟩ := h1
            obtain ⟨k2, hk2⟩ := h2
            have hlt : (⟨2 * k1.val, by omega⟩ : Fin (2 * t + 2)) < ⟨2 * k2.val + 1, by omega⟩ := by
              have : node ⟨2 * k1.val, by omega⟩ < node ⟨2 * k2.val + 1, by omega⟩ := by
                dsimp [node]
                have hdiv : (2 * k2.val + 1) / 2 = k2.val := by omega
                have hmod : (2 * k2.val + 1) % 2 = 1 := by omega
                simp [hdiv, hmod]; omega
              exact hnode_strict.lt_iff_lt.mp this
            have hgap := hnode_gap _ _ hlt
            dsimp [node] at hgap
            have hdiv : (2 * k2.val + 1) / 2 = k2.val := by omega
            have hmod : (2 * k2.val + 1) % 2 = 1 := by omega
            simp only [Nat.mul_div_right _ (by omega : 0 < 2), Nat.mul_mod_right, zero_mul, add_zero,
              hdiv, hmod, one_mul] at hgap
            omega
      · rfl
    shift_yx := fun s r hs hsr => by
      refine Finset.sum_eq_zero fun w _ => ?_
      split_ifs with hw
      · by_cases hy0 : y w = 0
        · simp [hy0]
        · by_cases hx0 : x ⟨w.val + s, by omega⟩ = 0
          · simp [hx0]
          · exfalso
            dsimp [y] at hy0; dsimp [x] at hx0
            have h1 : ∃ k : Fin (t + 1), w.val = k.val * N + a := by
              by_contra h; rw [dite_eq_right h] at hy0; exact hy0 rfl
            have h2 : ∃ k : Fin (t + 1), w.val + s = k.val * N := by
              by_contra h; rw [dite_eq_right h] at hx0; exact hx0 rfl
            obtain ⟨k1, hk1⟩ := h1
            obtain ⟨k2, hk2⟩ := h2
            have hlt : (⟨2 * k1.val + 1, by omega⟩ : Fin (2 * t + 2)) < ⟨2 * k2.val, by omega⟩ := by
              have : node ⟨2 * k1.val + 1, by omega⟩ < node ⟨2 * k2.val, by omega⟩ := by
                dsimp [node]
                have hdiv : (2 * k1.val + 1) / 2 = k1.val := by omega
                have hmod : (2 * k1.val + 1) % 2 = 1 := by omega
                simp [hdiv, hmod]; omega
              exact hnode_strict.lt_iff_lt.mp this
            have hgap := hnode_gap _ _ hlt
            dsimp [node] at hgap
            have hdiv : (2 * k1.val + 1) / 2 = k1.val := by omega
            have hmod : (2 * k1.val + 1) % 2 = 1 := by omega
            simp only [Nat.mul_div_right _ (by omega : 0 < 2), Nat.mul_mod_right, zero_mul, add_zero,
              hdiv, hmod, one_mul] at hgap
            omega
      · rfl
  }⟩

end InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
