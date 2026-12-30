import InfoTheory.PaperProofs.UniversalPolarCodesCompoundGapSupport.ToeplitzProfile
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Collision probabilities of the random causal Toeplitz map

`B 0` is uniform on the invertible matrices and `B 1, …, B (T-1)` are uniform
on all matrices, independently. If the first nonzero column of `Δ` is column
`q`, the first `k` streams of `V(Δ)` vanish with probability at most
`2^{-k(T-q)}`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
namespace Toeplitz

open Classical

/-! ### Causal product bound -/

section Causal

variable {M : Type*} [Fintype M] [Zero M]

/-- Extend a finite sequence by zero. -/
def extz {n : ℕ} (B : Fin n → M) (i : ℕ) : M := if h : i < n then B ⟨i, h⟩ else 0

theorem extz_of_lt {n : ℕ} (B : Fin n → M) {i : ℕ} (h : i < n) : extz B i = B ⟨i, h⟩ := by
  simp [extz, h]

/-- If each event is causal and has conditional weight at most `p j` given the
past, the joint weight is at most the product. -/
theorem causal_bound (ω : ℕ → M → ℝ) (hω : ∀ j x, 0 ≤ ω j x) (ev : ℕ → (ℕ → M) → Prop) (p : ℕ → ℝ)
    (hcausal : ∀ j B B', (∀ i ≤ j, B i = B' i) → (ev j B ↔ ev j B'))
    (hp : ∀ j, 0 ≤ p j)
    (hstep : ∀ j B, ∑ x, ω j x * (if ev j (Function.update B j x) then 1 else 0) ≤ p j) (n : ℕ) :
    ∑ B : Fin n → M, (∏ j, ω j.val (B j)) * (if ∀ j < n, ev j (extz B) then 1 else 0) ≤
      ∏ j ∈ Finset.range n, p j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.snocEquiv fun _ : Fin (n + 1) => M).sum_comp, Fintype.sum_prod_type_right,
      Finset.prod_range_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (hp n))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun B _ => ?_
    have hP : 0 ≤ ∏ j : Fin n, ω j.val (B j) := Finset.prod_nonneg fun j _ => hω _ _
    have hS : ∀ x, (∏ j : Fin (n + 1), ω j.val ((Fin.snocEquiv fun _ : Fin (n + 1) => M) (x, B) j)) *
        (if ∀ j < n + 1, ev j (extz ((Fin.snocEquiv fun _ : Fin (n + 1) => M) (x, B))) then 1 else 0)
        = ((∏ j : Fin n, ω j.val (B j)) * (if ∀ j < n, ev j (extz B) then 1 else 0)) *
          (ω n x * (if ev n (Function.update (extz B) n x) then 1 else 0)) := by
      intro x
      have hsn : ((Fin.snocEquiv fun _ : Fin (n + 1) => M) (x, B)) = Fin.snoc B x := rfl
      rw [hsn, Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
      have e1 : ∀ i < n, extz (Fin.snoc B x : Fin (n + 1) → M) i = extz B i := fun i hi => by
        rw [extz_of_lt _ (by omega : i < n + 1), extz_of_lt _ hi]
        exact Fin.snoc_castSucc (α := fun _ => M) x B ⟨i, hi⟩
      have e2 : extz (Fin.snoc B x : Fin (n + 1) → M) n = x := by
        rw [extz_of_lt _ (Nat.lt_succ_self n)]
        exact Fin.snoc_last (α := fun _ => M) x B
      have h1 : (∀ j < n + 1, ev j (extz (Fin.snoc B x : Fin (n + 1) → M))) ↔
          (∀ j < n, ev j (extz B)) ∧ ev n (Function.update (extz B) n x) := by
        have a1 : ∀ j < n, (ev j (extz (Fin.snoc B x : Fin (n + 1) → M)) ↔ ev j (extz B)) :=
          fun j hj => hcausal j _ _ fun i hi => e1 i (by omega)
        have a2 : ev n (extz (Fin.snoc B x : Fin (n + 1) → M)) ↔
            ev n (Function.update (extz B) n x) := hcausal n _ _ fun i hi => by
          rcases hi.lt_or_eq with h | h
          · rw [e1 i h, Function.update_of_ne h.ne]
          · subst h; rw [e2, Function.update_self]
        constructor
        · intro h
          exact ⟨fun j hj => (a1 j hj).1 (h j (by omega)), a2.1 (h n (Nat.lt_succ_self n))⟩
        · rintro ⟨h1, h2⟩ j hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
          · exact (a1 j h).2 (h1 j h)
          · subst h; exact a2.2 h2
      simp only [h1]
      by_cases c1 : ∀ j < n, ev j (extz B) <;>
        by_cases c2 : ev n (Function.update (extz B) n x) <;> simp [c1, c2]
    rw [Finset.sum_congr rfl fun x _ => hS x, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hstep n _) (mul_nonneg hP (by positivity))

end Causal

/-! ### One fresh matrix -/

variable {b k : ℕ}

/-- If no fibre of `φ` is smaller than the fibre over `0`, that fibre has at
most a `2^{-k}` fraction. -/
theorem count_le {M : Type*} (s : Finset M) (φ : M → Fin k → ZMod 2)
    (h : ∀ y, (s.filter fun x => φ x = 0).card ≤ (s.filter fun x => φ x = y).card) :
    (s.filter fun x => φ x = 0).card * 2 ^ k ≤ s.card := by
  have hc := Finset.card_eq_sum_card_fiberwise (s := s) (f := φ) (t := Finset.univ)
    fun _ _ => Finset.mem_univ _
  calc (s.filter fun x => φ x = 0).card * 2 ^ k = ∑ _y : Fin k → ZMod 2, (s.filter fun x => φ x = 0).card := by
        simp [ZMod.card, mul_comm]
    _ ≤ ∑ y : Fin k → ZMod 2, (s.filter fun x => φ x = y).card := Finset.sum_le_sum fun y _ => h y
    _ = s.card := hc.symm

/-- Pad a `k`-bit word to `b` bits. -/
def pad (b : ℕ) (y : Fin k → ZMod 2) (m : Fin b) : ZMod 2 := if h : m.val < k then y ⟨m, h⟩ else 0

/-- First `k` bits. -/
def low (hk : k ≤ b) (w : Fin b → ZMod 2) (m : Fin k) : ZMod 2 := w (Fin.castLE hk m)

theorem low_pad (hk : k ≤ b) (y : Fin k → ZMod 2) : low hk (pad b y) = y := by
  funext m; simp [low, pad]

theorem low_add (hk : k ≤ b) (v w : Fin b → ZMod 2) : low hk (v + w) = low hk v + low hk w := rfl

theorem low_eq_zero (hk : k ≤ b) (w : Fin b → ZMod 2) :
    low hk w = 0 ↔ ∀ m : Fin b, m.val < k → w m = 0 := by
  constructor
  · intro h m hm; exact congrFun h ⟨m, hm⟩
  · intro h; funext m; exact h _ m.2

theorem exists_one {d : Fin b → ZMod 2} (hd : d ≠ 0) : ∃ i, d i = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hd
  refine ⟨i, ?_⟩
  have : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  exact this _ hi

/-- A uniform matrix sends a nonzero vector to a uniform vector. -/
theorem mat_count (hk : k ≤ b) {d : Fin b → ZMod 2} (hd : d ≠ 0) (g : Fin b → ZMod 2) :
    ((Finset.univ : Finset (Matrix (Fin b) (Fin b) (ZMod 2))).filter fun M =>
      low hk (M.mulVec d + g) = 0).card * 2 ^ k ≤
        Fintype.card (Matrix (Fin b) (Fin b) (ZMod 2)) := by
  rw [← Finset.card_univ]
  refine count_le Finset.univ (fun M : Matrix (Fin b) (Fin b) (ZMod 2) =>
    low hk (M.mulVec d + g)) fun y => ?_
  obtain ⟨i, hi⟩ := exists_one hd
  refine Finset.card_le_card_of_injOn
    (fun M => M + Matrix.vecMulVec (pad b y) (Pi.single i 1)) ?_ ?_
  · intro M hM
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hM ⊢
    rw [Matrix.add_mulVec, Matrix.vecMulVec_mulVec]
    have h1 : (Pi.single i 1 : Fin b → ZMod 2) ⬝ᵥ d = 1 := by simp [hi]
    rw [h1, add_right_comm, low_add, hM, zero_add]
    simp [low_pad]
  · intro M _ M' _ h
    exact add_right_cancel h

/-- `GL_b(𝔽₂)` is transitive on nonzero vectors (explicit involutions). -/
theorem exists_unit_mulVec {v w : Fin b → ZMod 2} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ U : Matrix (Fin b) (Fin b) (ZMod 2), IsUnit U ∧ U.mulVec v = w := by
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  obtain ⟨φ, h1, h3⟩ : ∃ φ : Fin b → ZMod 2, φ ⬝ᵥ v = 1 ∧ φ ⬝ᵥ w = 1 := by
    by_cases h : ∃ i, v i = 1 ∧ w i = 1
    · obtain ⟨i, h1, h3⟩ := h
      exact ⟨Pi.single i 1, by simp [h1], by simp [h3]⟩
    · push Not at h
      obtain ⟨i, hi⟩ := exists_one hv
      obtain ⟨j, hj⟩ := exists_one hw
      have hwi : w i = 0 := (h01 (w i)).resolve_right (h i hi)
      have hvj : v j = 0 := (h01 (v j)).resolve_right fun hc => h j hc hj
      exact ⟨Pi.single i 1 + Pi.single j 1, by simp [add_dotProduct, hi, hvj],
        by simp [add_dotProduct, hwi, hj]⟩
  let U : Matrix (Fin b) (Fin b) (ZMod 2) := 1 + Matrix.vecMulVec (w + v) φ
  have hUU : U * U = 1 := by
    have h4 : φ ⬝ᵥ (w + v) = 0 := by rw [dotProduct_add, h1, h3]; decide
    have h5 : Matrix.vecMulVec (w + v) φ * Matrix.vecMulVec (w + v) φ = 0 := by
      rw [Matrix.vecMulVec_mul_vecMulVec, h4]; simp
    simp only [U]
    rw [add_mul, one_mul, mul_add, mul_one, h5, add_zero, add_assoc]
    have : Matrix.vecMulVec (w + v) φ + Matrix.vecMulVec (w + v) φ = 0 := by
      ext i j; exact h2 _
    rw [this, add_zero]
  refine ⟨U, ⟨⟨U, U, hUU, hUU⟩, rfl⟩, ?_⟩
  simp only [U]
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, h1]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, MulOpposite.op_one, one_smul]
  rw [add_comm (w i), ← add_assoc, h2, zero_add]

/-- A uniform invertible matrix: the first `k` bits of the image of a nonzero
vector vanish with probability at most `2^{-k}`. -/
theorem gl_count (hk : k ≤ b) {d : Fin b → ZMod 2} (hd : d ≠ 0) :
    ((Finset.univ.filter fun M : Matrix (Fin b) (Fin b) (ZMod 2) => IsUnit M).filter fun M =>
      low hk (M.mulVec d) = 0).card * 2 ^ k ≤
        (Finset.univ.filter fun M : Matrix (Fin b) (Fin b) (ZMod 2) => IsUnit M).card := by
  refine count_le _ (fun M : Matrix (Fin b) (Fin b) (ZMod 2) => low hk (M.mulVec d)) fun y => ?_
  by_cases hy : y = 0
  · rw [hy]
  have hU : ∀ w : Fin b → ZMod 2, ∃ U : Matrix (Fin b) (Fin b) (ZMod 2), IsUnit U ∧
      (w ≠ 0 → w + pad b y ≠ 0 → U.mulVec w = w + pad b y) := by
    intro w
    by_cases h : w ≠ 0 ∧ w + pad b y ≠ 0
    · obtain ⟨U, h1, h2⟩ := exists_unit_mulVec h.1 h.2
      exact ⟨U, h1, fun _ _ => h2⟩
    · exact ⟨1, isUnit_one, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose U hU1 hU2 using hU
  have hkey : ∀ M : Matrix (Fin b) (Fin b) (ZMod 2), IsUnit M → low hk (M.mulVec d) = 0 →
      (U (M.mulVec d) * M).mulVec d = M.mulVec d + pad b y := by
    intro M hM h0
    rw [← Matrix.mulVec_mulVec]
    refine hU2 _ ?_ ?_
    · intro h
      exact hd (Matrix.mulVec_injective_of_isUnit hM (h.trans (Matrix.mulVec_zero _).symm))
    · intro h
      have := congrArg (low hk) h
      rw [low_add, h0, low_pad, zero_add] at this
      exact hy this
  refine Finset.card_le_card_of_injOn (fun M => U (M.mulVec d) * M) ?_ ?_
  · intro M hM
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hM ⊢
    refine ⟨(hU1 _).mul hM.1, ?_⟩
    rw [hkey M hM.1 hM.2, low_add, hM.2, low_pad, zero_add]
  · intro M hM M' hM' h
    simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hM hM'
    have h1 := congrArg (fun N => Matrix.mulVec N d) h
    simp only at h1
    rw [hkey M hM.1 hM.2, hkey M' hM'.1 hM'.2] at h1
    have h2 := add_right_cancel h1
    simp only at h
    rw [h2] at h
    exact (hU1 _).mul_left_cancel h

/-! ### The random Toeplitz map -/

/-- Law of the `j`-th matrix: uniform on `GL_b` for `j = 0`, uniform on all
matrices for `j ≥ 1`. -/
noncomputable def matLaw (b j : ℕ) (M : Matrix (Fin b) (Fin b) (ZMod 2)) : ℝ :=
  if j = 0 then
    (if IsUnit M then
      1 / ((Finset.univ.filter fun M : Matrix (Fin b) (Fin b) (ZMod 2) => IsUnit M).card : ℝ) else 0)
  else 1 / (Fintype.card (Matrix (Fin b) (Fin b) (ZMod 2)) : ℝ)

theorem matLaw_nonneg (j : ℕ) (M : Matrix (Fin b) (Fin b) (ZMod 2)) : 0 ≤ matLaw b j M := by
  unfold matLaw; positivity

theorem matLaw_sum (j : ℕ) : ∑ M, matLaw b j M = 1 := by
  unfold matLaw
  split_ifs with h
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    refine mul_one_div_cancel (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨1, ?_⟩))
    simp
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    exact mul_one_div_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- Expectation over the random Toeplitz matrices `B_0, …, B_{T-1}`. -/
noncomputable def EB (b T : ℕ) (Φ : (ℕ → Matrix (Fin b) (Fin b) (ZMod 2)) → ℝ) : ℝ :=
  ∑ B : Fin T → Matrix (Fin b) (Fin b) (ZMod 2), (∏ j, matLaw b j.val (B j)) * Φ (extz B)

theorem EB_mono {T : ℕ} {Φ Ψ : (ℕ → Matrix (Fin b) (Fin b) (ZMod 2)) → ℝ} (h : ∀ B, Φ B ≤ Ψ B) :
    EB b T Φ ≤ EB b T Ψ :=
  Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _)
    (Finset.prod_nonneg fun _ _ => matLaw_nonneg _ _)

theorem EB_weights (T : ℕ) :
    ∑ B : Fin T → Matrix (Fin b) (Fin b) (ZMod 2), ∏ j, matLaw b j.val (B j) = 1 := by
  rw [← Fintype.prod_sum fun (j : Fin T) M => matLaw b j.val M]
  simp [matLaw_sum]

/-- A realization at most the mean exists, with `B 0` invertible. -/
theorem EB_exists {T : ℕ} (hT : 0 < T) {Φ : (ℕ → Matrix (Fin b) (Fin b) (ZMod 2)) → ℝ} {c : ℝ}
    (h : EB b T Φ ≤ c) : ∃ B : ℕ → Matrix (Fin b) (Fin b) (ZMod 2), IsUnit (B 0) ∧ Φ B ≤ c := by
  by_contra hne
  push Not at hne
  have hge : ∀ B : Fin T → Matrix (Fin b) (Fin b) (ZMod 2),
      (∏ j, matLaw b j.val (B j)) * c ≤ (∏ j, matLaw b j.val (B j)) * Φ (extz B) ∧
      (0 < ∏ j, matLaw b j.val (B j) →
        (∏ j, matLaw b j.val (B j)) * c < (∏ j, matLaw b j.val (B j)) * Φ (extz B)) := by
    intro B
    have hP : 0 ≤ ∏ j : Fin T, matLaw b j.val (B j) := Finset.prod_nonneg fun _ _ => matLaw_nonneg _ _
    have hpos : 0 < ∏ j : Fin T, matLaw b j.val (B j) → c < Φ (extz B) := by
      intro hpos
      refine hne _ ?_
      rw [extz_of_lt B hT]
      by_contra hu
      refine hpos.ne' (Finset.prod_eq_zero (Finset.mem_univ (⟨0, hT⟩ : Fin T)) ?_)
      simp [matLaw, hu]
    refine ⟨?_, fun hp => mul_lt_mul_of_pos_left (hpos hp) hp⟩
    rcases hP.eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_mul]
    · exact (mul_lt_mul_of_pos_left (hpos h0) h0).le
  obtain ⟨B, -, hB⟩ : ∃ B ∈ (Finset.univ : Finset (Fin T → Matrix (Fin b) (Fin b) (ZMod 2))),
      0 < ∏ j, matLaw b j.val (B j) := by
    refine Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ)) ?_
    rw [EB_weights]; simp
  have hlt := Finset.sum_lt_sum (fun B (_ : B ∈ Finset.univ) => (hge B).1)
    ⟨B, Finset.mem_univ _, (hge B).2 hB⟩
  rw [← Finset.sum_mul, EB_weights, one_mul] at hlt
  exact absurd (hlt.trans_le h) (lt_irrefl _)

/-- `V_s(c)` on columns. -/
def Vc {T : ℕ} (B : ℕ → Matrix (Fin b) (Fin b) (ZMod 2)) (c : Fin T → Fin b → ZMod 2) (s : Fin T) :
    Fin b → ZMod 2 := ∑ q : Fin T, if q ≤ s then (B (s.val - q.val)).mulVec (c q) else 0

theorem Vc_add {T : ℕ} (B : ℕ → Matrix (Fin b) (Fin b) (ZMod 2)) (c c' : Fin T → Fin b → ZMod 2)
    (s : Fin T) : Vc B (c + c') s = Vc B c s + Vc B c' s := by
  unfold Vc
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  split_ifs
  · rw [Pi.add_apply, Matrix.mulVec_add]
  · rw [add_zero]

/-- The part of `V_{q₀+j}` that involves only `B_0, …, B_{j-1}`. -/
def Vrest {T : ℕ} (B : ℕ → Matrix (Fin b) (Fin b) (ZMod 2)) (c : Fin T → Fin b → ZMod 2)
    (q₀ s : Fin T) : Fin b → ZMod 2 :=
  ∑ q : Fin T, if q₀ < q ∧ q ≤ s then (B (s.val - q.val)).mulVec (c q) else 0

theorem Vc_eq_fresh {T : ℕ} (B : ℕ → Matrix (Fin b) (Fin b) (ZMod 2)) {c : Fin T → Fin b → ZMod 2}
    {q₀ s : Fin T} (hq : ∀ q < q₀, c q = 0) (hs : q₀ ≤ s) :
    Vc B c s = (B (s.val - q₀.val)).mulVec (c q₀) + Vrest B c q₀ s := by
  unfold Vc Vrest
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q₀), ite_eq_left hs]
  congr 1
  rw [← Finset.add_sum_erase _ (fun q => if q₀ < q ∧ q ≤ s then
    (B (s.val - q.val)).mulVec (c q) else 0) (Finset.mem_univ q₀),
    ite_eq_right (fun h => lt_irrefl _ h.1), zero_add]
  refine Finset.sum_congr rfl fun q hqm => ?_
  have hne := (Finset.mem_erase.1 hqm).1
  rcases lt_or_gt_of_ne hne with h | h
  · rw [hq q h, Matrix.mulVec_zero, ite_self, ite_eq_right fun h' => lt_asymm h h'.1]
  · simp [h]

/-- **Collision bound.** If column `q₀` is the first nonzero column, the first
`k` streams vanish with probability at most `2^{-k(T-q₀)}`. -/
theorem collision_first {T : ℕ} (hk : k ≤ b) {c : Fin T → Fin b → ZMod 2} {q₀ : Fin T}
    (hq : ∀ q < q₀, c q = 0) (hne : c q₀ ≠ 0) :
    EB b T (fun B => if ∀ s, low hk (Vc B c s) = 0 then 1 else 0) ≤
      ((1 / 2 : ℝ) ^ k) ^ (T - q₀.val) := by
  let ev : ℕ → (ℕ → Matrix (Fin b) (Fin b) (ZMod 2)) → Prop := fun j B =>
    ∀ h : q₀.val + j < T, low hk (Vc B c ⟨q₀.val + j, h⟩) = 0
  let p : ℕ → ℝ := fun j => if j < T - q₀.val then (1 / 2 : ℝ) ^ k else 1
  have hbound := causal_bound (M := Matrix (Fin b) (Fin b) (ZMod 2)) (matLaw b)
    (fun j x => matLaw_nonneg j x) ev p ?_ ?_ ?_ T
  · have hprod : ∏ j ∈ Finset.range T, p j = ((1 / 2 : ℝ) ^ k) ^ (T - q₀.val) := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      congr 1
      have : (Finset.range T).filter (fun j => j < T - q₀.val) = Finset.range (T - q₀.val) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [this, Finset.card_range]
    rw [← hprod]
    refine le_trans ?_ hbound
    unfold EB
    refine Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_left ?_
      (Finset.prod_nonneg fun _ _ => matLaw_nonneg _ _)
    beta_reduce
    by_cases h : ∀ s, low hk (Vc (extz B) c s) = 0
    · rw [ite_eq_left h, ite_eq_left fun j _ hj => h _]
    · rw [ite_eq_right h]; positivity
  · intro j B B' hBB
    refine forall_congr' fun h => ?_
    have : Vc B c ⟨q₀.val + j, h⟩ = Vc B' c ⟨q₀.val + j, h⟩ := by
      unfold Vc
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hlt : q < q₀
      · rw [hq q hlt, Matrix.mulVec_zero, Matrix.mulVec_zero]
      · have : q₀.val ≤ q.val := not_lt.1 hlt
        rw [hBB _ (by simp only; omega)]
    rw [this]
  · intro j; simp only [p]; positivity
  · intro j B
    by_cases hj : j < T - q₀.val
    · have hlt : q₀.val + j < T := by omega
      have hle : q₀ ≤ (⟨q₀.val + j, hlt⟩ : Fin T) := Fin.le_def.2 (by simp only; omega)
      simp only [p, ite_eq_left hj]
      have hev : ∀ M, ev j (Function.update B j M) ↔
          low hk (M.mulVec (c q₀) + Vrest B c q₀ ⟨q₀.val + j, hlt⟩) = 0 := by
        intro M
        have hr : Vrest (Function.update B j M) c q₀ ⟨q₀.val + j, hlt⟩ =
            Vrest B c q₀ ⟨q₀.val + j, hlt⟩ := by
          unfold Vrest
          refine Finset.sum_congr rfl fun q _ => ?_
          split_ifs with h
          · have h1 : q₀.val < q.val := h.1
            have h2 : q.val ≤ q₀.val + j := h.2
            rw [Function.update_of_ne (by simp only; omega)]
          · rfl
        constructor
        · intro h
          have := h hlt
          rwa [Vc_eq_fresh _ hq hle, hr, show (⟨q₀.val + j, hlt⟩ : Fin T).val - q₀.val = j by
            simp only; omega, Function.update_self] at this
        · intro h _
          rwa [Vc_eq_fresh _ hq hle, hr, show (⟨q₀.val + j, hlt⟩ : Fin T).val - q₀.val = j by
            simp only; omega, Function.update_self]
      simp only [hev]
      have h2k : (0 : ℝ) < 2 ^ k := by positivity
      rw [one_div_pow, le_div_iff₀ h2k]
      by_cases hj0 : j = 0
      · subst hj0
        have hr0 : Vrest B c q₀ ⟨q₀.val + 0, hlt⟩ = 0 := by
          unfold Vrest
          refine Finset.sum_eq_zero fun q _ => ite_eq_right fun h => ?_
          have h1 : q₀.val < q.val := h.1
          have h2 : q.val ≤ q₀.val + 0 := h.2
          omega
        have hc := gl_count hk hne
        set N := (Finset.univ.filter fun M : Matrix (Fin b) (Fin b) (ZMod 2) => IsUnit M).card with hN
        have hN0 : (0 : ℝ) < N := by
          rw [hN]; exact_mod_cast Finset.card_pos.2 ⟨1, by simp⟩
        have hs : ∑ M, matLaw b 0 M * (if low hk (M.mulVec (c q₀) +
            Vrest B c q₀ ⟨q₀.val + 0, hlt⟩) = 0 then 1 else 0) =
            ((Finset.univ.filter fun M : Matrix (Fin b) (Fin b) (ZMod 2) => IsUnit M).filter fun M =>
              low hk (M.mulVec (c q₀)) = 0).card * (1 / N : ℝ) := by
          rw [Finset.filter_filter, ← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
          refine Finset.sum_congr rfl fun M _ => ?_
          rw [hr0, add_zero]
          unfold matLaw
          by_cases h1 : IsUnit M <;> by_cases h2 : low hk (M.mulVec (c q₀)) = 0 <;> simp [h1, h2, hN]
        rw [hs, mul_one_div, div_mul_eq_mul_div, div_le_one hN0]
        exact_mod_cast hc
      · have hc := mat_count hk hne (Vrest B c q₀ ⟨q₀.val + j, hlt⟩)
        set N := Fintype.card (Matrix (Fin b) (Fin b) (ZMod 2)) with hN
        have hN0 : (0 : ℝ) < N := by rw [hN]; exact_mod_cast Fintype.card_pos
        have hs : ∑ M, matLaw b j M * (if low hk (M.mulVec (c q₀) +
            Vrest B c q₀ ⟨q₀.val + j, hlt⟩) = 0 then 1 else 0) =
            ((Finset.univ : Finset (Matrix (Fin b) (Fin b) (ZMod 2))).filter fun M =>
              low hk (M.mulVec (c q₀) + Vrest B c q₀ ⟨q₀.val + j, hlt⟩) = 0).card * (1 / N : ℝ) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
          refine Finset.sum_congr rfl fun M _ => ?_
          unfold matLaw
          rw [ite_eq_right hj0]
          split_ifs <;> simp [hN]
        rw [hs, mul_one_div, div_mul_eq_mul_div, div_le_one hN0]
        exact_mod_cast hc
    · simp only [p, ite_eq_right hj]
      calc _ ≤ ∑ M, matLaw b j M := Finset.sum_le_sum fun M _ => by
            have := matLaw_nonneg (b := b) j M
            split_ifs <;> simp [this]
        _ = 1 := matLaw_sum j

/-- Union form of the collision bound, over the length of the agreeing prefix. -/
theorem collision_le {T : ℕ} (hk : k ≤ b) (c : Fin T → Fin b → ZMod 2) :
    EB b T (fun B => if ∀ s, low hk (Vc B c s) = 0 then 1 else 0) ≤
      ∑ q ∈ Finset.range (T + 1), ((1 / 2 : ℝ) ^ k) ^ (T - q) *
        (if ∀ s : Fin T, s.val < q → c s = 0 then 1 else 0) := by
  have hnn : ∀ q ∈ Finset.range (T + 1), 0 ≤ ((1 / 2 : ℝ) ^ k) ^ (T - q) *
      (if ∀ s : Fin T, s.val < q → c s = 0 then (1 : ℝ) else 0) := fun q _ => by positivity
  by_cases h0 : c = 0
  · refine le_trans ?_ (Finset.single_le_sum hnn (Finset.self_mem_range_succ T))
    rw [ite_eq_left fun s _ => by rw [h0]; rfl, Nat.sub_self, pow_zero, one_mul]
    calc _ ≤ EB b T fun _ => 1 := EB_mono fun B => by split_ifs <;> norm_num
      _ = 1 := by unfold EB; simp only [mul_one]; exact EB_weights T
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
    have hex : ∃ n, ∃ h : n < T, c ⟨n, h⟩ ≠ 0 := ⟨i.val, i.2, hi⟩
    obtain ⟨hlt, hne⟩ := Nat.find_spec hex
    have hmin : ∀ q : Fin T, q.val < Nat.find hex → c q = 0 := fun q hq => by
      by_contra hc
      exact Nat.find_min hex hq ⟨q.2, hc⟩
    refine le_trans (collision_first hk (q₀ := ⟨Nat.find hex, hlt⟩) (fun q hq => hmin q hq) hne) ?_
    refine le_trans ?_ (Finset.single_le_sum hnn
      (Finset.mem_range.2 (by omega : Nat.find hex < T + 1)))
    rw [ite_eq_left hmin, mul_one]

end Toeplitz
end InfoTheory.PaperProofs.UniversalPolarCodesCompoundGap
