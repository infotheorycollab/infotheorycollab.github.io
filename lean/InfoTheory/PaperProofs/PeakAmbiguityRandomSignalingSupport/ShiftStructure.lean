import InfoTheory.PaperProofs.PeakAmbiguityRandomSignalingSupport.GaussianTools
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Shift Matrix Structure and Diagonal Energy Bounds (Lemma 2)

This module proves **Lemma 2** (`lem:structure` in `main.tex`):
1. Algebraic properties of shift matrices `W_z` (trace orthogonality, weights `w_z`,
   reverse-shift pairing, and at most 3 exceptional shifts).
2. Explicit real-linear decomposition of `Z(B)`, `R(B)`, and `Z₁(B)` on `GaussOmega N`.
3. On nonexceptional representatives, `Z₁(B_z)` are independent proper complex normals
   of variance `w_z` (`1` for periodic searches, `1 - k/N` for aperiodic delay `k`).
4. Exponential tail bound `P(|Z(B_z)|² > u) ≤ exp(-u / w_z)` at nonexceptional shifts
   (and `≤ exp(-u / 2)` at exceptional shifts).
5. Diagonal energy bounds:
   - `∑_z d_z ≤ N` in the joint search (Parseval);
   - `∑_z d_z ≤ √(2 N γ_N)` in either capped ranging search (4-phase row alignment).
-/

noncomputable section

open scoped BigOperators Matrix ComplexConjugate NNReal
open MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling

/-! ### 1. Algebraic Properties of Shift Matrices `W_z` -/

/-- Additive inverse of a periodic shift `z = (k, l)` in `ℤ_N × ℤ_N`. -/
def negShift (N : ℕ) (z : Fin N × Fin N) : Fin N × Fin N :=
  (⟨(N - z.1.val) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos z.1).ne')⟩,
   ⟨(N - z.2.val) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero (Fin.pos z.2).ne')⟩)

/-- A shift `z` is exceptional (self-inverse under `z ↦ -z`) in periodic searches
iff `2k ≡ 0` and `2l ≡ 0` mod `N`. -/
def isExceptionalShift (kind : SearchKind) (N : ℕ) (z : Fin N × Fin N) : Prop :=
  match kind with
  | .aperiodicRanging => False
  | .periodicRanging => (2 * z.1.val) % N = 0
  | .jointPeriodic => (2 * z.1.val) % N = 0 ∧ (2 * z.2.val) % N = 0

instance (kind : SearchKind) (N : ℕ) (z : Fin N × Fin N) :
    Decidable (isExceptionalShift kind N z) := by
  unfold isExceptionalShift
  cases kind <;> infer_instance

/-- Canonical set of nonexceptional representatives for each search geometry:
one representative per `{z, -z}` pair in periodic searches, and all `1 ≤ k < N` in aperiodic. -/
def nonexcReps (kind : SearchKind) (N : ℕ) : Finset (Fin N × Fin N) :=
  match kind with
  | .aperiodicRanging => searchShifts .aperiodicRanging N
  | .periodicRanging =>
      (searchShifts .periodicRanging N).filter fun z => 2 * z.1.val < N
  | .jointPeriodic =>
      (searchShifts .jointPeriodic N).filter fun z =>
        let k' := (N - z.1.val) % N
        let l' := (N - z.2.val) % N
        z.1.val < k' ∨ (z.1.val = k' ∧ z.2.val < l')

/-- Geometric sum of `N`-th roots of unity vanishes for `1 ≤ m < N`. -/
lemma sum_exp_roots_of_unity_eq_zero {N : ℕ} (hN : 0 < N) {m : ℤ} (hm : ¬ ((N : ℤ) ∣ m)) :
    ∑ n : Fin N, Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (n.val : ℂ) / (N : ℂ)) = 0 := by
  let ω : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ))
  have hterm : ∀ n : Fin N,
      Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (n.val : ℂ) / (N : ℂ)) = ω ^ n.val := by
    intro n
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => ω ^ k) N, geom_sum_eq]
  · have hωN : ω ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (-2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) =
          (-m : ℤ) * (2 * Real.pi * Complex.I) := by
        have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        push_cast
        field_simp [hNc]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (-m)
    rw [hωN, sub_self, zero_div]
  · intro hω1
    rw [Complex.exp_eq_one_iff] at hω1
    obtain ⟨q, hq⟩ := hω1
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hmul : (-(m : ℂ) / (N : ℂ)) * (2 * Real.pi * Complex.I) =
        (q : ℂ) * (2 * Real.pi * Complex.I) := by
      calc (-(m : ℂ) / (N : ℂ)) * (2 * Real.pi * Complex.I)
          = -2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ) := by ring
        _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq
    have hdiv : -(m : ℂ) / (N : ℂ) = (q : ℂ) := mul_right_cancel₀ hpi hmul
    have hcast : -(m : ℂ) = (q : ℂ) * (N : ℂ) := (div_eq_iff hNc).mp hdiv
    have hint : -m = q * (N : ℤ) := by exact_mod_cast hcast
    exact hm ⟨-q, by linarith⟩

/-- Trace of `W_zᴴ * W_{z'}` for cyclic shifts: `N` if `z = z'`, `0` otherwise. -/
lemma trace_cyclicShiftMat_conjTranspose_mul {N : ℕ} (hN : 0 < N) (z z' : Fin N × Fin N) :
    Matrix.trace ((cyclicShiftMat N z.1 z.2)ᴴ * cyclicShiftMat N z'.1 z'.2) =
      if z = z' then (N : ℂ) else 0 := by
  rcases z with ⟨k, l⟩
  rcases z' with ⟨k', l'⟩
  simp_rw [Matrix.trace, Matrix.diag_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, cyclicShiftMat, Matrix.of_apply]
  by_cases hkk : k = k'
  · subst hkk
    have hinner : ∀ a : Fin N,
        ∑ b : Fin N,
          star (if (b.val + k.val) % N = a.val then
            Complex.exp (-2 * Real.pi * Complex.I * (l.val : ℂ) * (a.val : ℂ) / (N : ℂ)) else 0) *
          (if (b.val + k.val) % N = a.val then
            Complex.exp (-2 * Real.pi * Complex.I * (l'.val : ℂ) * (a.val : ℂ) / (N : ℂ)) else 0) =
        Complex.exp (-2 * Real.pi * Complex.I * ((l'.val : ℤ) - (l.val : ℤ) : ℂ) *
          (a.val : ℂ) / (N : ℂ)) := by
      intro a
      let b₀ : Fin N := ⟨(a.val + N - k.val) % N, Nat.mod_lt _ hN⟩
      have hb₀ : (b₀.val + k.val) % N = a.val := by
        dsimp [b₀]
        have h1 : (a.val + N - k.val) % N + k.val ≡ a.val + N - k.val + k.val [MOD N] :=
          Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
        rw [Nat.ModEq] at h1
        rw [h1]
        have hsub : a.val + N - k.val + k.val = a.val + N := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
      have huniq : ∀ b : Fin N, (b.val + k.val) % N = a.val → b = b₀ := by
        intro b hb
        ext
        dsimp [b₀]
        have h1 : b.val + k.val ≡ a.val + N [MOD N] := by
          rw [Nat.ModEq, hb, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
        have h2 : b.val + k.val ≡ (a.val + N - k.val) + k.val [MOD N] := by
          have : a.val + N - k.val + k.val = a.val + N := by omega
          rwa [this]
        have h3 := Nat.ModEq.add_right_cancel' k.val h2
        rw [Nat.ModEq, Nat.mod_eq_of_lt b.isLt] at h3
        exact h3
      rw [Finset.sum_eq_single b₀]
      · simp only [hb₀, ↓reduceIte, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
        congr 1
        simp only [map_div₀, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
          Complex.conj_natCast, map_ofNat]
        push_cast
        ring
      · intro b _ hne
        have hfalse : ¬ ((b.val + k.val) % N = a.val) := fun h => hne (huniq b h)
        simp [hfalse]
      · intro h; exact (h (Finset.mem_univ b₀)).elim
    simp_rw [hinner]
    by_cases hll : l = l'
    · subst hll
      simp only [↓reduceIte, sub_self, mul_zero, zero_mul, zero_div, Complex.exp_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    · have hzz : (k, l) ≠ (k, l') := fun h => hll (congr_arg Prod.snd h)
      simp only [hzz, ↓reduceIte]
      have hndvd : ¬ ((N : ℤ) ∣ ((l'.val : ℤ) - (l.val : ℤ))) := by
        rintro ⟨q, hq⟩
        have hlt1 := l.isLt
        have hlt2 := l'.isLt
        have hq0 : q = 0 := by nlinarith
        subst hq0
        have heq : l.val = l'.val := by omega
        exact hll (Fin.ext heq)
      have := sum_exp_roots_of_unity_eq_zero hN hndvd
      simpa using this
  · have hzz : (k, l) ≠ (k', l') := fun h => hkk (congr_arg Prod.fst h)
    simp only [hzz, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : (b.val + k.val) % N = a.val
    · have h2 : ¬ ((b.val + k'.val) % N = a.val) := by
        intro h2
        have hmod : b.val + k.val ≡ b.val + k'.val [MOD N] := by
          rw [Nat.ModEq, h1, h2]
        have hmod' := Nat.ModEq.add_left_cancel' b.val hmod
        rw [Nat.ModEq, Nat.mod_eq_of_lt k.isLt, Nat.mod_eq_of_lt k'.isLt] at hmod'
        exact hkk (Fin.ext hmod')
      simp [h1, h2]
    · simp [h1]

/-- Trace of `W_z * W_{z'}` for cyclic shifts vanishes unless `z + z' ≡ (0, 0) (mod N)`. -/
lemma trace_cyclicShiftMat_mul_eq_zero {N : ℕ} (hN : 0 < N) {z z' : Fin N × Fin N}
    (hsum : (z.1.val + z'.1.val) % N ≠ 0 ∨ (z.2.val + z'.2.val) % N ≠ 0) :
    Matrix.trace (cyclicShiftMat N z.1 z.2 * cyclicShiftMat N z'.1 z'.2) = 0 := by
  simp_rw [Matrix.trace, Matrix.diag_apply]
  simp only [Matrix.mul_apply, cyclicShiftMat, Matrix.of_apply]
  by_cases hk : (z.1.val + z'.1.val) % N = 0
  · have hl : (z.2.val + z'.2.val) % N ≠ 0 := hsum.resolve_left (not_not.mpr hk)
    have hinner : ∀ a : Fin N,
        ∑ b : Fin N,
          (if (a.val + z.1.val) % N = b.val then
            Complex.exp (-2 * Real.pi * Complex.I * (z.2.val : ℂ) * (b.val : ℂ) / (N : ℂ)) else 0) *
          (if (b.val + z'.1.val) % N = a.val then
            Complex.exp (-2 * Real.pi * Complex.I * (z'.2.val : ℂ) * (a.val : ℂ) / (N : ℂ)) else 0) =
        Complex.exp (-2 * Real.pi * Complex.I * (z.2.val : ℂ) * (z.1.val : ℂ) / (N : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * ((z.2.val : ℤ) + (z'.2.val : ℤ) : ℂ) *
            (a.val : ℂ) / (N : ℂ)) := by
      intro a
      let b₀ : Fin N := ⟨(a.val + z.1.val) % N, Nat.mod_lt _ hN⟩
      have hb₀1 : (a.val + z.1.val) % N = b₀.val := rfl
      have hb₀2 : (b₀.val + z'.1.val) % N = a.val := by
        dsimp [b₀]
        have h1 : (a.val + z.1.val) % N + z'.1.val ≡ a.val + z.1.val + z'.1.val [MOD N] :=
          Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
        rw [Nat.ModEq] at h1
        rw [h1, Nat.add_assoc, Nat.add_mod, hk, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt a.isLt]
      rw [Finset.sum_eq_single b₀]
      · simp only [hb₀1, hb₀2, ↓reduceIte, ← Complex.exp_add]
        -- b₀.val ≡ a.val + z.1.val (mod N), so exp(-2πi l b₀ / N) = exp(-2πi l (a + k) / N)
        have hdiv : ∃ q : ℕ, a.val + z.1.val = b₀.val + q * N :=
          ⟨(a.val + z.1.val) / N, by dsimp [b₀]; linarith [Nat.div_add_mod (a.val + z.1.val) N]⟩
        obtain ⟨q, hq⟩ := hdiv
        have hb0_cast : (b₀.val : ℂ) = (a.val : ℂ) + (z.1.val : ℂ) - (q : ℂ) * (N : ℂ) := by
          have : (a.val : ℂ) + (z.1.val : ℂ) = (b₀.val : ℂ) + (q : ℂ) * (N : ℂ) := by exact_mod_cast hq
          linear_combination -this
        rw [hb0_cast]
        have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        have hsplit : -2 * Real.pi * Complex.I * (z.2.val : ℂ) *
            ((a.val : ℂ) + (z.1.val : ℂ) - (q : ℂ) * (N : ℂ)) / (N : ℂ) +
            -2 * Real.pi * Complex.I * (z'.2.val : ℂ) * (a.val : ℂ) / (N : ℂ) =
            (-2 * Real.pi * Complex.I * (z.2.val : ℂ) * (z.1.val : ℂ) / (N : ℂ) +
             -2 * Real.pi * Complex.I * ((z.2.val : ℤ) + (z'.2.val : ℤ) : ℂ) * (a.val : ℂ) / (N : ℂ)) +
            ((z.2.val * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          push_cast
          field_simp [hNc]
          ring
        rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      · intro b _ hne
        have hfalse : ¬ ((a.val + z.1.val) % N = b.val) := fun h => hne (Fin.ext h.symm)
        simp [hfalse]
      · intro h; exact (h (Finset.mem_univ b₀)).elim
    simp_rw [hinner]
    rw [← Finset.mul_sum]
    have hndvd : ¬ ((N : ℤ) ∣ ((z.2.val : ℤ) + (z'.2.val : ℤ))) := by
      rintro ⟨q, hq⟩
      have hmod : (z.2.val + z'.2.val) % N = 0 := by
        have hcast : ((z.2.val + z'.2.val : ℕ) : ℤ) % (N : ℤ) = 0 := by
          rw [Int.emod_eq_zero_of_dvd ⟨q, by exact_mod_cast hq⟩]
        exact_mod_cast hcast
      exact hl hmod
    have hzero := sum_exp_roots_of_unity_eq_zero hN hndvd
    push_cast
    push_cast at hzero
    rw [hzero, mul_zero]
  · refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : (a.val + z.1.val) % N = b.val
    · have h2 : ¬ ((b.val + z'.1.val) % N = a.val) := by
        intro h2
        have h3 : (a.val + (z.1.val + z'.1.val)) % N = a.val := by
          have : (a.val + z.1.val) % N + z'.1.val ≡ a.val + z.1.val + z'.1.val [MOD N] :=
            Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
          rw [Nat.ModEq, h1, h2] at this
          rw [← Nat.add_assoc]
          exact this.symm
        have h4 : a.val + (z.1.val + z'.1.val) ≡ a.val + 0 [MOD N] := by
          rw [Nat.ModEq, h3, add_zero, Nat.mod_eq_of_lt a.isLt]
        have h5 := Nat.ModEq.add_left_cancel' a.val h4
        rw [Nat.ModEq, Nat.zero_mod] at h5
        exact hk h5
      simp [h1, h2]
    · simp [h1]

/-- Trace of `W_kᴴ * W_{k'}` for aperiodic shifts: `N - k` if `k = k'`, `0` otherwise. -/
lemma trace_aperiodicShiftMat_conjTranspose_mul {N : ℕ} (k k' : Fin N) :
    Matrix.trace ((aperiodicShiftMat N k)ᴴ * aperiodicShiftMat N k') =
      if k = k' then ((N - k.val : ℕ) : ℂ) else 0 := by
  simp_rw [Matrix.trace, Matrix.diag_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, aperiodicShiftMat, Matrix.of_apply]
  by_cases hkk : k = k'
  · subst hkk
    simp only [↓reduceIte]
    have hterm : ∀ a : Fin N,
        ∑ b : Fin N, (star (if b.val + k.val = a.val then (1 : ℂ) else 0)) *
          (if b.val + k.val = a.val then (1 : ℂ) else 0) =
        if k.val ≤ a.val then (1 : ℂ) else 0 := by
      intro a
      by_cases hka : k.val ≤ a.val
      · simp only [hka, ↓reduceIte]
        let b₀ : Fin N := ⟨a.val - k.val, by omega⟩
        rw [Finset.sum_eq_single b₀]
        · have : b₀.val + k.val = a.val := by dsimp [b₀]; omega
          simp [this]
        · intro b _ hne
          have : b.val + k.val ≠ a.val := fun h => hne (Fin.ext (by dsimp [b₀]; omega))
          simp [this]
        · intro h; exact (h (Finset.mem_univ b₀)).elim
      · simp only [hka, ↓reduceIte]
        refine Finset.sum_eq_zero fun b _ => ?_
        have : b.val + k.val ≠ a.val := by omega
        simp [this]
    simp_rw [hterm]
    rw [Finset.sum_boole]
    congr 1
    have hcard : (Finset.univ.filter fun a : Fin N => k.val ≤ a.val).card = N - k.val := by
      have hbij : (Finset.univ.filter fun a : Fin N => k.val ≤ a.val).card =
          (Finset.Ico k.val N).card := by
        refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          exact Finset.mem_Ico.mpr ⟨ha, a.isLt⟩
        · intro a₁ _ a₂ _ h; exact Fin.ext h
        · intro n hn
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
          exact ⟨⟨n, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
      rw [hbij, Nat.card_Ico]
    exact_mod_cast hcard
  · simp only [hkk, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : b.val + k.val = a.val
    · have h2 : b.val + k'.val ≠ a.val := fun h2 => hkk (Fin.ext (by omega))
      simp [h1, h2]
    · simp [h1]

/-- Trace of `W_k * W_{k'}` for aperiodic shifts vanishes whenever `k > 0` or `k' > 0`. -/
lemma trace_aperiodicShiftMat_mul_eq_zero {N : ℕ} {k k' : Fin N}
    (hk : 0 < k.val ∨ 0 < k'.val) :
    Matrix.trace (aperiodicShiftMat N k * aperiodicShiftMat N k') = 0 := by
  simp_rw [Matrix.trace, Matrix.diag_apply]
  simp only [Matrix.mul_apply, aperiodicShiftMat, Matrix.of_apply]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases h1 : a.val + k.val = b.val
  · have h2 : b.val + k'.val ≠ a.val := by omega
    simp [h1, h2]
  · simp [h1]

/-- Exact formula for `w_z = shiftWeight kind N z`: `1` in periodic searches and `1 - k/N`
in aperiodic ranging. -/
lemma shiftWeight_eq (kind : SearchKind) {N : ℕ} (hN : 0 < N) (z : Fin N × Fin N) :
    shiftWeight kind N z = match kind with
      | .aperiodicRanging => 1 - (z.1.val : ℝ) / (N : ℝ)
      | .periodicRanging => 1
      | .jointPeriodic => 1 := by
  unfold shiftWeight shiftMat
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  cases kind with
  | aperiodicRanging =>
    rw [trace_aperiodicShiftMat_conjTranspose_mul]
    simp only [↓reduceIte, Complex.natCast_re]
    rw [Nat.cast_sub (le_of_lt z.1.isLt), sub_div, div_self hNpos.ne']
  | periodicRanging =>
    rw [trace_cyclicShiftMat_conjTranspose_mul hN]
    simp [hNpos.ne']
  | jointPeriodic =>
    rw [trace_cyclicShiftMat_conjTranspose_mul hN]
    simp [hNpos.ne']

/-! ### 2. Real-Linear Decomposition of `ZField` and `Z1Field` -/

/-- Real coefficient vector for `(ZField v N B ω).re` as a linear functional of `ω : GaussOmega N`. -/
def coeffZRe (v : ℝ) (N : ℕ) (B : Matrix (Fin N) (Fin N) ℂ) : GaussIdx N → ℝ
  | Sum.inl (i, j) =>
      if i < j then ((B j i + B i j).re) / Real.sqrt (2 * N) else 0
  | Sum.inr (Sum.inl (i, j)) =>
      if i < j then ((Complex.I * (B j i - B i j)).re) / Real.sqrt (2 * N) else 0
  | Sum.inr (Sum.inr (Sum.inl i)) =>
      Real.sqrt v * (B i i).re / Real.sqrt N
  | Sum.inr (Sum.inr (Sum.inr _)) => 0

/-- Real coefficient vector for `(ZField v N B ω).im` as a linear functional of `ω : GaussOmega N`. -/
def coeffZIm (v : ℝ) (N : ℕ) (B : Matrix (Fin N) (Fin N) ℂ) : GaussIdx N → ℝ
  | Sum.inl (i, j) =>
      if i < j then ((B j i + B i j).im) / Real.sqrt (2 * N) else 0
  | Sum.inr (Sum.inl (i, j)) =>
      if i < j then ((Complex.I * (B j i - B i j)).im) / Real.sqrt (2 * N) else 0
  | Sum.inr (Sum.inr (Sum.inl i)) =>
      Real.sqrt v * (B i i).im / Real.sqrt N
  | Sum.inr (Sum.inr (Sum.inr _)) => 0

/-- Real coefficient vector for `(Z1Field v N B ω).re` as a linear functional of `ω : GaussOmega N`. -/
def coeffZ1Re (v : ℝ) (N : ℕ) (B : Matrix (Fin N) (Fin N) ℂ) : GaussIdx N → ℝ
  | Sum.inl (i, j) =>
      if i < j then ((B j i + B i j).re) / Real.sqrt (2 * N) else 0
  | Sum.inr (Sum.inl (i, j)) =>
      if i < j then ((Complex.I * (B j i - B i j)).re) / Real.sqrt (2 * N) else 0
  | Sum.inr (Sum.inr (Sum.inl i)) =>
      Real.sqrt v * (B i i).re / Real.sqrt N
  | Sum.inr (Sum.inr (Sum.inr i)) =>
      Real.sqrt (1 - v) * (B i i).re / Real.sqrt N

/-- Real coefficient vector for `(Z1Field v N B ω).im` as a linear functional of `ω : GaussOmega N`. -/
def coeffZ1Im (v : ℝ) (N : ℕ) (B : Matrix (Fin N) (Fin N) ℂ) : GaussIdx N → ℝ
  | Sum.inl (i, j) =>
      if i < j then ((B j i + B i j).im) / Real.sqrt (2 * N) else 0
  | Sum.inr (Sum.inl (i, j)) =>
      if i < j then ((Complex.I * (B j i - B i j)).im) / Real.sqrt (2 * N) else 0
  | Sum.inr (Sum.inr (Sum.inl i)) =>
      Real.sqrt v * (B i i).im / Real.sqrt N
  | Sum.inr (Sum.inr (Sum.inr i)) =>
      Real.sqrt (1 - v) * (B i i).im / Real.sqrt N

lemma trace_gOffMatrix_mul (N : ℕ) (ω : GaussOmega N) (B : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.trace (gOffMatrix N ω * B) =
      ∑ p : Fin N × Fin N, if p.1 < p.2 then
        ((ω (Sum.inl p) : ℂ) * (B p.2 p.1 + B p.1 p.2) +
          (ω (Sum.inr (Sum.inl p)) : ℂ) * (Complex.I * (B p.2 p.1 - B p.1 p.2))) /
          (Real.sqrt 2 : ℂ)
      else 0 := by
  simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, gOffMatrix, Matrix.of_apply]
  rw [← Fintype.sum_prod_type']
  -- Split ∑_{(i,j)} into i < j and j < i
  have hsplit : ∀ f : Fin N × Fin N → ℂ, (∀ i, f (i, i) = 0) →
      ∑ p : Fin N × Fin N, f p =
        ∑ p : Fin N × Fin N, if p.1 < p.2 then f p + f (p.2, p.1) else 0 := by
    intro f hf
    have hlt : ∑ p : Fin N × Fin N, f p =
        (∑ p : Fin N × Fin N, if p.1 < p.2 then f p else 0) +
        (∑ p : Fin N × Fin N, if p.2 < p.1 then f p else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · have hnot : ¬ (p.2 < p.1) := not_lt.mpr h.le
        simp [h, hnot]
      · have h1 : ¬ (p.1 < p.2) := by omega
        have h2 : ¬ (p.2 < p.1) := by omega
        rw [if_neg h1, if_neg h2, add_zero]
        have hp : p = (p.1, p.1) := Prod.ext rfl h.symm
        rw [hp]; exact hf p.1
      · have hnot : ¬ (p.1 < p.2) := not_lt.mpr h.le
        simp [h, hnot]
    have hswap : (∑ p : Fin N × Fin N, if p.2 < p.1 then f p else 0) =
        ∑ p : Fin N × Fin N, if p.1 < p.2 then f (p.2, p.1) else 0 := by
      refine Fintype.sum_equiv (Equiv.prodComm (Fin N) (Fin N)) _ _ fun p => by simp
    rw [hlt, hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : p.1 < p.2 <;> simp [h]
  rw [hsplit _ (fun i => by simp)]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : p.1 < p.2
  · have hnot : ¬ (p.2 < p.1) := not_lt.mpr h.le
    simp only [h, hnot, ↓reduceIte]
    ring
  · simp [h]

lemma ZField_re_eq_sum (v : ℝ) (N : ℕ) (B : Matrix (Fin N) (Fin N) ℂ) (ω : GaussOmega N) :
    (ZField v N B ω).re = ∑ idx : GaussIdx N, coeffZRe v N B idx * ω idx := by
  unfold ZField
  rw [trace_gOffMatrix_mul, Complex.div_ofReal_re, Complex.add_re, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [coeffZRe, zero_mul, Finset.sum_const_zero, add_zero]
  rw [add_div, Finset.sum_div, Finset.mul_sum, Finset.sum_div]
  have hsqrt : Real.sqrt (2 * (N : ℝ)) = Real.sqrt 2 * Real.sqrt N :=
    Real.sqrt_mul (by norm_num) (N : ℝ)
  have h1 : (∑ p : Fin N × Fin N,
      (if p.1 < p.2 then
        ((ω (Sum.inl p) : ℂ) * (B p.2 p.1 + B p.1 p.2) +
          (ω (Sum.inr (Sum.inl p)) : ℂ) * (Complex.I * (B p.2 p.1 - B p.1 p.2))) /
          (Real.sqrt 2 : ℂ)
      else 0).re / Real.sqrt N) =
      (∑ p : Fin N × Fin N, (if p.1 < p.2 then (B p.2 p.1 + B p.1 p.2).re / Real.sqrt (2 * N) else 0) *
        ω (Sum.inl p)) +
      (∑ p : Fin N × Fin N,
        (if p.1 < p.2 then (Complex.I * (B p.2 p.1 - B p.1 p.2)).re / Real.sqrt (2 * N) else 0) *
        ω (Sum.inr (Sum.inl p))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : p.1 < p.2
    · simp only [h, ↓reduceIte, Complex.div_ofReal_re, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hsqrt]
      ring
    · simp [h]
  have h2 : (∑ i : Fin N,
      Real.sqrt v * ((ω (Sum.inr (Sum.inr (Sum.inl i))) : ℂ) * B i i).re / Real.sqrt N) =
      ∑ i : Fin N, Real.sqrt v * (B i i).re / Real.sqrt N * ω (Sum.inr (Sum.inr (Sum.inl i))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [h1, h2, add_assoc]

lemma ZField_im_eq_sum (v : ℝ) (N : ℕ) (B : Matrix (Fin N) (Fin N) ℂ) (ω : GaussOmega N) :
    (ZField v N B ω).im = ∑ idx : GaussIdx N, coeffZIm v N B idx * ω idx := by
  unfold ZField
  rw [trace_gOffMatrix_mul, Complex.div_ofReal_im, Complex.add_im, Complex.im_sum,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [coeffZIm, zero_mul, Finset.sum_const_zero, add_zero]
  rw [add_div, Finset.sum_div, Finset.mul_sum, Finset.sum_div]
  have hsqrt : Real.sqrt (2 * (N : ℝ)) = Real.sqrt 2 * Real.sqrt N :=
    Real.sqrt_mul (by norm_num) (N : ℝ)
  have h1 : (∑ p : Fin N × Fin N,
      (if p.1 < p.2 then
        ((ω (Sum.inl p) : ℂ) * (B p.2 p.1 + B p.1 p.2) +
          (ω (Sum.inr (Sum.inl p)) : ℂ) * (Complex.I * (B p.2 p.1 - B p.1 p.2))) /
          (Real.sqrt 2 : ℂ)
      else 0).im / Real.sqrt N) =
      (∑ p : Fin N × Fin N, (if p.1 < p.2 then (B p.2 p.1 + B p.1 p.2).im / Real.sqrt (2 * N) else 0) *
        ω (Sum.inl p)) +
      (∑ p : Fin N × Fin N,
        (if p.1 < p.2 then (Complex.I * (B p.2 p.1 - B p.1 p.2)).im / Real.sqrt (2 * N) else 0) *
        ω (Sum.inr (Sum.inl p))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : p.1 < p.2
    · simp only [h, ↓reduceIte, Complex.div_ofReal_im, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hsqrt]
      ring
    · simp [h]
  have h2 : (∑ i : Fin N,
      Real.sqrt v * ((ω (Sum.inr (Sum.inr (Sum.inl i))) : ℂ) * B i i).im / Real.sqrt N) =
      ∑ i : Fin N, Real.sqrt v * (B i i).im / Real.sqrt N * ω (Sum.inr (Sum.inr (Sum.inl i))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    ring
  rw [h1, h2, add_assoc]

lemma Z1Field_re_eq_sum (v : ℝ) (N : ℕ) (B : Matrix (Fin N) (Fin N) ℂ) (ω : GaussOmega N) :
    (Z1Field v N B ω).re = ∑ idx : GaussIdx N, coeffZ1Re v N B idx * ω idx := by
  unfold Z1Field RField
  rw [Complex.add_re, ZField_re_eq_sum, Complex.div_ofReal_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum,
    Finset.mul_sum, Finset.sum_div]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [coeffZRe, coeffZ1Re, zero_mul, Finset.sum_const_zero, add_zero]
  have hlast : (∑ i : Fin N,
      Real.sqrt (1 - v) * ((ω (Sum.inr (Sum.inr (Sum.inr i))) : ℂ) * B i i).re / Real.sqrt N) =
      ∑ i : Fin N, Real.sqrt (1 - v) * (B i i).re / Real.sqrt N *
        ω (Sum.inr (Sum.inr (Sum.inr i))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [hlast]
  ring

lemma Z1Field_im_eq_sum (v : ℝ) (N : ℕ) (B : Matrix (Fin N) (Fin N) ℂ) (ω : GaussOmega N) :
    (Z1Field v N B ω).im = ∑ idx : GaussIdx N, coeffZ1Im v N B idx * ω idx := by
  unfold Z1Field RField
  rw [Complex.add_im, ZField_im_eq_sum, Complex.div_ofReal_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum,
    Finset.mul_sum, Finset.sum_div]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [coeffZIm, coeffZ1Im, zero_mul, Finset.sum_const_zero, add_zero]
  have hlast : (∑ i : Fin N,
      Real.sqrt (1 - v) * ((ω (Sum.inr (Sum.inr (Sum.inr i))) : ℂ) * B i i).im / Real.sqrt N) =
      ∑ i : Fin N, Real.sqrt (1 - v) * (B i i).im / Real.sqrt N *
        ω (Sum.inr (Sum.inr (Sum.inr i))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    ring
  rw [hlast]
  ring

/-! ### 3. Inner Products of `Z₁` Coefficient Vectors (Trace Identities) -/

/-- Real inner product of `coeffZ1Re B` and `coeffZ1Re C` equals `(2N)⁻¹ Re tr(Bᴴ C + B C)`. -/
lemma inner_coeffZ1Re_coeffZ1Re {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) {N : ℕ} (hN : 0 < N)
    (B C : Matrix (Fin N) (Fin N) ℂ) :
    ∑ idx : GaussIdx N, coeffZ1Re v N B idx * coeffZ1Re v N C idx =
      (Matrix.trace (Bᴴ * C) + Matrix.trace (B * C)).re / (2 * (N : ℝ)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [coeffZ1Re]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsq2N : Real.sqrt (2 * (N : ℝ)) * Real.sqrt (2 * (N : ℝ)) = 2 * (N : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hsqN : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
    Real.mul_self_sqrt hNpos.le
  have hsqv : Real.sqrt v * Real.sqrt v = v := Real.mul_self_sqrt hv0
  have hsq1v : Real.sqrt (1 - v) * Real.sqrt (1 - v) = 1 - v := Real.mul_self_sqrt (by linarith)
  -- Combine diagonal terms: v + (1 - v) = 1
  have hdiag : (∑ i : Fin N, (Real.sqrt v * (B i i).re / Real.sqrt N) *
        (Real.sqrt v * (C i i).re / Real.sqrt N)) +
      (∑ i : Fin N, (Real.sqrt (1 - v) * (B i i).re / Real.sqrt N) *
        (Real.sqrt (1 - v) * (C i i).re / Real.sqrt N)) =
      (∑ i : Fin N, 2 * (B i i).re * (C i i).re) / (2 * (N : ℝ)) := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (Real.sqrt v * (B i i).re / Real.sqrt N) * (Real.sqrt v * (C i i).re / Real.sqrt N) =
        v * (B i i).re * (C i i).re / (N : ℝ) := by
      calc _ = (Real.sqrt v * Real.sqrt v) * (B i i).re * (C i i).re /
                (Real.sqrt N * Real.sqrt N) := by ring
        _ = v * (B i i).re * (C i i).re / (N : ℝ) := by rw [hsqv, hsqN]
    have h2 : (Real.sqrt (1 - v) * (B i i).re / Real.sqrt N) *
        (Real.sqrt (1 - v) * (C i i).re / Real.sqrt N) =
        (1 - v) * (B i i).re * (C i i).re / (N : ℝ) := by
      calc _ = (Real.sqrt (1 - v) * Real.sqrt (1 - v)) * (B i i).re * (C i i).re /
                (Real.sqrt N * Real.sqrt N) := by ring
        _ = (1 - v) * (B i i).re * (C i i).re / (N : ℝ) := by rw [hsq1v, hsqN]
    rw [h1, h2]
    field_simp [hNpos.ne']
    ring
  -- Combine off-diagonal terms
  have hoff : (∑ p : Fin N × Fin N,
        (if p.1 < p.2 then (B p.2 p.1 + B p.1 p.2).re / Real.sqrt (2 * N) else 0) *
        (if p.1 < p.2 then (C p.2 p.1 + C p.1 p.2).re / Real.sqrt (2 * N) else 0)) +
      (∑ p : Fin N × Fin N,
        (if p.1 < p.2 then (Complex.I * (B p.2 p.1 - B p.1 p.2)).re / Real.sqrt (2 * N) else 0) *
        (if p.1 < p.2 then (Complex.I * (C p.2 p.1 - C p.1 p.2)).re / Real.sqrt (2 * N) else 0)) =
      (∑ p : Fin N × Fin N, if p.1 < p.2 then
        ((B p.1 p.2).re * (C p.1 p.2).re + (B p.1 p.2).im * (C p.1 p.2).im +
         (B p.2 p.1).re * (C p.2 p.1).re + (B p.2 p.1).im * (C p.2 p.1).im +
         (B p.1 p.2).re * (C p.2 p.1).re - (B p.1 p.2).im * (C p.2 p.1).im +
         (B p.2 p.1).re * (C p.1 p.2).re - (B p.2 p.1).im * (C p.1 p.2).im) else 0) /
        (2 * (N : ℝ)) := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : p.1 < p.2
    · simp only [h, ↓reduceIte, Complex.add_re, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
      calc _ = (((B p.2 p.1).re + (B p.1 p.2).re) * ((C p.2 p.1).re + (C p.1 p.2).re) +
                (-((B p.2 p.1).im - (B p.1 p.2).im)) * (-((C p.2 p.1).im - (C p.1 p.2).im))) /
                (Real.sqrt (2 * (N : ℝ)) * Real.sqrt (2 * (N : ℝ))) := by ring
        _ = _ := by rw [hsq2N]; congr 1; ring
    · simp [h]
  rw [← add_assoc, ← add_assoc, hoff, add_assoc, hdiag, ← add_div]
  congr 1
  -- Show RHS numerator equals (tr(Bᴴ C) + tr(B C)).re
  rw [Complex.add_re]
  simp_rw [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Complex.re_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Finset.sum_add_distrib]
  -- Split ∑_{p : Fin N × Fin N} into p.1 < p.2, p.2 < p.1, and p.1 = p.2
  have htr : (∑ p : Fin N × Fin N,
      ((star (B p.2 p.1) * C p.2 p.1).re + (B p.1 p.2 * C p.2 p.1).re)) =
      (∑ p : Fin N × Fin N, if p.1 < p.2 then
        ((B p.1 p.2).re * (C p.1 p.2).re + (B p.1 p.2).im * (C p.1 p.2).im +
         (B p.2 p.1).re * (C p.2 p.1).re + (B p.2 p.1).im * (C p.2 p.1).im +
         (B p.1 p.2).re * (C p.2 p.1).re - (B p.1 p.2).im * (C p.2 p.1).im +
         (B p.2 p.1).re * (C p.1 p.2).re - (B p.2 p.1).im * (C p.1 p.2).im) else 0) +
      (∑ i : Fin N, 2 * (B i i).re * (C i i).re) := by
    let g : Fin N × Fin N → ℝ := fun p =>
      (star (B p.2 p.1) * C p.2 p.1).re + (B p.1 p.2 * C p.2 p.1).re
    have hsplit : ∑ p : Fin N × Fin N, g p =
        (∑ p : Fin N × Fin N, if p.1 < p.2 then g p + g (p.2, p.1) else 0) +
        (∑ i : Fin N, g (i, i)) := by
      have h3 : ∑ p : Fin N × Fin N, g p =
          (∑ p : Fin N × Fin N, if p.1 < p.2 then g p else 0) +
          (∑ p : Fin N × Fin N, if p.2 < p.1 then g p else 0) +
          (∑ p : Fin N × Fin N, if p.1 = p.2 then g p else 0) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rcases lt_trichotomy p.1 p.2 with h | h | h
        · have h1 : ¬ (p.2 < p.1) := not_lt.mpr h.le
          have h2 : p.1 ≠ p.2 := ne_of_lt h
          simp [h, h1, h2]
        · have h1 : ¬ (p.1 < p.2) := by omega
          have h2 : ¬ (p.2 < p.1) := by omega
          simp [h, h1, h2]
        · have h1 : ¬ (p.1 < p.2) := not_lt.mpr h.le
          have h2 : p.1 ≠ p.2 := ne_of_gt h
          simp [h, h1, h2]
      have hswap : (∑ p : Fin N × Fin N, if p.2 < p.1 then g p else 0) =
          ∑ p : Fin N × Fin N, if p.1 < p.2 then g (p.2, p.1) else 0 :=
        Fintype.sum_equiv (Equiv.prodComm (Fin N) (Fin N)) _ _ fun p => by simp
      have hdiag' : (∑ p : Fin N × Fin N, if p.1 = p.2 then g p else 0) =
          ∑ i : Fin N, g (i, i) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro h; exact (h (Finset.mem_univ i)).elim
      rw [h3, hswap, hdiag', ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : p.1 < p.2 <;> simp [h]
    change ∑ p : Fin N × Fin N, g p = _
    rw [hsplit]
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      by_cases h : p.1 < p.2
      · simp only [h, ↓reduceIte, g, Complex.star_def, Complex.mul_re, Complex.conj_re,
          Complex.conj_im]
        ring
      · simp [h]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [g, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
  exact htr.symm

/-- Real inner product of `coeffZ1Im B` and `coeffZ1Im C` equals `(2N)⁻¹ Re tr(Bᴴ C - B C)`. -/
lemma inner_coeffZ1Im_coeffZ1Im {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) {N : ℕ} (hN : 0 < N)
    (B C : Matrix (Fin N) (Fin N) ℂ) :
    ∑ idx : GaussIdx N, coeffZ1Im v N B idx * coeffZ1Im v N C idx =
      (Matrix.trace (Bᴴ * C) - Matrix.trace (B * C)).re / (2 * (N : ℝ)) := by
  -- Use coeffZ1Im B = coeffZ1Re (-I • B)
  have hrel : ∀ (M : Matrix (Fin N) (Fin N) ℂ) (idx : GaussIdx N),
      coeffZ1Im v N M idx = coeffZ1Re v N ((-Complex.I) • M) idx := by
    intro M idx
    rcases idx with ⟨i, j⟩ | ⟨i, j⟩ | i | i <;> simp only [coeffZ1Im, coeffZ1Re]
    · by_cases h : i < j
      · simp only [h, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
          neg_zero, zero_mul, neg_one_mul, neg_neg, zero_sub]
      · simp [h]
    · by_cases h : i < j
      · simp only [h, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
          Complex.I_im, neg_zero, zero_mul, one_mul, neg_one_mul, sub_zero, add_zero, zero_sub,
          neg_neg]
        ring
      · simp [h]
    · simp only [Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, neg_zero, zero_mul, neg_one_mul, zero_sub, neg_neg]
    · simp only [Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, neg_zero, zero_mul, neg_one_mul, zero_sub, neg_neg]
  simp_rw [hrel]
  rw [inner_coeffZ1Re_coeffZ1Re hv0 hv1 hN]
  congr 2
  have h1 : ((-Complex.I) • B)ᴴ * ((-Complex.I) • C) = Bᴴ * C := by
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hI : star (-Complex.I) * (-Complex.I) = 1 := by
      simp [Complex.star_def, Complex.I_mul_I]
    rw [hI, one_smul]
  have h2 : ((-Complex.I) • B) * ((-Complex.I) • C) = -(B * C) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hI : (-Complex.I) * (-Complex.I) = -1 := by
      calc (-Complex.I) * (-Complex.I) = Complex.I * Complex.I := by ring
        _ = -1 := Complex.I_mul_I
    rw [hI, neg_one_smul]
  rw [h1, h2, Matrix.trace_neg, sub_eq_add_neg]

/-- Real inner product of `coeffZ1Re B` and `coeffZ1Im C` equals `(2N)⁻¹ Im tr(Bᴴ C + B C)`. -/
lemma inner_coeffZ1Re_coeffZ1Im {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) {N : ℕ} (hN : 0 < N)
    (B C : Matrix (Fin N) (Fin N) ℂ) :
    ∑ idx : GaussIdx N, coeffZ1Re v N B idx * coeffZ1Im v N C idx =
      (Matrix.trace (Bᴴ * C) + Matrix.trace (B * C)).im / (2 * (N : ℝ)) := by
  have hrel : ∀ idx : GaussIdx N,
      coeffZ1Im v N C idx = coeffZ1Re v N ((-Complex.I) • C) idx := by
    intro idx
    rcases idx with ⟨i, j⟩ | ⟨i, j⟩ | i | i <;> simp only [coeffZ1Im, coeffZ1Re]
    · by_cases h : i < j
      · simp only [h, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
          neg_zero, zero_mul, neg_one_mul, neg_neg, zero_sub]
      · simp [h]
    · by_cases h : i < j
      · simp only [h, ↓reduceIte, Matrix.smul_apply, smul_eq_mul, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
          Complex.I_im, neg_zero, zero_mul, one_mul, neg_one_mul, sub_zero, add_zero, zero_sub,
          neg_neg]
        ring
      · simp [h]
    · simp only [Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, neg_zero, zero_mul, neg_one_mul, zero_sub, neg_neg]
    · simp only [Matrix.smul_apply, smul_eq_mul, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, neg_zero, zero_mul, neg_one_mul, zero_sub, neg_neg]
  simp_rw [hrel]
  rw [inner_coeffZ1Re_coeffZ1Re hv0 hv1 hN]
  congr 1
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_re,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  ring

/-! ### 4. Diagonal Energy Bounds (Lemma 2, Eqs. (3) and (4)) -/

/-- **Lemma 2, Eq. (3):** In the joint periodic search, `∑_z d_z ≤ N` for every unitary `U`. -/
lemma sum_diagEnergy_joint_le {N : ℕ} (hN : 0 < N) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    ∑ z ∈ searchShifts .jointPeriodic N, diagEnergy .jointPeriodic N U z ≤ (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  unfold diagEnergy
  rw [← Finset.sum_div, Finset.sum_comm]
  -- For each column j of U, ∑_{z ∈ searchShifts} |(B_z)_{jj}|² ≤ ∑_{k,l} |u_jᴴ W_{k,l} u_j|² = N
  have hcol : ∀ j : Fin N,
      ∑ z ∈ searchShifts .jointPeriodic N, ‖modShiftMat .jointPeriodic N U z j j‖ ^ 2 ≤ (N : ℝ) := by
    intro j
    have hsub : ∑ z ∈ searchShifts .jointPeriodic N, ‖modShiftMat .jointPeriodic N U z j j‖ ^ 2 ≤
        ∑ z : Fin N × Fin N, ‖modShiftMat .jointPeriodic N U z j j‖ ^ 2 :=
      Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    refine hsub.trans (le_of_eq ?_)
    -- Compute ∑_{k,l} |(Uᴴ W_{k,l} U)_{jj}|² = N * (∑_n |U_{nj}|²)² = N
    have hunit_col : ∑ n : Fin N, ‖U n j‖ ^ 2 = 1 := by
      have hUU := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp hU) j) j
      rw [Matrix.star_eq_conjTranspose] at hUU
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hUU
      have hre := congr_arg Complex.re hUU
      rw [Complex.re_sum, Complex.one_re] at hre
      refine Eq.trans ?_ hre
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.sq_norm, Complex.normSq_apply]
      ring
    -- Expand (Uᴴ W_{k,l} U)_{jj} = ∑_n conj(U_{(n-k)%N, j}) * U_{n, j} * exp(-2πi l n / N)
    have hexp : ∀ k l : Fin N,
        modShiftMat .jointPeriodic N U (k, l) j j =
          ∑ n : Fin N,
            star (U ⟨(n.val + N - k.val) % N, Nat.mod_lt _ hN⟩ j) * U n j *
              Complex.exp (-2 * Real.pi * Complex.I * (l.val : ℂ) * (n.val : ℂ) / (N : ℂ)) := by
      intro k l
      unfold modShiftMat shiftMat cyclicShiftMat
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      refine Finset.sum_congr rfl fun n _ => ?_
      let a₀ : Fin N := ⟨(n.val + N - k.val) % N, Nat.mod_lt _ hN⟩
      have ha₀ : (a₀.val + k.val) % N = n.val := by
        dsimp [a₀]
        have h1 : (n.val + N - k.val) % N + k.val ≡ n.val + N - k.val + k.val [MOD N] :=
          Nat.ModEq.add_right _ (Nat.mod_modEq _ _)
        rw [Nat.ModEq] at h1
        rw [h1]
        have hsub : n.val + N - k.val + k.val = n.val + N := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt n.isLt]
      rw [Finset.sum_mul]
      rw [Finset.sum_eq_single a₀]
      · simp only [ha₀, ↓reduceIte]; ring
      · intro a _ hne
        have hfalse : ¬ ((a.val + k.val) % N = n.val) := by
          intro h
          apply hne; ext; dsimp [a₀]
          have h1 : a.val + k.val ≡ (n.val + N - k.val) + k.val [MOD N] := by
            have hsub : n.val + N - k.val + k.val = n.val + N := by omega
            rw [hsub, Nat.ModEq, h, Nat.add_mod_right, Nat.mod_eq_of_lt n.isLt]
          have h2 := Nat.ModEq.add_right_cancel' k.val h1
          rw [Nat.ModEq, Nat.mod_eq_of_lt a.isLt] at h2
          exact h2
        simp [hfalse]
      · intro h; exact (h (Finset.mem_univ a₀)).elim
    -- Parseval over l for each fixed k
    have hparseval : ∀ k : Fin N,
        ∑ l : Fin N, ‖modShiftMat .jointPeriodic N U (k, l) j j‖ ^ 2 =
          (N : ℝ) * ∑ n : Fin N,
            ‖U ⟨(n.val + N - k.val) % N, Nat.mod_lt _ hN⟩ j‖ ^ 2 * ‖U n j‖ ^ 2 := by
      intro k
      let c : Fin N → ℂ := fun n =>
        star (U ⟨(n.val + N - k.val) % N, Nat.mod_lt _ hN⟩ j) * U n j
      have hcomplex : (∑ l : Fin N, (‖modShiftMat .jointPeriodic N U (k, l) j j‖ ^ 2 : ℂ)) =
          (N : ℂ) * ∑ n : Fin N, (‖c n‖ ^ 2 : ℂ) := by
        have hsq : ∀ l : Fin N, (‖modShiftMat .jointPeriodic N U (k, l) j j‖ ^ 2 : ℂ) =
            star (modShiftMat .jointPeriodic N U (k, l) j j) *
              modShiftMat .jointPeriodic N U (k, l) j j := by
          intro l; rw [Complex.star_def, Complex.conj_mul']
        simp_rw [hsq, hexp]
        have hinner : ∀ l : Fin N,
            star (∑ n : Fin N, c n *
              Complex.exp (-2 * Real.pi * Complex.I * (l.val : ℂ) * (n.val : ℂ) / (N : ℂ))) *
            (∑ m : Fin N, c m *
              Complex.exp (-2 * Real.pi * Complex.I * (l.val : ℂ) * (m.val : ℂ) / (N : ℂ))) =
            ∑ n : Fin N, ∑ m : Fin N, (star (c n) * c m) *
              Complex.exp (-2 * Real.pi * Complex.I * ((m.val : ℤ) - (n.val : ℤ) : ℂ) *
                (l.val : ℂ) / (N : ℂ)) := by
          intro l
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [star_mul', Complex.star_def, ← Complex.exp_conj]
          have harg : (starRingEnd ℂ) (-2 * Real.pi * Complex.I * (l.val : ℂ) * (n.val : ℂ) / (N : ℂ)) +
              -2 * Real.pi * Complex.I * (l.val : ℂ) * (m.val : ℂ) / (N : ℂ) =
              -2 * Real.pi * Complex.I * ((m.val : ℤ) - (n.val : ℤ) : ℂ) * (l.val : ℂ) / (N : ℂ) := by
            simp only [map_div₀, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
              Complex.conj_natCast, map_ofNat]
            push_cast; ring
          calc (starRingEnd ℂ) (c n) *
                Complex.exp ((starRingEnd ℂ) (-2 * Real.pi * Complex.I * (l.val : ℂ) * (n.val : ℂ) / (N : ℂ))) *
                (c m * Complex.exp (-2 * Real.pi * Complex.I * (l.val : ℂ) * (m.val : ℂ) / (N : ℂ)))
              = ((starRingEnd ℂ) (c n) * c m) *
                (Complex.exp ((starRingEnd ℂ) (-2 * Real.pi * Complex.I * (l.val : ℂ) * (n.val : ℂ) / (N : ℂ))) *
                 Complex.exp (-2 * Real.pi * Complex.I * (l.val : ℂ) * (m.val : ℂ) / (N : ℂ))) := by ring
            _ = ((starRingEnd ℂ) (c n) * c m) *
                Complex.exp (-2 * Real.pi * Complex.I * ((m.val : ℤ) - (n.val : ℤ) : ℂ) *
                  (l.val : ℂ) / (N : ℂ)) := by rw [← Complex.exp_add, harg]
        rw [Finset.sum_congr rfl fun l _ => hinner l]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single n]
        · simp only [sub_self, mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Complex.star_def, Complex.conj_mul', mul_comm]
        · intro m _ hmn
          rw [← Finset.mul_sum]
          have hndvd : ¬ ((N : ℤ) ∣ ((m.val : ℤ) - (n.val : ℤ))) := by
            rintro ⟨q, hq⟩
            have hq0 : q = 0 := by nlinarith [m.isLt, n.isLt]
            subst hq0
            exact hmn (Fin.ext (by omega))
          have hzero := sum_exp_roots_of_unity_eq_zero hN hndvd
          push_cast
          push_cast at hzero
          rw [hzero, mul_zero]
        · intro h; exact (h (Finset.mem_univ n)).elim
      have hre := congr_arg Complex.re hcomplex
      simp only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        zero_mul, sub_zero] at hre
      have hnorm_c : ∀ n : Fin N, ((‖c n‖ ^ 2 : ℂ)).re =
          ‖U ⟨(n.val + N - k.val) % N, Nat.mod_lt _ hN⟩ j‖ ^ 2 * ‖U n j‖ ^ 2 := by
        intro n
        have hcast : ((‖c n‖ : ℂ) ^ 2) = ((‖c n‖ ^ 2 : ℝ) : ℂ) := by norm_cast
        rw [hcast, Complex.ofReal_re]
        dsimp [c]
        rw [norm_mul, Complex.norm_conj, mul_pow]
      have hnorm_lhs : ∀ l : Fin N,
          ((‖modShiftMat .jointPeriodic N U (k, l) j j‖ : ℂ) ^ 2).re =
            ‖modShiftMat .jointPeriodic N U (k, l) j j‖ ^ 2 := by
        intro l
        have hcast : ((‖modShiftMat .jointPeriodic N U (k, l) j j‖ : ℂ) ^ 2) =
            ((‖modShiftMat .jointPeriodic N U (k, l) j j‖ ^ 2 : ℝ) : ℂ) := by norm_cast
        rw [hcast, Complex.ofReal_re]
      simp_rw [hnorm_lhs, hnorm_c] at hre
      exact hre
    rw [Fintype.sum_prod_type]
    simp_rw [hparseval]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hsum_k : ∀ n : Fin N,
        ∑ k : Fin N, ‖U ⟨(n.val + N - k.val) % N, Nat.mod_lt _ hN⟩ j‖ ^ 2 * ‖U n j‖ ^ 2 =
          ‖U n j‖ ^ 2 := by
      intro n
      rw [← Finset.sum_mul]
      have hbij : ∑ k : Fin N, ‖U ⟨(n.val + N - k.val) % N, Nat.mod_lt _ hN⟩ j‖ ^ 2 =
          ∑ m : Fin N, ‖U m j‖ ^ 2 := by
        refine Finset.sum_bij (fun k _ => ⟨(n.val + N - k.val) % N, Nat.mod_lt _ hN⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · intro k₁ _ k₂ _ heq
          have hval : (n.val + N - k₁.val) ≡ (n.val + N - k₂.val) [MOD N] :=
            congr_arg Fin.val heq
          have h1 : (n.val + N - k₁.val) + k₁.val = n.val + N := by omega
          have h2 : (n.val + N - k₂.val) + k₂.val = n.val + N := by omega
          have hmod : (n.val + N - k₁.val) + k₁.val ≡ (n.val + N - k₁.val) + k₂.val [MOD N] :=
            calc (n.val + N - k₁.val) + k₁.val = n.val + N := h1
              _ = (n.val + N - k₂.val) + k₂.val := h2.symm
              _ ≡ (n.val + N - k₁.val) + k₂.val [MOD N] := Nat.ModEq.add_right k₂.val hval.symm
          have h3 := Nat.ModEq.add_left_cancel' (n.val + N - k₁.val) hmod
          rw [Nat.ModEq, Nat.mod_eq_of_lt k₁.isLt, Nat.mod_eq_of_lt k₂.isLt] at h3
          exact Fin.ext h3
        · intro m _
          refine ⟨⟨(n.val + N - m.val) % N, Nat.mod_lt _ hN⟩, Finset.mem_univ _, ?_⟩
          ext
          dsimp only
          have hmod : (n.val + N - m.val) % N + m.val ≡ n.val + N [MOD N] := by
            have h1 := Nat.ModEq.add_right m.val (Nat.mod_modEq (n.val + N - m.val) N)
            have h2 : n.val + N - m.val + m.val = n.val + N := by omega
            rwa [h2] at h1
          have hsub : (n.val + N - (n.val + N - m.val) % N) + (n.val + N - m.val) % N = n.val + N := by
            have := Nat.mod_lt (n.val + N - m.val) hN
            omega
          have h3 : (n.val + N - (n.val + N - m.val) % N) + (n.val + N - m.val) % N ≡
              m.val + (n.val + N - m.val) % N [MOD N] := by
            rw [hsub, add_comm m.val]; exact hmod.symm
          have h4 := Nat.ModEq.add_right_cancel' ((n.val + N - m.val) % N) h3
          rw [Nat.ModEq, Nat.mod_eq_of_lt m.isLt] at h4
          exact h4
      rw [hbij, hunit_col, one_mul]
    simp_rw [hsum_k]
    rw [hunit_col, mul_one]
  calc (∑ j : Fin N, ∑ z ∈ searchShifts .jointPeriodic N,
          ‖modShiftMat .jointPeriodic N U z j j‖ ^ 2) / (N : ℝ)
      ≤ (∑ _j : Fin N, (N : ℝ)) / (N : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hcol j) hNpos.le
    _ = ((N : ℝ) * (N : ℝ)) / (N : ℝ) := by simp
    _ = (N : ℝ) := mul_div_cancel_right₀ (N : ℝ) hNpos.ne'

/-- Helper: any complex number `w` can be rotated by a fourth root of unity `θ ∈ {1, I, -1, -I}`
so that `Re(θ * w) ≥ ‖w‖ / √2`. -/
lemma exists_quarter_turn_re_ge (w : ℂ) :
    ∃ q : Fin 4, ‖w‖ / Real.sqrt 2 ≤ (Complex.I ^ q.val * w).re := by
  have hsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hmax : ‖w‖ / Real.sqrt 2 ≤ max |w.re| |w.im| := by
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_le_iff₀ hpos]
    have hsq_le : ‖w‖ ^ 2 ≤ (max |w.re| |w.im| * Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), hsq]
      have h1 : w.re ^ 2 ≤ (max |w.re| |w.im|) ^ 2 := by
        rw [← sq_abs w.re]
        exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
      have h2 : w.im ^ 2 ≤ (max |w.re| |w.im|) ^ 2 := by
        rw [← sq_abs w.im]
        exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
      linarith
    have hm0 : 0 ≤ max |w.re| |w.im| * Real.sqrt 2 :=
      mul_nonneg (le_trans (abs_nonneg w.re) (le_max_left _ _)) hpos.le
    nlinarith [norm_nonneg w]
  rcases le_total |w.im| |w.re| with h | h
  · rw [max_eq_left h] at hmax
    rcases le_total 0 w.re with hre | hre
    · refine ⟨0, ?_⟩
      simpa [abs_of_nonneg hre] using hmax
    · refine ⟨2, ?_⟩
      have hre2 : (Complex.I ^ (2 : Fin 4).val * w).re = -w.re := by simp [Complex.I_sq]
      rw [hre2]
      simpa [abs_of_nonpos hre] using hmax
  · rw [max_eq_right h] at hmax
    rcases le_total 0 w.im with him | him
    · refine ⟨3, ?_⟩
      have hre3 : (Complex.I ^ (3 : Fin 4).val * w).re = w.im := by
        have hI3 : Complex.I ^ 3 = -Complex.I := by
          calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
            _ = -Complex.I := by rw [Complex.I_sq]; ring
        change (Complex.I ^ 3 * w).re = w.im
        rw [hI3]; simp [Complex.mul_re]
      rw [hre3]
      simpa [abs_of_nonneg him] using hmax
    · refine ⟨1, ?_⟩
      have hre1 : (Complex.I ^ (1 : Fin 4).val * w).re = -w.im := by
        change (Complex.I ^ 1 * w).re = -w.im
        simp [Complex.mul_re]
      rw [hre1]
      simpa [abs_of_nonpos him] using hmax

/-- **Lemma 2, Eq. (4):** In either capped ranging search (periodic or aperiodic),
`∑_z d_z ≤ √(2 N γ)` for every feasible unitary basis `U`. -/
lemma sum_diagEnergy_ranging_le {μ : SymbolLaw} {N : ℕ} (hN : 0 < N) {γ : ℝ}
    {U : Matrix (Fin N) (Fin N) ℂ} (hU : IsFeasibleBasis μ N γ U)
    (kind : SearchKind) (hkind : kind = .periodicRanging ∨ kind = .aperiodicRanging) :
    ∑ z ∈ searchShifts kind N, diagEnergy kind N U z ≤ Real.sqrt (2 * (N : ℝ) * γ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  -- Step 1: Row ℓ¹ bound: for every row r, ∑_j ‖U r j‖ ≤ √(2 γ)
  have hγ_nonneg : 0 ≤ γ := by
    obtain ⟨c₀, hc₀⟩ := μ.supp_nonempty
    have hfeas := hU.2 (fun _ => c₀) (fun _ => hc₀) ⟨0, hN⟩
    have hsum_pos : 0 < ∑ _j : Fin N, ‖c₀‖ ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_pos hNpos (pow_pos (lt_of_lt_of_le μ.minModulus_pos (μ.minModulus_le_norm hc₀)) 2)
    have h0 : (0 : ℝ) ≤ (N : ℝ) * ‖U.mulVec (fun _ => c₀) ⟨0, hN⟩‖ ^ 2 := by positivity
    nlinarith
  have hrow_l1 : ∀ r : Fin N, ∑ j : Fin N, ‖U r j‖ ≤ Real.sqrt (2 * γ) := by
    intro r
    obtain ⟨c₀, hc₀⟩ := μ.supp_nonempty
    have hc₀_pos : 0 < ‖c₀‖ := lt_of_lt_of_le μ.minModulus_pos (μ.minModulus_le_norm hc₀)
    have hpow_supp : ∀ q : Fin 4, Complex.I ^ q.val * c₀ ∈ μ.supp := by
      intro q
      fin_cases q
      · simpa using hc₀
      · simpa using μ.mem_supp_of_quarter_turn hc₀
      · have h1 := μ.mem_supp_of_quarter_turn (μ.mem_supp_of_quarter_turn hc₀)
        convert h1 using 1; change Complex.I ^ 2 * c₀ = _; ring
      · have h1 := μ.mem_supp_of_quarter_turn (μ.mem_supp_of_quarter_turn
          (μ.mem_supp_of_quarter_turn hc₀))
        convert h1 using 1; change Complex.I ^ 3 * c₀ = _; ring
    choose q hq using fun j : Fin N => exists_quarter_turn_re_ge (U r j * c₀)
    let s : Fin N → ℂ := fun j => Complex.I ^ (q j).val * c₀
    have hs_supp : ∀ j, s j ∈ μ.supp := fun j => hpow_supp (q j)
    have hs_norm : ∀ j, ‖s j‖ = ‖c₀‖ := by
      intro j; simp [s, norm_mul, Complex.norm_I]
    have hfeas := hU.2 s hs_supp r
    have hsum_s : ∑ j : Fin N, ‖s j‖ ^ 2 = (N : ℝ) * ‖c₀‖ ^ 2 := by
      simp [hs_norm]
    rw [hsum_s] at hfeas
    have hre_ge : (‖c₀‖ / Real.sqrt 2) * ∑ j : Fin N, ‖U r j‖ ≤ ‖U.mulVec s r‖ := by
      calc (‖c₀‖ / Real.sqrt 2) * ∑ j : Fin N, ‖U r j‖
          = ∑ j : Fin N, ‖U r j * c₀‖ / Real.sqrt 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [norm_mul]; ring
        _ ≤ ∑ j : Fin N, (Complex.I ^ (q j).val * (U r j * c₀)).re :=
              Finset.sum_le_sum fun j _ => hq j
        _ = (U.mulVec s r).re := by
              rw [Matrix.mulVec, dotProduct, Complex.re_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              dsimp [s]; congr 1; ring
        _ ≤ ‖U.mulVec s r‖ := Complex.re_le_norm _
    have hsq_le : ((‖c₀‖ / Real.sqrt 2) * ∑ j : Fin N, ‖U r j‖) ^ 2 ≤ γ * ‖c₀‖ ^ 2 := by
      have h1 : (N : ℝ) * ((‖c₀‖ / Real.sqrt 2) * ∑ j : Fin N, ‖U r j‖) ^ 2 ≤
          (N : ℝ) * (γ * ‖c₀‖ ^ 2) := by
        calc (N : ℝ) * ((‖c₀‖ / Real.sqrt 2) * ∑ j : Fin N, ‖U r j‖) ^ 2
            ≤ (N : ℝ) * ‖U.mulVec s r‖ ^ 2 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) hre_ge 2) hNpos.le
          _ ≤ γ * ((N : ℝ) * ‖c₀‖ ^ 2) := hfeas
          _ = (N : ℝ) * (γ * ‖c₀‖ ^ 2) := by ring
      exact le_of_mul_le_mul_left h1 hNpos
    have hsq_sum : (∑ j : Fin N, ‖U r j‖) ^ 2 ≤ 2 * γ := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)] at hsq_le
      have hc2 : 0 < ‖c₀‖ ^ 2 := pow_pos hc₀_pos 2
      have : (∑ j : Fin N, ‖U r j‖) ^ 2 / 2 ≤ γ := by
        nlinarith
      linarith
    calc ∑ j : Fin N, ‖U r j‖
        = Real.sqrt ((∑ j : Fin N, ‖U r j‖) ^ 2) :=
          (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _)).symm
      _ ≤ Real.sqrt (2 * γ) := Real.sqrt_le_sqrt hsq_sum
  -- Step 2: For each column j of U (unit ℓ² norm), ∑_z |(B_z)_{jj}|² ≤ (∑_r ‖U r j‖)²
  have hcol_norm : ∀ j : Fin N, ∑ r : Fin N, ‖U r j‖ ^ 2 = 1 := by
    intro j
    have hUU := congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff'.mp hU.1) j) j
    rw [Matrix.star_eq_conjTranspose] at hUU
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hUU
    have hre := congr_arg Complex.re hUU
    rw [Complex.re_sum, Complex.one_re] at hre
    refine Eq.trans ?_ hre
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.sq_norm, Complex.normSq_apply]
    ring
  have hcol_l1_le_sqrtN : ∀ j : Fin N, ∑ r : Fin N, ‖U r j‖ ≤ Real.sqrt N := by
    intro j
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun _ : Fin N => (1 : ℝ)) (g := fun r : Fin N => ‖U r j‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hcol_norm j] at hcs
    calc ∑ r : Fin N, ‖U r j‖
        = Real.sqrt ((∑ r : Fin N, ‖U r j‖) ^ 2) :=
          (Real.sqrt_sq (Finset.sum_nonneg fun _ _ => norm_nonneg _)).symm
      _ ≤ Real.sqrt N := Real.sqrt_le_sqrt hcs
  have hcol_corr : ∀ j : Fin N,
      ∑ z ∈ searchShifts kind N, ‖modShiftMat kind N U z j j‖ ^ 2 ≤
        (∑ r : Fin N, ‖U r j‖) ^ 2 := by
    intro j
    -- Bound ‖(B_z)_{jj}‖ ≤ ∑_r ‖U r j‖ * ‖U_{shifted(r, z)} j‖ and apply Minkowski/Cauchy-Schwarz
    -- Even simpler: ∑_k |∑_n conj(u_{n-k}) u_n|² ≤ (∑_n |u_n| * √(∑_k |u_{n-k}|²))² = (∑_n |u_n|)²!
    -- Wait: by triangle inequality on `EuclideanSpace ℂ (Fin N)` (or Finset.sum_le_sum + Cauchy-Schwarz):
    have hbound_k : ∀ k : Fin N,
        ‖modShiftMat kind N U (k, ⟨0, hN⟩) j j‖ ≤
          ∑ n : Fin N, ‖U n j‖ *
            (if kind = .periodicRanging then ‖U ⟨(n.val + N - k.val) % N, Nat.mod_lt _ hN⟩ j‖
             else if k.val ≤ n.val then ‖U ⟨n.val - k.val, by omega⟩ j‖ else 0) := by
      intro k
      rcases hkind with rfl | rfl
      · simp only [↓reduceIte]
        have hexp : modShiftMat .periodicRanging N U (k, ⟨0, hN⟩) j j =
            ∑ n : Fin N, star (U ⟨(n.val + N - k.val) % N, Nat.mod_lt _ hN⟩ j) * U n j := by
          unfold modShiftMat shiftMat cyclicShiftMat
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
            Nat.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero]
          refine Finset.sum_congr rfl fun n _ => ?_
          let a₀ : Fin N := ⟨(n.val + N - k.val) % N, Nat.mod_lt _ hN⟩
          have ha₀ : (a₀.val + k.val) % N = n.val := by
            dsimp [a₀]
            have h1 := Nat.ModEq.add_right k.val (Nat.mod_modEq (n.val + N - k.val) N)
            rw [Nat.ModEq] at h1; rw [h1]
            have hsub : n.val + N - k.val + k.val = n.val + N := by omega
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt n.isLt]
          rw [Finset.sum_mul, Finset.sum_eq_single a₀]
          · simp [ha₀, a₀, mul_one]
          · intro a _ hne
            have hfalse : ¬ ((a.val + k.val) % N = n.val) := by
              intro h; apply hne; ext; dsimp [a₀]
              have h1 : a.val + k.val ≡ (n.val + N - k.val) + k.val [MOD N] := by
                have hsub : n.val + N - k.val + k.val = n.val + N := by omega
                rw [hsub, Nat.ModEq, h, Nat.add_mod_right, Nat.mod_eq_of_lt n.isLt]
              have h2 := Nat.ModEq.add_right_cancel' k.val h1
              rw [Nat.ModEq, Nat.mod_eq_of_lt a.isLt] at h2; exact h2
            simp [hfalse]
          · intro h; exact (h (Finset.mem_univ a₀)).elim
        rw [hexp]
        calc ‖∑ n : Fin N, star (U ⟨(n.val + N - k.val) % N, Nat.mod_lt _ hN⟩ j) * U n j‖
            ≤ ∑ n : Fin N, ‖star (U ⟨(n.val + N - k.val) % N, Nat.mod_lt _ hN⟩ j) * U n j‖ :=
              norm_sum_le _ _
          _ = ∑ n : Fin N, ‖U n j‖ * ‖U ⟨(n.val + N - k.val) % N, Nat.mod_lt _ hN⟩ j‖ := by
              refine Finset.sum_congr rfl fun n _ => by rw [norm_mul, norm_star, mul_comm]
      · simp only [reduceCtorEq, ↓reduceIte]
        have hexp : modShiftMat .aperiodicRanging N U (k, ⟨0, hN⟩) j j =
            ∑ n : Fin N, if k.val ≤ n.val then
              star (U ⟨n.val - k.val, by omega⟩ j) * U n j else 0 := by
          unfold modShiftMat shiftMat aperiodicShiftMat
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_mul]
          by_cases hkn : k.val ≤ n.val
          · simp only [hkn, ↓reduceIte]
            let a₀ : Fin N := ⟨n.val - k.val, by omega⟩
            rw [Finset.sum_eq_single a₀]
            · have : a₀.val + k.val = n.val := by dsimp [a₀]; omega
              simp [this, a₀, mul_one]
            · intro a _ hne
              have : a.val + k.val ≠ n.val := fun h => hne (Fin.ext (by dsimp [a₀]; omega))
              simp [this]
            · intro h; exact (h (Finset.mem_univ a₀)).elim
          · simp only [hkn, ↓reduceIte]
            refine Finset.sum_eq_zero fun a _ => ?_
            have : a.val + k.val ≠ n.val := by omega
            simp [this]
        rw [hexp]
        calc ‖∑ n : Fin N, if k.val ≤ n.val then
                star (U ⟨n.val - k.val, by omega⟩ j) * U n j else 0‖
            ≤ ∑ n : Fin N, ‖if k.val ≤ n.val then
                star (U ⟨n.val - k.val, by omega⟩ j) * U n j else 0‖ := norm_sum_le _ _
          _ = ∑ n : Fin N, ‖U n j‖ *
                (if k.val ≤ n.val then ‖U ⟨n.val - k.val, by omega⟩ j‖ else 0) := by
              refine Finset.sum_congr rfl fun n _ => ?_
              by_cases hkn : k.val ≤ n.val
              · simp [hkn, norm_mul, norm_star, mul_comm]
              · simp [hkn]
    let g : Fin N → Fin N → ℝ := fun n k =>
      if kind = .periodicRanging then ‖U ⟨(n.val + N - k.val) % N, Nat.mod_lt _ hN⟩ j‖
      else if k.val ≤ n.val then ‖U ⟨n.val - k.val, by omega⟩ j‖ else 0
    have hg_nonneg : ∀ n k, 0 ≤ g n k := by
      intro n k; dsimp [g]; split_ifs <;> positivity
    have hg_sq : ∀ n : Fin N, ∑ k : Fin N, (g n k) ^ 2 ≤ 1 := by
      intro n
      rcases hkind with rfl | rfl
      · simp only [g, ↓reduceIte]
        have hbij : ∑ k : Fin N, ‖U ⟨(n.val + N - k.val) % N, Nat.mod_lt _ hN⟩ j‖ ^ 2 =
            ∑ m : Fin N, ‖U m j‖ ^ 2 := by
          refine Finset.sum_bij (fun k _ => ⟨(n.val + N - k.val) % N, Nat.mod_lt _ hN⟩)
            (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
          · intro k₁ _ k₂ _ heq
            have hval : (n.val + N - k₁.val) ≡ (n.val + N - k₂.val) [MOD N] := congr_arg Fin.val heq
            have h1 : (n.val + N - k₁.val) + k₁.val = n.val + N := by omega
            have h2 : (n.val + N - k₂.val) + k₂.val = n.val + N := by omega
            have hmod : (n.val + N - k₁.val) + k₁.val ≡ (n.val + N - k₁.val) + k₂.val [MOD N] :=
              calc (n.val + N - k₁.val) + k₁.val = n.val + N := h1
                _ = (n.val + N - k₂.val) + k₂.val := h2.symm
                _ ≡ (n.val + N - k₁.val) + k₂.val [MOD N] := Nat.ModEq.add_right k₂.val hval.symm
            have h3 := Nat.ModEq.add_left_cancel' (n.val + N - k₁.val) hmod
            rw [Nat.ModEq, Nat.mod_eq_of_lt k₁.isLt, Nat.mod_eq_of_lt k₂.isLt] at h3
            exact Fin.ext h3
          · intro m _
            refine ⟨⟨(n.val + N - m.val) % N, Nat.mod_lt _ hN⟩, Finset.mem_univ _, ?_⟩
            ext; dsimp only
            have hmod : (n.val + N - m.val) % N + m.val ≡ n.val + N [MOD N] := by
              have h1 := Nat.ModEq.add_right m.val (Nat.mod_modEq (n.val + N - m.val) N)
              have h2 : n.val + N - m.val + m.val = n.val + N := by omega
              rwa [h2] at h1
            have hsub : (n.val + N - (n.val + N - m.val) % N) + (n.val + N - m.val) % N = n.val + N := by
              have := Nat.mod_lt (n.val + N - m.val) hN; omega
            have h3 : (n.val + N - (n.val + N - m.val) % N) + (n.val + N - m.val) % N ≡
                m.val + (n.val + N - m.val) % N [MOD N] := by
              rw [hsub, add_comm m.val]; exact hmod.symm
            have h4 := Nat.ModEq.add_right_cancel' ((n.val + N - m.val) % N) h3
            rw [Nat.ModEq, Nat.mod_eq_of_lt m.isLt] at h4; exact h4
        rw [hbij, hcol_norm j]
      · simp only [g, reduceCtorEq, ↓reduceIte]
        have hle : ∑ k : Fin N, (if k.val ≤ n.val then ‖U ⟨n.val - k.val, by omega⟩ j‖ else 0) ^ 2 ≤
            ∑ m : Fin N, ‖U m j‖ ^ 2 := by
          have hite_sq : ∀ k : Fin N,
              (if k.val ≤ n.val then ‖U ⟨n.val - k.val, by omega⟩ j‖ else 0) ^ 2 =
                if k.val ≤ n.val then ‖U ⟨n.val - k.val, by omega⟩ j‖ ^ 2 else 0 := by
            intro k; split_ifs <;> simp
          simp_rw [hite_sq]
          rw [← Finset.sum_filter]
          have hcard_map : ∑ k ∈ Finset.univ.filter (fun k : Fin N => k.val ≤ n.val),
              ‖U ⟨n.val - k.val, by omega⟩ j‖ ^ 2 =
              ∑ m ∈ (Finset.univ.filter (fun k : Fin N => k.val ≤ n.val)).image
                (fun k : Fin N => (⟨n.val - k.val, by omega⟩ : Fin N)), ‖U m j‖ ^ 2 := by
            symm
            refine Finset.sum_image fun k₁ hk₁ k₂ hk₂ heq => ?_
            have h1 := (Finset.mem_filter.mp hk₁).2
            have h2 := (Finset.mem_filter.mp hk₂).2
            have hval : n.val - k₁.val = n.val - k₂.val := congr_arg Fin.val heq
            exact Fin.ext (by omega)
          rw [hcard_map]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
        exact hle.trans (le_of_eq (hcol_norm j))
    -- Now expand ∑_{z ∈ searchShifts} ‖(B_z)_{jj}‖² ≤ ∑_k (∑_n ‖U n j‖ * g n k)²
    -- = ∑_{n, m} ‖U n j‖ * ‖U m j‖ * (∑_k g n k * g m k) ≤ ∑_{n, m} ‖U n j‖ * ‖U m j‖ * 1
    have hshifts_le : ∑ z ∈ searchShifts kind N, ‖modShiftMat kind N U z j j‖ ^ 2 ≤
        ∑ k : Fin N, ‖modShiftMat kind N U (k, ⟨0, hN⟩) j j‖ ^ 2 := by
      have hinj : ∑ z ∈ searchShifts kind N, ‖modShiftMat kind N U z j j‖ ^ 2 =
          ∑ k ∈ (searchShifts kind N).image Prod.fst, ‖modShiftMat kind N U (k, ⟨0, hN⟩) j j‖ ^ 2 := by
        symm
        refine Finset.sum_bij (fun k hk => (k, ⟨0, hN⟩)) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro k hk
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk
          have hz2 : z.2 = ⟨0, hN⟩ := by
            rcases hkind with rfl | rfl <;>
            · simp only [searchShifts, Finset.mem_filter, Finset.mem_univ, true_and] at hz
              exact Fin.ext hz.2
          rwa [← hz2]
        · intro k₁ _ k₂ _ heq; exact congr_arg Prod.fst heq
        · intro z hz
          have hz2 : z.2 = ⟨0, hN⟩ := by
            rcases hkind with rfl | rfl <;>
            · simp only [searchShifts, Finset.mem_filter, Finset.mem_univ, true_and] at hz
              exact Fin.ext hz.2
          exact ⟨z.1, Finset.mem_image_of_mem _ hz, Prod.ext rfl hz2.symm⟩
      rw [hinj]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    calc ∑ z ∈ searchShifts kind N, ‖modShiftMat kind N U z j j‖ ^ 2
        ≤ ∑ k : Fin N, ‖modShiftMat kind N U (k, ⟨0, hN⟩) j j‖ ^ 2 := hshifts_le
      _ ≤ ∑ k : Fin N, (∑ n : Fin N, ‖U n j‖ * g n k) ^ 2 := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact pow_le_pow_left₀ (norm_nonneg _) (hbound_k k) 2
      _ = ∑ n : Fin N, ∑ m : Fin N, ‖U n j‖ * ‖U m j‖ * (∑ k : Fin N, g n k * g m k) := by
          have hexp_k : ∀ k : Fin N, (∑ n : Fin N, ‖U n j‖ * g n k) ^ 2 =
              ∑ n : Fin N, ∑ m : Fin N, (‖U n j‖ * ‖U m j‖) * (g n k * g m k) := by
            intro k
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
          simp_rw [hexp_k]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [← Finset.mul_sum]
      _ ≤ ∑ n : Fin N, ∑ m : Fin N, ‖U n j‖ * ‖U m j‖ * 1 := by
          refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun m _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ) (f := g n) (g := g m)
          have hprod : (∑ k : Fin N, g n k ^ 2) * (∑ k : Fin N, g m k ^ 2) ≤ 1 := by
            calc _ ≤ 1 * 1 := mul_le_mul (hg_sq n) (hg_sq m)
                    (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          have hsq1 : (∑ k : Fin N, g n k * g m k) ^ 2 ≤ 1 := hcs.trans hprod
          have hnn : 0 ≤ ∑ k : Fin N, g n k * g m k :=
            Finset.sum_nonneg fun k _ => mul_nonneg (hg_nonneg n k) (hg_nonneg m k)
          nlinarith [sq_nonneg ((∑ k : Fin N, g n k * g m k) - 1)]
      _ = (∑ r : Fin N, ‖U r j‖) ^ 2 := by
          simp only [mul_one, sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => by ring
  -- Step 3: Combine column bounds with row ℓ¹ bound
  unfold diagEnergy
  rw [← Finset.sum_div, Finset.sum_comm]
  have htotal : ∑ j : Fin N, ∑ z ∈ searchShifts kind N, ‖modShiftMat kind N U z j j‖ ^ 2 ≤
      Real.sqrt N * ((N : ℝ) * Real.sqrt (2 * γ)) := by
    calc ∑ j : Fin N, ∑ z ∈ searchShifts kind N, ‖modShiftMat kind N U z j j‖ ^ 2
        ≤ ∑ j : Fin N, (∑ r : Fin N, ‖U r j‖) ^ 2 := Finset.sum_le_sum fun j _ => hcol_corr j
      _ ≤ ∑ j : Fin N, Real.sqrt N * (∑ r : Fin N, ‖U r j‖) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hcol_l1_le_sqrtN j)
            (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      _ = Real.sqrt N * ∑ j : Fin N, ∑ r : Fin N, ‖U r j‖ := by rw [← Finset.mul_sum]
      _ = Real.sqrt N * ∑ r : Fin N, ∑ j : Fin N, ‖U r j‖ := by rw [Finset.sum_comm]
      _ ≤ Real.sqrt N * ∑ _r : Fin N, Real.sqrt (2 * γ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => hrow_l1 r)
            (Real.sqrt_nonneg _)
      _ = Real.sqrt N * ((N : ℝ) * Real.sqrt (2 * γ)) := by simp
  calc (∑ j : Fin N, ∑ z ∈ searchShifts kind N, ‖modShiftMat kind N U z j j‖ ^ 2) / (N : ℝ)
      ≤ (Real.sqrt N * ((N : ℝ) * Real.sqrt (2 * γ))) / (N : ℝ) :=
        div_le_div_of_nonneg_right htotal hNpos.le
    _ = Real.sqrt N * Real.sqrt (2 * γ) := by field_simp [hNpos.ne']
    _ = Real.sqrt (2 * (N : ℝ) * γ) := by
        rw [← Real.sqrt_mul hNpos.le]
        congr 1; ring

/-! ### 5. Independence of `Z₁(B_z)` and Exponential Tail Bound for `Z(B_z)` -/

/-- For any two vectors `a, b : ι → ℝ`, there exists an orthogonal rotation `θ ∈ [0, π/2]`
making `cos θ • a + sin θ • b` and `-sin θ • a + cos θ • b` orthogonal. -/
lemma exists_rotation_orthogonal {ι : Type*} [Fintype ι] (a b : ι → ℝ) :
    ∃ θ : ℝ, ∑ i : ι, (Real.cos θ * a i + Real.sin θ * b i) *
      (-Real.sin θ * a i + Real.cos θ * b i) = 0 := by
  let f : ℝ → ℝ := fun θ => ∑ i : ι, (Real.cos θ * a i + Real.sin θ * b i) *
    (-Real.sin θ * a i + Real.cos θ * b i)
  have hf_cont : Continuous f := by fun_prop
  have hf_half : f (Real.pi / 2) = -f 0 := by
    simp only [f, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rcases le_total (f 0) 0 with h0 | h0
  · have hmem : (0 : ℝ) ∈ Set.Icc (f 0) (f (Real.pi / 2)) := ⟨h0, by linarith⟩
    obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ Real.pi / 2)
      hf_cont.continuousOn hmem
    exact ⟨θ, hθ⟩
  · have hmem : (0 : ℝ) ∈ Set.Icc (f (Real.pi / 2)) (f 0) := ⟨by linarith, h0⟩
    obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ Real.pi / 2)
      hf_cont.continuousOn hmem
    exact ⟨θ, hθ⟩

/-- **Lemma 2, Eq. (2):** Exponential tail bound `P(|Z(B_z)|² > u) ≤ exp(-u / w_z)` at every
nonexceptional shift `z` (and `≤ exp(-u / 2)` at any shift with `w_z ≤ 1`). -/
lemma prob_ZField_sq_gt_le {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) {N : ℕ} (hN : 0 < N)
    {B : Matrix (Fin N) (Fin N) ℂ} {w : ℝ} (hw : 0 < w)
    (hdom : ∀ c₁ c₂ : ℝ, c₁ ^ 2 + c₂ ^ 2 = 1 →
      ∑ idx : GaussIdx N, (c₁ * coeffZRe v N B idx + c₂ * coeffZIm v N B idx) ^ 2 ≤ w / 2)
    {u : ℝ} (hu : 0 ≤ u) :
    (gaussMeasure N).real {ω | ‖ZField v N B ω‖ ^ 2 > u} ≤ Real.exp (-u / w) := by
  let a := coeffZRe v N B
  let b := coeffZIm v N B
  obtain ⟨θ, hθ⟩ := exists_rotation_orthogonal a b
  let a' : GaussIdx N → ℝ := fun idx => Real.cos θ * a idx + Real.sin θ * b idx
  let b' : GaussIdx N → ℝ := fun idx => -Real.sin θ * a idx + Real.cos θ * b idx
  have ha'_le : ∑ idx : GaussIdx N, (a' idx) ^ 2 ≤ w / 2 :=
    hdom (Real.cos θ) (Real.sin θ) (Real.cos_sq_add_sin_sq θ)
  have hb'_le : ∑ idx : GaussIdx N, (b' idx) ^ 2 ≤ w / 2 := by
    have h1 : (-Real.sin θ) ^ 2 + (Real.cos θ) ^ 2 = 1 := by
      rw [neg_sq, add_comm]; exact Real.cos_sq_add_sin_sq θ
    exact hdom (-Real.sin θ) (Real.cos θ) h1
  -- Express ‖ZField v N B ω‖² = (∑ a' ω)² + (∑ b' ω)²
  have hnorm_eq : ∀ ω : GaussOmega N,
      ‖ZField v N B ω‖ ^ 2 =
        (∑ idx : GaussIdx N, a' idx * ω idx) ^ 2 + (∑ idx : GaussIdx N, b' idx * ω idx) ^ 2 := by
    intro ω
    have hre : (ZField v N B ω).re = ∑ idx : GaussIdx N, a idx * ω idx := ZField_re_eq_sum v N B ω
    have him : (ZField v N B ω).im = ∑ idx : GaussIdx N, b idx * ω idx := ZField_im_eq_sum v N B ω
    have h1 : ∑ idx : GaussIdx N, a' idx * ω idx =
        Real.cos θ * (ZField v N B ω).re + Real.sin θ * (ZField v N B ω).im := by
      rw [hre, him, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ => by dsimp [a']; ring
    have h2 : ∑ idx : GaussIdx N, b' idx * ω idx =
        -Real.sin θ * (ZField v N B ω).re + Real.cos θ * (ZField v N B ω).im := by
      rw [hre, him, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ => by dsimp [b']; ring
    rw [h1, h2, Complex.sq_norm, Complex.normSq_apply]
    have hcs := Real.cos_sq_add_sin_sq θ
    nlinarith [sq_nonneg (ZField v N B ω).re, sq_nonneg (ZField v N B ω).im]
  -- Pair (∑ a' ω, ∑ b' ω) is independent N(0, σ₁²) × N(0, σ₂²)
  let σ₁sq : ℝ := ∑ idx : GaussIdx N, (a' idx) ^ 2
  let σ₂sq : ℝ := ∑ idx : GaussIdx N, (b' idx) ^ 2
  have hσ₁ : 0 ≤ σ₁sq := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hσ₂ : 0 ≤ σ₂sq := Finset.sum_nonneg fun _ _ => sq_nonneg _
  let X : GaussOmega N → ℝ := fun ω => ∑ idx : GaussIdx N, a' idx * ω idx
  let Y : GaussOmega N → ℝ := fun ω => ∑ idx : GaussIdx N, b' idx * ω idx
  have hX_meas : Measurable X :=
    Finset.measurable_sum _ fun idx _ => measurable_const.mul (measurable_pi_apply idx)
  have hY_meas : Measurable Y :=
    Finset.measurable_sum _ fun idx _ => measurable_const.mul (measurable_pi_apply idx)
  have hind : IndepFun X Y (gaussMeasure N) := by
    have hall := iIndepFun_orthogonal_linearFunctionals_stdGaussPi (ι := GaussIdx N) (κ := Bool)
      (fun flag => if flag then a' else b') (by
        intro j k hjk
        cases j <;> cases k
        · exact (hjk rfl).elim
        · change ∑ i : GaussIdx N, b' i * a' i = 0
          rw [← hθ]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        · exact hθ
        · exact (hjk rfl).elim)
    have h := hall.indepFun (by decide : true ≠ false)
    exact h
  have hlawX : Measure.map X (gaussMeasure N) = gaussianReal 0 ⟨σ₁sq, hσ₁⟩ :=
    map_linearFunctional_stdGaussPi a'
  have hlawY : Measure.map Y (gaussMeasure N) = gaussianReal 0 ⟨σ₂sq, hσ₂⟩ :=
    map_linearFunctional_stdGaussPi b'
  -- Joint law of (X, Y) is (gaussianReal 0 σ₁sq).prod (gaussianReal 0 σ₂sq)
  have hjoint : Measure.map (fun ω => (X ω, Y ω)) (gaussMeasure N) =
      (gaussianReal 0 ⟨σ₁sq, hσ₁⟩).prod (gaussianReal 0 ⟨σ₂sq, hσ₂⟩) := by
    rw [← hlawX, ← hlawY]
    exact (indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable hY_meas.aemeasurable).mp hind
  -- Couple with (g₁, g₂) ~ N(0,1) × N(0,1) via (√σ₁sq * g₁, √σ₂sq * g₂)
  let scale : ℝ × ℝ → ℝ × ℝ := fun p => (Real.sqrt σ₁sq * p.1, Real.sqrt σ₂sq * p.2)
  have hscale_law : Measure.map scale ((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      (gaussianReal 0 ⟨σ₁sq, hσ₁⟩).prod (gaussianReal 0 ⟨σ₂sq, hσ₂⟩) := by
    have h1 : Measure.map (fun x : ℝ => Real.sqrt σ₁sq * x) (gaussianReal 0 1) =
        gaussianReal 0 ⟨σ₁sq, hσ₁⟩ := by
      rw [gaussianReal_map_const_mul]
      simp only [mul_zero, mul_one]
      congr 1; ext; simp [Real.sq_sqrt hσ₁]; rfl
    have h2 : Measure.map (fun x : ℝ => Real.sqrt σ₂sq * x) (gaussianReal 0 1) =
        gaussianReal 0 ⟨σ₂sq, hσ₂⟩ := by
      rw [gaussianReal_map_const_mul]
      simp only [mul_zero, mul_one]
      congr 1; ext; simp [Real.sq_sqrt hσ₂]; rfl
    rw [← h1, ← h2]
    exact (Measure.map_prod_map _ _ (measurable_const_mul _) (measurable_const_mul _)).symm
  have hmeas_S : MeasurableSet {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 > u} :=
    measurableSet_lt measurable_const ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
  have hprob_eq : (gaussMeasure N).real {ω | ‖ZField v N B ω‖ ^ 2 > u} =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
        {p : ℝ × ℝ | σ₁sq * p.1 ^ 2 + σ₂sq * p.2 ^ 2 > u} := by
    have hset : {ω : GaussOmega N | ‖ZField v N B ω‖ ^ 2 > u} =
        (fun ω => (X ω, Y ω)) ⁻¹' {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 > u} := by
      ext ω; simp [hnorm_eq ω, X, Y]
    have hscale_meas : Measurable scale :=
      ((measurable_const_mul _).comp measurable_fst).prodMk
        ((measurable_const_mul _).comp measurable_snd)
    rw [hset, Measure.real, Measure.real,
      ← Measure.map_apply (hX_meas.prodMk hY_meas) hmeas_S, hjoint, ← hscale_law,
      Measure.map_apply hscale_meas hmeas_S]
    congr 2; ext p
    simp [scale, mul_pow, Real.sq_sqrt hσ₁, Real.sq_sqrt hσ₂]
  rw [hprob_eq]
  have hsub : {p : ℝ × ℝ | σ₁sq * p.1 ^ 2 + σ₂sq * p.2 ^ 2 > u} ⊆
      {p : ℝ × ℝ | (p.1 ^ 2 + p.2 ^ 2) / 2 > u / w} := by
    intro p hp
    simp only [Set.mem_setOf_eq] at hp ⊢
    rw [gt_iff_lt, div_lt_iff₀ hw]
    have h1 : σ₁sq * p.1 ^ 2 ≤ (w / 2) * p.1 ^ 2 := mul_le_mul_of_nonneg_right ha'_le (sq_nonneg _)
    have h2 : σ₂sq * p.2 ^ 2 ≤ (w / 2) * p.2 ^ 2 := mul_le_mul_of_nonneg_right hb'_le (sq_nonneg _)
    linarith
  have hmono : ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
      {p : ℝ × ℝ | σ₁sq * p.1 ^ 2 + σ₂sq * p.2 ^ 2 > u} ≤
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
        {p : ℝ × ℝ | (p.1 ^ 2 + p.2 ^ 2) / 2 > u / w} :=
    measureReal_mono hsub
  have htail := prob_two_stdGauss_sq_gt (div_nonneg hu hw.le)
  rw [show -(u / w) = -u / w from (neg_div w u).symm] at htail
  exact hmono.trans (le_of_eq htail)

/-- **Lemma 2 (complete):** Combines:
1. Mutual independence of `(Re Z₁(B_z), Im Z₁(B_z))` across all nonexceptional representatives,
   each with marginal `N(0, w_z / 2)` (so `Z₁(B_z)` are independent proper complex normals of
   variance `w_z`);
2. Exponential tail bound `P(|Z(B_z)|² > u) ≤ exp(-u / w_z)` at each nonexceptional representative;
3. Diagonal energy bounds `∑ d_z ≤ N` (joint) and `∑ d_z ≤ √(2 N γ)` (capped ranging). -/
theorem lemma2_structure_indep_and_tail {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    {N : ℕ} (hN : 0 < N) (kind : SearchKind) {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    -- (a) Independence of all real/imag parts of Z₁(B_z) on nonexceptional representatives
    iIndepFun (fun p : {z // z ∈ nonexcReps kind N} × Bool => fun ω : GaussOmega N =>
      if p.2 then (Z1Field v N (modShiftMat kind N U p.1.1) ω).re
      else (Z1Field v N (modShiftMat kind N U p.1.1) ω).im) (gaussMeasure N) ∧
    -- (b) Marginals are N(0, w_z / 2)
    (∀ z ∈ nonexcReps kind N,
      Measure.map (fun ω => (Z1Field v N (modShiftMat kind N U z) ω).re) (gaussMeasure N) =
        gaussianReal 0 ⟨shiftWeight kind N z / 2, by
          rw [shiftWeight_eq kind hN]
          cases kind
          · norm_num
          · have hlt : (z.1.val : ℝ) < N := Nat.cast_lt.mpr z.1.isLt
            have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
            have : (z.1.val : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hlt.le
            linarith
          · norm_num⟩ ∧
      Measure.map (fun ω => (Z1Field v N (modShiftMat kind N U z) ω).im) (gaussMeasure N) =
        gaussianReal 0 ⟨shiftWeight kind N z / 2, by
          rw [shiftWeight_eq kind hN]
          cases kind
          · norm_num
          · have hlt : (z.1.val : ℝ) < N := Nat.cast_lt.mpr z.1.isLt
            have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
            have : (z.1.val : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hlt.le
            linarith
          · norm_num⟩) ∧
    -- (c) Tail bound P(|Z(B_z)|² > u) ≤ exp(-u / w_z) for all nonexceptional representatives
    (∀ z ∈ nonexcReps kind N, ∀ u : ℝ, 0 ≤ u →
      (gaussMeasure N).real {ω | ‖ZField v N (modShiftMat kind N U z) ω‖ ^ 2 > u} ≤
        Real.exp (-u / shiftWeight kind N z)) := by
  have hU_mul : U * Uᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hU
    rwa [Matrix.star_eq_conjTranspose] at h
  -- Helper: unitary conjugation preserves trace of Bᴴ C and B C
  have htr_conj : ∀ z z' : Fin N × Fin N,
      Matrix.trace ((modShiftMat kind N U z)ᴴ * modShiftMat kind N U z') =
        Matrix.trace ((shiftMat kind N z)ᴴ * shiftMat kind N z') := by
    intro z z'
    unfold modShiftMat
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have h1 : Uᴴ * ((shiftMat kind N z)ᴴ * U) * (Uᴴ * shiftMat kind N z' * U) =
        Uᴴ * ((shiftMat kind N z)ᴴ * (U * Uᴴ) * shiftMat kind N z') * U := by
      simp only [Matrix.mul_assoc]
    rw [h1, hU_mul, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
  have htr_mul : ∀ z z' : Fin N × Fin N,
      Matrix.trace (modShiftMat kind N U z * modShiftMat kind N U z') =
        Matrix.trace (shiftMat kind N z * shiftMat kind N z') := by
    intro z z'
    unfold modShiftMat
    have h1 : Uᴴ * shiftMat kind N z * U * (Uᴴ * shiftMat kind N z' * U) =
        Uᴴ * (shiftMat kind N z * (U * Uᴴ) * shiftMat kind N z') * U := by
      simp only [Matrix.mul_assoc]
    rw [h1, hU_mul, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
  -- Helper: for any two shifts z, z' ∈ nonexcReps, tr(W_z * W_{z'}) = 0
  have htr_W_mul_zero : ∀ z ∈ nonexcReps kind N, ∀ z' ∈ nonexcReps kind N,
      Matrix.trace (shiftMat kind N z * shiftMat kind N z') = 0 := by
    intro z hz z' hz'
    cases kind with
    | aperiodicRanging =>
      simp only [nonexcReps, searchShifts, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      exact trace_aperiodicShiftMat_mul_eq_zero (Or.inl (Nat.pos_of_ne_zero hz.1))
    | periodicRanging =>
      simp only [nonexcReps, searchShifts, Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
      refine trace_cyclicShiftMat_mul_eq_zero hN (Or.inl ?_)
      have hpos : 0 < z.1.val + z'.1.val := by omega
      have hlt : z.1.val + z'.1.val < N := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
    | jointPeriodic =>
      simp only [nonexcReps, searchShifts, Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
      refine trace_cyclicShiftMat_mul_eq_zero hN ?_
      by_contra hall
      push Not at hall
      obtain ⟨hk0, hl0⟩ := hall
      -- hk0 implies z'.1.val = (N - z.1.val) % N and z.1.val = (N - z'.1.val) % N
      have hk_eq : z'.1.val = (N - z.1.val) % N := by
        have hlt1 := z.1.isLt; have hlt2 := z'.1.isLt
        by_cases hz1 : z.1.val = 0
        · simp [hz1] at hk0 ⊢
          rw [Nat.mod_eq_of_lt hlt2] at hk0; exact hk0
        · have hsum : z.1.val + z'.1.val = N := by
            have hlt : z.1.val + z'.1.val < 2 * N := by omega
            have hpos : 0 < z.1.val + z'.1.val := by omega
            have hdvd : N ∣ (z.1.val + z'.1.val) := Nat.dvd_of_mod_eq_zero hk0
            obtain ⟨q, hq⟩ := hdvd
            have hq1 : q = 1 := by nlinarith
            subst hq1; omega
          rw [show N - z.1.val = z'.1.val by omega, Nat.mod_eq_of_lt hlt2]
      have hl_eq : z'.2.val = (N - z.2.val) % N := by
        have hlt1 := z.2.isLt; have hlt2 := z'.2.isLt
        by_cases hz2 : z.2.val = 0
        · simp [hz2] at hl0 ⊢
          rw [Nat.mod_eq_of_lt hlt2] at hl0; exact hl0
        · have hsum : z.2.val + z'.2.val = N := by
            have hlt : z.2.val + z'.2.val < 2 * N := by omega
            have hpos : 0 < z.2.val + z'.2.val := by omega
            have hdvd : N ∣ (z.2.val + z'.2.val) := Nat.dvd_of_mod_eq_zero hl0
            obtain ⟨q, hq⟩ := hdvd
            have hq1 : q = 1 := by nlinarith
            subst hq1; omega
          rw [show N - z.2.val = z'.2.val by omega, Nat.mod_eq_of_lt hlt2]
      have hk_eq' : z.1.val = (N - z'.1.val) % N := by
        have hlt1 := z.1.isLt; have hlt2 := z'.1.isLt
        by_cases hz1 : z'.1.val = 0
        · simp [hz1] at hk0 ⊢
          rw [Nat.mod_eq_of_lt hlt1] at hk0; exact hk0
        · have hsum : z.1.val + z'.1.val = N := by
            have hlt : z.1.val + z'.1.val < 2 * N := by omega
            have hpos : 0 < z.1.val + z'.1.val := by omega
            have hdvd : N ∣ (z.1.val + z'.1.val) := Nat.dvd_of_mod_eq_zero hk0
            obtain ⟨q, hq⟩ := hdvd
            have hq1 : q = 1 := by nlinarith
            subst hq1; omega
          rw [show N - z'.1.val = z.1.val by omega, Nat.mod_eq_of_lt hlt1]
      have hl_eq' : z.2.val = (N - z'.2.val) % N := by
        have hlt1 := z.2.isLt; have hlt2 := z'.2.isLt
        by_cases hz2 : z'.2.val = 0
        · simp [hz2] at hl0 ⊢
          rw [Nat.mod_eq_of_lt hlt1] at hl0; exact hl0
        · have hsum : z.2.val + z'.2.val = N := by
            have hlt : z.2.val + z'.2.val < 2 * N := by omega
            have hpos : 0 < z.2.val + z'.2.val := by omega
            have hdvd : N ∣ (z.2.val + z'.2.val) := Nat.dvd_of_mod_eq_zero hl0
            obtain ⟨q, hq⟩ := hdvd
            have hq1 : q = 1 := by nlinarith
            subst hq1; omega
          rw [show N - z'.2.val = z.2.val by omega, Nat.mod_eq_of_lt hlt1]
      rw [← hk_eq, ← hl_eq] at hz
      rw [← hk_eq', ← hl_eq'] at hz'
      omega
  -- Helper: for distinct z ≠ z' in nonexcReps, tr(W_zᴴ * W_{z'}) = 0
  have htr_W_conj_zero : ∀ z ∈ nonexcReps kind N, ∀ z' ∈ nonexcReps kind N, z ≠ z' →
      Matrix.trace ((shiftMat kind N z)ᴴ * shiftMat kind N z') = 0 := by
    intro z hz z' hz' hne
    cases kind with
    | aperiodicRanging =>
      simp only [nonexcReps, searchShifts, Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
      have hk_ne : z.1 ≠ z'.1 := fun h => hne (Prod.ext h (Fin.ext (by omega)))
      simpa [shiftMat, hk_ne] using trace_aperiodicShiftMat_conjTranspose_mul z.1 z'.1
    | periodicRanging =>
      simpa [shiftMat, hne] using trace_cyclicShiftMat_conjTranspose_mul hN z z'
    | jointPeriodic =>
      simpa [shiftMat, hne] using trace_cyclicShiftMat_conjTranspose_mul hN z z'
  refine ⟨?_, ?_, ?_⟩
  · -- Part (a): Independence via `iIndepFun_orthogonal_linearFunctionals_stdGaussPi`
    let a : ({z // z ∈ nonexcReps kind N} × Bool) → GaussIdx N → ℝ := fun p =>
      if p.2 then coeffZ1Re v N (modShiftMat kind N U p.1.1)
      else coeffZ1Im v N (modShiftMat kind N U p.1.1)
    have hfun : (fun p : {z // z ∈ nonexcReps kind N} × Bool => fun ω : GaussOmega N =>
        if p.2 then (Z1Field v N (modShiftMat kind N U p.1.1) ω).re
        else (Z1Field v N (modShiftMat kind N U p.1.1) ω).im) =
        fun p ω => ∑ idx : GaussIdx N, a p idx * ω idx := by
      ext ⟨z, b⟩ ω
      cases b
      · simp only [a, Bool.false_eq_true, ↓reduceIte, Z1Field_im_eq_sum]
      · simp only [a, ↓reduceIte, Z1Field_re_eq_sum]
    rw [hfun]
    refine iIndepFun_orthogonal_linearFunctionals_stdGaussPi a fun p₁ p₂ hne => ?_
    rcases p₁ with ⟨⟨z₁, hz₁⟩, b₁⟩
    rcases p₂ with ⟨⟨z₂, hz₂⟩, b₂⟩
    cases b₁ <;> cases b₂
    · have hz_ne : z₁ ≠ z₂ := fun h => hne (by subst h; rfl)
      simp only [a, Bool.false_eq_true, ↓reduceIte]
      rw [inner_coeffZ1Im_coeffZ1Im hv0 hv1 hN, htr_conj, htr_mul,
        htr_W_conj_zero z₁ hz₁ z₂ hz₂ hz_ne, htr_W_mul_zero z₁ hz₁ z₂ hz₂]
      simp
    · simp only [a, Bool.false_eq_true, ↓reduceIte]
      have hcomm : (∑ idx : GaussIdx N, coeffZ1Im v N (modShiftMat kind N U z₁) idx *
          coeffZ1Re v N (modShiftMat kind N U z₂) idx) =
          ∑ idx : GaussIdx N, coeffZ1Re v N (modShiftMat kind N U z₂) idx *
            coeffZ1Im v N (modShiftMat kind N U z₁) idx :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcomm, inner_coeffZ1Re_coeffZ1Im hv0 hv1 hN, htr_conj, htr_mul,
        htr_W_mul_zero z₂ hz₂ z₁ hz₁]
      by_cases heq : z₂ = z₁
      · subst heq
        have hre_self : (Matrix.trace ((shiftMat kind N z₂)ᴴ * shiftMat kind N z₂)).im = 0 := by
          cases kind with
          | aperiodicRanging => rw [shiftMat, trace_aperiodicShiftMat_conjTranspose_mul]; simp
          | periodicRanging => rw [shiftMat, trace_cyclicShiftMat_conjTranspose_mul hN]; simp
          | jointPeriodic => rw [shiftMat, trace_cyclicShiftMat_conjTranspose_mul hN]; simp
        rw [add_zero, hre_self, zero_div]
      · rw [htr_W_conj_zero z₂ hz₂ z₁ hz₁ heq]; simp only [add_zero, Complex.zero_im, zero_div]
    · simp only [a, Bool.false_eq_true, ↓reduceIte]
      rw [inner_coeffZ1Re_coeffZ1Im hv0 hv1 hN, htr_conj, htr_mul,
        htr_W_mul_zero z₁ hz₁ z₂ hz₂]
      by_cases heq : z₁ = z₂
      · subst heq
        have hre_self : (Matrix.trace ((shiftMat kind N z₁)ᴴ * shiftMat kind N z₁)).im = 0 := by
          cases kind with
          | aperiodicRanging => rw [shiftMat, trace_aperiodicShiftMat_conjTranspose_mul]; simp
          | periodicRanging => rw [shiftMat, trace_cyclicShiftMat_conjTranspose_mul hN]; simp
          | jointPeriodic => rw [shiftMat, trace_cyclicShiftMat_conjTranspose_mul hN]; simp
        rw [add_zero, hre_self, zero_div]
      · rw [htr_W_conj_zero z₁ hz₁ z₂ hz₂ heq]; simp only [add_zero, Complex.zero_im, zero_div]
    · have hz_ne : z₁ ≠ z₂ := fun h => hne (by subst h; rfl)
      simp only [a, ↓reduceIte]
      rw [inner_coeffZ1Re_coeffZ1Re hv0 hv1 hN, htr_conj, htr_mul,
        htr_W_conj_zero z₁ hz₁ z₂ hz₂ hz_ne, htr_W_mul_zero z₁ hz₁ z₂ hz₂]
      simp
  · -- Part (b): Marginals N(0, w_z / 2)
    intro z hz
    constructor
    · have hfun : (fun ω : GaussOmega N => (Z1Field v N (modShiftMat kind N U z) ω).re) =
          fun ω => ∑ idx : GaussIdx N, coeffZ1Re v N (modShiftMat kind N U z) idx * ω idx :=
        funext (Z1Field_re_eq_sum v N _)
      rw [hfun]
      have hmap := map_linearFunctional_stdGaussPi (coeffZ1Re v N (modShiftMat kind N U z))
      change Measure.map _ (stdGaussPi (GaussIdx N)) = _
      rw [hmap]
      congr 1; ext
      change ∑ idx : GaussIdx N, coeffZ1Re v N (modShiftMat kind N U z) idx ^ 2 = shiftWeight kind N z / 2
      have hsq : ∑ idx : GaussIdx N, coeffZ1Re v N (modShiftMat kind N U z) idx ^ 2 =
          ∑ idx : GaussIdx N, coeffZ1Re v N (modShiftMat kind N U z) idx *
            coeffZ1Re v N (modShiftMat kind N U z) idx :=
        Finset.sum_congr rfl fun _ _ => sq _
      rw [hsq, inner_coeffZ1Re_coeffZ1Re hv0 hv1 hN, htr_conj, htr_mul, htr_W_mul_zero z hz z hz,
        add_zero, shiftWeight]
      ring
    · have hfun : (fun ω : GaussOmega N => (Z1Field v N (modShiftMat kind N U z) ω).im) =
          fun ω => ∑ idx : GaussIdx N, coeffZ1Im v N (modShiftMat kind N U z) idx * ω idx :=
        funext (Z1Field_im_eq_sum v N _)
      rw [hfun]
      have hmap := map_linearFunctional_stdGaussPi (coeffZ1Im v N (modShiftMat kind N U z))
      change Measure.map _ (stdGaussPi (GaussIdx N)) = _
      rw [hmap]
      congr 1; ext
      change ∑ idx : GaussIdx N, coeffZ1Im v N (modShiftMat kind N U z) idx ^ 2 = shiftWeight kind N z / 2
      have hsq : ∑ idx : GaussIdx N, coeffZ1Im v N (modShiftMat kind N U z) idx ^ 2 =
          ∑ idx : GaussIdx N, coeffZ1Im v N (modShiftMat kind N U z) idx *
            coeffZ1Im v N (modShiftMat kind N U z) idx :=
        Finset.sum_congr rfl fun _ _ => sq _
      rw [hsq, inner_coeffZ1Im_coeffZ1Im hv0 hv1 hN, htr_conj, htr_mul, htr_W_mul_zero z hz z hz,
        sub_zero, shiftWeight]
      ring
  · -- Part (c): Tail bound P(|Z(B_z)|² > u) ≤ exp(-u / w_z)
    intro z hz u hu
    have hw_pos : 0 < shiftWeight kind N z := by
      rw [shiftWeight_eq kind hN]
      cases kind
      · norm_num
      · have hlt : (z.1.val : ℝ) < N := Nat.cast_lt.mpr z.1.isLt
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have : (z.1.val : ℝ) / (N : ℝ) < 1 := (div_lt_one hNpos).mpr hlt
        linarith
      · norm_num
    refine prob_ZField_sq_gt_le hv0 hv1 hN hw_pos (fun c₁ c₂ hc => ?_) hu
    -- Pointwise domination: |c₁ coeffZRe + c₂ coeffZIm|² ≤ |c₁ coeffZ1Re + c₂ coeffZ1Im|²
    have hpt : ∀ idx : GaussIdx N,
        (c₁ * coeffZRe v N (modShiftMat kind N U z) idx +
          c₂ * coeffZIm v N (modShiftMat kind N U z) idx) ^ 2 ≤
        (c₁ * coeffZ1Re v N (modShiftMat kind N U z) idx +
          c₂ * coeffZ1Im v N (modShiftMat kind N U z) idx) ^ 2 := by
      intro idx
      rcases idx with ⟨i, j⟩ | ⟨i, j⟩ | i | i
      · exact le_refl _
      · exact le_refl _
      · exact le_refl _
      · simp only [coeffZRe, coeffZIm, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
        exact sq_nonneg _
    have hle := Finset.sum_le_sum fun idx (_ : idx ∈ Finset.univ) => hpt idx
    refine hle.trans (le_of_eq ?_)
    -- Expand ∑ (c₁ coeffZ1Re + c₂ coeffZ1Im)² = (c₁² + c₂²) * (w_z / 2) = w_z / 2
    have hexp : ∑ idx : GaussIdx N,
        (c₁ * coeffZ1Re v N (modShiftMat kind N U z) idx +
          c₂ * coeffZ1Im v N (modShiftMat kind N U z) idx) ^ 2 =
        c₁ ^ 2 * (∑ idx, coeffZ1Re v N (modShiftMat kind N U z) idx *
          coeffZ1Re v N (modShiftMat kind N U z) idx) +
        2 * c₁ * c₂ * (∑ idx, coeffZ1Re v N (modShiftMat kind N U z) idx *
          coeffZ1Im v N (modShiftMat kind N U z) idx) +
        c₂ ^ 2 * (∑ idx, coeffZ1Im v N (modShiftMat kind N U z) idx *
          coeffZ1Im v N (modShiftMat kind N U z) idx) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ => by ring
    rw [hexp, inner_coeffZ1Re_coeffZ1Re hv0 hv1 hN, inner_coeffZ1Im_coeffZ1Im hv0 hv1 hN,
      inner_coeffZ1Re_coeffZ1Im hv0 hv1 hN, htr_conj, htr_mul, htr_W_mul_zero z hz z hz,
      add_zero, sub_zero]
    have him_zero : (Matrix.trace ((shiftMat kind N z)ᴴ * shiftMat kind N z)).im = 0 := by
      cases kind with
      | aperiodicRanging => rw [shiftMat, trace_aperiodicShiftMat_conjTranspose_mul]; simp
      | periodicRanging => rw [shiftMat, trace_cyclicShiftMat_conjTranspose_mul hN]; simp
      | jointPeriodic => rw [shiftMat, trace_cyclicShiftMat_conjTranspose_mul hN]; simp
    simp only [him_zero, zero_div, mul_zero, add_zero]
    unfold shiftWeight
    calc c₁ ^ 2 * ((Matrix.trace ((shiftMat kind N z)ᴴ * shiftMat kind N z)).re / (2 * (N : ℝ))) +
          c₂ ^ 2 * ((Matrix.trace ((shiftMat kind N z)ᴴ * shiftMat kind N z)).re / (2 * (N : ℝ)))
        = (c₁ ^ 2 + c₂ ^ 2) *
            ((Matrix.trace ((shiftMat kind N z)ᴴ * shiftMat kind N z)).re / (N : ℝ) / 2) := by ring
      _ = (Matrix.trace ((shiftMat kind N z)ᴴ * shiftMat kind N z)).re / (N : ℝ) / 2 := by
          rw [hc, one_mul]

end InfoTheory.PaperProofs.PeakAmbiguityRandomSignaling
