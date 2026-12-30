import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import InfoTheory.PaperProofs.AmeStatesInvariantBarriersSupport.Ame84SpinDecomp

/-!
# Appendix B (Part 2): Exact Singlet-Dicke Multinomial Block-Entry Formula

Proves the exact Appendix B block-entry formula of `paper/ame-states-invariant-barriers/main.tex`:
1. Explicit coordinate formula for the singlet-Dicke basis `|e_{p, m}⟩ = |Ψ^-⟩^{⊗ p} ⊗ |D^r_m⟩`.
2. Singlet pair expectation `⟨Ψ^- | (Q_1 ⊗ Q_2) | Ψ^-⟩ = δ_{Q_1, Q_2} * (if Q_1 = I then 1 else -1)`.
3. Exact Dicke multinomial matrix identity:
   `√(C(r, m') C(r, m)) ⟨D^r_{m'} | (∑_{counts=(rI,rX,rY,rZ)} P) | D^r_m⟩ = N_{m', m}(r; rI, rX, rY, rZ)`.
4. Exact Appendix B diagonal congruence identity:
   `D_{m', m'} * (A_{k_0, k_1, k_2, p})_{m', m} * D_{m, m} = (B_{k_0, k_1, k_2, p})_{m', m} ∈ ℚ`
   for any `S_8`- and `π ↦ π⁻¹`-invariant rational functional `L` (in particular `L_8`) and both
   `LocalAW4` algebras (`ℂ[S_3]` with `κ = 3` and `B_{2,1}(4)` with `κ = 15`).
-/

namespace InfoTheory.PaperProofs.AmeStatesInvariantBarriers

noncomputable section

open scoped BigOperators Matrix ComplexOrder
open LocalAW4

/-! ### Part 1: Multinomial Coefficient & Exact Dicke Integer Matrix `dickeN` -/

/-- Four-part multinomial coefficient `(a + b + c + d)! / (a! b! c! d!)`. -/
def multinom4 (a b c d : ℕ) : ℕ :=
  Nat.factorial (a + b + c + d) /
    (Nat.factorial a * Nat.factorial b * Nat.factorial c * Nat.factorial d)

/-- Count occurrences of Pauli `q : PauliIdx` in a `k`-qubit Pauli string `P`. -/
def pauliCount {k : ℕ} (P : Fin k → PauliIdx) (q : PauliIdx) : ℕ :=
  (Finset.univ.filter (fun j : Fin k => P j = q)).card

/-- Exact integer Dicke matrix `N_{m', m}(r; rI, rX, rY, rZ)` of Appendix B. -/
def dickeN (r rI rX rY rZ m' m : ℕ) : ℤ :=
  (Nat.choose r m : ℤ) *
    ∑ a0 ∈ Finset.range (rI + 1),
    ∑ b0 ∈ Finset.range (rZ + 1),
    ∑ c0 ∈ Finset.range (rX + 1),
    ∑ d0 ∈ Finset.range (rY + 1),
      if a0 + b0 + c0 + d0 = r - m ∧
         (rI - a0) + (rZ - b0) + (rX - c0) + (rY - d0) = m ∧
         (m : ℤ) + (c0 + d0 : ℤ) - ((rX - c0) + (rY - d0) : ℤ) = (m' : ℤ)
      then
        (multinom4 a0 b0 c0 d0 : ℤ) *
        (multinom4 (rI - a0) (rZ - b0) (rX - c0) (rY - d0) : ℤ) *
        (-1 : ℤ) ^ ((rZ - b0) + (rY - d0) + rY / 2)
      else 0

/-- Rational moment `μ(k0, k1; mI, mX, mY, mZ)` of Appendix B. -/
def ratMoment (A : LocalAW4) (L : (Fin 8 → S3) → ℚ) (k0 k1 mI mX mY mZ : ℕ) : ℚ :=
  (-1 : ℚ) ^ (mY / 2) *
    ∑ π : Fin 8 → S3,
      (∏ j : Fin 8,
        if j.val < k0 then A.w0 (π j)
        else if j.val < k0 + k1 then A.w1 (π j)
        else if j.val < k0 + k1 + mI then A.wI (π j)
        else if j.val < k0 + k1 + mI + mX then A.wXr (π j)
        else if j.val < k0 + k1 + mI + mX + mY then A.wYr (π j)
        else A.wZ (π j)) * L π

/-- Exact rational block matrix `B_{k_0, k_1, k_2, p}` of Appendix B. -/
def dickeBlockQ (A : LocalAW4) (L : (Fin 8 → S3) → ℚ) (k0 k1 k2 p : ℕ)
    (m' m : Fin (k2 - 2 * p + 1)) : ℚ :=
  let r := k2 - 2 * p
  ((2 : ℚ) ^ k2)⁻¹ *
    ∑ pI ∈ Finset.range (p + 1),
    ∑ pX ∈ Finset.range (p - pI + 1),
    ∑ pY ∈ Finset.range (p - pI - pX + 1),
      let pZ := p - pI - pX - pY
      let wp : ℤ := (multinom4 pI pX pY pZ : ℤ) * (-1 : ℤ) ^ (pX + pY + pZ)
      ∑ rI ∈ Finset.range (r + 1),
      ∑ rX ∈ Finset.range (r - rI + 1),
      ∑ rY ∈ Finset.range (r - rI - rX + 1),
        if Even rY then
          let rZ := r - rI - rX - rY
          let mI := 2 * pI + rI
          let mX := 2 * pX + rX
          let mY := 2 * pY + rY
          let mZ := 2 * pZ + rZ
          let nv := dickeN r rI rX rY rZ m'.val m.val
          if nv = 0 then 0
          else
            let e : ℤ := ((m'.val % 2 : ℤ) + (m.val % 2 : ℤ) - ((mX + mY : ℕ) : ℤ)) / 2
            (wp : ℚ) * ratMoment A L k0 k1 mI mX mY mZ * (nv : ℚ) * (A.κ : ℚ) ^ e
        else 0

/-! ### Part 2: Explicit Coordinate Formula for `|e_{p, m}⟩ = |Ψ^-⟩^{⊗ p} ⊗ |D^r_m⟩` -/

/-- Tail Hamming weight on qubits `2p, ..., k - 1`. -/
def tailWeight {k : ℕ} (p : ℕ) (x : Fin k → Fin 2) : ℕ :=
  (Finset.univ.filter (fun j : Fin k => 2 * p ≤ j.val ∧ x j = 1)).card

/-- Explicit closed form of `|e_{p, m}⟩ = |Ψ^-⟩^{⊗ p} ⊗ |D^r_m⟩` on `Fin k → Fin 2`. -/
def singletDickeExplicit (k p : ℕ) (hp : 2 * p ≤ k) (m : Fin (k - 2 * p + 1)) :
    (Fin k → Fin 2) → ℂ := fun x =>
  if (∀ i : Fin p, x ⟨2 * i.val, by omega⟩ ≠ x ⟨2 * i.val + 1, by omega⟩) ∧
     tailWeight p x = m.val
  then
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ p *
    ((Real.sqrt (Nat.choose (k - 2 * p) m.val : ℝ) : ℝ) : ℂ)⁻¹ *
      ∏ i : Fin p, if x ⟨2 * i.val, by omega⟩ = 0 then (1 : ℂ) else -1
  else 0

/-- `J_-` acting on any singlet-pair-antisymmetric vector acts purely on the tail qubits `j ≥ 2p`,
since `(σ_- ⊗ I + I ⊗ σ_-)|Ψ^-⟩ = 0`. -/
lemma Jminus_pow_singletHighestWeight (k p : ℕ) (hp : 2 * p ≤ k) (m : ℕ) (hm : m ≤ k - 2 * p) :
    (Jminus k ^ m).mulVec (singletHighestWeight k p hp) = fun x =>
      if (∀ i : Fin p, x ⟨2 * i.val, by omega⟩ ≠ x ⟨2 * i.val + 1, by omega⟩) ∧
         tailWeight p x = m
      then
        (Nat.factorial m : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ p *
          ∏ i : Fin p, if x ⟨2 * i.val, by omega⟩ = 0 then (1 : ℂ) else -1
      else 0 := by
  induction m with
  | zero =>
    ext x
    simp only [pow_zero, Matrix.one_mulVec, Nat.factorial_zero, Nat.cast_one, one_mul, singletHighestWeight]
    have htw0 : tailWeight p x = 0 ↔ ∀ j : Fin k, 2 * p ≤ j.val → x j = 0 := by
      unfold tailWeight
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      constructor
      · intro h j hj
        have hne : x j ≠ 1 := fun h1 => h (Finset.mem_univ j) ⟨hj, h1⟩
        generalize x j = v at hne ⊢; fin_cases v <;> simp_all
      · intro h j _ ⟨hj, h1⟩
        have := h j hj; rw [h1] at this; exact absurd this (by decide)
    simp only [htw0]
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega), Jminus, symSum1, Matrix.sum_mulVec]
    ext x
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, singleSiteOp, Matrix.of_apply]
    -- Each site `j` with `x j = 1` flips `x j` to `0` (`y = update x j 0`)!
    have hsite : ∀ j : Fin k,
        ∑ y : Fin k → Fin 2,
          (if ∀ i : Fin k, i ≠ j → x i = y i then (1 : ℂ) else 0) * sigmaMinus (x j) (y j) *
          (if (∀ i : Fin p, y ⟨2 * i.val, by omega⟩ ≠ y ⟨2 * i.val + 1, by omega⟩) ∧ tailWeight p y = m
           then (Nat.factorial m : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ p *
             ∏ i : Fin p, if y ⟨2 * i.val, by omega⟩ = 0 then (1 : ℂ) else -1
           else 0) =
        if x j = 1 then
          let y := Function.update x j 0
          if (∀ i : Fin p, y ⟨2 * i.val, by omega⟩ ≠ y ⟨2 * i.val + 1, by omega⟩) ∧ tailWeight p y = m
          then (Nat.factorial m : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ p *
            ∏ i : Fin p, if y ⟨2 * i.val, by omega⟩ = 0 then (1 : ℂ) else -1
          else 0
        else 0 := by
      intro j
      by_cases hxj : x j = 1
      · simp only [hxj, ↓reduceIte]
        rw [Finset.sum_eq_single (Function.update x j 0)]
        · have hupd : ∀ i : Fin k, i ≠ j → x i = Function.update x j 0 i := fun i hi => by simp [hi]
          rw [if_pos hupd]
          simp [hxj, sigmaMinus]
        · intro y _ hy
          by_cases h1 : ∀ i : Fin k, i ≠ j → x i = y i
          · have hne : y j ≠ 0 := fun h => hy (funext fun i => by
              by_cases hi : i = j
              · subst hi; simp [h]
              · simp [hi, (h1 i hi).symm])
            have hy1 : y j = 1 := match hv : y j with | 0 => absurd hv hne | 1 => rfl
            simp [sigmaMinus, hxj, hy1]
          · simp [h1]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hxj, ↓reduceIte]
        apply Finset.sum_eq_zero; intro y _
        have hx0 : x j = 0 := match hv : x j with | 0 => rfl | 1 => absurd hv hxj
        have h0 : sigmaMinus (x j) (y j) = 0 := by generalize y j = w; fin_cases w <;> simp [sigmaMinus, hx0]
        simp [h0]
    have hsum_eq : ∑ j : Fin k, ∑ y : Fin k → Fin 2,
          (if ∀ i : Fin k, i ≠ j → x i = y i then (1 : ℂ) else 0) * sigmaMinus (x j) (y j) *
          (if (∀ i : Fin p, y ⟨2 * i.val, by omega⟩ ≠ y ⟨2 * i.val + 1, by omega⟩) ∧ tailWeight p y = m
           then (Nat.factorial m : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ p *
             ∏ i : Fin p, if y ⟨2 * i.val, by omega⟩ = 0 then (1 : ℂ) else -1
           else 0) =
        ∑ j : Fin k, if x j = 1 then
          let y := Function.update x j 0
          if (∀ i : Fin p, y ⟨2 * i.val, by omega⟩ ≠ y ⟨2 * i.val + 1, by omega⟩) ∧ tailWeight p y = m
          then (Nat.factorial m : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ p *
            ∏ i : Fin p, if y ⟨2 * i.val, by omega⟩ = 0 then (1 : ℂ) else -1
          else 0
        else 0 := Finset.sum_congr rfl (fun j _ => hsite j)
    rw [hsum_eq]
    -- Split sum over `j : Fin k` into paired sites `j < 2p` (which cancel to 0!) and tail sites `j ≥ 2p`!
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k => j.val < 2 * p)]
    have hpairs_zero : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < 2 * p),
        (if x j = 1 then
          let y := Function.update x j 0
          if (∀ i : Fin p, y ⟨2 * i.val, by omega⟩ ≠ y ⟨2 * i.val + 1, by omega⟩) ∧ tailWeight p y = m
          then (Nat.factorial m : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ p *
            ∏ i : Fin p, if y ⟨2 * i.val, by omega⟩ = 0 then (1 : ℂ) else -1
          else 0
        else 0) = 0 := by
      let e0 : Fin p ↪ Fin k := ⟨fun i => ⟨2 * i.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
      let e1 : Fin p ↪ Fin k := ⟨fun i => ⟨2 * i.val + 1, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
      have hunion : Finset.univ.filter (fun j : Fin k => j.val < 2 * p) =
          Finset.univ.map e0 ∪ Finset.univ.map e1 := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map]
        constructor
        · intro hj
          by_cases hev : j.val % 2 = 0
          · left; exact ⟨⟨j.val / 2, by omega⟩, Fin.ext (by change 2 * (j.val / 2) = j.val; omega)⟩
          · right; exact ⟨⟨j.val / 2, by omega⟩, Fin.ext (by change 2 * (j.val / 2) + 1 = j.val; omega)⟩
        · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
          · change 2 * i.val < 2 * p; omega
          · change 2 * i.val + 1 < 2 * p; omega
      have hdisj : Disjoint (Finset.univ.map e0) (Finset.univ.map e1) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        rcases Finset.mem_map.mp h1 with ⟨i1, _, rfl⟩
        rcases Finset.mem_map.mp h2 with ⟨i2, _, h⟩
        have hv : 2 * i2.val + 1 = 2 * i1.val := congrArg Fin.val h
        omega
      rw [hunion, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map, ← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero; intro i _
      let j0 : Fin k := ⟨2 * i.val, by omega⟩
      let j1 : Fin k := ⟨2 * i.val + 1, by omega⟩
      have he0 : e0 i = j0 := rfl
      have he1 : e1 i = j1 := rfl
      have hj01 : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j0, j1] at this
      simp only [he0, he1]
      by_cases h0 : x j0 = 1 <;> by_cases h1 : x j1 = 1
      · simp only [h0, h1, ↓reduceIte]
        -- Both `update x j0 0` and `update x j1 0` have the same support condition and opposite signs!
        have htw_eq : tailWeight p (Function.update x j0 0) = tailWeight p (Function.update x j1 0) := by
          unfold tailWeight; congr 1; ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hr : 2 * p ≤ r.val
          · have hne0 : r ≠ j0 := fun h => by have := congrArg Fin.val h; dsimp only [j0] at this; omega
            have hne1 : r ≠ j1 := fun h => by have := congrArg Fin.val h; dsimp only [j1] at this; omega
            simp [hr, hne0, hne1]
          · simp [hr]
        have hiff : ((∀ r : Fin p, Function.update x j0 0 ⟨2 * r.val, by omega⟩ ≠ Function.update x j0 0 ⟨2 * r.val + 1, by omega⟩) ∧
            tailWeight p (Function.update x j0 0) = m) ↔
            ((∀ r : Fin p, Function.update x j1 0 ⟨2 * r.val, by omega⟩ ≠ Function.update x j1 0 ⟨2 * r.val + 1, by omega⟩) ∧
            tailWeight p (Function.update x j1 0) = m) := by
          rw [htw_eq]
          constructor <;> rintro ⟨hp', ht'⟩ <;> refine ⟨fun r => ?_, ht'⟩
          · by_cases hr : r = i
            · subst hr; change Function.update x j1 0 j0 ≠ Function.update x j1 0 j1; simp [hj01, h0]
            · have hne0 : (⟨2 * r.val, by omega⟩ : Fin k) ≠ j0 := fun h => hr (Fin.ext (by have := congrArg Fin.val h; dsimp only [j0] at this; omega))
              have hne1 : (⟨2 * r.val + 1, by omega⟩ : Fin k) ≠ j0 := fun h => hr (Fin.ext (by have := congrArg Fin.val h; dsimp only [j0] at this; omega))
              have hne0' : (⟨2 * r.val, by omega⟩ : Fin k) ≠ j1 := fun h => hr (Fin.ext (by have := congrArg Fin.val h; dsimp only [j1] at this; omega))
              have hne1' : (⟨2 * r.val + 1, by omega⟩ : Fin k) ≠ j1 := fun h => hr (Fin.ext (by have := congrArg Fin.val h; dsimp only [j1] at this; omega))
              simpa [hne0, hne1, hne0', hne1'] using hp' r
          · by_cases hr : r = i
            · subst hr; change Function.update x j0 0 j0 ≠ Function.update x j0 0 j1; simp [hj01.symm, h1]
            · have hne0 : (⟨2 * r.val, by omega⟩ : Fin k) ≠ j0 := fun h => hr (Fin.ext (by have := congrArg Fin.val h; dsimp only [j0] at this; omega))
              have hne1 : (⟨2 * r.val + 1, by omega⟩ : Fin k) ≠ j0 := fun h => hr (Fin.ext (by have := congrArg Fin.val h; dsimp only [j0] at this; omega))
              have hne0' : (⟨2 * r.val, by omega⟩ : Fin k) ≠ j1 := fun h => hr (Fin.ext (by have := congrArg Fin.val h; dsimp only [j1] at this; omega))
              have hne1' : (⟨2 * r.val + 1, by omega⟩ : Fin k) ≠ j1 := fun h => hr (Fin.ext (by have := congrArg Fin.val h; dsimp only [j1] at this; omega))
              simpa [hne0, hne1, hne0', hne1'] using hp' r
        by_cases c1 : (∀ r : Fin p, Function.update x j0 0 ⟨2 * r.val, by omega⟩ ≠ Function.update x j0 0 ⟨2 * r.val + 1, by omega⟩) ∧
            tailWeight p (Function.update x j0 0) = m
        · have c2 := hiff.mp c1
          rw [if_pos c1, if_pos c2, ← mul_add]
          have hneg : (∏ r : Fin p, if Function.update x j0 0 ⟨2 * r.val, by omega⟩ = 0 then (1 : ℂ) else -1) +
              (∏ r : Fin p, if Function.update x j1 0 ⟨2 * r.val, by omega⟩ = 0 then (1 : ℂ) else -1) = 0 := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
                ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
            have hrest : ∏ r ∈ Finset.univ.erase i, (if Function.update x j0 0 ⟨2 * r.val, by omega⟩ = 0 then (1 : ℂ) else -1) =
                ∏ r ∈ Finset.univ.erase i, (if Function.update x j1 0 ⟨2 * r.val, by omega⟩ = 0 then (1 : ℂ) else -1) := by
              apply Finset.prod_congr rfl; intro r hr
              have hri : r ≠ i := (Finset.mem_erase.mp hr).1
              have hne0 : (⟨2 * r.val, by omega⟩ : Fin k) ≠ j0 := fun h => hri (Fin.ext (by have := congrArg Fin.val h; dsimp only [j0] at this; omega))
              have hne1 : (⟨2 * r.val, by omega⟩ : Fin k) ≠ j1 := fun h => hri (Fin.ext (by have := congrArg Fin.val h; dsimp only [j1] at this; omega))
              simp [hne0, hne1]
            rw [hrest]
            have hi0 : Function.update x j0 0 ⟨2 * i.val, by omega⟩ = 0 := by change Function.update x j0 0 j0 = 0; simp
            have hi1 : Function.update x j1 0 ⟨2 * i.val, by omega⟩ = 1 := by change Function.update x j1 0 j0 = 1; simp [hj01, h0]
            simp [hi0, hi1]
          rw [hneg, mul_zero]
        · have c2 : ¬ ((∀ r : Fin p, Function.update x j1 0 ⟨2 * r.val, by omega⟩ ≠ Function.update x j1 0 ⟨2 * r.val + 1, by omega⟩) ∧
              tailWeight p (Function.update x j1 0) = m) := fun h => c1 (hiff.mpr h)
          rw [if_neg c1, if_neg c2, add_zero]
      · rw [if_pos h0, if_neg h1, add_zero]
        have hx1 : x j1 = 0 := match hv : x j1 with | 0 => rfl | 1 => absurd hv h1
        have hnot : ¬ (∀ r : Fin p, Function.update x j0 0 ⟨2 * r.val, by omega⟩ ≠ Function.update x j0 0 ⟨2 * r.val + 1, by omega⟩) := by
          intro h; have hi := h i; change Function.update x j0 0 j0 ≠ Function.update x j0 0 j1 at hi
          simp [hj01.symm, hx1] at hi
        exact if_neg (fun h => hnot h.1)
      · rw [if_neg h0, if_pos h1, zero_add]
        have hx0 : x j0 = 0 := match hv : x j0 with | 0 => rfl | 1 => absurd hv h0
        have hnot : ¬ (∀ r : Fin p, Function.update x j1 0 ⟨2 * r.val, by omega⟩ ≠ Function.update x j1 0 ⟨2 * r.val + 1, by omega⟩) := by
          intro h; have hi := h i; change Function.update x j1 0 j0 ≠ Function.update x j1 0 j1 at hi
          simp [hj01, hx0] at hi
        exact if_neg (fun h => hnot h.1)
      · simp [h0, h1]
    rw [hpairs_zero, zero_add]
    -- Now evaluate the tail sum (`j ≥ 2p`): each `j` with `x j = 1` reduces `tailWeight p x` by 1!
    by_cases hc : (∀ i : Fin p, x ⟨2 * i.val, by omega⟩ ≠ x ⟨2 * i.val + 1, by omega⟩) ∧ tailWeight p x = m + 1
    · rw [if_pos hc]
      rcases hc with ⟨hp', htw⟩
      have hfilt : ∑ j ∈ Finset.univ.filter (fun j : Fin k => ¬ j.val < 2 * p),
          (if x j = 1 then
            let y := Function.update x j 0
            if (∀ i : Fin p, y ⟨2 * i.val, by omega⟩ ≠ y ⟨2 * i.val + 1, by omega⟩) ∧ tailWeight p y = m
            then (Nat.factorial m : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ p *
              ∏ i : Fin p, if y ⟨2 * i.val, by omega⟩ = 0 then (1 : ℂ) else -1
            else 0
          else 0) =
          ∑ _j ∈ Finset.univ.filter (fun j : Fin k => 2 * p ≤ j.val ∧ x j = 1),
            ((Nat.factorial m : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ p *
              ∏ i : Fin p, if x ⟨2 * i.val, by omega⟩ = 0 then (1 : ℂ) else -1) := by
        rw [← Finset.sum_filter]
        have hset : (Finset.univ.filter (fun j : Fin k => ¬ j.val < 2 * p)).filter (fun j => x j = 1) =
            Finset.univ.filter (fun j : Fin k => 2 * p ≤ j.val ∧ x j = 1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        rw [hset]
        apply Finset.sum_congr rfl; intro j hj
        have hjm := (Finset.mem_filter.mp hj).2
        have hp_upd : ∀ i : Fin p, Function.update x j 0 ⟨2 * i.val, by omega⟩ ≠ Function.update x j 0 ⟨2 * i.val + 1, by omega⟩ := by
          intro i
          have hne0 : (⟨2 * i.val, by omega⟩ : Fin k) ≠ j := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
          have hne1 : (⟨2 * i.val + 1, by omega⟩ : Fin k) ≠ j := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
          simpa [hne0, hne1] using hp' i
        have htw_upd : tailWeight p (Function.update x j 0) = m := by
          have hins : Finset.univ.filter (fun r : Fin k => 2 * p ≤ r.val ∧ x r = 1) =
              insert j (Finset.univ.filter (fun r : Fin k => 2 * p ≤ r.val ∧ Function.update x j 0 r = 1)) := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases hrj : r = j
            · subst hrj; simp [hjm]
            · simp [hrj]
          have hnot : j ∉ Finset.univ.filter (fun r : Fin k => 2 * p ≤ r.val ∧ Function.update x j 0 r = 1) := by simp
          unfold tailWeight at htw ⊢
          rw [hins, Finset.card_insert_of_notMem hnot] at htw
          omega
        have hprod_upd : ∏ i : Fin p, (if Function.update x j 0 ⟨2 * i.val, by omega⟩ = 0 then (1 : ℂ) else -1) =
            ∏ i : Fin p, (if x ⟨2 * i.val, by omega⟩ = 0 then (1 : ℂ) else -1) := by
          apply Finset.prod_congr rfl; intro i _
          have hne0 : (⟨2 * i.val, by omega⟩ : Fin k) ≠ j := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
          simp [hne0]
        rw [if_pos ⟨hp_upd, htw_upd⟩, hprod_upd]
      rw [hfilt, Finset.sum_const]
      change (tailWeight p x : ℕ) • _ = _
      rw [htw, nsmul_eq_mul, Nat.factorial_succ]
      push_cast; ring
    · simp only [hc, ↓reduceIte]
      apply Finset.sum_eq_zero; intro j hj
      have hjge : 2 * p ≤ j.val := by have := (Finset.mem_filter.mp hj).2; omega
      by_cases hxj : x j = 1
      · simp only [hxj, ↓reduceIte]
        have hnot : ¬ ((∀ i : Fin p, Function.update x j 0 ⟨2 * i.val, by omega⟩ ≠ Function.update x j 0 ⟨2 * i.val + 1, by omega⟩) ∧
            tailWeight p (Function.update x j 0) = m) := by
          rintro ⟨hp_u, htw_u⟩
          apply hc
          refine ⟨fun i => ?_, ?_⟩
          · have hne0 : (⟨2 * i.val, by omega⟩ : Fin k) ≠ j := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            have hne1 : (⟨2 * i.val + 1, by omega⟩ : Fin k) ≠ j := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
            simpa [hne0, hne1] using hp_u i
          · have hins : Finset.univ.filter (fun r : Fin k => 2 * p ≤ r.val ∧ x r = 1) =
                insert j (Finset.univ.filter (fun r : Fin k => 2 * p ≤ r.val ∧ Function.update x j 0 r = 1)) := by
              ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              by_cases hrj : r = j
              · subst hrj; simp [hjge, hxj]
              · simp [hrj]
            have hnotm : j ∉ Finset.univ.filter (fun r : Fin k => 2 * p ≤ r.val ∧ Function.update x j 0 r = 1) := by simp
            unfold tailWeight at htw_u ⊢
            rw [hins, Finset.card_insert_of_notMem hnotm, htw_u]
        simp [hnot]
      · simp [hxj]

lemma singletDickeVec_eq_explicit (k p : ℕ) (hp : 2 * p ≤ k) (m : Fin (k - 2 * p + 1)) :
    singletDickeVec k p hp m = singletDickeExplicit k p hp m := by
  ext x
  unfold singletDickeVec singletDickeExplicit
  rw [Pi.smul_apply, smul_eq_mul, Jminus_pow_singletHighestWeight k p hp m.val (by omega)]
  have hsqrt : Real.sqrt (spinNormSq (k - 2 * p) m.val : ℝ) =
      (Nat.factorial m.val : ℝ) * Real.sqrt (Nat.choose (k - 2 * p) m.val : ℝ) := by
    unfold spinNormSq
    rw [Nat.cast_mul, Nat.cast_pow, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  push_cast
  have hfac_ne : (Nat.factorial m.val : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m.val
  split_ifs
  · rw [mul_inv]; field_simp [hfac_ne]
  · simp

/-! ### Part 3: Singlet Expectation & Dicke Multinomial Matrix Identity -/

/-- Single singlet-pair expectation `⟨Ψ^- | (pauliMat p1 ⊗ pauliMat p2) | Ψ^-⟩`. -/
lemma singlet_pauli_expectation (p1 p2 : PauliIdx) :
    (2 : ℂ)⁻¹ * (pauliMat p1 0 0 * pauliMat p2 1 1 - pauliMat p1 0 1 * pauliMat p2 1 0 -
                 pauliMat p1 1 0 * pauliMat p2 0 1 + pauliMat p1 1 1 * pauliMat p2 0 0) =
      if p1 = p2 then (if p1 = 0 then 1 else -1) else 0 := by
  fin_cases p1 <;> fin_cases p2 <;>
    simp [pauliMat, Complex.I_mul_I] <;> ring

/-- Exact Dicke multinomial matrix identity of Appendix B. -/
theorem dicke_pauli_sum_eq (r rI rX rY rZ m' m : ℕ)
    (hsum : rI + rX + rY + rZ = r) (hY : Even rY) (hm' : m' ≤ r) (hm : m ≤ r) :
    ∑ P ∈ Finset.univ.filter (fun P : Fin r → PauliIdx =>
        pauliCount P 0 = rI ∧ pauliCount P 1 = rX ∧ pauliCount P 2 = rY ∧ pauliCount P 3 = rZ),
      ∑ y ∈ Finset.univ.filter (fun y : Fin r → Fin 2 => hammingWeight y = m'),
      ∑ x ∈ Finset.univ.filter (fun x : Fin r → Fin 2 => hammingWeight x = m),
        tensorPauli P y x = (dickeN r rI rX rY rZ m' m : ℂ) := by
  -- Swap outer sum to `x` first (there are `C(r, m)` bitstrings `x` of weight `m`),
  -- then for each fixed `x` and `P`, `tensorPauli P y x` is nonzero for a UNIQUE `y = flip(P, x)`!
  have hswap : ∑ P ∈ Finset.univ.filter (fun P : Fin r → PauliIdx =>
        pauliCount P 0 = rI ∧ pauliCount P 1 = rX ∧ pauliCount P 2 = rY ∧ pauliCount P 3 = rZ),
      ∑ y ∈ Finset.univ.filter (fun y : Fin r → Fin 2 => hammingWeight y = m'),
      ∑ x ∈ Finset.univ.filter (fun x : Fin r → Fin 2 => hammingWeight x = m),
        tensorPauli P y x =
      ∑ x ∈ Finset.univ.filter (fun x : Fin r → Fin 2 => hammingWeight x = m),
      ∑ P ∈ Finset.univ.filter (fun P : Fin r → PauliIdx =>
        pauliCount P 0 = rI ∧ pauliCount P 1 = rX ∧ pauliCount P 2 = rY ∧ pauliCount P 3 = rZ),
      ∑ y ∈ Finset.univ.filter (fun y : Fin r → Fin 2 => hammingWeight y = m'),
        tensorPauli P y x := by
    calc _ = ∑ y ∈ Finset.univ.filter (fun y : Fin r → Fin 2 => hammingWeight y = m'),
             ∑ P ∈ Finset.univ.filter (fun P : Fin r → PauliIdx =>
               pauliCount P 0 = rI ∧ pauliCount P 1 = rX ∧ pauliCount P 2 = rY ∧ pauliCount P 3 = rZ),
             ∑ x ∈ Finset.univ.filter (fun x : Fin r → Fin 2 => hammingWeight x = m),
               tensorPauli P y x := Finset.sum_comm
      _ = ∑ y ∈ Finset.univ.filter (fun y : Fin r → Fin 2 => hammingWeight y = m'),
          ∑ x ∈ Finset.univ.filter (fun x : Fin r → Fin 2 => hammingWeight x = m),
          ∑ P ∈ Finset.univ.filter (fun P : Fin r → PauliIdx =>
            pauliCount P 0 = rI ∧ pauliCount P 1 = rX ∧ pauliCount P 2 = rY ∧ pauliCount P 3 = rZ),
            tensorPauli P y x := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ x ∈ Finset.univ.filter (fun x : Fin r → Fin 2 => hammingWeight x = m),
          ∑ y ∈ Finset.univ.filter (fun y : Fin r → Fin 2 => hammingWeight y = m'),
          ∑ P ∈ Finset.univ.filter (fun P : Fin r → PauliIdx =>
            pauliCount P 0 = rI ∧ pauliCount P 1 = rX ∧ pauliCount P 2 = rY ∧ pauliCount P 3 = rZ),
            tensorPauli P y x := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [hswap]
  -- Count `Finset.univ.filter (hammingWeight = m)` = `C(r, m)`
  have hcard_x : (Finset.univ.filter (fun x : Fin r → Fin 2 => hammingWeight x = m)).card = Nat.choose r m := by
    let e : (Fin r → Fin 2) ≃ Finset (Fin r) :=
      { toFun := fun x => Finset.univ.filter (fun j => x j = 1)
        invFun := fun S j => if j ∈ S then 1 else 0
        left_inv := fun x => by ext j; by_cases h : x j = 1 <;> simp [h]; generalize x j = v at h ⊢; fin_cases v <;> simp_all
        right_inv := fun S => by ext j; simp }
    have hbij : (Finset.univ.filter (fun x : Fin r → Fin 2 => hammingWeight x = m)).card =
        (Finset.powersetCard m (Finset.univ : Finset (Fin r))).card := by
      refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
      · intro x1 _ x2 _ h; exact e.injective h
      · intro S hS
        rw [Finset.mem_powersetCard] at hS
        refine ⟨e.symm S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply S⟩
        change (e (e.symm S)).card = m
        rw [e.apply_symm_apply]; exact hS.2
    rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  -- For each fixed `x` of weight `m`, evaluate `∑ P, ∑ y, tensorPauli P y x`!
  -- Define `flipBit q b : Fin 2` and `phaseBit q b : ℂ`:
  -- `I (0): b ↦ b, phase 1`; `Z (3): b ↦ b, phase (-1)^b`;
  -- `X (1): b ↦ 1-b, phase 1`; `Y (2): b ↦ 1-b, phase i * (-1)^b`!
  let flipBit (q : PauliIdx) (b : Fin 2) : Fin 2 :=
    if q = 1 ∨ q = 2 then (if b = 0 then 1 else 0) else b
  let phaseBit (q : PauliIdx) (b : Fin 2) : ℂ :=
    match q with
    | 0 => 1
    | 1 => 1
    | 2 => if b = 0 then Complex.I else -Complex.I
    | 3 => if b = 0 then 1 else -1
  have hpauli_act : ∀ (q : PauliIdx) (a b : Fin 2),
      pauliMat q a b = if a = flipBit q b then phaseBit q b else 0 := by
    intro q a b; fin_cases q <;> fin_cases a <;> fin_cases b <;> simp [pauliMat, flipBit, phaseBit]
  -- Counting lemma: number of functions `f : α → Fin 4` with prescribed fiber cardinalities `(n0, n1, n2, n3)`
  -- summing to `|α|` equals `multinom4 n0 n1 n2 n3`!
  have hmultinom_count : ∀ {α : Type} [Fintype α] [DecidableEq α] (n0 n1 n2 n3 : ℕ),
      n0 + n1 + n2 + n3 = Fintype.card α →
      (Finset.univ.filter (fun f : α → PauliIdx =>
        (Finset.univ.filter (fun a => f a = 0)).card = n0 ∧
        (Finset.univ.filter (fun a => f a = 3)).card = n1 ∧
        (Finset.univ.filter (fun a => f a = 1)).card = n2 ∧
        (Finset.univ.filter (fun a => f a = 2)).card = n3)).card = multinom4 n0 n1 n2 n3 := by
    intro α _ _ n0 n1 n2 n3 hcard
    -- Standard bijection with `Finset.powersetCard`: choose `S0` of size `n0` from `univ`,
    -- `S1` of size `n1` from `univ \ S0`, `S2` of size `n2` from `univ \ (S0 ∪ S1)`,
    -- and the rest (`n3`) gets `2`!
    -- Number of choices = `C(n, n0) * C(n - n0, n1) * C(n - n0 - n1, n2) = multinom4 n0 n1 n2 n3`!
    have hmul_eq : Nat.choose (n0 + n1 + n2 + n3) n0 *
        Nat.choose (n1 + n2 + n3) n1 * Nat.choose (n2 + n3) n2 = multinom4 n0 n1 n2 n3 := by
      unfold multinom4
      have h1 := Nat.choose_mul_factorial_mul_factorial (show n0 ≤ n0 + n1 + n2 + n3 by omega)
      have h2 := Nat.choose_mul_factorial_mul_factorial (show n1 ≤ n1 + n2 + n3 by omega)
      have h3 := Nat.choose_mul_factorial_mul_factorial (show n2 ≤ n2 + n3 by omega)
      have hs1 : n0 + n1 + n2 + n3 - n0 = n1 + n2 + n3 := by omega
      have hs2 : n1 + n2 + n3 - n1 = n2 + n3 := by omega
      have hs3 : n2 + n3 - n2 = n3 := by omega
      rw [hs1] at h1; rw [hs2] at h2; rw [hs3] at h3
      have hprod : (Nat.choose (n0 + n1 + n2 + n3) n0 * Nat.choose (n1 + n2 + n3) n1 * Nat.choose (n2 + n3) n2) *
          (Nat.factorial n0 * Nat.factorial n1 * Nat.factorial n2 * Nat.factorial n3) =
          Nat.factorial (n0 + n1 + n2 + n3) := by
        calc _ = (Nat.choose (n0 + n1 + n2 + n3) n0 * Nat.factorial n0) *
                 ((Nat.choose (n1 + n2 + n3) n1 * Nat.factorial n1) *
                  (Nat.choose (n2 + n3) n2 * Nat.factorial n2 * Nat.factorial n3)) := by ring
          _ = (Nat.choose (n0 + n1 + n2 + n3) n0 * Nat.factorial n0) *
              ((Nat.choose (n1 + n2 + n3) n1 * Nat.factorial n1) * Nat.factorial (n2 + n3)) := by rw [h3]
          _ = (Nat.choose (n0 + n1 + n2 + n3) n0 * Nat.factorial n0) * Nat.factorial (n1 + n2 + n3) := by rw [h2]
          _ = Nat.factorial (n0 + n1 + n2 + n3) := h1
      have hpos : 0 < Nat.factorial n0 * Nat.factorial n1 * Nat.factorial n2 * Nat.factorial n3 := by positivity
      rw [← hprod, Nat.mul_div_cancel _ hpos]
    rw [← hmul_eq]
    -- Fiberwise count by `S0 = f⁻¹(0)`, then `S1 = f⁻¹(3)`, then `S2 = f⁻¹(1)`!
    let S := Finset.univ.filter (fun f : α → PauliIdx =>
        (Finset.univ.filter (fun a => f a = 0)).card = n0 ∧
        (Finset.univ.filter (fun a => f a = 3)).card = n1 ∧
        (Finset.univ.filter (fun a => f a = 1)).card = n2 ∧
        (Finset.univ.filter (fun a => f a = 2)).card = n3)
    let T := (Finset.powersetCard n0 (Finset.univ : Finset α)).sigma fun S0 =>
      ((Finset.powersetCard n1 (Finset.univ \ S0)).sigma fun S1 =>
        Finset.powersetCard n2 ((Finset.univ \ S0) \ S1))
    have hT_card : T.card = Nat.choose (n0 + n1 + n2 + n3) n0 *
        Nat.choose (n1 + n2 + n3) n1 * Nat.choose (n2 + n3) n2 := by
      simp only [T, Finset.card_sigma]
      have hinner : ∀ S0 ∈ Finset.powersetCard n0 (Finset.univ : Finset α),
          ∑ S1 ∈ Finset.powersetCard n1 (Finset.univ \ S0),
            (Finset.powersetCard n2 ((Finset.univ \ S0) \ S1)).card =
          Nat.choose (n1 + n2 + n3) n1 * Nat.choose (n2 + n3) n2 := by
        intro S0 hS0
        rw [Finset.mem_powersetCard] at hS0
        have hc0 : (Finset.univ \ S0).card = n1 + n2 + n3 := by
          rw [Finset.card_sdiff_of_subset hS0.1, Finset.card_univ, ← hcard, hS0.2]; omega
        have hconst : ∀ S1 ∈ Finset.powersetCard n1 (Finset.univ \ S0),
            (Finset.powersetCard n2 ((Finset.univ \ S0) \ S1)).card = Nat.choose (n2 + n3) n2 := by
          intro S1 hS1
          rw [Finset.mem_powersetCard] at hS1
          rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hS1.1, hc0, hS1.2]
          congr 1; omega
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, hc0, smul_eq_mul]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
          ← hcard, smul_eq_mul, mul_assoc]
    rw [← hT_card]
    refine Finset.card_bij
      (fun f _ => ⟨Finset.univ.filter (fun a => f a = 0),
        ⟨Finset.univ.filter (fun a => f a = 3), Finset.univ.filter (fun a => f a = 1)⟩⟩) ?_ ?_ ?_
    · intro f hf
      have hfm := (Finset.mem_filter.mp hf).2
      simp only [T, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and, hfm]
      refine ⟨⟨?_, trivial⟩, ⟨?_, trivial⟩⟩
      · exact Finset.subset_iff.mpr fun a ha => by
          rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; rw [ha]; decide
      · exact Finset.subset_iff.mpr fun a ha => by
          rw [Finset.mem_sdiff, Finset.mem_sdiff]
          refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩ <;>
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; rw [ha]; decide
    · intro f1 _ f2 _ h
      have h0 : Finset.univ.filter (fun a => f1 a = 0) = Finset.univ.filter (fun a => f2 a = 0) :=
        congrArg Sigma.fst h
      have h1 : Finset.univ.filter (fun a => f1 a = 3) = Finset.univ.filter (fun a => f2 a = 3) := by
        have := congrArg Sigma.snd h; simp only [heq_eq_eq] at this; exact congrArg Sigma.fst this
      have h2 : Finset.univ.filter (fun a => f1 a = 1) = Finset.univ.filter (fun a => f2 a = 1) := by
        have := congrArg Sigma.snd h; simp only [heq_eq_eq] at this
        have := congrArg Sigma.snd this; simp only [heq_eq_eq] at this; exact this
      funext a
      have ha0 : f1 a = 0 ↔ f2 a = 0 := by simpa using Finset.ext_iff.mp h0 a
      have ha3 : f1 a = 3 ↔ f2 a = 3 := by simpa using Finset.ext_iff.mp h1 a
      have ha1 : f1 a = 1 ↔ f2 a = 1 := by simpa using Finset.ext_iff.mp h2 a
      generalize f1 a = v1 at ha0 ha3 ha1 ⊢
      generalize f2 a = v2 at ha0 ha3 ha1 ⊢
      fin_cases v1 <;> fin_cases v2 <;> simp at ha0 ha3 ha1 ⊢
    · rintro ⟨S0, ⟨S1, S2⟩⟩ hT
      simp only [T, Finset.mem_sigma, Finset.mem_powersetCard] at hT
      rcases hT with ⟨⟨_, hS0⟩, ⟨hS1_sub, hS1⟩, ⟨hS2_sub, hS2⟩⟩
      let f : α → PauliIdx := fun a =>
        if a ∈ S0 then 0 else if a ∈ S1 then 3 else if a ∈ S2 then 1 else 2
      have hdisj01 : Disjoint S0 S1 := by
        rw [Finset.disjoint_left]; intro a ha0 ha1; exact (Finset.mem_sdiff.mp (hS1_sub ha1)).2 ha0
      have hdisj02 : Disjoint S0 S2 := by
        rw [Finset.disjoint_left]; intro a ha0 ha2
        exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hS2_sub ha2)).1).2 ha0
      have hdisj12 : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]; intro a ha1 ha2
        exact (Finset.mem_sdiff.mp (hS2_sub ha2)).2 ha1
      have hf0 : Finset.univ.filter (fun a => f a = 0) = S0 := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
        by_cases h0 : a ∈ S0 <;> by_cases h1 : a ∈ S1 <;> by_cases h2 : a ∈ S2 <;> simp [h0, h1, h2]
      have hf3 : Finset.univ.filter (fun a => f a = 3) = S1 := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
        by_cases h0 : a ∈ S0
        · have : a ∉ S1 := Finset.disjoint_left.mp hdisj01 h0; simp [h0, this]
        · by_cases h1 : a ∈ S1 <;> by_cases h2 : a ∈ S2 <;> simp [h0, h1, h2]
      have hf1 : Finset.univ.filter (fun a => f a = 1) = S2 := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
        by_cases h0 : a ∈ S0
        · have : a ∉ S2 := Finset.disjoint_left.mp hdisj02 h0; simp [h0, this]
        · by_cases h1 : a ∈ S1
          · have : a ∉ S2 := Finset.disjoint_left.mp hdisj12 h1; simp [h0, h1, this]
          · by_cases h2 : a ∈ S2 <;> simp [h0, h1, h2]
      have hf2 : Finset.univ.filter (fun a => f a = 2) = ((Finset.univ \ S0) \ S1) \ S2 := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, f]
        by_cases h0 : a ∈ S0 <;> by_cases h1 : a ∈ S1 <;> by_cases h2 : a ∈ S2 <;> simp [h0, h1, h2]
      have hf2_card : (Finset.univ.filter (fun a => f a = 2)).card = n3 := by
        rw [hf2, Finset.card_sdiff_of_subset hS2_sub, Finset.card_sdiff_of_subset hS1_sub, Finset.card_sdiff_of_subset (Finset.subset_univ S0),
            Finset.card_univ, ← hcard, hS0, hS1, hS2]; omega
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0 ▸ hS0, hf3 ▸ hS1, hf1 ▸ hS2, hf2_card⟩, ?_⟩
      simp [hf0, hf3, hf1]
  -- Now prove each `x` of weight `m` contributes the exact inner sum of `dickeN`!
  have hper_x : ∀ x ∈ Finset.univ.filter (fun x : Fin r → Fin 2 => hammingWeight x = m),
      ∑ P ∈ Finset.univ.filter (fun P : Fin r → PauliIdx =>
        pauliCount P 0 = rI ∧ pauliCount P 1 = rX ∧ pauliCount P 2 = rY ∧ pauliCount P 3 = rZ),
      ∑ y ∈ Finset.univ.filter (fun y : Fin r → Fin 2 => hammingWeight y = m'),
        tensorPauli P y x =
      (∑ a0 ∈ Finset.range (rI + 1),
       ∑ b0 ∈ Finset.range (rZ + 1),
       ∑ c0 ∈ Finset.range (rX + 1),
       ∑ d0 ∈ Finset.range (rY + 1),
         if a0 + b0 + c0 + d0 = r - m ∧
            (rI - a0) + (rZ - b0) + (rX - c0) + (rY - d0) = m ∧
            (m : ℤ) + (c0 + d0 : ℤ) - ((rX - c0) + (rY - d0) : ℤ) = (m' : ℤ)
         then
           ((multinom4 a0 b0 c0 d0 : ℤ) *
            (multinom4 (rI - a0) (rZ - b0) (rX - c0) (rY - d0) : ℤ) *
            (-1 : ℤ) ^ ((rZ - b0) + (rY - d0) + rY / 2) : ℂ)
         else 0) := by
    intro x hx
    have hwx : hammingWeight x = m := (Finset.mem_filter.mp hx).2
    -- Split `Fin r` into `Z0 = {j | x j = 0}` (card `r - m`) and `Z1 = {j | x j = 1}` (card `m`)
    let Z0 := {j : Fin r // x j = 0}
    let Z1 := {j : Fin r // x j = 1}
    have hZ1_card : Fintype.card Z1 = m := by
      simpa [Z1, hammingWeight, Fintype.card_subtype] using hwx
    have hZ0_card : Fintype.card Z0 = r - m := by
      have htot : Fintype.card Z0 + Fintype.card Z1 = r := by
        rw [Fintype.card_subtype, Fintype.card_subtype]
        have hcomp : Finset.univ.filter (fun j : Fin r => x j = 0) =
            Finset.univ.filter (fun j : Fin r => ¬ x j = 1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          generalize x j = v; fin_cases v <;> simp
        rw [hcomp, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
      omega
    -- Biject `P : Fin r → PauliIdx` with `(P0 : Z0 → PauliIdx, P1 : Z1 → PauliIdx)`!
    let eP : (Fin r → PauliIdx) ≃ (Z0 → PauliIdx) × (Z1 → PauliIdx) :=
      { toFun := fun P => (fun j => P j.1, fun j => P j.1)
        invFun := fun ⟨P0, P1⟩ j =>
          if h0 : x j = 0 then P0 ⟨j, h0⟩
          else P1 ⟨j, match hv : x j with | 0 => absurd hv h0 | 1 => rfl⟩
        left_inv := fun P => by ext j; dsimp only; split_ifs <;> rfl
        right_inv := fun ⟨P0, P1⟩ => by
          ext j
          · simp [j.2]
          · have hne : x j.1 ≠ 0 := by rw [j.2]; decide
            simp [hne] }
    -- For each `P`, collapse `∑ y, tensorPauli P y x` to `if hammingWeight (flipBit ∘ P) = m' then phase else 0`!
    have hinner_y : ∀ P : Fin r → PauliIdx,
        ∑ y ∈ Finset.univ.filter (fun y : Fin r → Fin 2 => hammingWeight y = m'),
          tensorPauli P y x =
        if hammingWeight (fun j => flipBit (P j) (x j)) = m' then
          ∏ j : Fin r, phaseBit (P j) (x j)
        else 0 := by
      intro P
      let y0 : Fin r → Fin 2 := fun j => flipBit (P j) (x j)
      by_cases hy0 : hammingWeight y0 = m'
      · rw [if_pos hy0]
        rw [Finset.sum_eq_single y0]
        · simp only [tensorPauli, Matrix.of_apply]
          apply Finset.prod_congr rfl; intro j _
          rw [hpauli_act]; simp [y0]
        · intro y _ hy
          have hne : ∃ j : Fin r, y j ≠ y0 j := by
            by_contra hall; push Not at hall; exact hy (funext hall)
          rcases hne with ⟨j, hj⟩
          simp only [tensorPauli, Matrix.of_apply]
          apply Finset.prod_eq_zero (Finset.mem_univ j)
          rw [hpauli_act]; simp [y0, hj]
        · intro hmem; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ y0, hy0⟩) hmem
      · rw [if_neg hy0]
        apply Finset.sum_eq_zero; intro y hy
        have hne : ∃ j : Fin r, y j ≠ y0 j := by
          by_contra hall; push Not at hall
          have : y = y0 := funext hall
          exact hy0 (this ▸ (Finset.mem_filter.mp hy).2)
        rcases hne with ⟨j, hj⟩
        simp only [tensorPauli, Matrix.of_apply]
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        rw [hpauli_act]; simp [y0, hj]
    simp_rw [hinner_y]
    -- Group `P` by its sub-counts `(a0, b0, c0, d0)` on `Z0`!
    let c0Of (P : Fin r → PauliIdx) (q : PauliIdx) : ℕ :=
      (Finset.univ.filter (fun j : Z0 => P j.1 = q)).card
    let c1Of (P : Fin r → PauliIdx) (q : PauliIdx) : ℕ :=
      (Finset.univ.filter (fun j : Z1 => P j.1 = q)).card
    have hc_add : ∀ P q, c0Of P q + c1Of P q = pauliCount P q := by
      intro P q
      unfold c0Of c1Of pauliCount
      rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun j : Fin r => P j = q))
            (p := fun j : Fin r => x j = 0)]
      congr 1
      · refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact ⟨hj, j.2⟩
        · intro j1 _ j2 _ h; exact Subtype.ext h
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨⟨j, hj.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1⟩, rfl⟩
      · refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨hj, by rw [j.2]; decide⟩
        · intro j1 _ j2 _ h; exact Subtype.ext h
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hx1 : x j = 1 := match hv : x j with | 0 => absurd hv hj.2 | 1 => rfl
          exact ⟨⟨j, hx1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1⟩, rfl⟩
    -- For any `P` in the filter with `c0Of P = (a0, b0, c0, d0)`, compute `hammingWeight (flipBit ∘ P)` and `∏ phaseBit`!
    have hwt_flip : ∀ P : Fin r → PauliIdx,
        (hammingWeight (fun j => flipBit (P j) (x j)) : ℤ) =
          (m : ℤ) + (c0Of P 1 + c0Of P 2 : ℤ) - (c1Of P 1 + c1Of P 2 : ℤ) := by
      intro P
      -- `flipBit (P j) (x j) = 1` iff `(x j = 0 ∧ (P j = 1 ∨ P j = 2)) ∨ (x j = 1 ∧ (P j = 0 ∨ P j = 3))`!
      have hsplit : hammingWeight (fun j => flipBit (P j) (x j)) =
          (c0Of P 1 + c0Of P 2) + (c1Of P 0 + c1Of P 3) := by
        unfold hammingWeight c0Of c1Of
        rw [← Finset.card_filter_add_card_filter_not
              (s := Finset.univ.filter (fun j : Fin r => flipBit (P j) (x j) = 1))
              (p := fun j : Fin r => x j = 0)]
        congr 1
        · have hdisj : Disjoint (Finset.univ.filter (fun j : Z0 => P j.1 = 1))
              (Finset.univ.filter (fun j : Z0 => P j.1 = 2)) :=
            Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
          rw [← Finset.card_union_of_disjoint hdisj]
          refine Finset.card_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hj ⊢
            have hxj := hj.2; rw [hxj] at hj
            generalize P j = hp at hj ⊢
            fin_cases hp <;> simp [flipBit] at hj ⊢
          · intro j1 _ j2 _ h; exact congrArg Subtype.val h
          · intro j hj
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine ⟨j.1, ?_, Subtype.ext rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, j.2]
            rcases hj with h | h <;> simp [flipBit, h]
        · have hdisj : Disjoint (Finset.univ.filter (fun j : Z1 => P j.1 = 0))
              (Finset.univ.filter (fun j : Z1 => P j.1 = 3)) :=
            Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
          rw [← Finset.card_union_of_disjoint hdisj]
          refine Finset.card_bij (fun j hj => ⟨j, match hv : x j with | 0 => absurd hv (Finset.mem_filter.mp hj).2 | 1 => rfl⟩) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hj ⊢
            have hx1 : x j = 1 := match hv : x j with | 0 => absurd hv hj.2 | 1 => rfl
            rw [hx1] at hj
            generalize P j = hp at hj ⊢
            fin_cases hp <;> simp [flipBit] at hj ⊢
          · intro j1 _ j2 _ h; exact congrArg Subtype.val h
          · intro j hj
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine ⟨j.1, ?_, Subtype.ext rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, j.2]
            rcases hj with h | h <;> simp [flipBit, h]
      have hc1_tot : c1Of P 0 + c1Of P 3 + c1Of P 1 + c1Of P 2 = m := by
        rw [← hZ1_card]
        unfold c1Of
        have hpart : (Finset.univ : Finset Z1) =
            Finset.univ.filter (fun j : Z1 => P j.1 = 0) ∪
            Finset.univ.filter (fun j : Z1 => P j.1 = 3) ∪
            Finset.univ.filter (fun j : Z1 => P j.1 = 1) ∪
            Finset.univ.filter (fun j : Z1 => P j.1 = 2) := by
          ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
          generalize P j.1 = hp; fin_cases hp <;> simp
        have hd03 : Disjoint (Finset.univ.filter (fun j : Z1 => P j.1 = 0)) (Finset.univ.filter (fun j : Z1 => P j.1 = 3)) :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
        have hd01 : Disjoint (Finset.univ.filter (fun j : Z1 => P j.1 = 0)) (Finset.univ.filter (fun j : Z1 => P j.1 = 1)) :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
        have hd31 : Disjoint (Finset.univ.filter (fun j : Z1 => P j.1 = 3)) (Finset.univ.filter (fun j : Z1 => P j.1 = 1)) :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
        have hd02 : Disjoint (Finset.univ.filter (fun j : Z1 => P j.1 = 0)) (Finset.univ.filter (fun j : Z1 => P j.1 = 2)) :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
        have hd32 : Disjoint (Finset.univ.filter (fun j : Z1 => P j.1 = 3)) (Finset.univ.filter (fun j : Z1 => P j.1 = 2)) :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
        have hd12 : Disjoint (Finset.univ.filter (fun j : Z1 => P j.1 = 1)) (Finset.univ.filter (fun j : Z1 => P j.1 = 2)) :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
        have hc := congrArg Finset.card hpart
        rw [Finset.card_univ,
            Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd02, hd32⟩, hd12⟩),
            Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd01, hd31⟩),
            Finset.card_union_of_disjoint hd03] at hc
        exact hc.symm
      rw [hsplit]; omega
    have hphase_prod : ∀ P : Fin r → PauliIdx, pauliCount P 2 = rY →
        ∏ j : Fin r, phaseBit (P j) (x j) = ((-1 : ℤ) ^ (c1Of P 3 + c1Of P 2 + rY / 2) : ℂ) := by
      intro P hPY
      -- `phaseBit (P j) (x j) = (if P j = 2 then I else 1) * (if x j = 1 ∧ (P j = 2 ∨ P j = 3) then -1 else 1)`!
      have hfac : ∀ j : Fin r, phaseBit (P j) (x j) =
          (if P j = 2 then Complex.I else 1) * (if x j = 1 ∧ (P j = 2 ∨ P j = 3) then (-1 : ℂ) else 1) := by
        intro j; generalize P j = hp; generalize x j = hxj
        fin_cases hp <;> fin_cases hxj <;> simp [phaseBit]
      simp_rw [hfac, Finset.prod_mul_distrib]
      have hI : ∏ j : Fin r, (if P j = 2 then Complex.I else 1) = (-1 : ℂ) ^ (rY / 2) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin r => P j = 2)]
        have hp1 : ∏ j ∈ Finset.univ.filter (fun j : Fin r => P j = 2), (if P j = 2 then Complex.I else 1) =
            Complex.I ^ rY := by
          calc _ = ∏ _j ∈ Finset.univ.filter (fun j : Fin r => P j = 2), Complex.I :=
                Finset.prod_congr rfl (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
            _ = Complex.I ^ (pauliCount P 2) := Finset.prod_const _
            _ = Complex.I ^ rY := by rw [hPY]
        have hp2 : ∏ j ∈ Finset.univ.filter (fun j : Fin r => ¬ P j = 2), (if P j = 2 then Complex.I else 1) = 1 :=
          Finset.prod_eq_one (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
        rw [hp1, hp2, mul_one]
        rcases hY with ⟨t, rfl⟩
        rw [show t + t = 2 * t by omega, Nat.mul_div_right t (by omega), pow_mul, sq, Complex.I_mul_I]
      have hS : ∏ j : Fin r, (if x j = 1 ∧ (P j = 2 ∨ P j = 3) then (-1 : ℂ) else 1) =
          (-1 : ℂ) ^ (c1Of P 3 + c1Of P 2) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin r => x j = 1 ∧ (P j = 2 ∨ P j = 3))]
        have hp1 : ∏ j ∈ Finset.univ.filter (fun j : Fin r => x j = 1 ∧ (P j = 2 ∨ P j = 3)),
            (if x j = 1 ∧ (P j = 2 ∨ P j = 3) then (-1 : ℂ) else 1) =
            (-1 : ℂ) ^ (Finset.univ.filter (fun j : Fin r => x j = 1 ∧ (P j = 2 ∨ P j = 3))).card := by
          calc _ = ∏ _j ∈ Finset.univ.filter (fun j : Fin r => x j = 1 ∧ (P j = 2 ∨ P j = 3)), (-1 : ℂ) :=
                Finset.prod_congr rfl (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
            _ = _ := Finset.prod_const _
        have hp2 : ∏ j ∈ Finset.univ.filter (fun j : Fin r => ¬ (x j = 1 ∧ (P j = 2 ∨ P j = 3))),
            (if x j = 1 ∧ (P j = 2 ∨ P j = 3) then (-1 : ℂ) else 1) = 1 :=
          Finset.prod_eq_one (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
        rw [hp1, hp2, mul_one]
        congr 1
        unfold c1Of
        have hdisj : Disjoint (Finset.univ.filter (fun j : Z1 => P j.1 = 3))
            (Finset.univ.filter (fun j : Z1 => P j.1 = 2)) :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
        rw [← Finset.card_union_of_disjoint hdisj]
        refine Finset.card_bij (fun j hj => ⟨j, (Finset.mem_filter.mp hj).2.1⟩) ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hj ⊢
          exact hj.2.symm
        · intro j1 _ j2 _ h; exact congrArg Subtype.val h
        · intro j hj; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2, hj.symm⟩, Subtype.ext rfl⟩
      rw [hI, hS, ← pow_add]
      push_cast
      congr 1; omega
    -- Fiber the sum over `P` by `(a0, b0, c0, d0) = (c0Of P 0, c0Of P 3, c0Of P 1, c0Of P 2)`!
    let fibMap (P : Fin r → PauliIdx) : ℕ × ℕ × ℕ × ℕ := (c0Of P 0, c0Of P 3, c0Of P 1, c0Of P 2)
    let targetBox : Finset (ℕ × ℕ × ℕ × ℕ) :=
      Finset.range (rI + 1) ×ˢ (Finset.range (rZ + 1) ×ˢ (Finset.range (rX + 1) ×ˢ Finset.range (rY + 1)))
    rw [← Finset.sum_fiberwise_of_maps_to (g := fibMap) (t := targetBox) (fun P hP => by
      have hPm := (Finset.mem_filter.mp hP).2
      simp only [targetBox, fibMap, Finset.mem_product, Finset.mem_range]
      have h0 := hc_add P 0; have h1 := hc_add P 1; have h2 := hc_add P 2; have h3 := hc_add P 3
      omega)]
    simp only [targetBox, Finset.sum_product]
    apply Finset.sum_congr rfl; intro a0 ha0
    apply Finset.sum_congr rfl; intro b0 hb0
    apply Finset.sum_congr rfl; intro c0 hc0
    apply Finset.sum_congr rfl; intro d0 hd0
    have ha0' : a0 ≤ rI := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha0)
    have hb0' : b0 ≤ rZ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb0)
    have hc0' : c0 ≤ rX := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc0)
    have hd0' : d0 ≤ rY := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd0)
    by_cases hvalid : a0 + b0 + c0 + d0 = r - m ∧
        (rI - a0) + (rZ - b0) + (rX - c0) + (rY - d0) = m ∧
        (m : ℤ) + (c0 + d0 : ℤ) - ((rX - c0) + (rY - d0) : ℤ) = (m' : ℤ)
    · rw [if_pos hvalid]
      -- Every `P` in this fiber has the exact same constant term `(-1)^(b1 + d1 + rY/2)`!
      have hterm : ∀ P ∈ (Finset.univ.filter (fun P : Fin r → PauliIdx =>
            pauliCount P 0 = rI ∧ pauliCount P 1 = rX ∧ pauliCount P 2 = rY ∧ pauliCount P 3 = rZ)).filter
            (fun P => fibMap P = (a0, b0, c0, d0)),
          (if hammingWeight (fun j => flipBit (P j) (x j)) = m' then ∏ j : Fin r, phaseBit (P j) (x j) else 0) =
          ((-1 : ℤ) ^ ((rZ - b0) + (rY - d0) + rY / 2) : ℂ) := by
        intro P hP
        rw [Finset.mem_filter, Finset.mem_filter] at hP
        rcases hP with ⟨⟨_, hI, hX, hY', hZ⟩, hfib⟩
        simp only [fibMap, Prod.mk.injEq] at hfib
        rcases hfib with ⟨fa0, fb0, fc0, fd0⟩
        have hc1_3 : c1Of P 3 = rZ - b0 := by have := hc_add P 3; omega
        have hc1_1 : c1Of P 1 = rX - c0 := by have := hc_add P 1; omega
        have hc1_2 : c1Of P 2 = rY - d0 := by have := hc_add P 2; omega
        have hwt : hammingWeight (fun j => flipBit (P j) (x j)) = m' := by
          have := hwt_flip P; rw [fc0, fd0, hc1_1, hc1_2] at this; omega
        rw [if_pos hwt, hphase_prod P hY', hc1_3, hc1_2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      -- Count the fiber via `eP`: product of `Z0`-count and `Z1`-count!
      have hfib_card : ((Finset.univ.filter (fun P : Fin r → PauliIdx =>
            pauliCount P 0 = rI ∧ pauliCount P 1 = rX ∧ pauliCount P 2 = rY ∧ pauliCount P 3 = rZ)).filter
            (fun P => fibMap P = (a0, b0, c0, d0))).card =
          multinom4 a0 b0 c0 d0 * multinom4 (rI - a0) (rZ - b0) (rX - c0) (rY - d0) := by
        rw [← hmultinom_count a0 b0 c0 d0 (by rw [hZ0_card]; exact hvalid.1),
            ← hmultinom_count (rI - a0) (rZ - b0) (rX - c0) (rY - d0) (by rw [hZ1_card]; exact hvalid.2.1),
            ← Finset.card_product]
        refine Finset.card_bij (fun P _ => eP P) ?_ ?_ ?_
        · intro P hP
          rw [Finset.mem_filter, Finset.mem_filter] at hP
          rcases hP with ⟨⟨_, hI, hX, hY', hZ⟩, hfib⟩
          simp only [fibMap, Prod.mk.injEq] at hfib
          rcases hfib with ⟨fa0, fb0, fc0, fd0⟩
          have hc0 := hc_add P 0; have hc1 := hc_add P 1; have hc2 := hc_add P 2; have hc3 := hc_add P 3
          unfold c1Of at hc0 hc1 hc2 hc3
          simp only [eP, Equiv.coe_fn_mk, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨fa0, fb0, fc0, fd0⟩, ⟨by omega, by omega, by omega, by omega⟩⟩
        · intro P1 _ P2 _ h; exact eP.injective h
        · rintro ⟨P0, P1⟩ hmem
          simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          rcases hmem with ⟨⟨h00, h03, h01, h02⟩, ⟨h10, h13, h11, h12⟩⟩
          let P := eP.symm (P0, P1)
          have hP0 : ∀ j : Z0, P j.1 = P0 j := fun j => by
            have := congrFun (congrArg Prod.fst (eP.apply_symm_apply (P0, P1))) j; exact this
          have hP1 : ∀ j : Z1, P j.1 = P1 j := fun j => by
            have := congrFun (congrArg Prod.snd (eP.apply_symm_apply (P0, P1))) j; exact this
          have hc0_eq : ∀ q, c0Of P q = (Finset.univ.filter (fun j : Z0 => P0 j = q)).card := fun q => by
            unfold c0Of; congr 1; ext j; simp [hP0 j]
          have hc1_eq : ∀ q, c1Of P q = (Finset.univ.filter (fun j : Z1 => P1 j = q)).card := fun q => by
            unfold c1Of; congr 1; ext j; simp [hP1 j]
          refine ⟨P, ?_, eP.apply_symm_apply (P0, P1)⟩
          rw [Finset.mem_filter, Finset.mem_filter]
          have hpa0 := hc_add P 0; have hpa1 := hc_add P 1; have hpa2 := hc_add P 2; have hpa3 := hc_add P 3
          rw [hc0_eq, hc1_eq] at hpa0 hpa1 hpa2 hpa3
          refine ⟨⟨Finset.mem_univ _, by omega, by omega, by omega, by omega⟩, ?_⟩
          simp [fibMap, hc0_eq, h00, h03, h01, h02]
      rw [hfib_card]; push_cast; ring
    · simp only [hvalid, ↓reduceIte]
      apply Finset.sum_eq_zero; intro P hP
      rw [Finset.mem_filter, Finset.mem_filter] at hP
      rcases hP with ⟨⟨_, hI, hX, hY', hZ⟩, hfib⟩
      simp only [fibMap, Prod.mk.injEq] at hfib
      rcases hfib with ⟨fa0, fb0, fc0, fd0⟩
      -- If `hammingWeight (flipBit ∘ P) = m'`, then all three conditions of `hvalid` would hold!
      split_ifs with hwt
      · exfalso; apply hvalid
        have hpa0 := hc_add P 0; have hpa1 := hc_add P 1; have hpa2 := hc_add P 2; have hpa3 := hc_add P 3
        have hc0_tot : c0Of P 0 + c0Of P 3 + c0Of P 1 + c0Of P 2 = r - m := by
          rw [← hZ0_card]; unfold c0Of
          have hpart : (Finset.univ : Finset Z0) =
              Finset.univ.filter (fun j : Z0 => P j.1 = 0) ∪
              Finset.univ.filter (fun j : Z0 => P j.1 = 3) ∪
              Finset.univ.filter (fun j : Z0 => P j.1 = 1) ∪
              Finset.univ.filter (fun j : Z0 => P j.1 = 2) := by
            ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
            generalize P j.1 = hp; fin_cases hp <;> simp
          have hd03 : Disjoint (Finset.univ.filter (fun j : Z0 => P j.1 = 0)) (Finset.univ.filter (fun j : Z0 => P j.1 = 3)) :=
            Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
          have hd01 : Disjoint (Finset.univ.filter (fun j : Z0 => P j.1 = 0)) (Finset.univ.filter (fun j : Z0 => P j.1 = 1)) :=
            Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
          have hd31 : Disjoint (Finset.univ.filter (fun j : Z0 => P j.1 = 3)) (Finset.univ.filter (fun j : Z0 => P j.1 = 1)) :=
            Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
          have hd02 : Disjoint (Finset.univ.filter (fun j : Z0 => P j.1 = 0)) (Finset.univ.filter (fun j : Z0 => P j.1 = 2)) :=
            Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
          have hd32 : Disjoint (Finset.univ.filter (fun j : Z0 => P j.1 = 3)) (Finset.univ.filter (fun j : Z0 => P j.1 = 2)) :=
            Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
          have hd12 : Disjoint (Finset.univ.filter (fun j : Z0 => P j.1 = 1)) (Finset.univ.filter (fun j : Z0 => P j.1 = 2)) :=
            Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
          have hc := congrArg Finset.card hpart
          rw [Finset.card_univ,
              Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd02, hd32⟩, hd12⟩),
              Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd01, hd31⟩),
              Finset.card_union_of_disjoint hd03] at hc
          exact hc.symm
        have hwf := hwt_flip P
        rw [hwt] at hwf
        refine ⟨by omega, by omega, by omega⟩
      · rfl
  rw [Finset.sum_congr rfl hper_x, Finset.sum_const, hcard_x, nsmul_eq_mul]
  unfold dickeN
  push_cast
  rfl

/-! ### Part 4: Exact Appendix B Block-Entry Formula (`D * A_{k0,k1,k2,p} * D = B_{k0,k1,k2,p}`) -/

/-- Parity selection rule for `dickeN`: if `dickeN r rI rX rY rZ m' m ≠ 0`, then
`2 ∣ ((m' % 2 : ℤ) + (m % 2 : ℤ) - ((2 * pX + rX + (2 * pY + rY) : ℕ) : ℤ))`. -/
lemma dickeN_parity {r rI rX rY rZ m' m pX pY : ℕ}
    (hnz : dickeN r rI rX rY rZ m' m ≠ 0) :
    2 ∣ ((m' % 2 : ℤ) + (m % 2 : ℤ) - ((2 * pX + rX + (2 * pY + rY) : ℕ) : ℤ)) := by
  -- Some summand `(a0, b0, c0, d0)` in `dickeN` must satisfy the `if` condition!
  unfold dickeN at hnz
  have hsum_ne : (∑ a0 ∈ Finset.range (rI + 1), ∑ b0 ∈ Finset.range (rZ + 1),
      ∑ c0 ∈ Finset.range (rX + 1), ∑ d0 ∈ Finset.range (rY + 1),
        if a0 + b0 + c0 + d0 = r - m ∧
           (rI - a0) + (rZ - b0) + (rX - c0) + (rY - d0) = m ∧
           (m : ℤ) + (c0 + d0 : ℤ) - ((rX - c0) + (rY - d0) : ℤ) = (m' : ℤ)
        then (multinom4 a0 b0 c0 d0 : ℤ) *
          (multinom4 (rI - a0) (rZ - b0) (rX - c0) (rY - d0) : ℤ) *
          (-1 : ℤ) ^ ((rZ - b0) + (rY - d0) + rY / 2)
        else 0) ≠ 0 := (mul_ne_zero_iff.mp hnz).2
  obtain ⟨a0, _, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  obtain ⟨b0, _, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨c0, hc0, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  obtain ⟨d0, hd0, h4⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
  have hc0' : c0 ≤ rX := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc0)
  have hd0' : d0 ≤ rY := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd0)
  by_cases hcond : a0 + b0 + c0 + d0 = r - m ∧
      (rI - a0) + (rZ - b0) + (rX - c0) + (rY - d0) = m ∧
      (m : ℤ) + (c0 + d0 : ℤ) - ((rX - c0) + (rY - d0) : ℤ) = (m' : ℤ)
  · exact dicke_exponent_even m m' rX rY pX pY c0 (rX - c0) d0 (rY - d0)
      (by omega) (by omega) (by omega)
  · exact absurd (if_neg hcond) h4

/-- Evaluation of the `L`-moment on any Pauli string `P : Fin k2 → PauliIdx` in `rieszMatrix`:
vanishes if `Odd (pauliCount P 2)`, and equals `(√κ)^{-(mX + mY)} * ratMoment` if `Even (pauliCount P 2)`. -/
lemma riesz_pauli_moment (A : LocalAW4) (L : (Fin 8 → S3) → ℚ)
    (hS8 : ∀ (π : Fin 8 → S3) (τ : Equiv.Perm (Fin 8)), L (π ∘ τ) = L π)
    (hinv : ∀ (π : Fin 8 → S3), L (fun j => (π j)⁻¹) = L π)
    (k0 k1 k2 : ℕ) (hsum : k0 + k1 + k2 = 8) (P : Fin k2 → PauliIdx) :
    (∑ π : Fin 8 → S3,
      (∏ j : Fin 8,
        if _ : j.val < k0 then A.awCoeff 0 (π j)
        else if _ : j.val < k0 + k1 then A.awCoeff 1 (π j)
        else
          let idx : PauliIdx := P ⟨j.val - k0 - k1, by omega⟩
          match idx with
          | 0 => A.awCoeff 2 (π j)
          | 1 => A.awCoeff 4 (π j)
          | 2 => A.awCoeff 5 (π j)
          | 3 => A.awCoeff 3 (π j)) * (L π : ℂ)) =
    if Even (pauliCount P 2) then
      (A.sqrtK⁻¹) ^ (pauliCount P 1 + pauliCount P 2) *
        (ratMoment A L k0 k1 (pauliCount P 0) (pauliCount P 1) (pauliCount P 2) (pauliCount P 3) : ℂ)
    else 0 := by
  let mI := pauliCount P 0
  let mX := pauliCount P 1
  let mY := pauliCount P 2
  let mZ := pauliCount P 3
  have hm_sum : mI + mX + mY + mZ = k2 := by
    unfold mI mX mY mZ pauliCount
    have hpart : (Finset.univ : Finset (Fin k2)) =
        Finset.univ.filter (fun j => P j = 0) ∪
        Finset.univ.filter (fun j => P j = 1) ∪
        Finset.univ.filter (fun j => P j = 2) ∪
        Finset.univ.filter (fun j => P j = 3) := by
      ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      generalize P j = hp; fin_cases hp <;> simp
    have hd01 : Disjoint (Finset.univ.filter (fun j => P j = 0)) (Finset.univ.filter (fun j => P j = 1)) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
    have hd02 : Disjoint (Finset.univ.filter (fun j => P j = 0)) (Finset.univ.filter (fun j => P j = 2)) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
    have hd12 : Disjoint (Finset.univ.filter (fun j => P j = 1)) (Finset.univ.filter (fun j => P j = 2)) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
    have hd03 : Disjoint (Finset.univ.filter (fun j => P j = 0)) (Finset.univ.filter (fun j => P j = 3)) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
    have hd13 : Disjoint (Finset.univ.filter (fun j => P j = 1)) (Finset.univ.filter (fun j => P j = 3)) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
    have hd23 : Disjoint (Finset.univ.filter (fun j => P j = 2)) (Finset.univ.filter (fun j => P j = 3)) :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
    have hc := congrArg Finset.card hpart
    rw [Finset.card_univ, Fintype.card_fin,
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩),
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
        Finset.card_union_of_disjoint hd01] at hc
    exact hc.symm
  -- Factor out `A.sqrtK⁻¹ ^ (mX + mY) * Complex.I ^ mY` from the product!
  have hfactor : ∀ π : Fin 8 → S3,
      (∏ j : Fin 8,
        if _ : j.val < k0 then A.awCoeff 0 (π j)
        else if _ : j.val < k0 + k1 then A.awCoeff 1 (π j)
        else match P ⟨j.val - k0 - k1, by omega⟩ with
          | 0 => A.awCoeff 2 (π j)
          | 1 => A.awCoeff 4 (π j)
          | 2 => A.awCoeff 5 (π j)
          | 3 => A.awCoeff 3 (π j)) =
      (A.sqrtK⁻¹) ^ (mX + mY) * Complex.I ^ mY *
      (∏ j : Fin 8,
        if _ : j.val < k0 then (A.w0 (π j) : ℂ)
        else if _ : j.val < k0 + k1 then (A.w1 (π j) : ℂ)
        else match P ⟨j.val - k0 - k1, by omega⟩ with
          | 0 => (A.wI (π j) : ℂ)
          | 1 => (A.wXr (π j) : ℂ)
          | 2 => (A.wYr (π j) : ℂ)
          | 3 => (A.wZ (π j) : ℂ)) := by
    intro π
    have hpt : ∀ j : Fin 8,
        (if _ : j.val < k0 then A.awCoeff 0 (π j)
         else if _ : j.val < k0 + k1 then A.awCoeff 1 (π j)
         else match P ⟨j.val - k0 - k1, by omega⟩ with
           | 0 => A.awCoeff 2 (π j)
           | 1 => A.awCoeff 4 (π j)
           | 2 => A.awCoeff 5 (π j)
           | 3 => A.awCoeff 3 (π j)) =
        (if h : k0 + k1 ≤ j.val then
          if P ⟨j.val - k0 - k1, by omega⟩ = 1 then A.sqrtK⁻¹
          else if P ⟨j.val - k0 - k1, by omega⟩ = 2 then Complex.I * A.sqrtK⁻¹
          else 1
         else 1) *
        (if _ : j.val < k0 then (A.w0 (π j) : ℂ)
         else if _ : j.val < k0 + k1 then (A.w1 (π j) : ℂ)
         else match P ⟨j.val - k0 - k1, by omega⟩ with
           | 0 => (A.wI (π j) : ℂ)
           | 1 => (A.wXr (π j) : ℂ)
           | 2 => (A.wYr (π j) : ℂ)
           | 3 => (A.wZ (π j) : ℂ)) := by
      intro j
      by_cases h0 : j.val < k0
      · simp [h0, show ¬ k0 + k1 ≤ j.val by omega, LocalAW4.awCoeff]
      · by_cases h1 : j.val < k0 + k1
        · simp [h0, h1, show ¬ k0 + k1 ≤ j.val by omega, LocalAW4.awCoeff]
        · have hge : k0 + k1 ≤ j.val := by omega
          simp only [h0, h1, hge, ↓reduceIte, ↓reduceDIte]
          generalize P ⟨j.val - k0 - k1, by omega⟩ = hp
          fin_cases hp <;> simp [LocalAW4.awCoeff]
    simp_rw [hpt, Finset.prod_mul_distrib]
    congr 1
    -- Collapse the scalar product over `j : Fin 8` to `A.sqrtK⁻¹ ^ (mX + mY) * Complex.I ^ mY`!
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin 8 => k0 + k1 ≤ j.val)]
    have hlow : ∏ j ∈ Finset.univ.filter (fun j : Fin 8 => ¬ k0 + k1 ≤ j.val),
        (if h : k0 + k1 ≤ j.val then
          if P ⟨j.val - k0 - k1, by omega⟩ = 1 then A.sqrtK⁻¹
          else if P ⟨j.val - k0 - k1, by omega⟩ = 2 then Complex.I * A.sqrtK⁻¹
          else 1
         else 1) = 1 := Finset.prod_eq_one (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
    rw [hlow, mul_one]
    have hbij : ∏ j ∈ Finset.univ.filter (fun j : Fin 8 => k0 + k1 ≤ j.val),
        (if h : k0 + k1 ≤ j.val then
          if P ⟨j.val - k0 - k1, by omega⟩ = 1 then A.sqrtK⁻¹
          else if P ⟨j.val - k0 - k1, by omega⟩ = 2 then Complex.I * A.sqrtK⁻¹
          else 1
         else 1) =
        ∏ i : Fin k2, (if P i = 1 then A.sqrtK⁻¹ else if P i = 2 then Complex.I * A.sqrtK⁻¹ else 1) := by
      refine Finset.prod_bij (fun j hj => ⟨j.val - k0 - k1, by have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro j1 h1 j2 h2 h
        have hj1 := (Finset.mem_filter.mp h1).2; have hj2 := (Finset.mem_filter.mp h2).2
        have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
      · intro i _
        refine ⟨⟨k0 + k1 + i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Fin.ext (by dsimp only; omega)⟩
      · intro j hj; simp [(Finset.mem_filter.mp hj).2]
    rw [hbij]
    have hsplit_s : ∀ i : Fin k2,
        (if P i = 1 then A.sqrtK⁻¹ else if P i = 2 then Complex.I * A.sqrtK⁻¹ else 1) =
        (if P i = 1 ∨ P i = 2 then A.sqrtK⁻¹ else 1) * (if P i = 2 then Complex.I else 1) := by
      intro i; generalize P i = hp; fin_cases hp <;> simp [mul_comm]
    simp_rw [hsplit_s, Finset.prod_mul_distrib]
    congr 1
    · rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k2 => P i = 1 ∨ P i = 2)]
      have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin k2 => P i = 1 ∨ P i = 2),
          (if P i = 1 ∨ P i = 2 then A.sqrtK⁻¹ else 1) = A.sqrtK⁻¹ ^ (mX + mY) := by
        calc _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin k2 => P i = 1 ∨ P i = 2), A.sqrtK⁻¹ :=
              Finset.prod_congr rfl (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
          _ = A.sqrtK⁻¹ ^ (Finset.univ.filter (fun i : Fin k2 => P i = 1 ∨ P i = 2)).card := Finset.prod_const _
          _ = A.sqrtK⁻¹ ^ (mX + mY) := by
              congr 1; unfold mX mY pauliCount
              have hd : Disjoint (Finset.univ.filter (fun i : Fin k2 => P i = 1))
                  (Finset.univ.filter (fun i : Fin k2 => P i = 2)) :=
                Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
              rw [← Finset.card_union_of_disjoint hd]
              congr 1; ext i; simp
      have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin k2 => ¬ (P i = 1 ∨ P i = 2)),
          (if P i = 1 ∨ P i = 2 then A.sqrtK⁻¹ else 1) = 1 :=
        Finset.prod_eq_one (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
      rw [h1, h2, mul_one]
    · rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k2 => P i = 2)]
      have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin k2 => P i = 2), (if P i = 2 then Complex.I else 1) =
          Complex.I ^ mY := by
        calc _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin k2 => P i = 2), Complex.I :=
              Finset.prod_congr rfl (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
          _ = Complex.I ^ mY := Finset.prod_const _
      have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin k2 => ¬ P i = 2), (if P i = 2 then Complex.I else 1) = 1 :=
        Finset.prod_eq_one (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
      rw [h1, h2, mul_one]
  simp_rw [hfactor, mul_assoc, ← Finset.mul_sum]
  -- Now reindex the rational sum by a party permutation `τ : Equiv.Perm (Fin 8)` sorting `P` into `[I..I, X..X, Y..Y, Z..Z]`!
  -- Also note `π ↦ π⁻¹` multiplies the rational sum by `(-1)^mY`!
  by_cases hY : Even mY
  · rw [if_pos hY]
    -- Show `Complex.I ^ mY = (-1 : ℂ) ^ (mY / 2)`
    have hI : Complex.I ^ mY = (-1 : ℂ) ^ (mY / 2) := by
      rcases hY with ⟨t, ht⟩
      rw [ht, show t + t = 2 * t by omega, Nat.mul_div_right t (by omega), pow_mul, sq, Complex.I_mul_I]
    rw [hI]
    unfold ratMoment
    push_cast
    apply congrArg (A.sqrtK⁻¹ ^ (mX + mY) * ·)
    apply congrArg ((-1 : ℂ) ^ (mY / 2) * ·)
    -- Build permutation `σ : Equiv.Perm (Fin k2)` sorting `P` into `[0..0, 1..1, 2..2, 3..3]`
    let S0 := Finset.univ.filter (fun i : Fin k2 => P i = 0)
    let S1 := Finset.univ.filter (fun i : Fin k2 => P i = 1)
    let S2 := Finset.univ.filter (fun i : Fin k2 => P i = 2)
    let S3' := Finset.univ.filter (fun i : Fin k2 => P i = 3)
    let U0 := Finset.univ.filter (fun i : Fin k2 => i.val < mI)
    let U1 := Finset.univ.filter (fun i : Fin k2 => mI ≤ i.val ∧ i.val < mI + mX)
    let U2 := Finset.univ.filter (fun i : Fin k2 => mI + mX ≤ i.val ∧ i.val < mI + mX + mY)
    let U3 := Finset.univ.filter (fun i : Fin k2 => mI + mX + mY ≤ i.val)
    have hU0 : U0.card = mI := by
      rw [← Finset.card_range mI]
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro a _ b _ h; exact Fin.ext h
      · intro n hn; have := Finset.mem_range.mp hn
        exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩, rfl⟩
    have hU1 : U1.card = mX := by
      rw [← Finset.card_range mX]
      refine Finset.card_bij (fun i _ => i.val - mI) ?_ ?_ ?_
      · intro i hi; have := (Finset.mem_filter.mp hi).2; exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb h
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        exact Fin.ext (by omega)
      · intro n hn; have := Finset.mem_range.mp hn
        exact ⟨⟨mI + n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩
    have hU2 : U2.card = mY := by
      rw [← Finset.card_range mY]
      refine Finset.card_bij (fun i _ => i.val - mI - mX) ?_ ?_ ?_
      · intro i hi; have := (Finset.mem_filter.mp hi).2; exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb h
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        exact Fin.ext (by omega)
      · intro n hn; have := Finset.mem_range.mp hn
        exact ⟨⟨mI + mX + n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩
    have hU3 : U3.card = mZ := by
      rw [← Finset.card_range mZ]
      refine Finset.card_bij (fun i _ => i.val - mI - mX - mY) ?_ ?_ ?_
      · intro i hi; have := (Finset.mem_filter.mp hi).2; exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb h
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        exact Fin.ext (by omega)
      · intro n hn; have := Finset.mem_range.mp hn
        exact ⟨⟨mI + mX + mY + n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
    let e0 : {i : Fin k2 // i ∈ U0} ≃ {i : Fin k2 // i ∈ S0} :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hU0]; rfl)
    let e1 : {i : Fin k2 // i ∈ U1} ≃ {i : Fin k2 // i ∈ S1} :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hU1]; rfl)
    let e2 : {i : Fin k2 // i ∈ U2} ≃ {i : Fin k2 // i ∈ S2} :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hU2]; rfl)
    let e3 : {i : Fin k2 // i ∈ U3} ≃ {i : Fin k2 // i ∈ S3'} :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hU3]; rfl)
    let σFun : Fin k2 → Fin k2 := fun i =>
      if h0 : i.val < mI then (e0 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩).1
      else if h1 : i.val < mI + mX then (e1 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h1⟩⟩).1
      else if h2 : i.val < mI + mX + mY then (e2 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h2⟩⟩).1
      else (e3 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩).1
    let σInv : Fin k2 → Fin k2 := fun i =>
      if h0 : P i = 0 then (e0.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩).1
      else if h1 : P i = 1 then (e1.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩).1
      else if h2 : P i = 2 then (e2.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩).1
      else (e3.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, match hv : P i with | 0 => absurd hv h0 | 1 => absurd hv h1 | 2 => absurd hv h2 | 3 => rfl⟩⟩).1
    let σ : Equiv.Perm (Fin k2) :=
      { toFun := σFun
        invFun := σInv
        left_inv := fun i => by
          dsimp only [σFun, σInv]
          by_cases h0 : i.val < mI
          · rw [dif_pos h0]
            have hm := (Finset.mem_filter.mp (e0 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩).2).2
            rw [dif_pos hm]
            exact congrArg Subtype.val (e0.symm_apply_apply ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩)
          · rw [dif_neg h0]
            by_cases h1 : i.val < mI + mX
            · rw [dif_pos h1]
              have hm := (Finset.mem_filter.mp (e1 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h1⟩⟩).2).2
              rw [dif_neg (by rw [hm]; decide), dif_pos hm]
              exact congrArg Subtype.val (e1.symm_apply_apply ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h1⟩⟩)
            · rw [dif_neg h1]
              by_cases h2 : i.val < mI + mX + mY
              · rw [dif_pos h2]
                have hm := (Finset.mem_filter.mp (e2 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h2⟩⟩).2).2
                rw [dif_neg (by rw [hm]; decide), dif_neg (by rw [hm]; decide), dif_pos hm]
                exact congrArg Subtype.val (e2.symm_apply_apply ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, h2⟩⟩)
              · rw [dif_neg h2]
                have hm := (Finset.mem_filter.mp (e3 ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩).2).2
                rw [dif_neg (by rw [hm]; decide), dif_neg (by rw [hm]; decide), dif_neg (by rw [hm]; decide)]
                exact congrArg Subtype.val (e3.symm_apply_apply ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩)
        right_inv := fun i => by
          dsimp only [σFun, σInv]
          by_cases h0 : P i = 0
          · rw [dif_pos h0]
            have hm := (Finset.mem_filter.mp (e0.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩).2).2
            rw [dif_pos hm]
            exact congrArg Subtype.val (e0.apply_symm_apply ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩)
          · rw [dif_neg h0]
            by_cases h1 : P i = 1
            · rw [dif_pos h1]
              have hm := (Finset.mem_filter.mp (e1.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩).2).2
              rw [dif_neg (by omega), dif_pos hm.2]
              exact congrArg Subtype.val (e1.apply_symm_apply ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩)
            · rw [dif_neg h1]
              by_cases h2 : P i = 2
              · rw [dif_pos h2]
                have hm := (Finset.mem_filter.mp (e2.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩).2).2
                rw [dif_neg (by omega), dif_neg (by omega), dif_pos hm.2]
                exact congrArg Subtype.val (e2.apply_symm_apply ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩)
              · rw [dif_neg h2]
                have hm := (Finset.mem_filter.mp (e3.symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, match hv : P i with | 0 => absurd hv h0 | 1 => absurd hv h1 | 2 => absurd hv h2 | 3 => rfl⟩⟩).2).2
                rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
                exact congrArg Subtype.val (e3.apply_symm_apply ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, match hv : P i with | 0 => absurd hv h0 | 1 => absurd hv h1 | 2 => absurd hv h2 | 3 => rfl⟩⟩) }
    -- Extend `σ` to `τ : Equiv.Perm (Fin 8)` fixing `< k0 + k1` and acting as `σ` on `≥ k0 + k1`!
    let τ : Equiv.Perm (Fin 8) :=
      { toFun := fun j => if h : j.val < k0 + k1 then j else ⟨k0 + k1 + (σ ⟨j.val - k0 - k1, by omega⟩).val, by omega⟩
        invFun := fun j => if h : j.val < k0 + k1 then j else ⟨k0 + k1 + (σ.symm ⟨j.val - k0 - k1, by omega⟩).val, by omega⟩
        left_inv := fun j => by
          dsimp only
          by_cases h1 : j.val < k0 + k1
          · rw [dif_pos h1, dif_pos h1]
          · rw [dif_neg h1, dif_neg (by dsimp only; omega)]
            have hsub : (⟨k0 + k1 + (σ ⟨j.val - k0 - k1, by omega⟩).val - k0 - k1, by omega⟩ : Fin k2) =
                σ ⟨j.val - k0 - k1, by omega⟩ := Fin.ext (by dsimp only; omega)
            apply Fin.ext; dsimp only; rw [hsub, Equiv.symm_apply_apply]; dsimp only; omega
        right_inv := fun j => by
          dsimp only
          by_cases h1 : j.val < k0 + k1
          · rw [dif_pos h1, dif_pos h1]
          · rw [dif_neg h1, dif_neg (by dsimp only; omega)]
            have hsub : (⟨k0 + k1 + (σ.symm ⟨j.val - k0 - k1, by omega⟩).val - k0 - k1, by omega⟩ : Fin k2) =
                σ.symm ⟨j.val - k0 - k1, by omega⟩ := Fin.ext (by dsimp only; omega)
            apply Fin.ext; dsimp only; rw [hsub, Equiv.apply_symm_apply]; dsimp only; omega }
    let ePi : (Fin 8 → S3) ≃ (Fin 8 → S3) :=
      { toFun := fun π => π ∘ τ
        invFun := fun π => π ∘ τ.symm
        left_inv := fun π => by ext j; simp
        right_inv := fun π => by ext j; simp }
    rw [← Equiv.sum_comp ePi.symm]
    apply Finset.sum_congr rfl; intro π _
    have hL : L (π ∘ τ.symm) = L π := hS8 π τ.symm
    change _ * (L (π ∘ τ.symm) : ℂ) = _
    rw [hL]; congr 1
    rw [← Equiv.prod_comp τ]
    apply Finset.prod_congr rfl; intro j _
    simp only [ePi, Equiv.coe_fn_symm_mk, Function.comp_apply, Equiv.symm_apply_apply]
    by_cases h0 : j.val < k0
    · have hlt : j.val < k0 + k1 := by omega
      have hτ : τ j = j := by simp [τ, hlt]
      simp [hτ, h0]
    · by_cases h1 : j.val < k0 + k1
      · have hτ : τ j = j := by simp [τ, h1]
        simp [hτ, h0, h1]
      · have hτ_val : (τ j).val = k0 + k1 + (σ ⟨j.val - k0 - k1, by omega⟩).val := by simp [τ, h1]
        have hτ0 : ¬ (τ j).val < k0 := by omega
        have hτ1 : ¬ (τ j).val < k0 + k1 := by omega
        simp only [h0, h1, hτ0, hτ1, ↓reduceIte, ↓reduceDIte]
        have hidx : (⟨(τ j).val - k0 - k1, by omega⟩ : Fin k2) = σ ⟨j.val - k0 - k1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx]
        -- Evaluate `P (σ ⟨j - k0 - k1⟩)`!
        dsimp only [σ, Equiv.coe_fn_mk, σFun]
        by_cases ha : j.val - k0 - k1 < mI
        · have hm := (Finset.mem_filter.mp (e0 ⟨⟨j.val - k0 - k1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩).2).2
          have hjI : j.val < k0 + k1 + pauliCount P 0 := by omega
          simp [ha, hm, hjI]
        · by_cases hb : j.val - k0 - k1 < mI + mX
          · have hm := (Finset.mem_filter.mp (e1 ⟨⟨j.val - k0 - k1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, hb⟩⟩).2).2
            have hjI : ¬ j.val < k0 + k1 + pauliCount P 0 := by omega
            have hjX : j.val < k0 + k1 + pauliCount P 0 + pauliCount P 1 := by omega
            simp [ha, hb, hm, hjI, hjX]
          · by_cases hc : j.val - k0 - k1 < mI + mX + mY
            · have hm := (Finset.mem_filter.mp (e2 ⟨⟨j.val - k0 - k1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, hc⟩⟩).2).2
              have hjI : ¬ j.val < k0 + k1 + pauliCount P 0 := by omega
              have hjX : ¬ j.val < k0 + k1 + pauliCount P 0 + pauliCount P 1 := by omega
              have hjY : j.val < k0 + k1 + pauliCount P 0 + pauliCount P 1 + pauliCount P 2 := by omega
              simp [ha, hb, hc, hm, hjI, hjX, hjY]
            · have hm := (Finset.mem_filter.mp (e3 ⟨⟨j.val - k0 - k1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩⟩).2).2
              have hjI : ¬ j.val < k0 + k1 + pauliCount P 0 := by omega
              have hjX : ¬ j.val < k0 + k1 + pauliCount P 0 + pauliCount P 1 := by omega
              have hjY : ¬ j.val < k0 + k1 + pauliCount P 0 + pauliCount P 1 + pauliCount P 2 := by omega
              simp [ha, hb, hc, hm, hjI, hjX, hjY]
  · -- `Odd mY`: substituting `π ↦ π⁻¹` negates the sum, so it equals `0`!
    rw [if_neg hY]
    have hodd : Odd mY := Nat.not_even_iff_odd.mp hY
    have hneg : ∑ π : Fin 8 → S3,
        (∏ j : Fin 8,
          if _ : j.val < k0 then (A.w0 (π j) : ℂ)
          else if _ : j.val < k0 + k1 then (A.w1 (π j) : ℂ)
          else match P ⟨j.val - k0 - k1, by omega⟩ with
            | 0 => (A.wI (π j) : ℂ)
            | 1 => (A.wXr (π j) : ℂ)
            | 2 => (A.wYr (π j) : ℂ)
            | 3 => (A.wZ (π j) : ℂ)) * (L π : ℂ) = 0 := by
      let eInv : (Fin 8 → S3) ≃ (Fin 8 → S3) :=
        { toFun := fun π j => (π j)⁻¹
          invFun := fun π j => (π j)⁻¹
          left_inv := fun π => by ext j; simp
          right_inv := fun π => by ext j; simp }
      have hself : ∑ π : Fin 8 → S3,
          (∏ j : Fin 8,
            if _ : j.val < k0 then (A.w0 (π j) : ℂ)
            else if _ : j.val < k0 + k1 then (A.w1 (π j) : ℂ)
            else match P ⟨j.val - k0 - k1, by omega⟩ with
              | 0 => (A.wI (π j) : ℂ)
              | 1 => (A.wXr (π j) : ℂ)
              | 2 => (A.wYr (π j) : ℂ)
              | 3 => (A.wZ (π j) : ℂ)) * (L π : ℂ) =
          -(∑ π : Fin 8 → S3,
            (∏ j : Fin 8,
              if _ : j.val < k0 then (A.w0 (π j) : ℂ)
              else if _ : j.val < k0 + k1 then (A.w1 (π j) : ℂ)
              else match P ⟨j.val - k0 - k1, by omega⟩ with
                | 0 => (A.wI (π j) : ℂ)
                | 1 => (A.wXr (π j) : ℂ)
                | 2 => (A.wYr (π j) : ℂ)
                | 3 => (A.wZ (π j) : ℂ)) * (L π : ℂ)) := by
        conv_lhs => rw [← Equiv.sum_comp eInv]
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro π _
        have hLp : L (eInv π) = L π := hinv π
        rw [hLp]
        have hsign : (∏ j : Fin 8,
            if _ : j.val < k0 then (A.w0 (eInv π j) : ℂ)
            else if _ : j.val < k0 + k1 then (A.w1 (eInv π j) : ℂ)
            else match P ⟨j.val - k0 - k1, by omega⟩ with
              | 0 => (A.wI (eInv π j) : ℂ)
              | 1 => (A.wXr (eInv π j) : ℂ)
              | 2 => (A.wYr (eInv π j) : ℂ)
              | 3 => (A.wZ (eInv π j) : ℂ)) =
            (-1 : ℂ) ^ mY * (∏ j : Fin 8,
            if _ : j.val < k0 then (A.w0 (π j) : ℂ)
            else if _ : j.val < k0 + k1 then (A.w1 (π j) : ℂ)
            else match P ⟨j.val - k0 - k1, by omega⟩ with
              | 0 => (A.wI (π j) : ℂ)
              | 1 => (A.wXr (π j) : ℂ)
              | 2 => (A.wYr (π j) : ℂ)
              | 3 => (A.wZ (π j) : ℂ)) := by
          have hpt : ∀ j : Fin 8,
              (if _ : j.val < k0 then (A.w0 (eInv π j) : ℂ)
               else if _ : j.val < k0 + k1 then (A.w1 (eInv π j) : ℂ)
               else match P ⟨j.val - k0 - k1, by omega⟩ with
                 | 0 => (A.wI (eInv π j) : ℂ)
                 | 1 => (A.wXr (eInv π j) : ℂ)
                 | 2 => (A.wYr (eInv π j) : ℂ)
                 | 3 => (A.wZ (eInv π j) : ℂ)) =
              (if h : k0 + k1 ≤ j.val then if P ⟨j.val - k0 - k1, by omega⟩ = 2 then (-1 : ℂ) else 1 else 1) *
              (if _ : j.val < k0 then (A.w0 (π j) : ℂ)
               else if _ : j.val < k0 + k1 then (A.w1 (π j) : ℂ)
               else match P ⟨j.val - k0 - k1, by omega⟩ with
                 | 0 => (A.wI (π j) : ℂ)
                 | 1 => (A.wXr (π j) : ℂ)
                 | 2 => (A.wYr (π j) : ℂ)
                 | 3 => (A.wZ (π j) : ℂ)) := by
            intro j
            have hi := A.hinv (π j)
            by_cases h0 : j.val < k0
            · simp [eInv, h0, show ¬ k0 + k1 ≤ j.val by omega, hi.1]
            · by_cases h1 : j.val < k0 + k1
              · simp [eInv, h0, h1, show ¬ k0 + k1 ≤ j.val by omega, hi.2.1]
              · have hge : k0 + k1 ≤ j.val := by omega
                simp only [eInv, Equiv.coe_fn_mk, h0, h1, hge, ↓reduceIte, ↓reduceDIte]
                generalize P ⟨j.val - k0 - k1, by omega⟩ = hp
                fin_cases hp <;> simp [hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2]
          simp_rw [hpt, Finset.prod_mul_distrib]
          congr 1
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin 8 => k0 + k1 ≤ j.val)]
          have hlow : ∏ j ∈ Finset.univ.filter (fun j : Fin 8 => ¬ k0 + k1 ≤ j.val),
              (if h : k0 + k1 ≤ j.val then if P ⟨j.val - k0 - k1, by omega⟩ = 2 then (-1 : ℂ) else 1 else 1) = 1 :=
            Finset.prod_eq_one (fun j hj => by simp [(Finset.mem_filter.mp hj).2])
          rw [hlow, mul_one]
          have hbij : ∏ j ∈ Finset.univ.filter (fun j : Fin 8 => k0 + k1 ≤ j.val),
              (if h : k0 + k1 ≤ j.val then if P ⟨j.val - k0 - k1, by omega⟩ = 2 then (-1 : ℂ) else 1 else 1) =
              ∏ i : Fin k2, (if P i = 2 then (-1 : ℂ) else 1) := by
            refine Finset.prod_bij (fun j hj => ⟨j.val - k0 - k1, by have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro j1 h1 j2 h2 h
              have hj1 := (Finset.mem_filter.mp h1).2; have hj2 := (Finset.mem_filter.mp h2).2
              have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
            · intro i _; exact ⟨⟨k0 + k1 + i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Fin.ext (by dsimp only; omega)⟩
            · intro j hj; simp [(Finset.mem_filter.mp hj).2]
          rw [hbij, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k2 => P i = 2)]
          have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin k2 => P i = 2), (if P i = 2 then (-1 : ℂ) else 1) = (-1 : ℂ) ^ mY := by
            calc _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin k2 => P i = 2), (-1 : ℂ) :=
                  Finset.prod_congr rfl (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
              _ = (-1 : ℂ) ^ mY := Finset.prod_const _
          have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin k2 => ¬ P i = 2), (if P i = 2 then (-1 : ℂ) else 1) = 1 :=
            Finset.prod_eq_one (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
          rw [h1, h2, mul_one]
        rw [hsign, hodd.neg_one_pow]; ring
      have h2 : (2 : ℂ) * (∑ π : Fin 8 → S3,
          (∏ j : Fin 8,
            if _ : j.val < k0 then (A.w0 (π j) : ℂ)
            else if _ : j.val < k0 + k1 then (A.w1 (π j) : ℂ)
            else match P ⟨j.val - k0 - k1, by omega⟩ with
              | 0 => (A.wI (π j) : ℂ)
              | 1 => (A.wXr (π j) : ℂ)
              | 2 => (A.wYr (π j) : ℂ)
              | 3 => (A.wZ (π j) : ℂ)) * (L π : ℂ)) = 0 := by linear_combination hself
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    rw [hneg, mul_zero, mul_zero]

set_option maxHeartbeats 800000 in
/-- **Appendix B Master Block-Entry Formula**:
Conjugating the `(r + 1) × (r + 1)` singlet-Dicke block matrix `A_{k_0, k_1, k_2, p}` by the
invertible real diagonal matrix `D_{m, m} = √(C(r, m)) * (√κ)^{m % 2}` cancels all square roots
and produces the exact rational matrix `dickeBlockQ A L k0 k1 k2 p`. -/
theorem appendixB_block_entry_eq (A : LocalAW4) (L : (Fin 8 → S3) → ℚ)
    (hS8 : ∀ (π : Fin 8 → S3) (τ : Equiv.Perm (Fin 8)), L (π ∘ τ) = L π)
    (hinv : ∀ (π : Fin 8 → S3), L (fun j => (π j)⁻¹) = L π)
    (k0 k1 k2 p : ℕ) (hsum : k0 + k1 + k2 = 8) (hp : 2 * p ≤ k2)
    (m' m : Fin (k2 - 2 * p + 1)) :
    let D (t : Fin (k2 - 2 * p + 1)) : ℝ :=
      Real.sqrt (Nat.choose (k2 - 2 * p) t.val : ℝ) * (Real.sqrt (A.κ : ℝ)) ^ (t.val % 2)
    ((D m' : ℂ) *
      (star (singletDickeVec k2 p hp m') ⬝ᵥ
        (A.rieszMatrix (fun π => (L π : ℂ)) k0 k1 k2 hsum).mulVec (singletDickeVec k2 p hp m)) *
      (D m : ℂ)) = (dickeBlockQ A L k0 k1 k2 p m' m : ℂ) := by
  intro D
  let r := k2 - 2 * p
  -- Expand `rieszMatrix` and pull `D m'`, `D m` inside the sum over `P : Fin k2 → PauliIdx`!
  unfold LocalAW4.rieszMatrix
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_smul, dotProduct_sum, smul_eq_mul]
  simp_rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hsum_mom :
      (∑ P : Fin k2 → PauliIdx,
        (∑ π : Fin 8 → S3,
          (∏ j : Fin 8,
            if _ : j.val < k0 then A.awCoeff 0 (π j)
            else if _ : j.val < k0 + k1 then A.awCoeff 1 (π j)
            else
              let idx : PauliIdx := P ⟨j.val - k0 - k1, by omega⟩
              match idx with
              | 0 => A.awCoeff 2 (π j)
              | 1 => A.awCoeff 4 (π j)
              | 2 => A.awCoeff 5 (π j)
              | 3 => A.awCoeff 3 (π j)) * (L π : ℂ)) *
        (star (singletDickeVec k2 p hp m') ⬝ᵥ (tensorPauli P).mulVec (singletDickeVec k2 p hp m))) =
      ∑ P : Fin k2 → PauliIdx,
        (if Even (pauliCount P 2) then
          (A.sqrtK⁻¹) ^ (pauliCount P 1 + pauliCount P 2) *
            (ratMoment A L k0 k1 (pauliCount P 0) (pauliCount P 1) (pauliCount P 2) (pauliCount P 3) : ℂ)
        else 0) *
        (star (singletDickeVec k2 p hp m') ⬝ᵥ (tensorPauli P).mulVec (singletDickeVec k2 p hp m)) :=
    Finset.sum_congr rfl (fun P _ => congrArg (· * _) (riesz_pauli_moment A L hS8 hinv k0 k1 k2 hsum P))
  trans ((D m' : ℂ) * ((2 : ℂ)⁻¹ ^ k2 *
      ∑ P : Fin k2 → PauliIdx,
        (if Even (pauliCount P 2) then
          (A.sqrtK⁻¹) ^ (pauliCount P 1 + pauliCount P 2) *
            (ratMoment A L k0 k1 (pauliCount P 0) (pauliCount P 1) (pauliCount P 2) (pauliCount P 3) : ℂ)
        else 0) *
        (star (singletDickeVec k2 p hp m') ⬝ᵥ (tensorPauli P).mulVec (singletDickeVec k2 p hp m))) * (D m : ℂ))
  · exact congrArg (fun S => (D m' : ℂ) * ((2 : ℂ)⁻¹ ^ k2 * S) * (D m : ℂ)) hsum_mom
  -- Split `Fin k2` into `p` singlet pairs `(Fin p → PauliIdx × PauliIdx)` and `r` tail qubits `(Fin r → PauliIdx)`!
  let eSplitP : (Fin k2 → PauliIdx) ≃ (Fin p → PauliIdx × PauliIdx) × (Fin r → PauliIdx) :=
    { toFun := fun P =>
        (fun i => (P ⟨2 * i.val, by omega⟩, P ⟨2 * i.val + 1, by omega⟩),
         fun j => P ⟨2 * p + j.val, by omega⟩)
      invFun := fun ⟨Pp, Pr⟩ j =>
        if h : j.val < 2 * p then
          if j.val % 2 = 0 then (Pp ⟨j.val / 2, by omega⟩).1
          else (Pp ⟨j.val / 2, by omega⟩).2
        else Pr ⟨j.val - 2 * p, by omega⟩
      left_inv := fun P => by
        funext j; dsimp only
        split_ifs with h1 h2
        · apply congrArg P; apply Fin.ext; dsimp only; omega
        · apply congrArg P; apply Fin.ext; dsimp only; omega
        · apply congrArg P; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨Pp, Pr⟩ => by
        ext i
        · have hlt : 2 * i.val < 2 * p := by omega
          have hev : (2 * i.val) % 2 = 0 := by omega
          have hd : (⟨2 * i.val / 2, by omega⟩ : Fin p) = i := Fin.ext (by dsimp only; omega)
          simp [hlt, hev, hd]
        · have hlt : 2 * i.val + 1 < 2 * p := by omega
          have hev : (2 * i.val + 1) % 2 ≠ 0 := by omega
          have hd : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin p) = i := Fin.ext (by dsimp only; omega)
          simp [hlt, hev, hd]
        · have hnot : ¬ 2 * p + i.val < 2 * p := by omega
          have hd : (⟨2 * p + i.val - 2 * p, by omega⟩ : Fin r) = i := Fin.ext (by dsimp only; omega)
          simp [hnot, hd] }
  -- Compute `√(C(r, m') C(r, m)) * ⟨e_{p, m'} | tensorPauli P | e_{p, m}⟩` for any `P`!
  have hmat_elem : ∀ (Pp : Fin p → PauliIdx × PauliIdx) (Pr : Fin r → PauliIdx),
      ((Real.sqrt (Nat.choose r m'.val : ℝ) : ℝ) : ℂ) *
      (star (singletDickeVec k2 p hp m') ⬝ᵥ
        (tensorPauli (eSplitP.symm (Pp, Pr))).mulVec (singletDickeVec k2 p hp m)) *
      ((Real.sqrt (Nat.choose r m.val : ℝ) : ℝ) : ℂ) =
      (∏ i : Fin p, if (Pp i).1 = (Pp i).2 then (if (Pp i).1 = 0 then (1 : ℂ) else -1) else 0) *
      ∑ y ∈ Finset.univ.filter (fun y : Fin r → Fin 2 => hammingWeight y = m'.val),
      ∑ x ∈ Finset.univ.filter (fun x : Fin r → Fin 2 => hammingWeight x = m.val),
        tensorPauli Pr y x := by
    intro Pp Pr
    rw [singletDickeVec_eq_explicit, singletDickeVec_eq_explicit]
    -- Split `Fin k2 → Fin 2` into `(Fin p → Fin 2 × Fin 2) × (Fin r → Fin 2)`!
    let eSplitB : (Fin k2 → Fin 2) ≃ (Fin p → Fin 2 × Fin 2) × (Fin r → Fin 2) :=
      { toFun := fun x =>
          (fun i => (x ⟨2 * i.val, by omega⟩, x ⟨2 * i.val + 1, by omega⟩),
           fun j => x ⟨2 * p + j.val, by omega⟩)
        invFun := fun ⟨xp, xr⟩ j =>
          if h : j.val < 2 * p then
            if j.val % 2 = 0 then (xp ⟨j.val / 2, by omega⟩).1
            else (xp ⟨j.val / 2, by omega⟩).2
          else xr ⟨j.val - 2 * p, by omega⟩
        left_inv := fun x => by
          funext j; dsimp only
          split_ifs with h1 h2
          · apply congrArg x; apply Fin.ext; dsimp only; omega
          · apply congrArg x; apply Fin.ext; dsimp only; omega
          · apply congrArg x; apply Fin.ext; dsimp only; omega
        right_inv := fun ⟨xp, xr⟩ => by
          ext i
          · have h1 : 2 * i.val < 2 * p := by omega
            have h2 : (2 * i.val) % 2 = 0 := by omega
            have h3 : (⟨2 * i.val / 2, by omega⟩ : Fin p) = i := Fin.ext (by dsimp only; omega)
            simp [h1, h2, h3]
          · have h1 : 2 * i.val + 1 < 2 * p := by omega
            have h2 : (2 * i.val + 1) % 2 ≠ 0 := by omega
            have h3 : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin p) = i := Fin.ext (by dsimp only; omega)
            simp [h1, h2, h3]
          · have h1 : ¬ 2 * p + i.val < 2 * p := by omega
            have h2 : (⟨2 * p + i.val - 2 * p, by omega⟩ : Fin r) = i := Fin.ext (by dsimp only; omega)
            simp [h1, h2] }
    have hc'_ne : ((Real.sqrt (Nat.choose r m'.val : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos (by omega : m'.val ≤ r)))
    have hc_ne : ((Real.sqrt (Nat.choose r m.val : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos (by omega : m.val ≤ r)))
    have hsqrt2_sq : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      rw [← mul_inv, h2]
    -- Factor `tensorPauli (eSplitP.symm (Pp, Pr)) (eSplitB.symm (yp, yr)) (eSplitB.symm (xp, xr))`
    have hten_fac : ∀ (yp xp : Fin p → Fin 2 × Fin 2) (yr xr : Fin r → Fin 2),
        tensorPauli (eSplitP.symm (Pp, Pr)) (eSplitB.symm (yp, yr)) (eSplitB.symm (xp, xr)) =
        (∏ i : Fin p, pauliMat (Pp i).1 (yp i).1 (xp i).1 * pauliMat (Pp i).2 (yp i).2 (xp i).2) *
        tensorPauli Pr yr xr := by
      intro yp xp yr xr
      simp only [tensorPauli, Matrix.of_apply]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin k2 => j.val < 2 * p)]
      congr 1
      · let e0 : Fin p ↪ Fin k2 := ⟨fun i => ⟨2 * i.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
        let e1 : Fin p ↪ Fin k2 := ⟨fun i => ⟨2 * i.val + 1, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
        have hunion : Finset.univ.filter (fun j : Fin k2 => j.val < 2 * p) =
            Finset.univ.map e0 ∪ Finset.univ.map e1 := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map]
          constructor
          · intro hj; by_cases hev : j.val % 2 = 0
            · left; exact ⟨⟨j.val / 2, by omega⟩, Fin.ext (by change 2 * (j.val / 2) = j.val; omega)⟩
            · right; exact ⟨⟨j.val / 2, by omega⟩, Fin.ext (by change 2 * (j.val / 2) + 1 = j.val; omega)⟩
          · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
            · change 2 * i.val < 2 * p; omega
            · change 2 * i.val + 1 < 2 * p; omega
        have hdisj : Disjoint (Finset.univ.map e0) (Finset.univ.map e1) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          rcases Finset.mem_map.mp h1 with ⟨i1, _, rfl⟩
          rcases Finset.mem_map.mp h2 with ⟨i2, _, h⟩
          have hv : 2 * i2.val + 1 = 2 * i1.val := congrArg Fin.val h
          omega
        rw [hunion, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro i _
        have he0 : e0 i = ⟨2 * i.val, by omega⟩ := rfl
        have he1 : e1 i = ⟨2 * i.val + 1, by omega⟩ := rfl
        have hlt0 : 2 * i.val < 2 * p := by omega
        have hlt1 : 2 * i.val + 1 < 2 * p := by omega
        have hev0 : (2 * i.val) % 2 = 0 := by omega
        have hev1 : (2 * i.val + 1) % 2 ≠ 0 := by omega
        have hd0 : (⟨2 * i.val / 2, by omega⟩ : Fin p) = i := Fin.ext (by dsimp only; omega)
        have hd1 : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin p) = i := Fin.ext (by dsimp only; omega)
        rw [he0, he1]
        simp only [eSplitP, eSplitB, Equiv.coe_fn_symm_mk, hlt0, hlt1, hev0, hev1, hd0, hd1, ↓reduceDIte, ↓reduceIte]
      · refine Finset.prod_bij (fun j hj => ⟨j.val - 2 * p, by have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro j1 h1 j2 h2 h
          have hj1 := (Finset.mem_filter.mp h1).2; have hj2 := (Finset.mem_filter.mp h2).2
          have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
        · intro i _; exact ⟨⟨2 * p + i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, Fin.ext (by dsimp only; omega)⟩
        · intro j hj
          have hge : ¬ j.val < 2 * p := (Finset.mem_filter.mp hj).2
          simp [eSplitP, eSplitB, hge]
    -- Factor the `singletDickeExplicit` amplitudes on `eSplitB.symm (xp, xr)`!
    have htw_eq : ∀ (xp : Fin p → Fin 2 × Fin 2) (xr : Fin r → Fin 2),
        tailWeight p (eSplitB.symm (xp, xr)) = hammingWeight xr := by
      intro xp xr
      unfold tailWeight hammingWeight
      refine Finset.card_bij (fun j hj => ⟨j.val - 2 * p, by have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_
      · intro j hj
        have hjm := (Finset.mem_filter.mp hj).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hnot : ¬ j.val < 2 * p := by omega
        simpa [eSplitB, hnot] using hjm.2
      · intro j1 h1 j2 h2 h
        have hj1 := (Finset.mem_filter.mp h1).2.1; have hj2 := (Finset.mem_filter.mp h2).2.1
        have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
      · intro i hi
        have him := (Finset.mem_filter.mp hi).2
        refine ⟨⟨2 * p + i.val, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hnot : ¬ 2 * p + i.val < 2 * p := by omega
        have hd : (⟨2 * p + i.val - 2 * p, by omega⟩ : Fin r) = i := Fin.ext (by dsimp only; omega)
        exact ⟨by omega, by simpa [eSplitB, hnot, hd] using him⟩
    have hsing_val : ∀ (xp : Fin p → Fin 2 × Fin 2) (xr : Fin r → Fin 2) (t : Fin (r + 1)),
        ((Real.sqrt (Nat.choose r t.val : ℝ) : ℝ) : ℂ) * singletDickeExplicit k2 p hp t (eSplitB.symm (xp, xr)) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ p *
        (∏ i : Fin p, if (xp i).1 ≠ (xp i).2 then (if (xp i).1 = 0 then (1 : ℂ) else -1) else 0) *
        (if hammingWeight xr = t.val then (1 : ℂ) else 0) := by
      intro xp xr t
      have ht_ne : ((Real.sqrt (Nat.choose r t.val : ℝ) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast Nat.choose_pos (by omega : t.val ≤ r)))
      unfold singletDickeExplicit
      rw [htw_eq]
      have hp_iff : (∀ i : Fin p, eSplitB.symm (xp, xr) ⟨2 * i.val, by omega⟩ ≠ eSplitB.symm (xp, xr) ⟨2 * i.val + 1, by omega⟩) ↔
          (∀ i : Fin p, (xp i).1 ≠ (xp i).2) := by
        constructor <;> intro h i
        · have hi := h i
          have hlt0 : 2 * i.val < 2 * p := by omega
          have hlt1 : 2 * i.val + 1 < 2 * p := by omega
          have hev0 : (2 * i.val) % 2 = 0 := by omega
          have hev1 : (2 * i.val + 1) % 2 ≠ 0 := by omega
          have hd0 : (⟨2 * i.val / 2, by omega⟩ : Fin p) = i := Fin.ext (by dsimp only; omega)
          have hd1 : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin p) = i := Fin.ext (by dsimp only; omega)
          simpa [eSplitB, hlt0, hlt1, hev0, hev1, hd0, hd1] using hi
        · have hlt0 : 2 * i.val < 2 * p := by omega
          have hlt1 : 2 * i.val + 1 < 2 * p := by omega
          have hev0 : (2 * i.val) % 2 = 0 := by omega
          have hev1 : (2 * i.val + 1) % 2 ≠ 0 := by omega
          have hd0 : (⟨2 * i.val / 2, by omega⟩ : Fin p) = i := Fin.ext (by dsimp only; omega)
          have hd1 : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin p) = i := Fin.ext (by dsimp only; omega)
          simpa [eSplitB, hlt0, hlt1, hev0, hev1, hd0, hd1] using h i
      by_cases h1 : ∀ i : Fin p, (xp i).1 ≠ (xp i).2
      · by_cases h2 : hammingWeight xr = t.val
        · have hc : (∀ i : Fin p, eSplitB.symm (xp, xr) ⟨2 * i.val, by omega⟩ ≠ eSplitB.symm (xp, xr) ⟨2 * i.val + 1, by omega⟩) ∧
              hammingWeight xr = t.val := ⟨hp_iff.mpr h1, h2⟩
          rw [if_pos hc, if_pos h2, mul_one]
          have hprod : ∏ i : Fin p, (if eSplitB.symm (xp, xr) ⟨2 * i.val, by omega⟩ = 0 then (1 : ℂ) else -1) =
              ∏ i : Fin p, (if (xp i).1 ≠ (xp i).2 then if (xp i).1 = 0 then (1 : ℂ) else -1 else 0) := by
            apply Finset.prod_congr rfl; intro i _
            have hlt0 : 2 * i.val < 2 * p := by omega
            have hev0 : (2 * i.val) % 2 = 0 := by omega
            have hd0 : (⟨2 * i.val / 2, by omega⟩ : Fin p) = i := Fin.ext (by dsimp only; omega)
            simp [eSplitB, hlt0, hev0, hd0, h1 i]
          rw [hprod]
          have hcancel : ∀ (a b c : ℂ), a ≠ 0 → a * (b * a⁻¹ * c) = b * c := fun a b c ha => by
            rw [← mul_assoc, ← mul_assoc, mul_comm a b, mul_assoc b a a⁻¹, mul_inv_cancel₀ ha, mul_one]
          exact hcancel _ _ _ ht_ne
        · simp [h2]
      · have hnot : ¬ ((∀ i : Fin p, eSplitB.symm (xp, xr) ⟨2 * i.val, by omega⟩ ≠ eSplitB.symm (xp, xr) ⟨2 * i.val + 1, by omega⟩) ∧
            hammingWeight xr = t.val) := fun h => h1 (hp_iff.mp h.1)
        simp only [hnot, ↓reduceIte, mul_zero]
        push Not at h1
        rcases h1 with ⟨i, hi⟩
        have h0 : ∏ j : Fin p, (if (xp j).1 ≠ (xp j).2 then if (xp j).1 = 0 then (1 : ℂ) else -1 else 0) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ i); simp [hi]
        rw [h0, mul_zero, zero_mul]
    -- Now compute the full dot product by splitting sums via `eSplitB`!
    conv_lhs => simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    rw [← Equiv.sum_comp eSplitB.symm, Fintype.sum_prod_type]
    simp_rw [← Equiv.sum_comp eSplitB.symm, Fintype.sum_prod_type]
    have hrearr : ∀ (yp : Fin p → Fin 2 × Fin 2) (yr : Fin r → Fin 2)
        (xp : Fin p → Fin 2 × Fin 2) (xr : Fin r → Fin 2),
        ((Real.sqrt (Nat.choose r m'.val : ℝ) : ℝ) : ℂ) *
        (star (singletDickeExplicit k2 p hp m' (eSplitB.symm (yp, yr))) *
          (tensorPauli (eSplitP.symm (Pp, Pr)) (eSplitB.symm (yp, yr)) (eSplitB.symm (xp, xr)) *
           singletDickeExplicit k2 p hp m (eSplitB.symm (xp, xr)))) *
        ((Real.sqrt (Nat.choose r m.val : ℝ) : ℝ) : ℂ) =
        (∏ i : Fin p, (2 : ℂ)⁻¹ *
          star (if (yp i).1 ≠ (yp i).2 then if (yp i).1 = 0 then (1 : ℂ) else -1 else 0) *
          (pauliMat (Pp i).1 (yp i).1 (xp i).1 * pauliMat (Pp i).2 (yp i).2 (xp i).2) *
          (if (xp i).1 ≠ (xp i).2 then if (xp i).1 = 0 then (1 : ℂ) else -1 else 0)) *
        ((if hammingWeight yr = m'.val then (1 : ℂ) else 0) *
         (if hammingWeight xr = m.val then (1 : ℂ) else 0) *
         tensorPauli Pr yr xr) := by
      intro yp yr xp xr
      have h1 : star (singletDickeExplicit k2 p hp m' (eSplitB.symm (yp, yr))) *
          ((Real.sqrt (Nat.choose r m'.val : ℝ) : ℝ) : ℂ) =
          star (if hammingWeight yr = m'.val then (1 : ℂ) else 0) *
          (star (∏ i : Fin p, if (yp i).1 ≠ (yp i).2 then if (yp i).1 = 0 then (1 : ℂ) else -1 else 0) *
            star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ p)) := by
        have hs := congrArg star (hsing_val yp yr m')
        have hst : star (((Real.sqrt (Nat.choose r m'.val : ℝ) : ℝ) : ℂ)) = ((Real.sqrt (Nat.choose r m'.val : ℝ) : ℝ) : ℂ) := by simp
        rw [star_mul', hst, star_mul', star_mul'] at hs
        rw [mul_comm, hs]; ring
      have h2 := hsing_val xp xr m
      rw [hten_fac]
      calc ((Real.sqrt (Nat.choose r m'.val : ℝ) : ℝ) : ℂ) *
            (star (singletDickeExplicit k2 p hp m' (eSplitB.symm (yp, yr))) *
              ((∏ i : Fin p, pauliMat (Pp i).1 (yp i).1 (xp i).1 * pauliMat (Pp i).2 (yp i).2 (xp i).2) *
               tensorPauli Pr yr xr * singletDickeExplicit k2 p hp m (eSplitB.symm (xp, xr)))) *
            ((Real.sqrt (Nat.choose r m.val : ℝ) : ℝ) : ℂ)
          = (star (singletDickeExplicit k2 p hp m' (eSplitB.symm (yp, yr))) *
              ((Real.sqrt (Nat.choose r m'.val : ℝ) : ℝ) : ℂ)) *
            (((Real.sqrt (Nat.choose r m.val : ℝ) : ℝ) : ℂ) *
              singletDickeExplicit k2 p hp m (eSplitB.symm (xp, xr))) *
            ((∏ i : Fin p, pauliMat (Pp i).1 (yp i).1 (xp i).1 * pauliMat (Pp i).2 (yp i).2 (xp i).2) *
              tensorPauli Pr yr xr) := by ring
        _ = _ := by
            rw [h1, h2]
            simp only [star_prod, star_pow, ← Finset.prod_mul_distrib]
            have h2p : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ p * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ p = ∏ _i : Fin p, (2 : ℂ)⁻¹ := by
              rw [← mul_pow, hsqrt2_sq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            have hst_ite : star (if hammingWeight yr = m'.val then (1 : ℂ) else 0) =
                if hammingWeight yr = m'.val then (1 : ℂ) else 0 := by split_ifs <;> simp
            rw [hst_ite]
            calc (if hammingWeight yr = m'.val then (1 : ℂ) else 0) *
                  ((∏ i : Fin p, star (if (yp i).1 ≠ (yp i).2 then if (yp i).1 = 0 then (1 : ℂ) else -1 else 0)) *
                   star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ p) *
                  (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ p *
                   (∏ i : Fin p, if (xp i).1 ≠ (xp i).2 then if (xp i).1 = 0 then (1 : ℂ) else -1 else 0) *
                   (if hammingWeight xr = m.val then (1 : ℂ) else 0)) *
                  ((∏ i : Fin p, pauliMat (Pp i).1 (yp i).1 (xp i).1 * pauliMat (Pp i).2 (yp i).2 (xp i).2) *
                   tensorPauli Pr yr xr)
                = ((star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ p * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ p) *
                   (∏ i : Fin p, star (if (yp i).1 ≠ (yp i).2 then if (yp i).1 = 0 then (1 : ℂ) else -1 else 0)) *
                   (∏ i : Fin p, pauliMat (Pp i).1 (yp i).1 (xp i).1 * pauliMat (Pp i).2 (yp i).2 (xp i).2) *
                   (∏ i : Fin p, if (xp i).1 ≠ (xp i).2 then if (xp i).1 = 0 then (1 : ℂ) else -1 else 0)) *
                  ((if hammingWeight yr = m'.val then (1 : ℂ) else 0) *
                   (if hammingWeight xr = m.val then (1 : ℂ) else 0) * tensorPauli Pr yr xr) := by ring
              _ = _ := by rw [h2p]; simp only [← Finset.prod_mul_distrib]
    simp_rw [hrearr]
    -- Factor the double sum over `(yp, yr)` and `(xp, xr)` into singlet-product × tail-sum!
    have hfac_sum :
        (∑ yp : Fin p → Fin 2 × Fin 2, ∑ yr : Fin r → Fin 2, ∑ xp : Fin p → Fin 2 × Fin 2, ∑ xr : Fin r → Fin 2,
          (∏ i : Fin p, (2 : ℂ)⁻¹ *
            star (if (yp i).1 ≠ (yp i).2 then if (yp i).1 = 0 then (1 : ℂ) else -1 else 0) *
            (pauliMat (Pp i).1 (yp i).1 (xp i).1 * pauliMat (Pp i).2 (yp i).2 (xp i).2) *
            (if (xp i).1 ≠ (xp i).2 then if (xp i).1 = 0 then (1 : ℂ) else -1 else 0)) *
          ((if hammingWeight yr = m'.val then (1 : ℂ) else 0) *
           (if hammingWeight xr = m.val then (1 : ℂ) else 0) * tensorPauli Pr yr xr)) =
        (∏ i : Fin p, ∑ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2,
          (2 : ℂ)⁻¹ *
            star (if a.1 ≠ a.2 then if a.1 = 0 then (1 : ℂ) else -1 else 0) *
            (pauliMat (Pp i).1 a.1 b.1 * pauliMat (Pp i).2 a.2 b.2) *
            (if b.1 ≠ b.2 then if b.1 = 0 then (1 : ℂ) else -1 else 0)) *
        (∑ yr : Fin r → Fin 2, ∑ xr : Fin r → Fin 2,
          (if hammingWeight yr = m'.val then (1 : ℂ) else 0) *
          (if hammingWeight xr = m.val then (1 : ℂ) else 0) * tensorPauli Pr yr xr) := by
      have h1 : ∀ yp : Fin p → Fin 2 × Fin 2,
          ∑ yr : Fin r → Fin 2, ∑ xp : Fin p → Fin 2 × Fin 2, ∑ xr : Fin r → Fin 2,
            (∏ i : Fin p, (2 : ℂ)⁻¹ *
              star (if (yp i).1 ≠ (yp i).2 then if (yp i).1 = 0 then (1 : ℂ) else -1 else 0) *
              (pauliMat (Pp i).1 (yp i).1 (xp i).1 * pauliMat (Pp i).2 (yp i).2 (xp i).2) *
              (if (xp i).1 ≠ (xp i).2 then if (xp i).1 = 0 then (1 : ℂ) else -1 else 0)) *
            ((if hammingWeight yr = m'.val then (1 : ℂ) else 0) *
             (if hammingWeight xr = m.val then (1 : ℂ) else 0) * tensorPauli Pr yr xr) =
          (∑ xp : Fin p → Fin 2 × Fin 2, ∏ i : Fin p, (2 : ℂ)⁻¹ *
              star (if (yp i).1 ≠ (yp i).2 then if (yp i).1 = 0 then (1 : ℂ) else -1 else 0) *
              (pauliMat (Pp i).1 (yp i).1 (xp i).1 * pauliMat (Pp i).2 (yp i).2 (xp i).2) *
              (if (xp i).1 ≠ (xp i).2 then if (xp i).1 = 0 then (1 : ℂ) else -1 else 0)) *
          (∑ yr : Fin r → Fin 2, ∑ xr : Fin r → Fin 2,
            (if hammingWeight yr = m'.val then (1 : ℂ) else 0) *
            (if hammingWeight xr = m.val then (1 : ℂ) else 0) * tensorPauli Pr yr xr) := by
        intro yp
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      simp_rw [h1, ← Finset.sum_mul]
      congr 1
      symm
      have hprod_sum : ∏ i : Fin p, ∑ a : Fin 2 × Fin 2, ∑ b : Fin 2 × Fin 2,
            (2 : ℂ)⁻¹ *
              star (if a.1 ≠ a.2 then if a.1 = 0 then (1 : ℂ) else -1 else 0) *
              (pauliMat (Pp i).1 a.1 b.1 * pauliMat (Pp i).2 a.2 b.2) *
              (if b.1 ≠ b.2 then if b.1 = 0 then (1 : ℂ) else -1 else 0) =
          ∑ yp : Fin p → Fin 2 × Fin 2, ∏ i : Fin p, ∑ b : Fin 2 × Fin 2,
            (2 : ℂ)⁻¹ *
              star (if (yp i).1 ≠ (yp i).2 then if (yp i).1 = 0 then (1 : ℂ) else -1 else 0) *
              (pauliMat (Pp i).1 (yp i).1 b.1 * pauliMat (Pp i).2 (yp i).2 b.2) *
              (if b.1 ≠ b.2 then if b.1 = 0 then (1 : ℂ) else -1 else 0) := Fintype.prod_sum _
      rw [hprod_sum]
      apply Finset.sum_congr rfl; intro yp _
      exact Fintype.prod_sum _
    rw [hfac_sum]
    congr 1
    · apply Finset.prod_congr rfl; intro i _
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      have hs := singlet_pauli_expectation (Pp i).1 (Pp i).2
      rw [← hs]; simp; ring
    · rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro yr _
      by_cases hy : hammingWeight yr = m'.val
      · simp only [hy, ↓reduceIte, one_mul, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro xr _
        split_ifs <;> simp
      · simp [hy]
  -- Now reindex the sum over `P : Fin k2 → PauliIdx` via `eSplitP`, apply `hmat_elem`,
  -- group by singlet counts `(pI, pX, pY, pZ)` and tail counts `(rI, rX, rY, rZ)`,
  -- and apply `dicke_pauli_sum_eq` + `dickeN_parity`!
  rw [← Equiv.sum_comp eSplitP.symm, Fintype.sum_prod_type]
  -- Pull `D m'` and `D m` inside the sum!
  have hD_split : ∀ t : Fin (r + 1), (D t : ℂ) =
      ((Real.sqrt (Nat.choose r t.val : ℝ) : ℝ) : ℂ) * A.sqrtK ^ (t.val % 2) := by
    intro t; simp [D, r, LocalAW4.sqrtK]
  rw [hD_split m', hD_split m]
  -- Pull `((2 : ℂ)⁻¹ ^ k2)` out and simplify
  have hpull :
      ((Real.sqrt (Nat.choose r m'.val : ℝ) : ℝ) : ℂ) * A.sqrtK ^ (m'.val % 2) *
      ((2 : ℂ)⁻¹ ^ k2 *
        ∑ Pp : Fin p → PauliIdx × PauliIdx, ∑ Pr : Fin r → PauliIdx,
          (if Even (pauliCount (eSplitP.symm (Pp, Pr)) 2) then
            A.sqrtK⁻¹ ^ (pauliCount (eSplitP.symm (Pp, Pr)) 1 + pauliCount (eSplitP.symm (Pp, Pr)) 2) *
              (ratMoment A L k0 k1 (pauliCount (eSplitP.symm (Pp, Pr)) 0)
                (pauliCount (eSplitP.symm (Pp, Pr)) 1) (pauliCount (eSplitP.symm (Pp, Pr)) 2)
                (pauliCount (eSplitP.symm (Pp, Pr)) 3) : ℂ)
           else 0) *
          (star (singletDickeVec k2 p hp m') ⬝ᵥ
            (tensorPauli (eSplitP.symm (Pp, Pr))).mulVec (singletDickeVec k2 p hp m))) *
      (((Real.sqrt (Nat.choose r m.val : ℝ) : ℝ) : ℂ) * A.sqrtK ^ (m.val % 2)) =
      (2 : ℂ)⁻¹ ^ k2 *
        ∑ Pp : Fin p → PauliIdx × PauliIdx, ∑ Pr : Fin r → PauliIdx,
          A.sqrtK ^ (m'.val % 2) * A.sqrtK ^ (m.val % 2) *
          (if Even (pauliCount (eSplitP.symm (Pp, Pr)) 2) then
            A.sqrtK⁻¹ ^ (pauliCount (eSplitP.symm (Pp, Pr)) 1 + pauliCount (eSplitP.symm (Pp, Pr)) 2) *
              (ratMoment A L k0 k1 (pauliCount (eSplitP.symm (Pp, Pr)) 0)
                (pauliCount (eSplitP.symm (Pp, Pr)) 1) (pauliCount (eSplitP.symm (Pp, Pr)) 2)
                (pauliCount (eSplitP.symm (Pp, Pr)) 3) : ℂ)
           else 0) *
          ((∏ i : Fin p, if (Pp i).1 = (Pp i).2 then (if (Pp i).1 = 0 then (1 : ℂ) else -1) else 0) *
            ∑ y ∈ Finset.univ.filter (fun y : Fin r → Fin 2 => hammingWeight y = m'.val),
            ∑ x ∈ Finset.univ.filter (fun x : Fin r → Fin 2 => hammingWeight x = m.val),
              tensorPauli Pr y x) := by
    conv_lhs => simp only [Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.mul_sum]; arg 2; ext Pp; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro Pp _
    apply Finset.sum_congr rfl; intro Pr _
    rw [← hmat_elem Pp Pr]; ring
  rw [hpull]
  -- Collapse `Pp` to matched pairs `Pp i = (q i, q i)` for `q : Fin p → PauliIdx`!
  let diagP (q : Fin p → PauliIdx) : Fin p → PauliIdx × PauliIdx := fun i => (q i, q i)
  have hdiag_inj : Function.Injective diagP := fun q1 q2 h => funext fun i => congrArg Prod.fst (congrFun h i)
  have hPp_col : ∀ f : (Fin p → PauliIdx × PauliIdx) → ℂ,
      (∀ Pp, (∃ i : Fin p, (Pp i).1 ≠ (Pp i).2) → f Pp = 0) →
      ∑ Pp : Fin p → PauliIdx × PauliIdx, f Pp = ∑ q : Fin p → PauliIdx, f (diagP q) := by
    intro f hf
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image diagP))]
    · exact Finset.sum_image (fun _ _ _ _ h => hdiag_inj h)
    · intro Pp _ hPp
      apply hf Pp
      by_contra hall; push Not at hall
      apply hPp; rw [Finset.mem_image]
      exact ⟨fun i => (Pp i).1, Finset.mem_univ _, funext fun i => Prod.ext rfl (hall i)⟩
  rw [hPp_col]
  · -- For matched pairs `diagP q`, `pauliCount (eSplitP.symm (diagP q, Pr)) t = 2 * pauliCount q t + pauliCount Pr t`!
    have hcnt_split : ∀ (q : Fin p → PauliIdx) (Pr : Fin r → PauliIdx) (t : PauliIdx),
        pauliCount (eSplitP.symm (diagP q, Pr)) t = 2 * pauliCount q t + pauliCount Pr t := by
      intro q Pr t
      unfold pauliCount
      rw [← Finset.card_filter_add_card_filter_not
            (s := Finset.univ.filter (fun j : Fin k2 => eSplitP.symm (diagP q, Pr) j = t))
            (p := fun j : Fin k2 => j.val < 2 * p)]
      congr 1
      · let e0 : Fin p ↪ Fin k2 := ⟨fun i => ⟨2 * i.val, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
        let e1 : Fin p ↪ Fin k2 := ⟨fun i => ⟨2 * i.val + 1, by omega⟩, fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)⟩
        have hset : (Finset.univ.filter (fun j : Fin k2 => eSplitP.symm (diagP q, Pr) j = t)).filter (fun j => j.val < 2 * p) =
            (Finset.univ.filter (fun i : Fin p => q i = t)).map e0 ∪
            (Finset.univ.filter (fun i : Fin p => q i = t)).map e1 := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map]
          constructor
          · rintro ⟨hj, hlt⟩
            by_cases hev : j.val % 2 = 0
            · left; refine ⟨⟨j.val / 2, by omega⟩, ?_, Fin.ext (by change 2 * (j.val / 2) = j.val; omega)⟩
              simpa [eSplitP, diagP, hlt, hev] using hj
            · right; refine ⟨⟨j.val / 2, by omega⟩, ?_, Fin.ext (by change 2 * (j.val / 2) + 1 = j.val; omega)⟩
              simpa [eSplitP, diagP, hlt, hev] using hj
          · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
            · have he0 : e0 i = ⟨2 * i.val, by omega⟩ := rfl
              have hlt : 2 * i.val < 2 * p := by omega
              have hev : (2 * i.val) % 2 = 0 := by omega
              have hd : (⟨2 * i.val / 2, by omega⟩ : Fin p) = i := Fin.ext (by dsimp only; omega)
              rw [he0]
              exact ⟨by simpa [eSplitP, diagP, hlt, hev, hd] using hi, hlt⟩
            · have he1 : e1 i = ⟨2 * i.val + 1, by omega⟩ := rfl
              have hlt : 2 * i.val + 1 < 2 * p := by omega
              have hev : (2 * i.val + 1) % 2 ≠ 0 := by omega
              have hd : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin p) = i := Fin.ext (by dsimp only; omega)
              rw [he1]
              exact ⟨by simpa [eSplitP, diagP, hlt, hev, hd] using hi, hlt⟩
        have hdisj : Disjoint ((Finset.univ.filter (fun i : Fin p => q i = t)).map e0)
            ((Finset.univ.filter (fun i : Fin p => q i = t)).map e1) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          rcases Finset.mem_map.mp h1 with ⟨i1, _, rfl⟩
          rcases Finset.mem_map.mp h2 with ⟨i2, _, h⟩
          have hv : 2 * i2.val + 1 = 2 * i1.val := congrArg Fin.val h
          omega
        rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]; omega
      · refine Finset.card_bij (fun j hj => ⟨j.val - 2 * p, by have := (Finset.mem_filter.mp hj).2; omega⟩) ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_filter, Finset.mem_filter] at hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simpa [eSplitP, hj.2] using hj.1.2
        · intro j1 h1 j2 h2 h
          have hj1 := (Finset.mem_filter.mp h1).2; have hj2 := (Finset.mem_filter.mp h2).2
          have hv := congrArg Fin.val h; dsimp only at hv; exact Fin.ext (by omega)
        · intro i hi
          have him := (Finset.mem_filter.mp hi).2
          refine ⟨⟨2 * p + i.val, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
          rw [Finset.mem_filter, Finset.mem_filter]
          have hnot : ¬ 2 * p + i.val < 2 * p := by omega
          have hd : (⟨2 * p + i.val - 2 * p, by omega⟩ : Fin r) = i := Fin.ext (by dsimp only; omega)
          exact ⟨⟨Finset.mem_univ _, by simpa [eSplitP, hnot, hd] using him⟩, hnot⟩
    -- Group `q` by `(pI, pX, pY)` and `Pr` by `(rI, rX, rY)`!
    unfold dickeBlockQ
    push_cast
    rw [inv_pow]
    congr 1
    -- Helper: fiberwise sum over `f : Fin s → PauliIdx` grouped by `(c0, c1, c2)` in the simplex
    have hsimplex_sum : ∀ {s : ℕ} (F : ℕ → ℕ → ℕ → ℕ → ℂ),
        ∑ g : Fin s → PauliIdx,
          F (pauliCount g 0) (pauliCount g 1) (pauliCount g 2) (pauliCount g 3) =
        ∑ c0 ∈ Finset.range (s + 1),
        ∑ c1 ∈ Finset.range (s - c0 + 1),
        ∑ c2 ∈ Finset.range (s - c0 - c1 + 1),
          (multinom4 c0 c1 c2 (s - c0 - c1 - c2) : ℂ) * F c0 c1 c2 (s - c0 - c1 - c2) := by
      intro s F
      -- Count fibers using `multinom4`!
      have htot : ∀ g : Fin s → PauliIdx,
          pauliCount g 0 + pauliCount g 1 + pauliCount g 2 + pauliCount g 3 = s := by
        intro g; unfold pauliCount
        have hpart : (Finset.univ : Finset (Fin s)) =
            Finset.univ.filter (fun j => g j = 0) ∪ Finset.univ.filter (fun j => g j = 1) ∪
            Finset.univ.filter (fun j => g j = 2) ∪ Finset.univ.filter (fun j => g j = 3) := by
          ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
          generalize g j = v; fin_cases v <;> simp
        have hd01 : Disjoint (Finset.univ.filter (fun j => g j = 0)) (Finset.univ.filter (fun j => g j = 1)) :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
        have hd02 : Disjoint (Finset.univ.filter (fun j => g j = 0)) (Finset.univ.filter (fun j => g j = 2)) :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
        have hd12 : Disjoint (Finset.univ.filter (fun j => g j = 1)) (Finset.univ.filter (fun j => g j = 2)) :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
        have hd03 : Disjoint (Finset.univ.filter (fun j => g j = 0)) (Finset.univ.filter (fun j => g j = 3)) :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
        have hd13 : Disjoint (Finset.univ.filter (fun j => g j = 1)) (Finset.univ.filter (fun j => g j = 3)) :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
        have hd23 : Disjoint (Finset.univ.filter (fun j => g j = 2)) (Finset.univ.filter (fun j => g j = 3)) :=
          Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
        have hc := congrArg Finset.card hpart
        rw [Finset.card_univ, Fintype.card_fin,
            Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩),
            Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
            Finset.card_union_of_disjoint hd01] at hc
        exact hc.symm
      -- Fiber over the sigma simplex `Σ c0 ∈ range(s+1), Σ c1 ∈ range(s-c0+1), range(s-c0-c1+1)`
      let simpSet : Finset (ℕ × ℕ × ℕ) :=
        (Finset.range (s + 1)).biUnion fun c0 =>
        (Finset.range (s - c0 + 1)).biUnion fun c1 =>
        (Finset.range (s - c0 - c1 + 1)).image fun c2 => (c0, c1, c2)
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun g : Fin s → PauliIdx => (pauliCount g 0, pauliCount g 1, pauliCount g 2))
            (t := simpSet) (fun g _ => by
              have h := htot g
              simp only [simpSet, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
              exact ⟨pauliCount g 0, by omega, pauliCount g 1, by omega, pauliCount g 2, by omega, rfl⟩)]
      -- Unroll `simpSet` sum
      have hbi : ∀ G : (ℕ × ℕ × ℕ) → ℂ,
          ∑ t ∈ simpSet, G t =
          ∑ c0 ∈ Finset.range (s + 1), ∑ c1 ∈ Finset.range (s - c0 + 1), ∑ c2 ∈ Finset.range (s - c0 - c1 + 1),
            G (c0, c1, c2) := by
        intro G
        unfold simpSet
        rw [Finset.sum_biUnion]
        · apply Finset.sum_congr rfl; intro c0 _
          rw [Finset.sum_biUnion]
          · apply Finset.sum_congr rfl; intro c1 _
            rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
          · intro a _ b _ hab
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]; intro x hx1 hx2
            rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
            exact hab (congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h).symm
        · intro a _ b _ hab
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases Finset.mem_biUnion.mp hx1 with ⟨_, _, hx1'⟩
          rcases Finset.mem_biUnion.mp hx2 with ⟨_, _, hx2'⟩
          rcases Finset.mem_image.mp hx1' with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hx2' with ⟨_, _, h⟩
          exact hab (congrArg Prod.fst h).symm
      rw [hbi]
      apply Finset.sum_congr rfl; intro c0 hc0
      apply Finset.sum_congr rfl; intro c1 hc1
      apply Finset.sum_congr rfl; intro c2 hc2
      have hc0' : c0 ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc0)
      have hc1' : c1 ≤ s - c0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc1)
      have hc2' : c2 ≤ s - c0 - c1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc2)
      have hconst : ∀ g ∈ Finset.univ.filter (fun g : Fin s → PauliIdx => (pauliCount g 0, pauliCount g 1, pauliCount g 2) = (c0, c1, c2)),
          F (pauliCount g 0) (pauliCount g 1) (pauliCount g 2) (pauliCount g 3) = F c0 c1 c2 (s - c0 - c1 - c2) := by
        intro g hg
        have hgm := (Finset.mem_filter.mp hg).2
        simp only [Prod.mk.injEq] at hgm
        have h := htot g
        rw [hgm.1, hgm.2.1, hgm.2.2, show pauliCount g 3 = s - c0 - c1 - c2 by omega]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      congr 1; congr 1
      -- Count fiber = `multinom4 c0 c1 c2 (s - c0 - c1 - c2)`!
      let c3 := s - c0 - c1 - c2
      have hc_sum : c0 + c1 + c2 + c3 = s := by omega
      have hmul_eq : Nat.choose (c0 + c1 + c2 + c3) c0 *
          Nat.choose (c1 + c2 + c3) c1 * Nat.choose (c2 + c3) c2 = multinom4 c0 c1 c2 c3 := by
        unfold multinom4
        have h1 := Nat.choose_mul_factorial_mul_factorial (show c0 ≤ c0 + c1 + c2 + c3 by omega)
        have h2 := Nat.choose_mul_factorial_mul_factorial (show c1 ≤ c1 + c2 + c3 by omega)
        have h3 := Nat.choose_mul_factorial_mul_factorial (show c2 ≤ c2 + c3 by omega)
        rw [show c0 + c1 + c2 + c3 - c0 = c1 + c2 + c3 by omega] at h1
        rw [show c1 + c2 + c3 - c1 = c2 + c3 by omega] at h2
        rw [show c2 + c3 - c2 = c3 by omega] at h3
        have hprod : (Nat.choose (c0 + c1 + c2 + c3) c0 * Nat.choose (c1 + c2 + c3) c1 * Nat.choose (c2 + c3) c2) *
            (Nat.factorial c0 * Nat.factorial c1 * Nat.factorial c2 * Nat.factorial c3) =
            Nat.factorial (c0 + c1 + c2 + c3) := by
          calc _ = (Nat.choose (c0 + c1 + c2 + c3) c0 * Nat.factorial c0) *
                   ((Nat.choose (c1 + c2 + c3) c1 * Nat.factorial c1) *
                    (Nat.choose (c2 + c3) c2 * Nat.factorial c2 * Nat.factorial c3)) := by ring
            _ = (Nat.choose (c0 + c1 + c2 + c3) c0 * Nat.factorial c0) *
                ((Nat.choose (c1 + c2 + c3) c1 * Nat.factorial c1) * Nat.factorial (c2 + c3)) := by rw [h3]
            _ = (Nat.choose (c0 + c1 + c2 + c3) c0 * Nat.factorial c0) * Nat.factorial (c1 + c2 + c3) := by rw [h2]
            _ = Nat.factorial (c0 + c1 + c2 + c3) := h1
        have hpos : 0 < Nat.factorial c0 * Nat.factorial c1 * Nat.factorial c2 * Nat.factorial c3 := by positivity
        rw [← hprod, Nat.mul_div_cancel _ hpos]
      rw [← hmul_eq]
      let T := (Finset.powersetCard c0 (Finset.univ : Finset (Fin s))).sigma fun S0 =>
        ((Finset.powersetCard c1 (Finset.univ \ S0)).sigma fun S1 =>
          Finset.powersetCard c2 ((Finset.univ \ S0) \ S1))
      have hT_card : T.card = Nat.choose (c0 + c1 + c2 + c3) c0 *
          Nat.choose (c1 + c2 + c3) c1 * Nat.choose (c2 + c3) c2 := by
        simp only [T, Finset.card_sigma]
        have hinner : ∀ S0 ∈ Finset.powersetCard c0 (Finset.univ : Finset (Fin s)),
            ∑ S1 ∈ Finset.powersetCard c1 (Finset.univ \ S0),
              (Finset.powersetCard c2 ((Finset.univ \ S0) \ S1)).card =
            Nat.choose (c1 + c2 + c3) c1 * Nat.choose (c2 + c3) c2 := by
          intro S0 hS0; rw [Finset.mem_powersetCard] at hS0
          have hc0s : (Finset.univ \ S0).card = c1 + c2 + c3 := by
            rw [Finset.card_sdiff_of_subset hS0.1, Finset.card_univ, Fintype.card_fin, hS0.2]; omega
          have hcon : ∀ S1 ∈ Finset.powersetCard c1 (Finset.univ \ S0),
              (Finset.powersetCard c2 ((Finset.univ \ S0) \ S1)).card = Nat.choose (c2 + c3) c2 := by
            intro S1 hS1; rw [Finset.mem_powersetCard] at hS1
            rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hS1.1, hc0s, hS1.2]; congr 1; omega
          rw [Finset.sum_congr rfl hcon, Finset.sum_const, Finset.card_powersetCard, hc0s, smul_eq_mul]
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
            Fintype.card_fin, hc_sum, smul_eq_mul, mul_assoc]
      rw [← hT_card]
      refine Finset.card_bij
        (fun g _ => ⟨Finset.univ.filter (fun a => g a = 0),
          ⟨Finset.univ.filter (fun a => g a = 1), Finset.univ.filter (fun a => g a = 2)⟩⟩) ?_ ?_ ?_
      · intro g hg
        have hgm := (Finset.mem_filter.mp hg).2; simp only [Prod.mk.injEq] at hgm
        simp only [T, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        refine ⟨hgm.1, ⟨?_, hgm.2.1⟩, ⟨?_, hgm.2.2⟩⟩
        · intro a ha; rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; rw [ha]; decide
        · intro a ha; rw [Finset.mem_sdiff, Finset.mem_sdiff]
          refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩ <;>
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; rw [ha]; decide
      · intro g1 _ g2 _ h
        have h0 : Finset.univ.filter (fun a => g1 a = 0) = Finset.univ.filter (fun a => g2 a = 0) := congrArg Sigma.fst h
        have h1 : Finset.univ.filter (fun a => g1 a = 1) = Finset.univ.filter (fun a => g2 a = 1) := by
          have := congrArg Sigma.snd h; simp only [heq_eq_eq] at this; exact congrArg Sigma.fst this
        have h2 : Finset.univ.filter (fun a => g1 a = 2) = Finset.univ.filter (fun a => g2 a = 2) := by
          have := congrArg Sigma.snd h; simp only [heq_eq_eq] at this
          have := congrArg Sigma.snd this; simp only [heq_eq_eq] at this; exact this
        funext a
        have ha0 : g1 a = 0 ↔ g2 a = 0 := by simpa using Finset.ext_iff.mp h0 a
        have ha1 : g1 a = 1 ↔ g2 a = 1 := by simpa using Finset.ext_iff.mp h1 a
        have ha2 : g1 a = 2 ↔ g2 a = 2 := by simpa using Finset.ext_iff.mp h2 a
        generalize g1 a = v1 at ha0 ha1 ha2 ⊢
        generalize g2 a = v2 at ha0 ha1 ha2 ⊢
        fin_cases v1 <;> fin_cases v2 <;> simp at ha0 ha1 ha2 ⊢
      · rintro ⟨S0, ⟨S1, S2⟩⟩ hT
        simp only [T, Finset.mem_sigma, Finset.mem_powersetCard] at hT
        rcases hT with ⟨⟨_, hS0⟩, ⟨hS1_sub, hS1⟩, ⟨hS2_sub, hS2⟩⟩
        let g : Fin s → PauliIdx := fun a => if a ∈ S0 then 0 else if a ∈ S1 then 1 else if a ∈ S2 then 2 else 3
        have hd01 : Disjoint S0 S1 := Finset.disjoint_left.mpr (fun a h0 h1 => (Finset.mem_sdiff.mp (hS1_sub h1)).2 h0)
        have hd02 : Disjoint S0 S2 := Finset.disjoint_left.mpr (fun a h0 h2 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hS2_sub h2)).1).2 h0)
        have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr (fun a h1 h2 => (Finset.mem_sdiff.mp (hS2_sub h2)).2 h1)
        have hg0 : Finset.univ.filter (fun a => g a = 0) = S0 := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
          by_cases h0 : a ∈ S0 <;> by_cases h1 : a ∈ S1 <;> by_cases h2 : a ∈ S2 <;> simp [h0, h1, h2]
        have hg1 : Finset.univ.filter (fun a => g a = 1) = S1 := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
          by_cases h0 : a ∈ S0
          · simp [h0, Finset.disjoint_left.mp hd01 h0]
          · by_cases h1 : a ∈ S1 <;> by_cases h2 : a ∈ S2 <;> simp [h0, h1, h2]
        have hg2 : Finset.univ.filter (fun a => g a = 2) = S2 := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g]
          by_cases h0 : a ∈ S0
          · simp [h0, Finset.disjoint_left.mp hd02 h0]
          · by_cases h1 : a ∈ S1
            · simp [h0, h1, Finset.disjoint_left.mp hd12 h1]
            · by_cases h2 : a ∈ S2 <;> simp [h0, h1, h2]
        refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [pauliCount, hg0, hg1, hg2, hS0, hS1, hS2]⟩, ?_⟩
        simp [hg0, hg1, hg2]
    -- Apply `hsimplex_sum` to `q` (outer) and fiber `Pr` by `(rI, rX, rY)` (inner)!
    have hq_sign : ∀ q : Fin p → PauliIdx,
        (∏ i : Fin p, if (diagP q i).1 = (diagP q i).2 then if (diagP q i).1 = 0 then (1 : ℂ) else -1 else 0) =
        (-1 : ℂ) ^ (pauliCount q 1 + pauliCount q 2 + pauliCount q 3) := by
      intro q
      simp only [diagP, ↓reduceIte]
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin p => q i = 0)]
      have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin p => q i = 0), (if q i = 0 then (1 : ℂ) else -1) = 1 :=
        Finset.prod_eq_one (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
      have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin p => ¬ q i = 0), (if q i = 0 then (1 : ℂ) else -1) =
          (-1 : ℂ) ^ (Finset.univ.filter (fun i : Fin p => ¬ q i = 0)).card := by
        calc _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin p => ¬ q i = 0), (-1 : ℂ) :=
              Finset.prod_congr rfl (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
          _ = _ := Finset.prod_const _
      rw [h1, one_mul, h2]; congr 1
      have hcomp : Finset.univ.filter (fun i : Fin p => ¬ q i = 0) =
          Finset.univ.filter (fun i : Fin p => q i = 1) ∪
          Finset.univ.filter (fun i : Fin p => q i = 2) ∪
          Finset.univ.filter (fun i : Fin p => q i = 3) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        generalize q i = v; fin_cases v <;> simp
      have hd12 : Disjoint (Finset.univ.filter (fun i : Fin p => q i = 1)) (Finset.univ.filter (fun i : Fin p => q i = 2)) :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
      have hd13 : Disjoint (Finset.univ.filter (fun i : Fin p => q i = 1)) (Finset.univ.filter (fun i : Fin p => q i = 3)) :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
      have hd23 : Disjoint (Finset.univ.filter (fun i : Fin p => q i = 2)) (Finset.univ.filter (fun i : Fin p => q i = 3)) :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
      rw [hcomp, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
          Finset.card_union_of_disjoint hd12]
      rfl
    simp_rw [hcnt_split, hq_sign]
    rw [hsimplex_sum (s := p) (F := fun pI pX pY pZ =>
      ∑ Pr : Fin r → PauliIdx,
        A.sqrtK ^ (m'.val % 2) * A.sqrtK ^ (m.val % 2) *
        (if Even (2 * pY + pauliCount Pr 2) then
          A.sqrtK⁻¹ ^ (2 * pX + pauliCount Pr 1 + (2 * pY + pauliCount Pr 2)) *
            (ratMoment A L k0 k1 (2 * pI + pauliCount Pr 0) (2 * pX + pauliCount Pr 1)
              (2 * pY + pauliCount Pr 2) (2 * pZ + pauliCount Pr 3) : ℂ)
         else 0) *
        ((-1 : ℂ) ^ (pX + pY + pZ) *
          ∑ y ∈ Finset.univ.filter (fun y : Fin r → Fin 2 => hammingWeight y = m'.val),
          ∑ x ∈ Finset.univ.filter (fun x : Fin r → Fin 2 => hammingWeight x = m.val),
            tensorPauli Pr y x))]
    apply Finset.sum_congr rfl; intro pI hpI
    apply Finset.sum_congr rfl; intro pX hpX
    apply Finset.sum_congr rfl; intro pY hpY
    let pZ := p - pI - pX - pY
    -- Fiber `Pr : Fin r → PauliIdx` over `(rI, rX, rY)` in the `r`-simplex!
    let rSimp : Finset (ℕ × ℕ × ℕ) :=
      (Finset.range (r + 1)).biUnion fun rI =>
      (Finset.range (r - rI + 1)).biUnion fun rX =>
      (Finset.range (r - rI - rX + 1)).image fun rY => (rI, rX, rY)
    have hPr_tot : ∀ Pr : Fin r → PauliIdx,
        pauliCount Pr 0 + pauliCount Pr 1 + pauliCount Pr 2 + pauliCount Pr 3 = r := by
      intro Pr; unfold pauliCount
      have hpart : (Finset.univ : Finset (Fin r)) =
          Finset.univ.filter (fun j => Pr j = 0) ∪ Finset.univ.filter (fun j => Pr j = 1) ∪
          Finset.univ.filter (fun j => Pr j = 2) ∪ Finset.univ.filter (fun j => Pr j = 3) := by
        ext j; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        generalize Pr j = v; fin_cases v <;> simp
      have hd01 : Disjoint (Finset.univ.filter (fun j => Pr j = 0)) (Finset.univ.filter (fun j => Pr j = 1)) :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
      have hd02 : Disjoint (Finset.univ.filter (fun j => Pr j = 0)) (Finset.univ.filter (fun j => Pr j = 2)) :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
      have hd12 : Disjoint (Finset.univ.filter (fun j => Pr j = 1)) (Finset.univ.filter (fun j => Pr j = 2)) :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
      have hd03 : Disjoint (Finset.univ.filter (fun j => Pr j = 0)) (Finset.univ.filter (fun j => Pr j = 3)) :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
      have hd13 : Disjoint (Finset.univ.filter (fun j => Pr j = 1)) (Finset.univ.filter (fun j => Pr j = 3)) :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
      have hd23 : Disjoint (Finset.univ.filter (fun j => Pr j = 2)) (Finset.univ.filter (fun j => Pr j = 3)) :=
        Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by rw [h1] at h2; exact absurd h2 (by decide))
      have hc := congrArg Finset.card hpart
      rw [Finset.card_univ, Fintype.card_fin,
          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩),
          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
          Finset.card_union_of_disjoint hd01] at hc
      exact hc.symm
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun Pr : Fin r → PauliIdx => (pauliCount Pr 0, pauliCount Pr 1, pauliCount Pr 2))
          (t := rSimp) (fun Pr _ => by
            have h := hPr_tot Pr
            simp only [rSimp, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
            exact ⟨pauliCount Pr 0, by omega, pauliCount Pr 1, by omega, pauliCount Pr 2, by omega, rfl⟩)]
    have hbiR : ∀ G : (ℕ × ℕ × ℕ) → ℂ,
        ∑ t ∈ rSimp, G t =
        ∑ rI ∈ Finset.range (r + 1), ∑ rX ∈ Finset.range (r - rI + 1), ∑ rY ∈ Finset.range (r - rI - rX + 1),
          G (rI, rX, rY) := by
      intro G; unfold rSimp
      rw [Finset.sum_biUnion]
      · apply Finset.sum_congr rfl; intro rI _
        rw [Finset.sum_biUnion]
        · apply Finset.sum_congr rfl; intro rX _
          rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
        · intro a _ b _ hab; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
          exact hab (congrArg (fun q : ℕ × ℕ × ℕ => q.2.1) h).symm
      · intro a _ b _ hab; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
        rcases Finset.mem_biUnion.mp hx1 with ⟨_, _, hx1'⟩
        rcases Finset.mem_biUnion.mp hx2 with ⟨_, _, hx2'⟩
        rcases Finset.mem_image.mp hx1' with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hx2' with ⟨_, _, h⟩
        exact hab (congrArg Prod.fst h).symm
    rw [hbiR, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro rI hrI
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro rX hrX
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro rY hrY
    have hrI' : rI ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrI)
    have hrX' : rX ≤ r - rI := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrX)
    have hrY' : rY ≤ r - rI - rX := Nat.lt_succ_iff.mp (Finset.mem_range.mp hrY)
    let rZ := r - rI - rX - rY
    have hev_iff : Even (2 * pY + rY) ↔ Even rY := by
      simp [Nat.even_add, Nat.even_mul]
    by_cases hY : Even rY
    · simp only [hY, ↓reduceIte]
      have hfilt_eq : Finset.univ.filter (fun Pr : Fin r → PauliIdx => (pauliCount Pr 0, pauliCount Pr 1, pauliCount Pr 2) = (rI, rX, rY)) =
          Finset.univ.filter (fun Pr : Fin r → PauliIdx => pauliCount Pr 0 = rI ∧ pauliCount Pr 1 = rX ∧ pauliCount Pr 2 = rY ∧ pauliCount Pr 3 = rZ) := by
        ext Pr; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
        have h := hPr_tot Pr
        constructor
        · rintro ⟨h0, h1, h2⟩; exact ⟨h0, h1, h2, by omega⟩
        · rintro ⟨h0, h1, h2, _⟩; exact ⟨h0, h1, h2⟩
      rw [hfilt_eq]
      have hpull_Pr : ∑ Pr ∈ Finset.univ.filter (fun Pr : Fin r → PauliIdx =>
            pauliCount Pr 0 = rI ∧ pauliCount Pr 1 = rX ∧ pauliCount Pr 2 = rY ∧ pauliCount Pr 3 = rZ),
          A.sqrtK ^ (m'.val % 2) * A.sqrtK ^ (m.val % 2) *
          (if Even (2 * pY + pauliCount Pr 2) then
            A.sqrtK⁻¹ ^ (2 * pX + pauliCount Pr 1 + (2 * pY + pauliCount Pr 2)) *
              (ratMoment A L k0 k1 (2 * pI + pauliCount Pr 0) (2 * pX + pauliCount Pr 1)
                (2 * pY + pauliCount Pr 2) (2 * pZ + pauliCount Pr 3) : ℂ)
           else 0) *
          ((-1 : ℂ) ^ (pX + pY + pZ) *
            ∑ y ∈ Finset.univ.filter (fun y : Fin r → Fin 2 => hammingWeight y = m'.val),
            ∑ x ∈ Finset.univ.filter (fun x : Fin r → Fin 2 => hammingWeight x = m.val),
              tensorPauli Pr y x) =
          (A.sqrtK ^ (m'.val % 2) * A.sqrtK ^ (m.val % 2) *
           A.sqrtK⁻¹ ^ (2 * pX + rX + (2 * pY + rY)) *
           (ratMoment A L k0 k1 (2 * pI + rI) (2 * pX + rX) (2 * pY + rY) (2 * pZ + rZ) : ℂ) *
           (-1 : ℂ) ^ (pX + pY + pZ)) *
          ∑ Pr ∈ Finset.univ.filter (fun Pr : Fin r → PauliIdx =>
            pauliCount Pr 0 = rI ∧ pauliCount Pr 1 = rX ∧ pauliCount Pr 2 = rY ∧ pauliCount Pr 3 = rZ),
            ∑ y ∈ Finset.univ.filter (fun y : Fin r → Fin 2 => hammingWeight y = m'.val),
            ∑ x ∈ Finset.univ.filter (fun x : Fin r → Fin 2 => hammingWeight x = m.val),
              tensorPauli Pr y x := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro Pr hPr
        have hPm := (Finset.mem_filter.mp hPr).2
        rw [hPm.1, hPm.2.1, hPm.2.2.1, hPm.2.2.2, if_pos (hev_iff.mpr hY)]
        ring
      rw [hpull_Pr, dicke_pauli_sum_eq r rI rX rY rZ m'.val m.val (by omega) hY (by omega) (by omega)]
      by_cases hnv : dickeN r rI rX rY rZ m'.val m.val = 0
      · have hnv' : dickeN (k2 - 2 * p) rI rX rY (k2 - 2 * p - rI - rX - rY) m'.val m.val = 0 := hnv
        rw [if_pos hnv', hnv]; simp
      · have hnv' : dickeN (k2 - 2 * p) rI rX rY (k2 - 2 * p - rI - rX - rY) m'.val m.val ≠ 0 := hnv
        rw [if_neg hnv']
        -- Simplify `A.sqrtK ^ (m'%2) * A.sqrtK ^ (m%2) * A.sqrtK⁻¹ ^ (mX + mY) = (A.κ : ℂ) ^ e`!
        have hpar : 2 ∣ ((m'.val % 2 : ℤ) + (m.val % 2 : ℤ) - ((2 * pX + rX + (2 * pY + rY) : ℕ) : ℤ)) :=
          dickeN_parity hnv
        let e : ℤ := ((m'.val % 2 : ℤ) + (m.val % 2 : ℤ) - ((2 * pX + rX + (2 * pY + rY) : ℕ) : ℤ)) / 2
        have h2e : 2 * e = (m'.val % 2 : ℤ) + (m.val % 2 : ℤ) - ((2 * pX + rX + (2 * pY + rY) : ℕ) : ℤ) :=
          Int.mul_ediv_cancel' hpar
        have hpow_eq : A.sqrtK ^ (m'.val % 2) * A.sqrtK ^ (m.val % 2) *
            A.sqrtK⁻¹ ^ (2 * pX + rX + (2 * pY + rY)) = ((A.κ : ℂ) ^ e) := by
          have hne := A.sqrtK_ne_zero
          have h1 : A.sqrtK ^ (m'.val % 2) * A.sqrtK ^ (m.val % 2) * A.sqrtK⁻¹ ^ (2 * pX + rX + (2 * pY + rY)) =
              A.sqrtK ^ (2 * e) := by
            rw [h2e, ← pow_add, ← zpow_natCast, ← zpow_natCast, inv_zpow, ← zpow_neg, ← zpow_add₀ hne]
            congr 1; try (push_cast; ring)
          rw [h1, zpow_mul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, sq, A.sqrtK_sq]
        have hexp : e = ((m'.val % 2 : ℤ) + (m.val % 2 : ℤ) - (2 * (pX : ℤ) + (rX : ℤ) + (2 * (pY : ℤ) + (rY : ℤ)))) / 2 := by
          dsimp only [e]; congr 1
        rw [hpow_eq, hexp]
        push_cast
        dsimp only [r, rZ, pZ]
        ring
    · simp only [hY, ↓reduceIte, Rat.cast_zero]
      rw [mul_eq_zero]; right
      apply Finset.sum_eq_zero; intro Pr hPr
      have hPm := (Finset.mem_filter.mp hPr).2
      simp only [Prod.mk.injEq] at hPm
      rw [hPm.2.2, if_neg (mt hev_iff.mp hY)]; ring
  · -- Off-diagonal `Pp` vanishes!
    intro Pp ⟨i, hi⟩
    apply Finset.sum_eq_zero; intro Pr _
    have h0 : ∏ j : Fin p, (if (Pp j).1 = (Pp j).2 then if (Pp j).1 = 0 then (1 : ℂ) else -1 else 0) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i); simp [hi]
    rw [h0, zero_mul, mul_zero]

end

end InfoTheory.PaperProofs.AmeStatesInvariantBarriers