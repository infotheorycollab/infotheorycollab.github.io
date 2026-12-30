import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPEncoding
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinRatEncoding

/-! # Bit lengths of the encoded Bernstein linear program -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

private theorem natCast_height {n T : ℕ} (h : n ≤ T) :
    BernsteinRatHeight (n : ℚ) T :=
  BernsteinRatHeight.natCast (h.trans (Nat.lt_two_pow_self (n := T)).le)

private theorem unit_height {C : Type*} [DecidableEq C] (i j : C) :
    BernsteinRatHeight (bernsteinUnitColumn i j) 0 := by
  by_cases h : j = i
  · simpa [bernsteinUnitColumn, h] using BernsteinRatHeight.one
  · simpa [bernsteinUnitColumn, h] using BernsteinRatHeight.zero

private theorem bernsteinScalarWeight_height {n j T B : ℕ} (hn : n ≤ T) (hj : j ≤ n)
    {x : ℚ} (hx : BernsteinRatHeight x B) :
    BernsteinRatHeight (bernsteinScalarWeight n j x) (T + n * (B + 1)) := by
  have hchoose : BernsteinRatHeight (n.choose j : ℚ) T :=
    BernsteinRatHeight.natCast ((Nat.choose_le_two_pow n j).trans (Nat.pow_le_pow_right (by decide) hn))
  have hsub := BernsteinRatHeight.one.sub hx
  refine ((hchoose.mul (hx.pow j)).mul (hsub.pow (n - j))).mono ?_
  rw [zero_add]
  calc
    _ ≤ T + j * (B + 1) + (n - j) * (B + 1) := by gcongr; omega
    _ = T + n * (B + 1) := by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hj]

def tensorHeight (d n T B C : ℕ) : ℕ :=
  (n + 1) ^ d * (C + d * (T + n * (B + 1)) + 1)

private theorem bernsteinTensorMap_height {d n T B C : ℕ} (deg : Fin d → ℕ)
    (hn : n ≤ T) (hdeg : ∀ i, deg i ≤ n)
    (x : Fin d → ℚ) (hx : ∀ i, BernsteinRatHeight (x i) B)
    (c : ((i : Fin d) → Fin (deg i + 1)) → ℚ) (hc : ∀ j, BernsteinRatHeight (c j) C) :
    BernsteinRatHeight (bernsteinTensorMap deg x c) (tensorHeight d n T B C) := by
  classical
  change BernsteinRatHeight (∑ j, c j * ∏ i, bernsteinScalarWeight (deg i) (j i).val (x i)) _
  have hw (j : (i : Fin d) → Fin (deg i + 1)) :
      BernsteinRatHeight (∏ i : Fin d, bernsteinScalarWeight (deg i) (j i).val (x i))
        (d * (T + n * (B + 1))) := by
    simpa using BernsteinRatHeight.prod Finset.univ
      (fun i : Fin d => bernsteinScalarWeight (deg i) (j i).val (x i))
      (fun i _ => (bernsteinScalarWeight_height ((hdeg i).trans hn)
        (Nat.le_of_lt_succ (j i).isLt) (hx i)).mono (by gcongr; exact hdeg i))
  have hsum := BernsteinRatHeight.sum Finset.univ
    (fun j : (i : Fin d) → Fin (deg i + 1) => c j * ∏ i, bernsteinScalarWeight (deg i) (j i).val (x i))
    (fun j _ => (hc j).mul (hw j))
  have hcard : Fintype.card ((i : Fin d) → Fin (deg i + 1)) ≤ (n + 1) ^ d := by
    rw [Fintype.card_pi]
    calc
      (∏ i : Fin d, Fintype.card (Fin (deg i + 1))) ≤ ∏ _ : Fin d, (n + 1) := by
        simp only [Fintype.card_fin]
        exact Finset.prod_le_prod fun i _ => Nat.add_le_add_right (hdeg i) 1
      _ = _ := by simp
  exact hsum.mono (by
    simp only [tensorHeight, Finset.card_univ]
    exact Nat.mul_le_mul_right _ hcard)

private theorem bernsteinDiffMap_height {d T C : ℕ} (deg : Fin d → ℕ) (r : Fin d) {m : ℕ}
    (hr : deg r = m + 1) (hm : m + 1 ≤ T)
    (c : ((i : Fin d) → Fin (deg i + 1)) → ℚ) (hc : ∀ j, BernsteinRatHeight (c j) C) (j) :
    BernsteinRatHeight (bernsteinDiffMap deg r hr c j) (T + (C + C + 1)) := by
  change BernsteinRatHeight (((m + 1 : ℕ) : ℚ) * (c _ - c _)) _
  exact (natCast_height hm).mul ((hc _).sub (hc _))

private theorem update_degree_le {d n : ℕ} (deg : Fin d → ℕ) (r : Fin d) {m : ℕ}
    (hdeg : ∀ i, deg i ≤ n) (hm : m ≤ n) (i : Fin d) : Function.update deg r m i ≤ n := by
  by_cases h : i = r
  · simpa [h] using hm
  · simpa [Function.update, h] using hdeg i

private theorem bernsteinHessianMap_height {d n T B : ℕ} (hn : 2 ≤ n) (hT : n ≤ T)
    (x : Fin d → ℚ) (hx : ∀ i, BernsteinRatHeight (x i) B) (r s : Fin d)
    (j : BernsteinLPColumn d n) :
    BernsteinRatHeight (bernsteinHessianMap n hn r s x (bernsteinUnitColumn j))
      (tensorHeight d n T B (3 * T + 3)) := by
  let deg1 : Fin d → ℕ := Function.update (fun _ => n) r (n - 1)
  let m2 := if s = r then n - 2 else n - 1
  have hs : deg1 s = m2 + 1 := by
    dsimp only [deg1, m2]; by_cases h : s = r <;> simp [h] <;> omega
  have hdeg1 : ∀ i, deg1 i ≤ n := update_degree_le _ _ (fun _ => le_rfl) (by omega)
  have hm2 : m2 ≤ n := by dsimp only [m2]; split <;> omega
  have hdeg2 : ∀ i, Function.update deg1 s m2 i ≤ n := update_degree_le _ _ hdeg1 hm2
  let c1 := bernsteinDiffMap (R := ℚ) (fun _ => n) r (by omega : n = (n - 1) + 1) (bernsteinUnitColumn j)
  have hc1 : ∀ i, BernsteinRatHeight (c1 i) (T + 1) := by
    intro i
    simpa [c1] using bernsteinDiffMap_height (fun _ : Fin d => n) r
      (by omega : n = (n - 1) + 1) (by omega : (n - 1) + 1 ≤ T)
      (bernsteinUnitColumn j) (fun u => unit_height j u) i
  have hmT : m2 + 1 ≤ T := hs ▸ (hdeg1 s).trans hT
  have hc2 : ∀ i, BernsteinRatHeight (bernsteinDiffMap deg1 s hs c1 i) (3 * T + 3) := by
    intro i
    exact (bernsteinDiffMap_height (T := T) (C := T + 1) deg1 s hs hmT c1 hc1 i).mono (by omega)
  exact bernsteinTensorMap_height (Function.update deg1 s m2) hT hdeg2 x hx
    (bernsteinDiffMap deg1 s hs c1) hc2

private theorem bernsteinCurvatureMap_height {d b n T B : ℕ}
    (hn : 2 ≤ n) (hT : n ≤ T) (hb : b ≤ d) (ι : Fin b → Fin d)
    (x : Fin d → ℚ) (v : Fin b → ℚ)
    (hx : ∀ i, BernsteinRatHeight (x i) B) (hv : ∀ i, BernsteinRatHeight (v i) B)
    (j : BernsteinLPColumn d n) :
    BernsteinRatHeight (bernsteinCurvatureMap n hn ι x v (bernsteinUnitColumn j))
      (d * (d * (B + B + tensorHeight d n T B (3 * T + 3) + 1) + 1)) := by
  let H := tensorHeight d n T B (3 * T + 3)
  have hterm (r s : Fin b) :
      BernsteinRatHeight ((v r * v s) * bernsteinHessianMap n hn (ι r) (ι s) x (bernsteinUnitColumn j))
        (B + B + H) :=
    ((hv r).mul (hv s)).mul (bernsteinHessianMap_height hn hT x hx (ι r) (ι s) j)
  simp only [bernsteinCurvatureMap, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  have hsum (r : Fin b) :
      BernsteinRatHeight (∑ s : Fin b, (v r * v s) *
        bernsteinHessianMap n hn (ι r) (ι s) x (bernsteinUnitColumn j))
        (b * (B + B + H + 1)) := by
    simpa using BernsteinRatHeight.sum Finset.univ (fun s : Fin b => (v r * v s) *
      bernsteinHessianMap n hn (ι r) (ι s) x (bernsteinUnitColumn j)) (fun s _ => hterm r s)
  have h := BernsteinRatHeight.sum Finset.univ (fun r : Fin b => ∑ s : Fin b, (v r * v s) *
    bernsteinHessianMap n hn (ι r) (ι s) x (bernsteinUnitColumn j)) (fun r _ => hsum r)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  exact h.mono (by dsimp only [H]; gcongr)

/-- A polynomial bound in the mesh dimensions, with the column count included explicitly. -/
def bernsteinLPCoefficientHeight (k l n N J inputBits : ℕ) : ℕ :=
  let d := (k - 1) + (l - 1)
  let T := k + l + n + N + 2 * J + 2
  let B := 4 * T
  1 + inputBits + (2 * inputBits + 5) + (inputBits + 4 + T) +
    tensorHeight d n T B 0 + d * (d * (B + B + tensorHeight d n T B (3 * T + 3) + 1) + 1)

/-- Bounds the bit lengths of the rational coefficients and right-hand sides of all rows, and
of the objective coefficients. The enclosure bit budget is supplied independently. -/
theorem rationalBernsteinLP_coefficient_height {k l n N J inputBits : ℕ} (hn : 2 ≤ n)
    {M0 ε : ℚ} (hM0 : BernsteinRatHeight M0 inputBits) (hε : BernsteinRatHeight ε inputBits)
    (Fbar : BernsteinSimplexNumerators k l N → ℚ)
    (hF : ∀ m, BernsteinRatHeight (Fbar m) inputBits) :
    let P := mkRationalBernsteinLP k l n N J hn M0 ε Fbar
    let H := bernsteinLPCoefficientHeight k l n N J inputBits
    (∀ r j, BernsteinRatHeight (P.coef r j) H) ∧
      (∀ r, BernsteinRatHeight (P.rhs r) H) ∧ (∀ j, BernsteinRatHeight (P.objective j) H) := by
  let d := (k - 1) + (l - 1)
  let T := k + l + n + N + 2 * J + 2
  let B := 4 * T
  let H := bernsteinLPCoefficientHeight k l n N J inputBits
  let P := mkRationalBernsteinLP k l n N J hn M0 ε Fbar
  change (∀ r j, BernsteinRatHeight (P.coef r j) H) ∧
    (∀ r, BernsteinRatHeight (P.rhs r) H) ∧ (∀ j, BernsteinRatHeight (P.objective j) H)
  have hT : n ≤ T := by dsimp only [T]; omega
  have hsimplex (m : BernsteinSimplexNumerators k l N) (i : Fin d) :
      BernsteinRatHeight (bernsteinSimplexPoint m i) B := by
    exact ((natCast_height (n := (m.val i).val) (T := T) (by dsimp only [T]; omega)).div
      (natCast_height (n := N) (T := T) (by dsimp only [T]; omega))).mono (by dsimp only [B]; omega)
  have hdir {b : ℕ} (v : BernsteinDirectionNumerators b J) (i : Fin b) :
      BernsteinRatHeight (bernsteinDirectionPoint v i) B := by
    have hj := natCast_height (n := J) (T := T) (by dsimp only [T]; omega)
    have hv := natCast_height (n := (v.val i).val) (T := T) (by dsimp only [T]; omega)
    exact ((hv.sub hj).div hj).mono (by dsimp only [B, T]; omega)
  refine ⟨?_, ?_, ?_⟩
  · intro r j
    rcases r with ⟨s, i⟩ | ⟨m, u | v | v⟩
    · cases s
      · exact (unit_height i j).neg.mono (Nat.zero_le _)
      · exact (unit_height i j).mono (Nat.zero_le _)
    · exact (bernsteinTensorMap_height (fun _ : Fin d => n) hT (fun _ => le_rfl)
        (bernsteinSimplexPoint m) (hsimplex m) (bernsteinUnitColumn j) (unit_height j)).neg.mono
        (by dsimp only [H, bernsteinLPCoefficientHeight, d, T, B]; omega)
    · exact (bernsteinCurvatureMap_height (d := d) hn hT (by omega)
        (Fin.castAdd (l - 1)) (bernsteinSimplexPoint m) (bernsteinDirectionPoint v)
        (hsimplex m) (hdir v) j).mono (by dsimp only [H, bernsteinLPCoefficientHeight, d, T, B]; omega)
    · exact (bernsteinCurvatureMap_height (d := d) hn hT (by omega)
        (Fin.natAdd (k - 1)) (bernsteinSimplexPoint m) (bernsteinDirectionPoint v)
        (hsimplex m) (hdir v) j).mono (by dsimp only [H, bernsteinLPCoefficientHeight, d, T, B]; omega)
  · intro r
    rcases r with ⟨s, i⟩ | ⟨m, u | v⟩
    · exact (hM0.add BernsteinRatHeight.one).mono
        (by dsimp only [H, bernsteinLPCoefficientHeight]; omega)
    · cases u
      have h8 : BernsteinRatHeight 8 3 := by unfold BernsteinRatHeight; decide
      exact ((hF m).add (hε.div h8)).neg.mono
        (by dsimp only [H, bernsteinLPCoefficientHeight]; omega)
    · have h16 : BernsteinRatHeight 16 4 := by unfold BernsteinRatHeight; decide
      have hd : BernsteinRatHeight ((d : ℚ) + 1) T := by
        rw [← Nat.cast_one, ← Nat.cast_add]
        apply natCast_height
        dsimp only [d, T]
        omega
      exact (hε.div (h16.mul hd)).neg.mono
        (by dsimp only [H, bernsteinLPCoefficientHeight]; omega)
  · intro j
    have hx (i : Fin d) : BernsteinRatHeight (bernsteinUniformPoint k l i) B := by
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · simp only [bernsteinUniformPoint, Fin.addCases_left]
        exact (BernsteinRatHeight.one.div (natCast_height (n := k) (T := T) (by dsimp only [T]; omega))).mono
          (by dsimp only [B]; omega)
      · simp only [bernsteinUniformPoint, Fin.addCases_right]
        exact (BernsteinRatHeight.one.div (natCast_height (n := l) (T := T) (by dsimp only [T]; omega))).mono
          (by dsimp only [B]; omega)
    exact (bernsteinTensorMap_height (fun _ : Fin d => n) hT (fun _ => le_rfl)
      (bernsteinUniformPoint k l) hx (bernsteinUnitColumn j) (unit_height j)).mono
      (by dsimp only [H, bernsteinLPCoefficientHeight, d, T, B]; omega)


/-- A univariate polynomial majorant for the encoded coefficient height, for fixed dimension. -/
def bernsteinLPHeightPolynomial (d s : ℕ) : ℕ :=
  1 + s + (2 * s + 5) + (2 * s + 4) +
    tensorHeight d s s (4 * s) 0 +
    d * (d * (4 * s + 4 * s + tensorHeight d s s (4 * s) (3 * s + 3) + 1) + 1)

private theorem tensorHeight_mono {d n n' T T' B B' C C' : ℕ}
    (hn : n ≤ n') (hT : T ≤ T') (hB : B ≤ B') (hC : C ≤ C') :
    tensorHeight d n T B C ≤ tensorHeight d n' T' B' C' := by
  unfold tensorHeight
  gcongr

theorem bernsteinLPCoefficientHeight_le_polynomial {k l n N J inputBits s : ℕ}
    (hs : k + l + n + N + 2 * J + 2 + inputBits ≤ s) :
    bernsteinLPCoefficientHeight k l n N J inputBits ≤
      bernsteinLPHeightPolynomial ((k - 1) + (l - 1)) s := by
  let T := k + l + n + N + 2 * J + 2
  have hT : T ≤ s := by dsimp only [T]; omega
  have hn : n ≤ s := by dsimp only [T] at hT; omega
  have hi : inputBits ≤ s := by dsimp only [T] at hT; omega
  have hb : 4 * T ≤ 4 * s := Nat.mul_le_mul_left _ hT
  have hc : 3 * T + 3 ≤ 3 * s + 3 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hT) _
  have hbudget : inputBits + 4 + T ≤ 2 * s + 4 := by omega
  have hT₀ : tensorHeight ((k - 1) + (l - 1)) n T (4 * T) 0 ≤
      tensorHeight ((k - 1) + (l - 1)) s s (4 * s) 0 := tensorHeight_mono hn hT hb (le_refl 0)
  have hT₁ : tensorHeight ((k - 1) + (l - 1)) n T (4 * T) (3 * T + 3) ≤
      tensorHeight ((k - 1) + (l - 1)) s s (4 * s) (3 * s + 3) := tensorHeight_mono hn hT hb hc
  unfold bernsteinLPCoefficientHeight bernsteinLPHeightPolynomial
  dsimp only
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left hi 1) (by omega)) hbudget
    · exact hT₀
  · exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hb hb) hT₁) 1)) 1)

/-- The dense coefficient payload consists of the objective, one right-hand side per
row, and one matrix coefficient for each row-column pair. -/
def bernsteinLPCoefficientPayload {k l n N J : ℕ} (P : RationalBernsteinLP k l n N J) : ℕ :=
  (∑ j, bernsteinRatBitLength (P.objective j)) +
    ∑ r, (bernsteinRatBitLength (P.rhs r) + ∑ j, bernsteinRatBitLength (P.coef r j))

theorem bernsteinLPCoefficientPayload_le {k l n N J : ℕ} (P : RationalBernsteinLP k l n N J)
    (W : ℕ) (hobj : ∀ j, bernsteinRatBitLength (P.objective j) ≤ W)
    (hrhs : ∀ r, bernsteinRatBitLength (P.rhs r) ≤ W)
    (hcoef : ∀ r j, bernsteinRatBitLength (P.coef r j) ≤ W) :
    bernsteinLPCoefficientPayload P ≤
      (Fintype.card (BernsteinLPColumn ((k - 1) + (l - 1)) n) +
        Fintype.card (BernsteinLPRow k l n N J) *
          (1 + Fintype.card (BernsteinLPColumn ((k - 1) + (l - 1)) n))) * W := by
  simp only [bernsteinLPCoefficientPayload, Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
  apply Nat.add_le_add
  · simpa using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hobj j)
  · calc
      _ ≤ ∑ r : BernsteinLPRow k l n N J,
          (W + Fintype.card (BernsteinLPColumn ((k - 1) + (l - 1)) n) * W) := by
        refine Finset.sum_le_sum fun r _ => Nat.add_le_add (hrhs r) ?_
        simpa using Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hcoef r j)
      _ = _ := by simp [Nat.mul_add]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
