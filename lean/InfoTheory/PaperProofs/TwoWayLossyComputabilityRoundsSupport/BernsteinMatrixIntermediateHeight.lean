import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinScalarIntermediateHeight
import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.EffectiveInputBitBounds

/-! # Intermediate widths in the Bernstein LP matrix

The tensor and curvature folds include their partial accumulators. The
coefficient arithmetic begins with the available grid coordinates and matrix
indices, as in `ArithmeticWork.matrixCoefficient`.
-/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ArithmeticHeightTrace

open scoped BigOperators

def tensorWeight {d : ℕ} (deg : Fin d → ℕ) (x : Fin d → ℚ)
    (c : ((i : Fin d) → Fin (deg i + 1)) → ArithmeticHeightTrace ℚ) :
    ArithmeticHeightTrace ℚ :=
  sum fun j => mul (c j) (prod fun i => scalarWeight (deg i) (j i).val (x i))

@[simp] theorem tensorWeight_result {d : ℕ} (deg : Fin d → ℕ) (x : Fin d → ℚ)
    (c : ((i : Fin d) → Fin (deg i + 1)) → ArithmeticHeightTrace ℚ) :
    (tensorWeight deg x c).result =
      bernsteinTensorMap deg x (fun j => (c j).result) := by
  simp [tensorWeight, sum, prod, mul, binary, bernsteinTensorMap]

theorem tensorWeight_mem {d : ℕ} (deg : Fin d → ℕ) (x : Fin d → ℚ)
    (c : ((i : Fin d) → Fin (deg i + 1)) → ArithmeticHeightTrace ℚ) :
    (tensorWeight deg x c).result ∈ (tensorWeight deg x c).registers := sum_mem _

def tensorTraceWidth (d n B C : ℕ) : ℕ :=
  (n + 1) ^ d * (C + d * scalarTraceWidth n B + 1)

theorem tensorWeight_bounded {d n B C : ℕ} (deg : Fin d → ℕ) (hd : ∀ i, deg i ≤ n)
    (x : Fin d → ℚ) (hx : ∀ i, BernsteinRatHeight (x i) B)
    (c : ((i : Fin d) → Fin (deg i + 1)) → ArithmeticHeightTrace ℚ)
    (hc : ∀ j, (c j).bounded C) (hm : ∀ j, (c j).result ∈ (c j).registers) :
    (tensorWeight deg x c).bounded (tensorTraceWidth d n B C) := by
  have hcard : Fintype.card (((i : Fin d) → Fin (deg i + 1))) ≤ (n + 1) ^ d := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    calc
      _ ≤ ∏ _ : Fin d, (n + 1) := Finset.prod_le_prod fun i _ => Nat.succ_le_succ (hd i)
      _ = _ := by simp
  have hprod (j : (i : Fin d) → Fin (deg i + 1)) :
      (prod fun i => scalarWeight (deg i) (j i).val (x i)).bounded (d * scalarTraceWidth n B) := by
    have hstep (i : Fin d) :
        (scalarWeight (deg i) (j i).val (x i)).bounded (scalarTraceWidth n B) :=
      (scalarWeight_bounded (Nat.le_of_lt_succ (j i).isLt) (hx i)).mono (by
        unfold scalarTraceWidth scalarIntegerWidth
        exact Nat.add_le_add (Nat.mul_le_mul (Nat.succ_le_succ (hd i)) (Nat.succ_le_succ (hd i)))
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ (hd i)))))
    simpa only [Fintype.card_fin] using prod_bounded hstep (fun i => scalarWeight_mem _ _ _)
  exact (sum_bounded (fun j => mul_bounded (hc j) (hprod j) (hm j) (prod_mem _))
    (fun _ => mul_mem _ _)).mono (Nat.mul_le_mul_right _ hcard)

def difference {d : ℕ} (deg : Fin d → ℕ) (r : Fin d) {m : ℕ} (hr : deg r = m + 1)
    (c : ((i : Fin d) → Fin (deg i + 1)) → ArithmeticHeightTrace ℚ)
    (j : (i : Fin d) → Fin (Function.update deg r m i + 1)) : ArithmeticHeightTrace ℚ :=
  let kr : Fin (m + 1) := (by simp [Function.update] :
    Function.update deg r m r + 1 = m + 1) ▸ j r
  let k1 : Fin (deg r + 1) := ⟨kr.val + 1, by omega⟩
  let k0 : Fin (deg r + 1) := ⟨kr.val, by omega⟩
  mul (rational ((m + 1 : ℕ) : ℚ))
    (sub (c (liftIndex deg r m j k1)) (c (liftIndex deg r m j k0)))

@[simp] theorem difference_result {d : ℕ} (deg : Fin d → ℕ) (r : Fin d) {m : ℕ}
    (hr : deg r = m + 1) (c : ((i : Fin d) → Fin (deg i + 1)) → ArithmeticHeightTrace ℚ)
    (j : (i : Fin d) → Fin (Function.update deg r m i + 1)) :
    (difference deg r hr c j).result = bernsteinDiffMap deg r hr (fun k => (c k).result) j := rfl

theorem difference_mem {d : ℕ} (deg : Fin d → ℕ) (r : Fin d) {m : ℕ}
    (hr : deg r = m + 1) (c : ((i : Fin d) → Fin (deg i + 1)) → ArithmeticHeightTrace ℚ)
    (j : (i : Fin d) → Fin (Function.update deg r m i + 1)) :
    (difference deg r hr c j).result ∈ (difference deg r hr c j).registers := mul_mem _ _

theorem difference_bounded {d n C : ℕ} (deg : Fin d → ℕ) (r : Fin d) {m : ℕ}
    (hr : deg r = m + 1) (hd : deg r ≤ n)
    (c : ((i : Fin d) → Fin (deg i + 1)) → ArithmeticHeightTrace ℚ)
    (hc : ∀ j, (c j).bounded C) (hm : ∀ j, (c j).result ∈ (c j).registers)
    (j : (i : Fin d) → Fin (Function.update deg r m i + 1)) :
    (difference deg r hr c j).bounded (n + (C + C + 1)) := by
  have hnat : m + 1 ≤ 2 ^ n := (hr ▸ hd).trans Nat.lt_two_pow_self.le
  exact mul_bounded (rational_bounded (BernsteinRatHeight.natCast hnat))
    (sub_bounded (hc _) (hc _) (hm _) (hm _)) (rational_mem _) (sub_mem _ _)

def hessian {d : ℕ} (n : ℕ) (hn : 2 ≤ n) (r s : Fin d) (x : Fin d → ℚ)
    (c : BernsteinLPColumn d n → ArithmeticHeightTrace ℚ) : ArithmeticHeightTrace ℚ :=
  let deg1 : Fin d → ℕ := Function.update (fun _ => n) r (n - 1)
  let m2 : ℕ := if s = r then n - 2 else n - 1
  have hs2 : deg1 s = m2 + 1 := by
    dsimp only [deg1, m2]
    by_cases h : s = r <;> simp [h] <;> omega
  tensorWeight (Function.update deg1 s m2) x
    (difference deg1 s hs2 (difference (fun _ => n) r (by omega) c))

@[simp] theorem hessian_result {d n : ℕ} (hn : 2 ≤ n) (r s : Fin d) (x : Fin d → ℚ)
    (c : BernsteinLPColumn d n → ArithmeticHeightTrace ℚ) :
    (hessian n hn r s x c).result = bernsteinHessianMap n hn r s x (fun j => (c j).result) := by
  simp [hessian, bernsteinHessianMap]

theorem hessian_mem {d n : ℕ} (hn : 2 ≤ n) (r s : Fin d) (x : Fin d → ℚ)
    (c : BernsteinLPColumn d n → ArithmeticHeightTrace ℚ) :
    (hessian n hn r s x c).result ∈ (hessian n hn r s x c).registers := tensorWeight_mem _ _ _

private theorem update_degree_le {d n : ℕ} (deg : Fin d → ℕ) (r : Fin d) {m : ℕ}
    (hdeg : ∀ i, deg i ≤ n) (hm : m ≤ n) (i : Fin d) : Function.update deg r m i ≤ n := by
  by_cases h : i = r
  · simpa [h] using hm
  · simpa [Function.update, h] using hdeg i

def hessianTraceWidth (d n B C : ℕ) : ℕ :=
  tensorTraceWidth d n B (3 * n + 4 * C + 3)

theorem hessian_bounded {d n B C : ℕ} (hn : 2 ≤ n) (r s : Fin d) (x : Fin d → ℚ)
    (hx : ∀ i, BernsteinRatHeight (x i) B) (c : BernsteinLPColumn d n → ArithmeticHeightTrace ℚ)
    (hc : ∀ j, (c j).bounded C) (hm : ∀ j, (c j).result ∈ (c j).registers) :
    (hessian n hn r s x c).bounded (hessianTraceWidth d n B C) := by
  let deg1 : Fin d → ℕ := Function.update (fun _ => n) r (n - 1)
  let m2 : ℕ := if s = r then n - 2 else n - 1
  have hs2 : deg1 s = m2 + 1 := by
    dsimp only [deg1, m2]
    by_cases h : s = r <;> simp [h] <;> omega
  have hdeg1 : ∀ i, deg1 i ≤ n := update_degree_le _ _ (fun _ => le_rfl) (by omega)
  have hdeg2 : ∀ i, Function.update deg1 s m2 i ≤ n :=
    update_degree_le _ _ hdeg1 (by dsimp only [m2]; split <;> omega)
  let c1 := difference (fun _ : Fin d => n) r (m := n - 1) (by omega) c
  have hc1 (j) : (c1 j).bounded (n + (C + C + 1)) :=
    difference_bounded _ _ _ (le_refl n) _ hc hm j
  have hm1 (j) : (c1 j).result ∈ (c1 j).registers := difference_mem _ _ _ _ j
  change (tensorWeight _ x (difference deg1 s hs2 c1)).bounded (hessianTraceWidth d n B C)
  apply tensorWeight_bounded _ hdeg2 x hx
  · intro j
    exact (difference_bounded deg1 s hs2 (hdeg1 s) c1 hc1 hm1 j).mono (by omega)
  · exact fun j => difference_mem _ _ _ _ j

def curvature {d b : ℕ} (n : ℕ) (hn : 2 ≤ n) (ι : Fin b → Fin d) (x : Fin d → ℚ)
    (v : Fin b → ℚ) (c : BernsteinLPColumn d n → ArithmeticHeightTrace ℚ) :
    ArithmeticHeightTrace ℚ :=
  sum fun r => sum fun s => mul (mul (rational (v r)) (rational (v s)))
    (hessian n hn (ι r) (ι s) x c)

@[simp] theorem curvature_result {d b n : ℕ} (hn : 2 ≤ n) (ι : Fin b → Fin d)
    (x : Fin d → ℚ) (v : Fin b → ℚ) (c : BernsteinLPColumn d n → ArithmeticHeightTrace ℚ) :
    (curvature n hn ι x v c).result = bernsteinCurvatureMap n hn ι x v (fun j => (c j).result) := by
  simp [curvature, bernsteinCurvatureMap, LinearMap.sum_apply, sum, mul, binary, rational, exact]

def curvatureTraceWidth (d b n B C : ℕ) : ℕ :=
  b * (b * (B + B + hessianTraceWidth d n B C + 1) + 1)

theorem curvature_bounded {d b n B C : ℕ} (hn : 2 ≤ n) (ι : Fin b → Fin d) (x : Fin d → ℚ)
    (hx : ∀ i, BernsteinRatHeight (x i) B) (v : Fin b → ℚ) (hv : ∀ i, BernsteinRatHeight (v i) B)
    (c : BernsteinLPColumn d n → ArithmeticHeightTrace ℚ)
    (hc : ∀ j, (c j).bounded C) (hm : ∀ j, (c j).result ∈ (c j).registers) :
    (curvature n hn ι x v c).bounded (curvatureTraceWidth d b n B C) := by
  let f (r s : Fin b) := mul (mul (rational (v r)) (rational (v s))) (hessian n hn (ι r) (ι s) x c)
  have hterm (r s : Fin b) : (f r s).bounded (B + B + hessianTraceWidth d n B C) :=
    mul_bounded (mul_bounded (rational_bounded (hv r)) (rational_bounded (hv s))
      (rational_mem _) (rational_mem _)) (hessian_bounded hn _ _ x hx c hc hm)
      (mul_mem _ _) (hessian_mem hn _ _ x c)
  have hinner (r : Fin b) : (sum (f r)).bounded (b * (B + B + hessianTraceWidth d n B C + 1)) := by
    simpa only [Fintype.card_fin] using sum_bounded (hterm r) (fun _ => mul_mem _ _)
  change (sum fun r => sum (f r)).bounded _
  simpa only [curvatureTraceWidth, Fintype.card_fin] using sum_bounded hinner (fun _ => sum_mem _)

def matrixCoefficient {k l n N J : ℕ} (hn : 2 ≤ n)
    (row : BernsteinLPRow k l n N J) (col : BernsteinLPColumn ((k - 1) + (l - 1)) n) :
    ArithmeticHeightTrace ℚ :=
  let c j := rational (bernsteinUnitColumn col j : ℚ)
  match row with
  | .inl (side, i) =>
      if side then rational (bernsteinUnitColumn i col) else neg (rational (bernsteinUnitColumn i col))
  | .inr (m, .inl _) =>
      neg (tensorWeight (fun _ => n) (bernsteinSimplexPoint m) c)
  | .inr (m, .inr (.inl v)) =>
      curvature n hn (Fin.castAdd (l - 1)) (bernsteinSimplexPoint m) (bernsteinDirectionPoint v) c
  | .inr (m, .inr (.inr v)) =>
      curvature n hn (Fin.natAdd (k - 1)) (bernsteinSimplexPoint m) (bernsteinDirectionPoint v) c

@[simp] theorem matrixCoefficient_result {k l n N J : ℕ} (hn : 2 ≤ n)
    (row : BernsteinLPRow k l n N J) (col : BernsteinLPColumn ((k - 1) + (l - 1)) n) :
    (matrixCoefficient hn row col).result = (ArithmeticWork.matrixCoefficient hn row col).result := by
  rcases row with ⟨side, r⟩ | ⟨m, u | a | b⟩
  · cases side <;> rfl
  · simp [matrixCoefficient, ArithmeticWork.matrixCoefficient, neg, unary, rational, exact,
      ArithmeticWork.unary, ArithmeticWork.exact]
  · simp [matrixCoefficient, ArithmeticWork.matrixCoefficient, rational, exact, ArithmeticWork.exact]
  · simp [matrixCoefficient, ArithmeticWork.matrixCoefficient, rational, exact, ArithmeticWork.exact]

private theorem unit_height {C : Type} [DecidableEq C] (i j : C) :
    BernsteinRatHeight (bernsteinUnitColumn i j : ℚ) 0 := by
  by_cases he : j = i
  · simpa [bernsteinUnitColumn, he] using BernsteinRatHeight.one
  · simpa [bernsteinUnitColumn, he] using BernsteinRatHeight.zero

/-- Maximum intermediate height in any coefficient, after coordinates are formed. -/
def matrixTraceWidth (d n B : ℕ) : ℕ :=
  tensorTraceWidth d n B 0 + curvatureTraceWidth d d n B 0

theorem matrixTraceWidth_mono {d n n' B B' : ℕ} (hn : n ≤ n') (hB : B ≤ B') :
    matrixTraceWidth d n B ≤ matrixTraceWidth d n' B' := by
  unfold matrixTraceWidth curvatureTraceWidth hessianTraceWidth tensorTraceWidth
    scalarTraceWidth scalarIntegerWidth
  gcongr

theorem matrixCoefficient_bounded {k l n N J H : ℕ} (hn : 2 ≤ n)
    (hN : N ≤ 2 ^ H) (hJ : 2 * J ≤ 2 ^ H)
    (row : BernsteinLPRow k l n N J) (col : BernsteinLPColumn ((k - 1) + (l - 1)) n) :
    (matrixCoefficient hn row col).bounded (matrixTraceWidth ((k - 1) + (l - 1)) n (3 * H + 1)) := by
  let d := (k - 1) + (l - 1)
  let B := 3 * H + 1
  let c (j : BernsteinLPColumn d n) := rational (bernsteinUnitColumn col j : ℚ)
  have hc (j) : (c j).bounded 0 := rational_bounded (unit_height col j)
  have hm (j) : (c j).result ∈ (c j).registers := rational_mem _
  have hx (m : BernsteinSimplexNumerators k l N) (i) :
      BernsteinRatHeight (bernsteinSimplexPoint m i) B :=
    (bernsteinSimplexPoint_height hN m i).mono (by dsimp [B]; omega)
  have hv {b : ℕ} (v : BernsteinDirectionNumerators b J) (i : Fin b) :
      BernsteinRatHeight (bernsteinDirectionPoint v i) B := by
    have hnum : (v.val i).val ≤ 2 ^ H := (Nat.le_of_lt_succ (v.val i).isLt).trans hJ
    have hden : J ≤ 2 ^ H := (by omega : J ≤ 2 * J).trans hJ
    have hv := ((BernsteinRatHeight.natCast hnum).sub (BernsteinRatHeight.natCast hden)).div
      (BernsteinRatHeight.natCast hden)
    exact hv.mono (by dsimp [B]; omega)
  have hb {b : ℕ} (hbd : b ≤ d) (ι : Fin b → Fin d) (m : BernsteinSimplexNumerators k l N)
      (v : BernsteinDirectionNumerators b J) :
      (curvature n hn ι (bernsteinSimplexPoint m) (bernsteinDirectionPoint v) c).bounded
        (matrixTraceWidth d n B) := by
    have hwidth : curvatureTraceWidth d b n B 0 ≤ curvatureTraceWidth d d n B 0 := by
      unfold curvatureTraceWidth
      exact Nat.mul_le_mul hbd (Nat.succ_le_succ (Nat.mul_le_mul_right _ hbd))
    exact (curvature_bounded hn ι _ (hx m) _ (hv v) c hc hm).mono
      (hwidth.trans (Nat.le_add_left _ _))
  rcases row with ⟨side, r⟩ | ⟨m, u | a | b⟩
  · cases side
    · exact (neg_bounded (rational_bounded (unit_height r col)) (rational_mem _)).mono (Nat.zero_le _)
    · exact (rational_bounded (unit_height r col)).mono (Nat.zero_le _)
  · exact (neg_bounded (tensorWeight_bounded _ (fun _ => le_refl n) _ (hx m) c hc hm)
      (tensorWeight_mem _ _ _)).mono (Nat.le_add_right _ _)
  · exact hb (Nat.le_add_right _ _) _ m a
  · exact hb (Nat.le_add_left _ _) _ m b

theorem matrixCoefficient_register_bits {k l n N J H : ℕ} (hn : 2 ≤ n)
    (hN : N ≤ 2 ^ H) (hJ : 2 * J ≤ 2 ^ H)
    (row : BernsteinLPRow k l n N J) (col : BernsteinLPColumn ((k - 1) + (l - 1)) n)
    (q : ℚ) (hq : q ∈ (matrixCoefficient hn row col).registers) :
    bernsteinRatBitLength q ≤ 4 * matrixTraceWidth ((k - 1) + (l - 1)) n (3 * H + 1) + 7 :=
  (matrixCoefficient_bounded hn hN hJ row col q hq).bitLength_le

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds.ArithmeticHeightTrace
