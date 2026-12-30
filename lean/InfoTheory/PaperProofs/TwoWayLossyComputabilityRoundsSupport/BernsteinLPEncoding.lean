import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.BernsteinLPAndComputability

/-! # Rational matrices for the Bernstein envelope program -/

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

abbrev BernsteinLPColumn (d n : ℕ) := Fin d → Fin (n + 1)

/-- Integer numerators for the two factors of the affine simplex grid. -/
abbrev BernsteinSimplexNumerators (k l N : ℕ) :=
  {m : Fin ((k - 1) + (l - 1)) → Fin (N + 1) //
    (∑ i : Fin (k - 1), (m (Fin.castAdd (l - 1) i)).val) ≤ N ∧
      (∑ j : Fin (l - 1), (m (Fin.natAdd (k - 1) j)).val) ≤ N}

/-- Shifted integer numerators for the boundary of a direction cube. -/
abbrev BernsteinDirectionNumerators (b J : ℕ) :=
  {m : Fin b → Fin (2 * J + 1) // ∃ i, (m i).val = 0 ∨ (m i).val = 2 * J}

def bernsteinSimplexPoint {k l N : ℕ} (m : BernsteinSimplexNumerators k l N) :
    Fin ((k - 1) + (l - 1)) → ℚ :=
  fun i => ((m.val i).val : ℚ) / N

def bernsteinDirectionPoint {b J : ℕ} (m : BernsteinDirectionNumerators b J) :
    Fin b → ℚ :=
  fun i => (((m.val i).val : ℚ) - J) / J

private theorem natNumerators_affine_iff {k l N : ℕ} (hN : 0 < N)
    (m : Fin ((k - 1) + (l - 1)) → Fin (N + 1)) :
    (fun i => ((m i).val : ℝ) / N) ∈ affineSet k l ↔
      (∑ i : Fin (k - 1), (m (Fin.castAdd (l - 1) i)).val) ≤ N ∧
      (∑ j : Fin (l - 1), (m (Fin.natAdd (k - 1) j)).val) ≤ N := by
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hblock (b : ℕ) (a : Fin b → ℕ) :
      ((∀ i, 0 ≤ ((a i : ℕ) : ℝ) / N) ∧
        (∑ i, ((a i : ℕ) : ℝ) / N) ≤ 1) ↔ (∑ i, a i) ≤ N := by
    have hnn : ∀ i, 0 ≤ ((a i : ℕ) : ℝ) / N := fun _ => by positivity
    constructor
    · intro h
      have hs := h.2
      rw [← Finset.sum_div, div_le_iff₀ hNreal, one_mul] at hs
      exact_mod_cast hs
    · intro h
      refine ⟨hnn, ?_⟩
      rw [← Finset.sum_div, div_le_iff₀ hNreal, one_mul]
      exact_mod_cast h
  change (((∀ i, 0 ≤ (((m (Fin.castAdd (l - 1) i)).val : ℕ) : ℝ) / N) ∧
      (∑ i : Fin (k - 1), (((m (Fin.castAdd (l - 1) i)).val : ℕ) : ℝ) / N) ≤ 1) ∧
    ((∀ j, 0 ≤ (((m (Fin.natAdd (k - 1) j)).val : ℕ) : ℝ) / N) ∧
      (∑ j : Fin (l - 1), (((m (Fin.natAdd (k - 1) j)).val : ℕ) : ℝ) / N) ≤ 1)) ↔ _
  rw [hblock, hblock]

theorem bernsteinSimplexPoint_mem {k l N : ℕ} (hN : 0 < N)
    (m : BernsteinSimplexNumerators k l N) :
    (fun i => (bernsteinSimplexPoint m i : ℝ)) ∈ simplexGrid k l N := by
  classical
  simp only [bernsteinSimplexPoint, Rat.cast_div, Rat.cast_natCast]
  exact Finset.mem_image.mpr
    ⟨m.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (natNumerators_affine_iff hN m.val).mpr m.prop⟩, rfl⟩

theorem exists_bernsteinSimplexPoint {k l N : ℕ} (hN : 0 < N)
    {z : Fin ((k - 1) + (l - 1)) → ℝ} (hz : z ∈ simplexGrid k l N) :
    ∃ m : BernsteinSimplexNumerators k l N, (fun i => (bernsteinSimplexPoint m i : ℝ)) = z := by
  classical
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
  exact ⟨⟨m, (natNumerators_affine_iff hN m).mp (Finset.mem_filter.mp hm).2⟩,
    by funext i; simp [bernsteinSimplexPoint]⟩

theorem bernsteinDirectionPoint_mem {b J : ℕ} (m : BernsteinDirectionNumerators b J) :
    (fun i => (bernsteinDirectionPoint m i : ℝ)) ∈ dirGrid b J := by
  classical
  simp only [bernsteinDirectionPoint, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast]
  exact Finset.mem_image.mpr ⟨m.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, m.prop⟩, rfl⟩

theorem exists_bernsteinDirectionPoint {b J : ℕ} {v : Fin b → ℝ} (hv : v ∈ dirGrid b J) :
    ∃ m : BernsteinDirectionNumerators b J, (fun i => (bernsteinDirectionPoint m i : ℝ)) = v := by
  classical
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
  exact ⟨⟨m, (Finset.mem_filter.mp hm).2⟩, by funext i; simp [bernsteinDirectionPoint]⟩

/-- Every inequality is a box row, a majorant row, or one of two curvature rows. -/
abbrev BernsteinLPRow (k l n N J : ℕ) :=
  (Bool × BernsteinLPColumn ((k - 1) + (l - 1)) n) ⊕
    (BernsteinSimplexNumerators k l N ×
      (Unit ⊕ (BernsteinDirectionNumerators (k - 1) J ⊕ BernsteinDirectionNumerators (l - 1) J)))

structure RationalBernsteinLP (k l n N J : ℕ) where
  coef : BernsteinLPRow k l n N J → BernsteinLPColumn ((k - 1) + (l - 1)) n → ℚ
  rhs : BernsteinLPRow k l n N J → ℚ
  objective : BernsteinLPColumn ((k - 1) + (l - 1)) n → ℚ

/-- Feasibility of the rational matrix, with the decisions interpreted in the reals. -/
def RationalBernsteinLP.Feasible {k l n N J : ℕ} (P : RationalBernsteinLP k l n N J)
    (c : BernsteinLPColumn ((k - 1) + (l - 1)) n → ℝ) : Prop :=
  ∀ r, (∑ j, (P.coef r j : ℝ) * c j) ≤ (P.rhs r : ℝ)

noncomputable def RationalBernsteinLP.value {k l n N J : ℕ} (P : RationalBernsteinLP k l n N J) : ℝ :=
  sInf {v : ℝ | ∃ c, P.Feasible c ∧ v = ∑ j, (P.objective j : ℝ) * c j}

/-- Finite sums giving the Bernstein evaluation and derivative coefficients work over any
commutative ring, in particular over the rationals and the reals. -/
def bernsteinScalarWeight {R : Type*} [CommRing R] (n j : ℕ) (x : R) : R :=
  (n.choose j : R) * x ^ j * (1 - x) ^ (n - j)

def bernsteinTensorMap {R : Type*} [CommRing R] {d : ℕ} (deg : Fin d → ℕ)
    (x : Fin d → R) : (((i : Fin d) → Fin (deg i + 1)) → R) →ₗ[R] R where
  toFun c := ∑ j, c j * ∏ i, bernsteinScalarWeight (deg i) (j i).val (x i)
  map_add' c c' := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_assoc, Finset.mul_sum]

def bernsteinDiffMap {R : Type*} [CommRing R] {d : ℕ} (deg : Fin d → ℕ) (r : Fin d)
    {m : ℕ} (hr : deg r = m + 1) :
    (((i : Fin d) → Fin (deg i + 1)) → R) →ₗ[R]
      (((i : Fin d) → Fin (Function.update deg r m i + 1)) → R) where
  toFun c j :=
    let kr : Fin (m + 1) := (by simp [Function.update] :
      Function.update deg r m r + 1 = m + 1) ▸ j r
    let k1 : Fin (deg r + 1) := ⟨kr.val + 1, by omega⟩
    let k0 : Fin (deg r + 1) := ⟨kr.val, by omega⟩
    ((m + 1 : ℕ) : R) * (c (liftIndex deg r m j k1) - c (liftIndex deg r m j k0))
  map_add' c c' := by
    funext j
    simp only [Pi.add_apply]
    ring
  map_smul' a c := by
    funext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

def bernsteinHessianMap {R : Type*} [CommRing R] {d : ℕ} (n : ℕ) (hn : 2 ≤ n) (r s : Fin d)
    (x : Fin d → R) : (BernsteinLPColumn d n → R) →ₗ[R] R :=
  let deg1 : Fin d → ℕ := Function.update (fun _ => n) r (n - 1)
  let m2 : ℕ := if s = r then n - 2 else n - 1
  have hs2 : deg1 s = m2 + 1 := by
    dsimp only [deg1, m2]; by_cases h : s = r <;> simp [h] <;> omega
  (bernsteinTensorMap (Function.update deg1 s m2) x).comp
    ((bernsteinDiffMap deg1 s hs2).comp (bernsteinDiffMap (fun _ => n) r (by omega)))

/-- The quadratic form of a diagonal Hessian block, represented as a linear map in
the Bernstein coefficients. -/
def bernsteinCurvatureMap {R : Type*} [CommRing R] {d b : ℕ} (n : ℕ) (hn : 2 ≤ n)
    (ι : Fin b → Fin d) (x : Fin d → R) (v : Fin b → R) :
    (BernsteinLPColumn d n → R) →ₗ[R] R :=
  ∑ r, ∑ s, (v r * v s) • bernsteinHessianMap n hn (ι r) (ι s) x

theorem bernsteinTensorMap_real {d : ℕ} (deg : Fin d → ℕ)
    (c : ((i : Fin d) → Fin (deg i + 1)) → ℝ) (x : Fin d → ℝ) :
    bernsteinTensorMap deg x c = tensorBernsteinPoly deg c x := rfl

theorem bernsteinHessianMap_real {d n : ℕ} (hn : 2 ≤ n) (r s : Fin d)
    (x : Fin d → ℝ) (c : BernsteinLPColumn d n → ℝ) :
    bernsteinHessianMap n hn r s x c = bernHess n hn c r s x := rfl

private theorem bernsteinTensorMap_cast {d : ℕ} (deg : Fin d → ℕ) (x : Fin d → ℚ)
    (c : ((i : Fin d) → Fin (deg i + 1)) → ℚ) :
    (bernsteinTensorMap deg x c : ℝ) =
      bernsteinTensorMap deg (fun i => (x i : ℝ)) (fun j => (c j : ℝ)) := by
  simp [bernsteinTensorMap, bernsteinScalarWeight]

private theorem bernsteinDiffMap_cast {d : ℕ} (deg : Fin d → ℕ) (r : Fin d) {m : ℕ}
    (hr : deg r = m + 1) (c : ((i : Fin d) → Fin (deg i + 1)) → ℚ) :
    (fun j => (bernsteinDiffMap (R := ℚ) deg r hr c j : ℝ)) =
      bernsteinDiffMap (R := ℝ) deg r hr (fun j => (c j : ℝ)) := by
  funext j
  simp [bernsteinDiffMap]

private theorem bernsteinHessianMap_cast {d n : ℕ} (hn : 2 ≤ n) (r s : Fin d)
    (x : Fin d → ℚ) (c : BernsteinLPColumn d n → ℚ) :
    (bernsteinHessianMap n hn r s x c : ℝ) =
      bernsteinHessianMap n hn r s (fun i => (x i : ℝ)) (fun j => (c j : ℝ)) := by
  simp only [bernsteinHessianMap, LinearMap.comp_apply, bernsteinTensorMap_cast,
    bernsteinDiffMap_cast]

private theorem bernsteinCurvatureMap_cast {d b n : ℕ} (hn : 2 ≤ n)
    (ι : Fin b → Fin d) (x : Fin d → ℚ) (v : Fin b → ℚ) (c : BernsteinLPColumn d n → ℚ) :
    (bernsteinCurvatureMap n hn ι x v c : ℝ) =
      bernsteinCurvatureMap n hn ι (fun i => (x i : ℝ)) (fun i => (v i : ℝ))
        (fun j => (c j : ℝ)) := by
  simp [bernsteinCurvatureMap, LinearMap.sum_apply, bernsteinHessianMap_cast]

/-- Unit vector for one LP column. -/
def bernsteinUnitColumn {R C : Type*} [DecidableEq C] [Zero R] [One R] (j : C) (i : C) : R :=
  if i = j then 1 else 0

private theorem linearMap_apply_columns {R C : Type*} [CommRing R] [Fintype C] [DecidableEq C]
    (L : (C → R) →ₗ[R] R) (c : C → R) :
    L c = ∑ j, L (bernsteinUnitColumn j) * c j := by
  have he : (∑ j, c j • bernsteinUnitColumn j) = c := by
    funext i
    simp [Finset.sum_apply, bernsteinUnitColumn, mul_ite]
  calc
    L c = L (∑ j, c j • bernsteinUnitColumn j) := congrArg L he.symm
    _ = _ := by simp [mul_comm]

private theorem bernsteinUnitColumn_cast {C : Type*} [DecidableEq C] (j : C) :
    (fun i => (bernsteinUnitColumn (R := ℚ) j i : ℝ)) = bernsteinUnitColumn j := by
  funext i; by_cases h : i = j <;> simp [bernsteinUnitColumn, h]


/-- Rational form of the point at which the LP evaluates its objective. -/
def bernsteinUniformPoint (k l : ℕ) : Fin ((k - 1) + (l - 1)) → ℚ :=
  Fin.addCases (fun _ => (1 : ℚ) / k) (fun _ => (1 : ℚ) / l)

private theorem bernsteinUniformPoint_cast (k l : ℕ) :
    (fun i => (bernsteinUniformPoint k l i : ℝ)) = uniformAffine k l := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp [bernsteinUniformPoint, uniformAffine, combineAB]

/-- Equation (24) as an explicitly rational matrix, written with all inequalities in
the same direction. -/
def mkRationalBernsteinLP (k l n N J : ℕ) (hn : 2 ≤ n) (M0 ε : ℚ)
    (Fbar : BernsteinSimplexNumerators k l N → ℚ) : RationalBernsteinLP k l n N J where
  coef
    | .inl (side, i), j => if side then bernsteinUnitColumn i j else -bernsteinUnitColumn i j
    | .inr (m, .inl _), j =>
        -(bernsteinTensorMap (fun _ => n) (bernsteinSimplexPoint m) (bernsteinUnitColumn j))
    | .inr (m, .inr (.inl v)), j =>
        bernsteinCurvatureMap n hn (Fin.castAdd (l - 1)) (bernsteinSimplexPoint m)
          (bernsteinDirectionPoint v) (bernsteinUnitColumn j)
    | .inr (m, .inr (.inr v)), j =>
        bernsteinCurvatureMap n hn (Fin.natAdd (k - 1)) (bernsteinSimplexPoint m)
          (bernsteinDirectionPoint v) (bernsteinUnitColumn j)
  rhs
    | .inl _ => M0 + 1
    | .inr (m, .inl _) => -(Fbar m + ε / 8)
    | .inr (_, .inr _) => -(ε / (16 * ((((k - 1) + (l - 1) : ℕ) : ℚ) + 1)))
  objective j := bernsteinTensorMap (fun _ => n) (bernsteinUniformPoint k l) (bernsteinUnitColumn j)

private theorem dot_bernsteinEval {d n : ℕ} (x : Fin d → ℚ) (c : BernsteinLPColumn d n → ℝ) :
    (∑ j, (bernsteinTensorMap (fun _ => n) x (bernsteinUnitColumn j) : ℝ) * c j) =
      bernPoly n c (fun i => (x i : ℝ)) := by
  classical
  simp_rw [bernsteinTensorMap_cast, bernsteinUnitColumn_cast]
  rw [← linearMap_apply_columns]
  rfl

private theorem dot_bernsteinCurvature {d b n : ℕ} (hn : 2 ≤ n) (ι : Fin b → Fin d)
    (x : Fin d → ℚ) (v : Fin b → ℚ) (c : BernsteinLPColumn d n → ℝ) :
    (∑ j, (bernsteinCurvatureMap n hn ι x v (bernsteinUnitColumn j) : ℝ) * c j) =
      ∑ r : Fin b, ∑ s : Fin b,
        ((v r : ℝ) * (v s : ℝ)) * bernHess n hn c (ι r) (ι s) (fun i => (x i : ℝ)) := by
  classical
  simp_rw [bernsteinCurvatureMap_cast, bernsteinUnitColumn_cast]
  rw [← linearMap_apply_columns]
  simp [bernsteinCurvatureMap, LinearMap.sum_apply, bernsteinHessianMap_real]

theorem rationalBernsteinLP_objective {k l n N J : ℕ} (hn : 2 ≤ n) (M0 ε : ℚ)
    (Fbar : BernsteinSimplexNumerators k l N → ℚ) (c : BernsteinLPColumn ((k - 1) + (l - 1)) n → ℝ) :
    (∑ j, ((mkRationalBernsteinLP k l n N J hn M0 ε Fbar).objective j : ℝ) * c j) =
      bernPoly n c (uniformAffine k l) := by
  simp only [mkRationalBernsteinLP, dot_bernsteinEval, bernsteinUniformPoint_cast]

theorem rationalBernsteinLP_feasible_iff {k l : ℕ} {A0 : ℝ} {M0 ε : ℚ}
    (p : BernsteinLPParams k l A0 (M0 : ℝ) (ε : ℝ))
    (Fbar : BernsteinSimplexNumerators k l p.N → ℚ)
    (F : (Fin ((k - 1) + (l - 1)) → ℝ) → ℝ)
    (hF : ∀ m, (Fbar m : ℝ) = F (fun i => (bernsteinSimplexPoint m i : ℝ)))
    (c : BernsteinLPColumn ((k - 1) + (l - 1)) p.n → ℝ) :
    (mkRationalBernsteinLP k l p.n p.N p.J p.hn2 M0 ε Fbar).Feasible c ↔
      BernsteinLPFeasible p F c := by
  classical
  let P := mkRationalBernsteinLP k l p.n p.N p.J p.hn2 M0 ε Fbar
  let α : ℝ := (ε : ℝ) / (16 * ((((k - 1) + (l - 1) : ℕ) : ℝ) + 1))
  have boxTrue (i : BernsteinLPColumn ((k - 1) + (l - 1)) p.n) :
      (∑ j, (P.coef (.inl (true, i)) j : ℝ) * c j) = c i := by
    simp only [P, mkRationalBernsteinLP, ite_true]
    simp_rw [congrFun (bernsteinUnitColumn_cast i)]
    simp [bernsteinUnitColumn, ite_mul]
  have boxFalse (i : BernsteinLPColumn ((k - 1) + (l - 1)) p.n) :
      (∑ j, (P.coef (.inl (false, i)) j : ℝ) * c j) = -c i := by
    have hbox : (∑ j, ((bernsteinUnitColumn i j : ℚ) : ℝ) * c j) = c i := boxTrue i
    simp only [P, mkRationalBernsteinLP, Bool.false_eq_true, ite_false, Rat.cast_neg, neg_mul,
      Finset.sum_neg_distrib]
    exact congrArg Neg.neg hbox
  have majorant (m : BernsteinSimplexNumerators k l p.N) :
      (∑ j, (P.coef (.inr (m, .inl ())) j : ℝ) * c j) =
        -bernPoly p.n c (fun i => (bernsteinSimplexPoint m i : ℝ)) := by
    simp only [P, mkRationalBernsteinLP, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib,
      dot_bernsteinEval]
  have curvatureA (m : BernsteinSimplexNumerators k l p.N)
      (v : BernsteinDirectionNumerators (k - 1) p.J) :
      (∑ j, (P.coef (.inr (m, .inr (.inl v))) j : ℝ) * c j) =
        quadFormA (fun r s => bernHess p.n p.hn2 c r s (fun i => (bernsteinSimplexPoint m i : ℝ)))
          (fun i => (bernsteinDirectionPoint v i : ℝ)) := by
    simp only [P, mkRationalBernsteinLP, dot_bernsteinCurvature, quadFormA]
  have curvatureB (m : BernsteinSimplexNumerators k l p.N)
      (v : BernsteinDirectionNumerators (l - 1) p.J) :
      (∑ j, (P.coef (.inr (m, .inr (.inr v))) j : ℝ) * c j) =
        quadFormB (fun r s => bernHess p.n p.hn2 c r s (fun i => (bernsteinSimplexPoint m i : ℝ)))
          (fun i => (bernsteinDirectionPoint v i : ℝ)) := by
    simp only [P, mkRationalBernsteinLP, dot_bernsteinCurvature, quadFormB]
  have boxRhs (s : Bool) (i : BernsteinLPColumn ((k - 1) + (l - 1)) p.n) :
      (P.rhs (.inl (s, i)) : ℝ) = (M0 : ℝ) + 1 := by simp [P, mkRationalBernsteinLP]
  have majorantRhs (m : BernsteinSimplexNumerators k l p.N) :
      (P.rhs (.inr (m, .inl ())) : ℝ) =
        -(F (fun i => (bernsteinSimplexPoint m i : ℝ)) + (ε : ℝ) / 8) := by
    simp [P, mkRationalBernsteinLP, hF]
  have curvatureRhs (m : BernsteinSimplexNumerators k l p.N) (v :
      BernsteinDirectionNumerators (k - 1) p.J ⊕ BernsteinDirectionNumerators (l - 1) p.J) :
      (P.rhs (.inr (m, .inr v)) : ℝ) = -α := by
    simp [P, mkRationalBernsteinLP, α]
  change P.Feasible c ↔ BernsteinLPFeasible p F c
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      have hu := h (.inl (true, i))
      have hl := h (.inl (false, i))
      rw [boxTrue, boxRhs] at hu
      rw [boxFalse, boxRhs] at hl
      exact abs_le.mpr ⟨by linarith, hu⟩
    · intro z hz
      obtain ⟨m, rfl⟩ := exists_bernsteinSimplexPoint p.hN1 hz
      have hc := h (.inr (m, .inl ()))
      rw [majorant, majorantRhs] at hc
      linarith
    · intro z hz v hv
      obtain ⟨m, rfl⟩ := exists_bernsteinSimplexPoint p.hN1 hz
      obtain ⟨u, rfl⟩ := exists_bernsteinDirectionPoint hv
      have hc := h (.inr (m, .inr (.inl u)))
      rwa [curvatureA, curvatureRhs] at hc
    · intro z hz v hv
      obtain ⟨m, rfl⟩ := exists_bernsteinSimplexPoint p.hN1 hz
      obtain ⟨u, rfl⟩ := exists_bernsteinDirectionPoint hv
      have hc := h (.inr (m, .inr (.inr u)))
      rwa [curvatureB, curvatureRhs] at hc
  · rintro ⟨hbox, hmaj, hA, hB⟩ r
    rcases r with ⟨s, i⟩ | ⟨m, u | v | v⟩
    · cases s
      · rw [boxFalse, boxRhs]
        linarith [(abs_le.mp (hbox i)).1]
      · rw [boxTrue, boxRhs]
        exact (abs_le.mp (hbox i)).2
    · cases u
      rw [majorant, majorantRhs]
      linarith [hmaj _ (bernsteinSimplexPoint_mem p.hN1 m)]
    · rw [curvatureA, curvatureRhs]
      exact hA _ (bernsteinSimplexPoint_mem p.hN1 m) _ (bernsteinDirectionPoint_mem v)
    · rw [curvatureB, curvatureRhs]
      exact hB _ (bernsteinSimplexPoint_mem p.hN1 m) _ (bernsteinDirectionPoint_mem v)

theorem rationalBernsteinLP_value_eq {k l : ℕ} {A0 : ℝ} {M0 ε : ℚ}
    (p : BernsteinLPParams k l A0 (M0 : ℝ) (ε : ℝ))
    (Fbar : BernsteinSimplexNumerators k l p.N → ℚ)
    (F : (Fin ((k - 1) + (l - 1)) → ℝ) → ℝ)
    (hF : ∀ m, (Fbar m : ℝ) = F (fun i => (bernsteinSimplexPoint m i : ℝ))) :
    (mkRationalBernsteinLP k l p.n p.N p.J p.hn2 M0 ε Fbar).value = bernsteinLPVal p F := by
  simp [RationalBernsteinLP.value, bernsteinLPVal, rationalBernsteinLP_feasible_iff p Fbar F hF,
    rationalBernsteinLP_objective]

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
