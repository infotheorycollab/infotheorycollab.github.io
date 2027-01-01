import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.TensorDetectors

/-! Quantitative strict separation for arbitrary tensor powers of CZ_d. -/
open scoped Matrix ComplexOrder
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

variable {d : ℕ} [NeZero d]

private noncomputable def mode (d : ℕ) [NeZero d] (c : ZMod d) :=
  Matrix.diagonal fun x : Fin d => charZMod d c (x.val : ZMod d)

private lemma mode_mul (a b : ZMod d) : mode d a * mode d b = mode d (a+b) := by
  simp only [mode,Matrix.diagonal_mul_diagonal,charZMod_mul]

private lemma mode_adj (a : ZMod d) : (mode d a)ᴴ = mode d (-a) := by
  simp only [mode,Matrix.diagonal_conjTranspose,charZMod_neg]
  rfl

private lemma mode_unitary (a : ZMod d) : IsUnitary (mode d a) := by
  unfold IsUnitary
  rw [mode_adj,mode_mul,neg_add_cancel]
  ext i j; simp [mode,charZMod_zero,Matrix.one_apply,Matrix.diagonal_apply]

private lemma mode_trace (a : ZMod d) :
    (mode d a).trace = if a = 0 then (Fintype.card (Fin d) : ℂ) else 0 := by
  rw [mode,Matrix.trace_diagonal,show Fintype.card (Fin d) = Fintype.card (ZMod d) by simp,
    ← charZMod_orth]
  refine Finset.sum_bij (fun i _ => (i.val : ZMod d)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro i _ j _ hij
    have hh := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt i.isLt,ZMod.val_natCast_of_lt j.isLt] at hh
    exact Fin.ext hh
  · intro x _
    exact ⟨⟨x.val,x.val_lt⟩,Finset.mem_univ _,ZMod.natCast_zmod_val x⟩
  · intros; rfl

private noncomputable def modes (d : ℕ) [NeZero d] (i : Fin 2) := mode d (i.val : ZMod d)

private lemma modes_orth (hd : 3 ≤ d) : orthTargets (modes d) := by
  haveI : Fact (1 < d) := ⟨by omega⟩
  intro i j
  unfold modes
  rw [mode_adj,mode_mul,mode_trace]
  fin_cases i <;> fin_cases j <;> simp [neg_add_eq_zero]

private lemma mode_detects (hd : 3 ≤ d) {i j : Fin 2} (hij : i ≠ j) :
    detects (modes d) i j (mode d ((j.val : ZMod d) - i.val)) := by
  haveI : Fact (1 < d) := ⟨by omega⟩
  have h2 : (2 : ZMod d) ≠ 0 := by
    have h : ((2:ℕ) : ZMod d) ≠ 0 := by
      intro h0
      have h1 := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at h1
      omega
    simpa using h
  constructor
  · rw [mode_trace]
    fin_cases i <;> fin_cases j <;> simp_all
  intro a b
  unfold modes
  rw [mode_adj,mode_mul,mode_mul,mode_trace]
  have h3 : (1 : ZMod d) + 1 ≠ 0 := by simpa [one_add_one_eq_two] using h2
  have h4 : (-1 : ZMod d) + -1 ≠ 0 := by rw [← neg_add]; exact neg_ne_zero.mpr h3
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp_all

private lemma unit_detector {β : Type*} [Fintype β] [DecidableEq β]
    {D : Matrix β β ℂ} (hd : IsUnitary D) :
    (((1^2:ℝ):ℂ) • (1 : Matrix (β × β) (β × β) ℂ) -
      (liftDetector D)ᴴ * liftDetector D).PosSemidef := by
  have h : D * Dᴴ = 1 := mul_eq_one_comm.mp hd
  unfold liftDetector
  rw [kron_conjTranspose,kron_mul,Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
    ← Matrix.transpose_mul,h,Matrix.transpose_one,Matrix.conjTranspose_one,Matrix.one_mul,kron_one]
  norm_num
  exact Matrix.PosSemidef.zero

/-- Tensor power in the word basis, with the target at each letter given by modes. -/
noncomputable def czPower (d n : ℕ) [NeZero d] :=
  controlledUnitary ctrlProjector (productTargets
    (r := fun _ : Fin n => 2) (β := fun _ => Fin d) (fun _ => modes d))

theorem czPower_entries (hd : 3 ≤ d) (n : ℕ)
    (i j : Fin n → Fin 2) (x y : Fin n → Fin d) :
    czPower d n (i,x) (j,y) = ∏ k, czGate d (i k,x k) (j k,y k) := by
  haveI : Fact (1 < d) := ⟨by omega⟩
  have hu : ∀ i j : Fin 2, ∀ x y : Fin d, czGate d (i,x) (j,y) =
      if i=j then modes d i x y else 0 := by
    intro a b x y
    by_cases h : a=b
    · subst b
      fin_cases a
      · simp [czGate,diagUnitary,modes,mode,Matrix.diagonal_apply,charZMod_zero]
      · by_cases he : x = y
        · subst y
          simp [czGate,diagUnitary,modes,mode,charZMod,ZMod.val_one,Nat.mod_eq_of_lt x.isLt,
            omegaD,← Complex.exp_nat_mul]
          congr 1; ring
        · simp [czGate,diagUnitary,modes,mode,Matrix.diagonal_apply,he]
    · simp [czGate,diagUnitary,Matrix.diagonal_apply,h]
  simp_rw [hu]
  by_cases h : i=j
  · subst j
    simp [czPower,controlledUnitary,ctrlProjector,Matrix.sum_apply,kron,ite_mul,
      productTargets,matrixProd]
  · obtain ⟨k,hk⟩ := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)]
    simp [czPower,controlledUnitary,ctrlProjector,Matrix.sum_apply,kron,Matrix.diagonal_apply,h]

theorem thm_cz_multicopy (hd : 3 ≤ d) {n : ℕ} (hn : 1 ≤ n) :
    let R := (2:ℝ)^n
    let M := 2*R-1
    M + 1 / (R^2 * (Real.sqrt (M + 1/R) + Real.sqrt M)^2) ≤ gammaLO (czPower d n) ∧
    1 / (8*R^3) < 1 / (R^2 * (Real.sqrt (M + 1/R) + Real.sqrt M)^2) := by
  haveI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let r := fun _ : Fin n => 2
  let V : ∀ k, Fin (r k) → Matrix (Fin d) (Fin d) ℂ := fun _ => modes d
  let σ := shiftWords r
  have hr : ∀ k, 2 ≤ r k := fun _ => le_rfl
  have hR := product_card_ge hr
  have hs : ∀ i, Selector (productTargets V) i (σ i) 1 := by
    intro i
    exact selector_of_detector (product_detector (fun k =>
      mode_detects hd (shiftWords_ne hr i k))) (unit_detector (matrixProd_unitary (fun _ => mode_unitary _)))
  have h := test_lower (productTargets_orth (V := V) (fun _ => modes_orth hd))
    σ le_rfl hs hR (fun _ => matrixProd_unitary (fun _ => mode_unitary _))
  have he : (Fintype.card (∀ k, Fin (r k)) : ℝ) = (2:ℝ)^n := by simp [r]
  dsimp only at h
  rw [he,mul_one] at h
  have h2 : (2:ℝ) ≤ Fintype.card (∀ k, Fin (r k)) := by exact_mod_cast hR
  rw [he] at h2
  exact ⟨h,gap_cz_strict h2⟩

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
