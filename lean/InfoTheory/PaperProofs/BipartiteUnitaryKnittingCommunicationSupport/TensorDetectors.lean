import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.Selector
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.FrameWitness
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Tensor detectors and strict separation for arbitrary nonempty products. -/
open scoped Matrix ComplexOrder
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
    {β : κ → Type*} [∀ k, Fintype (β k)] [∀ k, DecidableEq (β k)]
    {r : κ → ℕ}

def matrixProd (X : ∀ k, Matrix (β k) (β k) ℂ) :
    Matrix (∀ k, β k) (∀ k, β k) ℂ :=
  Matrix.of fun i j => ∏ k, X k (i k) (j k)

lemma matrixProd_mul (X Y : ∀ k, Matrix (β k) (β k) ℂ) :
    matrixProd X * matrixProd Y = matrixProd (fun k => X k * Y k) := by
  ext i j
  simp only [matrixProd,Matrix.mul_apply,Matrix.of_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun k x => X k (i k) x * Y k x (j k))).symm

lemma matrixProd_adj (X : ∀ k, Matrix (β k) (β k) ℂ) :
    (matrixProd X)ᴴ = matrixProd (fun k => (X k)ᴴ) := by
  ext i j
  simp only [matrixProd,Matrix.conjTranspose_apply,Matrix.of_apply,star_prod]

lemma matrixProd_trace (X : ∀ k, Matrix (β k) (β k) ℂ) :
    (matrixProd X).trace = ∏ k, (X k).trace := by
  simp only [matrixProd,Matrix.trace,Matrix.diag,Matrix.of_apply]
  exact (Fintype.prod_sum (fun k x => X k x x)).symm

lemma matrixProd_unitary {X : ∀ k, Matrix (β k) (β k) ℂ} (hx : ∀ k, IsUnitary (X k)) :
    IsUnitary (matrixProd X) := by
  unfold IsUnitary at *
  rw [matrixProd_adj,matrixProd_mul]
  simp_rw [hx]
  ext i j
  simp only [matrixProd,Matrix.of_apply,Matrix.one_apply]
  by_cases h : i = j
  · subst j; simp
  · obtain ⟨k,hk⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

def productTargets (V : ∀ k, Fin (r k) → Matrix (β k) (β k) ℂ)
    (i : ∀ k, Fin (r k)) := matrixProd (fun k => V k (i k))

lemma productTargets_orth {V : ∀ k, Fin (r k) → Matrix (β k) (β k) ℂ}
    (ho : ∀ k, orthTargets (V k)) : orthTargets (productTargets V) := by
  intro i j
  rw [productTargets,productTargets,matrixProd_adj,matrixProd_mul,matrixProd_trace]
  unfold orthTargets at ho
  simp_rw [ho]
  by_cases h : i = j
  · subst j; simp
  · obtain ⟨k,hk⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

variable [Nonempty κ]

lemma product_detector {V : ∀ k, Fin (r k) → Matrix (β k) (β k) ℂ}
    {i j : ∀ k, Fin (r k)} {D : ∀ k, Matrix (β k) (β k) ℂ}
    (hd : ∀ k, detects (V k) (i k) (j k) (D k)) :
    detects (productTargets V) i j (matrixProd D) := by
  constructor
  · rw [matrixProd_trace]
    let k := Classical.arbitrary κ
    exact Finset.prod_eq_zero (Finset.mem_univ k) (hd k).1
  intro a b
  rw [productTargets,productTargets,matrixProd_adj,matrixProd_mul,matrixProd_mul,matrixProd_trace]
  simp_rw [fun k => (hd k).2]
  by_cases h : a = j ∧ b = i
  · obtain ⟨rfl,rfl⟩ := h; simp
  rw [ite_eq_right h]
  have hk : ∃ k, ¬ (a k = j k ∧ b k = i k) := by
    by_contra! h0
    exact h ⟨funext (fun k => (h0 k).1),funext (fun k => (h0 k).2)⟩
  obtain ⟨k,hk⟩ := hk
  exact Finset.prod_eq_zero (Finset.mem_univ k) (ite_eq_right hk)

def shiftWords (r : κ → ℕ) : Equiv.Perm (∀ k, Fin (r k)) :=
  Equiv.piCongrRight (fun k => finRotate (r k))

lemma shiftWords_ne (hr : ∀ k, 2 ≤ r k) (i : ∀ k, Fin (r k)) (k : κ) :
    i k ≠ shiftWords r i k := by
  letI : NeZero (r k) := ⟨by have := hr k; omega⟩
  haveI : Fact (1 < r k) := ⟨hr k⟩
  change i k ≠ finRotate (r k) (i k)
  rw [finRotate_apply]
  intro h
  have h1 : (1 : Fin (r k)) = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
  have h2 := congrArg Fin.val h1
  rw [Fin.val_one', Nat.mod_eq_of_lt (hr k), Fin.val_zero] at h2
  omega

lemma product_card_ge (hr : ∀ k, 2 ≤ r k) : 2 ≤ Fintype.card (∀ k, Fin (r k)) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  let k := Classical.arbitrary κ
  exact (hr k).trans (Finset.single_le_prod (fun i _ => (by have := hr i; omega : 1 ≤ r i))
    (Finset.mem_univ k))

variable [∀ k, Nonempty (β k)]

private lemma common_bound {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ]
    (N : ι → Matrix γ γ ℂ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ i, (((L^2:ℝ):ℂ) • (1 : Matrix γ γ ℂ) - (N i)ᴴ * N i).PosSemidef := by
  let a := fun i => ((N i)ᴴ * N i).trace.re
  have h : ∀ i, 0 ≤ a i := fun i => trace_posSemidef_nonneg (Matrix.posSemidef_conjTranspose_mul_self _)
  let L := 1 + ∑ i, a i
  have hl : 1 ≤ L := le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => h i))
  refine ⟨L,hl,fun i => ?_⟩
  have h0 : 0 ≤ L^2 - a i := by
    have hi := Finset.single_le_sum (fun j _ => h j) (Finset.mem_univ i)
    unfold L at *
    nlinarith
  have h1 := (Matrix.PosSemidef.one : (1 : Matrix γ γ ℂ).PosSemidef).smul (Complex.zero_le_real.mpr h0)
  have h2 := h1.add (trace_slack (Matrix.posSemidef_conjTranspose_mul_self (N i)))
  rw [Complex.ofReal_sub,sub_smul,sub_add_sub_cancel] at h2
  exact h2

/-- Theorem 7(a) for a product over an arbitrary nonempty finite index set. -/
theorem thm_multicopy_strict (hr : ∀ k, 2 ≤ r k)
    (V : ∀ k, Fin (r k) → Matrix (β k) (β k) ℂ)
    (hv : ∀ k i, IsUnitary (V k i)) (ho : ∀ k, orthTargets (V k))
    (hi : ∀ k, LinearIndependent ℂ (differenceFamily (V k))) :
    let U := controlledUnitary ctrlProjector (productTargets V)
    let m := 2 * ((∏ k, r k : ℕ) : ℝ) - 1
    L_e U = m ∧ gammaPPT U = m ∧ gammaSEP U = m ∧ gammaLOCC U = m ∧ m < gammaLO U := by
  haveI : ∀ k, Nonempty (Fin (r k)) := fun k => ⟨⟨0,by have := hr k; omega⟩⟩
  let σ := shiftWords r
  have hd : ∀ (i : ∀ k, Fin (r k)) (k : κ),
      ∃ D, detects (V k) (i k) (σ i k) D :=
    fun i k => exists_detector (hv k) (hi k) (shiftWords_ne hr i k)
  choose D hD using hd
  obtain ⟨L,hL,hN⟩ := common_bound (fun i => liftDetector (matrixProd (D i)))
  have hs : ∀ i, Selector (productTargets V) i (σ i) L :=
    fun i => selector_of_detector (product_detector (hD i)) (hN i)
  have hV : ∀ i, IsUnitary (productTargets V i) := fun i =>
    matrixProd_unitary (fun k => hv k (i k))
  have hR := product_card_ge hr
  obtain ⟨h1,h2,h3,h4,_⟩ := indexed_hierarchy hR _ hV (productTargets_orth ho)
  have h5 := test_lower (productTargets_orth ho) σ hL hs hR hV
  have hp : 0 < 2*(Fintype.card (∀ k, Fin (r k)) : ℝ)-1 := by
    have he : (2:ℝ) ≤ Fintype.card (∀ k, Fin (r k)) := by exact_mod_cast hR
    linarith
  have h6 := lt_of_lt_of_le (lt_add_of_pos_right _ (gap_pos hp (mul_pos
    (Nat.cast_pos.mpr Fintype.card_pos) (by linarith : 0 < L)))) h5
  simpa using And.intro h1 (And.intro h2 (And.intro h3 (And.intro h4 h6)))

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
