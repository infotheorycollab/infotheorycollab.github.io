import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.WState

/-! # Single-use marginals and the violation ratio -/
noncomputable section
open Matrix Finset Filter Topology
open scoped Matrix ComplexOrder MatrixOrder
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Spectral

variable {n : ℕ}

lemma hot_phase (x : Bits n) : star (encode n 1 x) = encode n 1 x := by
  simp [encode]

lemma w_density (t : ℝ) (ht : 0 < t) (ht' : t < 1) (n : ℕ) :
    reduced (wState n t) =
      (1 - (t:ℂ)^2) • Matrix.single (zeroString n) (zeroString n) 1 +
      ((t:ℂ)^2 / n) • ∑ i, ∑ j, Matrix.single (hot i) (hot j) 1 := by
  have hsq : (Real.sqrt (1-t^2):ℂ)*Real.sqrt (1-t^2) = 1 - (t:ℂ)^2 := by
    exact_mod_cast Real.mul_self_sqrt (by nlinarith : 0 ≤ 1-t^2)
  have hr : ((Real.sqrt n : ℝ) : ℂ)⁻¹ * ((Real.sqrt n : ℝ) : ℂ)⁻¹ = (n:ℂ)⁻¹ := by
    rw [← mul_inv,← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity),Complex.ofReal_natCast]
  ext x y
  simp only [reduced,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.transpose_apply,
    Fin.sum_univ_two,wState,Matrix.of_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,star_mul]
  congr 1
  · by_cases hx : x = zeroString n <;> by_cases hy : y = zeroString n <;>
      simp [encode,weight,hx,hy,Ne.symm,hsq]
  · have he :
        encode n 1 x * encode n 1 y =
          (n:ℂ)⁻¹ * (∑ i : Fin n, ∑ j : Fin n, Matrix.single (hot i) (hot j) (1:ℂ)) x y := by
      simp only [encode,show (1:Bit) ≠ 0 by decide,↓reduceIte]
      rw [mul_mul_mul_comm,hr]
      congr 1
      rw [Finset.sum_mul]
      simp only [Finset.mul_sum,Matrix.sum_apply,Matrix.single_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [eq_comm,ite_and,mul_ite]
      split_ifs <;> rfl
    rw [hot_phase,mul_comm (encode n 1 y),mul_mul_mul_comm,he]
    simp [weight,div_eq_mul_inv,sq,mul_assoc]

lemma slot_single (t : Fin n) (x : Bits n) :
    slot t (Matrix.single x x 1) = Matrix.single (x t) (x t) 1 := by
  rw [slot,through_single]
  simp

lemma slot_cross (t i j : Fin n) (h : i ≠ j) :
    slot t (Matrix.single (hot i) (hot j) 1) = 0 := by
  rw [slot,through_single]
  have hh : ∃ k ∈ Finset.univ.erase t, hot i k ≠ hot j k := by
    by_cases he : i = t
    · exact ⟨j,by simp [← he,h.symm],by simp [hot,h.symm]⟩
    · exact ⟨i,by simp [he],by simp [hot,h]⟩
  obtain ⟨k,hk,hne⟩ := hh
  rw [Finset.prod_eq_zero hk (ite_eq_right hne),zero_smul]

def bitProjector (v : Bit) := Matrix.single v v (1:ℂ)

lemma slot_hot (t : Fin n) :
    slot t (∑ i : Fin n, ∑ j : Fin n, Matrix.single (hot i) (hot j) 1) =
      (n:ℂ) • bitProjector 0 + (bitProjector 1 - bitProjector 0) := by
  simp only [map_sum]
  have hh (i : Fin n) :
      ∑ j, slot t (Matrix.single (hot i) (hot j) 1) =
      bitProjector 0 + if i = t then bitProjector 1 - bitProjector 0 else 0 := by
    rw [Finset.sum_eq_single_of_mem i (mem_univ i) (fun j _ h => slot_cross t i j h.symm),
      slot_single]
    change bitProjector (hot i t) = _
    by_cases h : i = t <;> simp [hot,h,Ne.symm,add_comm]
  simp only [hh,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,Finset.mem_univ,ite_true,Nat.cast_smul_eq_nsmul]

def diagonalInput (p : ℝ) := (1-(p:ℂ)) • bitProjector 0 + (p:ℂ) • bitProjector 1

theorem w_marginal (t : Fin n) {ε : ℝ} (hε : 0 < ε) (h : ε < 1) :
    slot t (reduced (wState n (Real.sqrt ε))) = diagonalInput (ε/n) := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt t.isLt).ne'
  rw [w_density _ (Real.sqrt_pos.mpr hε) (sqrt_lt_one h),map_add,map_smul,map_smul,
    slot_single,slot_hot,← Complex.ofReal_pow,Real.sq_sqrt hε.le]
  unfold diagonalInput
  rw [Complex.ofReal_div,Complex.ofReal_natCast,smul_add,smul_sub,smul_smul,
    div_mul_cancel₀ _ hn]
  change (1-(ε:ℂ)) • bitProjector 0 + ((ε:ℂ) • bitProjector 0 + _) = _
  rw [sub_smul,sub_smul,one_smul]
  abel

def oneCut (p : ℝ) := (matrixTriple letter (diagonalInput p) (diagonalInput p)).1

lemma oneCut_eq {p : ℝ} (hp : 0 < p) (h : p < 1) : oneCut p = f 1 p := by
  have hh := w_marginal (n := 1) 0 hp h
  simp only [Nat.cast_one,div_one] at hh
  have hv : Isometry letter := by
    intro x y
    have hi := V_M0_isometry x y
    rw [Fintype.sum_prod_type] at hi
    rw [← hi]
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  let x : Block Bit 1 := ⟨reduced (wState 1 (Real.sqrt p)),posSemidef_self_mul_conjTranspose _,
    by rw [reduced_trace,wState_norm (by decide) _ (Real.sqrt_pos.mpr hp) (sqrt_lt_one h)]⟩
  have he := congrArg Prod.fst (block_one letter hv x x)
  change f 1 p = (matrixTriple letter (slot 0 (reduced (wState 1 (Real.sqrt p))))
    (slot 0 (reduced (wState 1 (Real.sqrt p))))).1 at he
  rw [hh] at he
  exact he.symm

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Spectral
