import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.CitedInputs
import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.Entropy

/-!
# Separable-cone and semidefinite formulas for the tail parameter
-/

open scoped BigOperators Matrix ComplexOrder Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace InfoTheory.PaperProofs.QubitLocc

open InfoTheory

variable {D : Type} [Fintype D] [DecidableEq D]

/-- Partial trace over the output. -/
def trB (Z : Matrix (Fin 2 × D) (Fin 2 × D) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a a' => ∑ d, Z (a, d) (a', d)

/-- The program over a cone `C`: the values `c` for which there are `Z` and `Y ∈ C` with
`[[J, Z], [Zᴴ, Y]] ≥ 0`, `Tr_B Y = 1` and `(Tr_B Z + (Tr_B Z)ᴴ)/2 ≥ c`. -/
def program (C : Matrix (Fin 2 × D) (Fin 2 × D) ℂ → Prop) (N : Chan (Fin 2) D) : Set ℝ :=
  {c | ∃ Z Y : Matrix (Fin 2 × D) (Fin 2 × D) ℂ,
    (Matrix.fromBlocks N.choi Z Zᴴ Y).PosSemidef ∧ C Y ∧ trB Y = 1 ∧
      ((1 / 2 : ℂ) • (trB Z + (trB Z)ᴴ) - (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef}

/-- The positive-partial-transpose cone. -/
def PPT (Y : Matrix (Fin 2 × D) (Fin 2 × D) ℂ) : Prop := Y.PosSemidef ∧ (ptrans Y).PosSemidef

theorem separable_ppt {Y : Matrix (Fin 2 × D) (Fin 2 × D) ℂ} (h : Separable Y) : PPT Y := by
  obtain ⟨m, a, b, rfl⟩ := h
  constructor
  · exact Matrix.posSemidef_sum _ fun k _ => proj_posSemidef _
  · have : ptrans (∑ k, proj (Matrix.vecMulVec (a k) (b k))) =
        ∑ k, proj (Matrix.vecMulVec (a k) (star (b k))) := by
      ext p q
      simp only [ptrans, Matrix.of_apply, Matrix.sum_apply, proj, Matrix.vecMulVec_apply,
        Pi.star_apply, star_mul', star_star]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this]
    exact Matrix.posSemidef_sum _ fun k _ => proj_posSemidef _

/-- The optimal frames are feasible with value `√(1 - t)`. -/
theorem sqrt_mem_program (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) :
    Real.sqrt (1 - chanTail N) ∈ program Separable N := by
  obtain ⟨w, ⟨hw, hw1⟩, hJ, ht⟩ := exists_optimal_frames hD N
  have ht2 := chanTail_le_half hD N
  set t := chanTail N
  set s := Real.sqrt (1 - t)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have hss : (s : ℂ) * s = ((1 - t : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  have hsne : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have h0 : ∀ a a', ∑ i, (w i).2.2.1 a * star ((w i).2.2.1 a') =
      if a = a' then (s : ℂ) * s else 0 := fun a a' => by
    have h1 := congrFun (congrFun hw1 a) a'
    rw [← ht, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.one_apply] at h1
    simp only [out, Matrix.of_apply, smul_eq_mul] at h1
    rw [hss, eq_sub_of_add_eq h1]
    split
    · push_cast; ring
    · simp
  let L : Fin (len D) → Matrix D (Fin 2) ℂ := fun i =>
    Matrix.of fun d a => (s : ℂ)⁻¹ * (star ((w i).2.2.1 a) * (w i).1 d)
  have hstar : star ((s : ℂ)⁻¹) = (s : ℂ)⁻¹ := by
    rw [RCLike.star_def, map_inv₀, Complex.conj_ofReal]
  have hu : ∀ i, ∑ d, (w i).1 d * star ((w i).1 d) = 1 := fun i => by
    rw [← (hw i).1, dotProduct]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have huv : ∀ i, ∑ d, (w i).2.1 d * star ((w i).1 d) = 0 := fun i => by
    rw [← (hw i).2.2, dotProduct]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  let Z : Matrix (Fin 2 × D) (Fin 2 × D) ℂ :=
    Matrix.of fun p q => ∑ i, op (w i) p.2 p.1 * star (L i q.2 q.1)
  have hZ : trB Z = (s : ℂ) • 1 := by
    ext a a'
    simp only [trB, Z, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    have h1 : ∀ i, ∑ d, op (w i) d a * star (L i d a') =
        (s : ℂ)⁻¹ * ((w i).2.2.1 a' * star ((w i).2.2.1 a)) := fun i => by
      have h2 : ∀ d, op (w i) d a * star (L i d a') =
          (s : ℂ)⁻¹ * ((w i).2.2.1 a' * star ((w i).2.2.1 a)) * ((w i).1 d * star ((w i).1 d)) +
          (s : ℂ)⁻¹ * ((w i).2.2.1 a' * star ((w i).2.2.2 a)) * ((w i).2.1 d * star ((w i).1 d)) :=
        fun d => by
          simp only [op, L, Matrix.of_apply, star_mul', star_star, hstar]; ring
      simp only [h2, Finset.sum_add_distrib, ← Finset.mul_sum, hu, huv, mul_one, mul_zero, add_zero]
    simp only [h1, ← Finset.mul_sum, h0, eq_comm (a := a')]
    split
    · field_simp
    · simp
  refine ⟨Z, ∑ i, proj (L i)ᵀ, ?_, ?_, ?_, ?_⟩
  · let V : Matrix ((Fin 2 × D) ⊕ (Fin 2 × D)) (Fin (len D)) ℂ := Matrix.of fun x i =>
      Sum.elim (fun p => op (w i) p.2 p.1) (fun p => L i p.2 p.1) x
    have : Matrix.fromBlocks N.choi Z Zᴴ (∑ i, proj (L i)ᵀ) = V * Vᴴ := by
      ext x y
      rcases x with x | x <;> rcases y with y | y
      · rw [Matrix.fromBlocks_apply₁₁, hJ]
        simp [V, Matrix.mul_apply, Matrix.sum_apply, proj]
      · simp [V, Matrix.mul_apply, Z]
      · simp [V, Matrix.mul_apply, Z, mul_comm]
      · simp [V, Matrix.mul_apply, Matrix.sum_apply, proj]
    rw [this]; exact Matrix.posSemidef_self_mul_conjTranspose V
  · refine ⟨_, fun i a => (s : ℂ)⁻¹ * star ((w i).2.2.1 a), fun i => (w i).1, ?_⟩
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1; ext a d; simp [L, Matrix.vecMulVec_apply, mul_assoc]
  · ext a a'
    simp only [trB, Matrix.of_apply, Matrix.sum_apply, proj, Matrix.transpose_apply,
      Matrix.one_apply]
    rw [Finset.sum_comm]
    have h1 : ∀ i, ∑ d, L i d a * star (L i d a') =
        (s : ℂ)⁻¹ * (s : ℂ)⁻¹ * ((w i).2.2.1 a' * star ((w i).2.2.1 a)) := fun i => by
      have h2 : ∀ d, L i d a * star (L i d a') = (s : ℂ)⁻¹ * (s : ℂ)⁻¹ *
          ((w i).2.2.1 a' * star ((w i).2.2.1 a)) * ((w i).1 d * star ((w i).1 d)) := fun d => by
        simp only [L, Matrix.of_apply, star_mul', star_star, hstar]; ring
      simp only [h2, ← Finset.mul_sum, hu, mul_one]
    simp only [h1, ← Finset.mul_sum, h0, eq_comm (a := a')]
    split
    · field_simp
    · simp
  · have h1 : (1 / 2 : ℂ) • (trB Z + (trB Z)ᴴ) - (s : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      rw [hZ, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, RCLike.star_def,
        Complex.conj_ofReal]
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply,
        smul_eq_mul]; ring
    rw [h1]; exact Matrix.PosSemidef.zero

theorem dot_sq_le {A : Type} [Fintype A] (u v : A → ℂ) :
    ‖star u ⬝ᵥ v‖ ≤ Real.sqrt (hv u) * Real.sqrt (hv v) := by
  calc ‖star u ⬝ᵥ v‖ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
        rw [dotProduct]
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun i _ => by rw [norm_mul, Pi.star_apply, norm_star]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- Overlap of a product vector with an arbitrary one. -/
theorem overlap_le {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (u : A → ℂ) (v : B → ℂ) (M : Matrix A B ℂ) :
    ‖∑ r, ∑ d, star (Matrix.vecMulVec u v r d) * M r d‖ ≤
      Real.sqrt (lamMax M) * Real.sqrt (hs (Matrix.vecMulVec u v)) := by
  have h1 : ∑ r, ∑ d, star (Matrix.vecMulVec u v r d) * M r d = star u ⬝ᵥ (M *ᵥ star v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum,
      star_mul']
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h2 : hs (Matrix.vecMulVec u v) = hv u * hv v := by
    simp only [hs, hv, Matrix.vecMulVec_apply, norm_mul, mul_pow, Finset.sum_mul_sum]
  have h3 := hv_mulVec_le M (star v)
  rw [hv_star] at h3
  rw [h1, h2]
  calc _ ≤ Real.sqrt (hv u) * Real.sqrt (hv (M *ᵥ star v)) := dot_sq_le _ _
    _ ≤ Real.sqrt (hv u) * Real.sqrt (lamMax M * hv v) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h3) (Real.sqrt_nonneg _)
    _ = _ := by
        rw [Real.sqrt_mul (lamMax_nonneg _), Real.sqrt_mul (hv_nonneg _)]; ring

/-- Every feasible value is at most `√(1 - t)`. -/
theorem program_le (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) {c : ℝ}
    (hc : c ∈ program Separable N) : c ≤ Real.sqrt (1 - chanTail N) := by
  rcases le_or_gt c 0 with hc0 | hc0
  · exact hc0.trans (Real.sqrt_nonneg _)
  obtain ⟨Z, Y, hG, ⟨m, a, b, hY⟩, hY1, hT⟩ := hc
  obtain ⟨V, hV⟩ := psd_factor hG
  let P := Fin 2 × D
  let ι := (P ⊕ P) ⊕ Fin m
  let e := Fintype.equivFin ι
  let A₀ : ι → Matrix D (Fin 2) ℂ := Sum.elim
    (fun x => Matrix.of fun d a => star (V x (Sum.inl (a, d)))) (fun _ => 0)
  let B₀ : ι → Matrix D (Fin 2) ℂ := Sum.elim
    (fun x => Matrix.of fun d a => star (V x (Sum.inr (a, d)))) (fun _ => 0)
  let u : ι → Fin 2 → ℂ := Sum.elim (fun _ => 0) a
  let v : ι → D → ℂ := Sum.elim (fun _ => 0) b
  let L₀ : ι → Matrix D (Fin 2) ℂ := fun x => (Matrix.vecMulVec (u x) (v x))ᵀ
  have hJ : N.choi = ∑ x, proj (A₀ x)ᵀ := by
    rw [Fintype.sum_sum_type]
    ext p q
    have := congrFun (congrFun hV (Sum.inl p)) (Sum.inl q)
    rw [Matrix.fromBlocks_apply₁₁] at this
    rw [this]
    simp [A₀, Matrix.mul_apply, Matrix.sum_apply, proj] <;> rfl
  have hYB : Y = ∑ x, proj (B₀ x)ᵀ := by
    rw [Fintype.sum_sum_type]
    ext p q
    have := congrFun (congrFun hV (Sum.inr p)) (Sum.inr q)
    rw [Matrix.fromBlocks_apply₂₂] at this
    rw [this]
    simp [B₀, Matrix.mul_apply, Matrix.sum_apply, proj] <;> rfl
  have hYL : Y = ∑ x, proj (L₀ x)ᵀ := by
    rw [Fintype.sum_sum_type, hY]
    have : ∑ x : P ⊕ P, proj (L₀ (Sum.inl x))ᵀ = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      ext p q; simp [L₀, u, v, proj, Matrix.vecMulVec_apply]
    rw [this, zero_add]; rfl
  have hZ' : ∀ p q, Z p q = ∑ x, A₀ x p.2 p.1 * star (B₀ x q.2 q.1) := fun p q => by
    have := congrFun (congrFun hV (Sum.inl p)) (Sum.inr q)
    rw [Matrix.fromBlocks_apply₁₂] at this
    rw [this, Fintype.sum_sum_type]
    simp [A₀, B₀, Matrix.mul_apply] <;> rfl
  -- align the two factorizations of `Y`
  have hsame : SameFam (fun i => B₀ (e.symm i)) (fun i => L₀ (e.symm i)) := by
    unfold SameFam
    rw [e.symm.sum_comp fun x => proj (B₀ x)ᵀ, e.symm.sum_comp fun x => proj (L₀ x)ᵀ, ← hYB, hYL]
  obtain ⟨U, hU, hBU⟩ := same_length_freedom hsame
  have hU' : Uᴴ * Uᴴᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]; exact mul_eq_one_comm.1 hU
  let K : Fin (Fintype.card ι) → Matrix D (Fin 2) ℂ := fun y =>
    ∑ x, Uᴴ x y • A₀ (e.symm x)
  have hNK : SameFam N.K K := by
    have h1 : SameFam (fun i => A₀ (e.symm i)) K := sameFam_unitary _ hU'
    unfold SameFam at h1 ⊢
    rw [← h1, e.symm.sum_comp fun x => proj (A₀ x)ᵀ, ← hJ, Chan.choi_eq]
  have hZK : ∀ p q, Z p q = ∑ y, K y p.2 p.1 * star (L₀ (e.symm y) q.2 q.1) := fun p q => by
    rw [hZ', ← e.symm.sum_comp]
    have h1 : ∀ i, B₀ (e.symm i) q.2 q.1 = ∑ j, U j i * L₀ (e.symm j) q.2 q.1 := fun i => by
      have := congrFun (congrFun (hBU i) q.2) q.1
      simpa [Matrix.sum_apply] using this
    have h2 : ∀ y, K y p.2 p.1 = ∑ x, star (U y x) * A₀ (e.symm x) p.2 p.1 := fun y => by
      simp [K, Matrix.sum_apply, Matrix.conjTranspose_apply]
    simp only [h1, h2, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hL1 : ∑ y, (L₀ (e.symm y))ᴴ * L₀ (e.symm y) = 1 := by
    rw [e.symm.sum_comp fun x => (L₀ x)ᴴ * L₀ x]
    ext i j
    have h1 := congrFun (congrFun hY1 j) i
    rw [hYL] at h1
    simp only [trB, Matrix.of_apply, Matrix.sum_apply, proj, Matrix.transpose_apply] at h1
    have h2 : (1 : Matrix (Fin 2) (Fin 2) ℂ) i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) j i := by
      simp only [Matrix.one_apply, eq_comm]
    rw [h2, ← h1, Matrix.sum_apply, Finset.sum_comm]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  -- the bound for each pure input
  have key : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, hs X = 1 →
      tailRoof (N.ext (proj X)) ≤ 1 - c ^ 2 := by
    intro X hX
    let lam : Fin (Fintype.card ι) → ℝ := fun y => lamMax (X * (K y)ᵀ)
    let hh : Fin (Fintype.card ι) → ℝ := fun y => hs (X * (L₀ (e.symm y))ᵀ)
    have e1 : N.ext (proj X) = ∑ y, proj (X * (K y)ᵀ) := by rw [ext_proj]; exact hNK.mul X
    have hsum := sum_hs_of_state (ext_isState N (isState_proj hX)) e1
    have h1 : tailRoof (N.ext (proj X)) ≤ 1 - ∑ y, lam y := by
      rw [e1]
      refine (roof_le tail_homog _ hsum).trans (le_of_eq ?_)
      simp only [tail, Finset.sum_sub_distrib, hsum, lam]
    have h2 : ∑ y, hh y = 1 := by rw [← hX]; exact sum_hs_kraus hL1 X
    let S : ℂ := ∑ y, ∑ r, ∑ d, star ((X * (L₀ (e.symm y))ᵀ) r d) * (X * (K y)ᵀ) r d
    have h3 : ‖S‖ ≤ Real.sqrt (∑ y, lam y) := by
      calc ‖S‖ ≤ ∑ y, Real.sqrt (lam y) * Real.sqrt (hh y) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
            have : X * (L₀ (e.symm y))ᵀ =
                Matrix.vecMulVec (X *ᵥ u (e.symm y)) (v (e.symm y)) := by
              ext r d
              simp only [L₀, Matrix.transpose_transpose, Matrix.mul_apply, Matrix.vecMulVec_apply,
                Matrix.mulVec, dotProduct, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ => by ring
            simp only [lam, hh]
            rw [this]; exact overlap_le _ _ _
        _ ≤ Real.sqrt (∑ y, lam y) * Real.sqrt (∑ y, hh y) := by
            refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (le_of_eq ?_)
            simp only [Real.sq_sqrt (lamMax_nonneg _), Real.sq_sqrt (hs_nonneg _), lam, hh]
        _ = _ := by rw [h2, Real.sqrt_one, mul_one]
    have h4 : S = ∑ r, star (star (X r)) ⬝ᵥ (trB Z *ᵥ star (X r)) := by
      have h5 : ∀ r, star (star (X r)) ⬝ᵥ (trB Z *ᵥ star (X r)) =
          ∑ d, ∑ i, ∑ j, X r i * Z (i, d) (j, d) * star (X r j) := fun r => by
        simp only [star_star, dotProduct, Matrix.mulVec, trB, Matrix.of_apply, Pi.star_apply,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
      simp only [h5, hZK]
      simp only [S]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [Matrix.mul_apply, Matrix.transpose_apply, star_sum, star_mul', star_add,
        Finset.sum_mul_sum,
        Finset.mul_sum, Finset.sum_mul, Fin.sum_univ_two, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have h6 : ∀ w : Fin 2 → ℂ, c * hv w ≤ (star w ⬝ᵥ (trB Z *ᵥ w)).re := fun w => by
      have h7 := hT.dotProduct_mulVec_nonneg w
      have h8 : star w ⬝ᵥ ((trB Z)ᴴ *ᵥ w) = star (star w ⬝ᵥ (trB Z *ᵥ w)) := by
        rw [Matrix.star_dotProduct, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
          ← Matrix.dotProduct_mulVec]
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.smul_mulVec,
        dotProduct_smul, dotProduct_smul, Matrix.add_mulVec, dotProduct_add, h8,
        Matrix.one_mulVec, star_dot_self] at h7
      have h9 := (Complex.le_def.1 h7).1
      have h10 : ((1 / 2 : ℂ) • (star w ⬝ᵥ (trB Z *ᵥ w) + star (star w ⬝ᵥ (trB Z *ᵥ w))) -
          (c : ℂ) • ((hv w : ℝ) : ℂ)).re = (star w ⬝ᵥ (trB Z *ᵥ w)).re - c * hv w := by
        rw [RCLike.star_def, Complex.add_conj, smul_eq_mul, smul_eq_mul]
        have : (1 / 2 : ℂ) * ((2 * (star w ⬝ᵥ (trB Z *ᵥ w)).re : ℝ) : ℂ) - (c : ℂ) * (hv w : ℂ) =
            (((star w ⬝ᵥ (trB Z *ᵥ w)).re - c * hv w : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.ofReal_re]
      rw [h10, Complex.zero_re] at h9
      linarith
    have h11 : c ≤ S.re := by
      rw [h4, Complex.re_sum]
      calc c = ∑ r, c * hv (star (X r)) := by
            rw [← Finset.mul_sum]
            have : ∑ r, hv (star (X r)) = hs X := by simp [hv, hs]
            rw [this, hX, mul_one]
        _ ≤ _ := Finset.sum_le_sum fun r _ => h6 _
    have h12 : c ≤ Real.sqrt (∑ y, lam y) := h11.trans ((Complex.re_le_norm S).trans h3)
    have h13 : c ^ 2 ≤ ∑ y, lam y :=
      (Real.le_sqrt' hc0).1 h12
    linarith
  have hs0 : 0 ≤ 1 - c ^ 2 := (roof_nonneg tail_homog _).trans
    (key (stdRes 0) (hs_stdRes le_rfl zero_le_one))
  refine (Real.le_sqrt' hc0).2 ?_
  have : chanTail N ≤ 1 - c ^ 2 := by
    rcases le_total (1 - c ^ 2) (1 / 2) with h | h
    · exact chanTail_le (mem_effSet_of_forall_le hD N hs0 h key)
    · exact (chanTail_le_half hD N).trans h
  linarith

/-- **Theorem 2.** Separable-cone formula, with the maximum attained. -/
theorem conic_formula (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) :
    IsGreatest (program Separable N) (Real.sqrt (1 - chanTail N)) :=
  ⟨sqrt_mem_program hD N, fun _ h => program_le hD N h⟩

/-- **Theorem 2, part 2.** For every output dimension the semidefinite relaxation bounds
`√(1 - t)` from above, hence the tail and the cost from below. -/
theorem ppt_relaxation (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) {u : ℝ}
    (hu : u ∈ upperBounds (program PPT N)) :
    Real.sqrt (1 - chanTail N) ≤ u ∧ 1 - u ^ 2 ≤ chanTail N := by
  obtain ⟨Z, Y, h1, h2, h3, h4⟩ := sqrt_mem_program hD N
  have h : Real.sqrt (1 - chanTail N) ≤ u := hu ⟨Z, Y, h1, separable_ppt h2, h3, h4⟩
  refine ⟨h, ?_⟩
  have h5 : 0 ≤ 1 - chanTail N := by linarith [chanTail_le_half hD N]
  have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt h5] at this
  linarith

/-- **Theorem 2, part 1.** For output dimension two or three the semidefinite program is exact,
given the published criterion `PPTSuffices` (which the source proves for `|D| ≤ 3`). -/
theorem ppt_exact (hD : 2 ≤ Fintype.card D) (hH : PPTSuffices D) (N : Chan (Fin 2) D) :
    IsGreatest (program PPT N) (Real.sqrt (1 - chanTail N)) := by
  have : program PPT N = program Separable N := by
    ext c
    constructor
    · rintro ⟨Z, Y, h1, h2, h3, h4⟩; exact ⟨Z, Y, h1, hH Y h2.1 h2.2, h3, h4⟩
    · rintro ⟨Z, Y, h1, h2, h3, h4⟩; exact ⟨Z, Y, h1, separable_ppt h2, h3, h4⟩
  rw [this]; exact conic_formula hD N

end InfoTheory.PaperProofs.QubitLocc
