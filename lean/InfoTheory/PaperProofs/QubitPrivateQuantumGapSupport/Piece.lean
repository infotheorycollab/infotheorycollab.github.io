import InfoTheory.PaperProofs.QubitPrivateQuantumGapSupport.CoverTensor
import InfoTheory.PaperProofs.SuperactivationQubitChannelsSupport.FilterMargin

/-! State-level degradable extensions with a cost, closed under sums and scaling. -/

noncomputable section
namespace InfoTheory.PaperProofs.QubitPrivateQuantumGap
open Matrix InfoTheory.PaperProofs.SuperactivationQubitChannels
open scoped Matrix ComplexOrder ComplexConjugate Kronecker

variable {B E F G R X : Type} [Fintype B] [Fintype E] [Fintype F] [Fintype G] [Fintype R]
  [Fintype X] [DecidableEq B] [DecidableEq E] [DecidableEq F] [DecidableEq G] [DecidableEq R]
  [DecidableEq X]

/-- `J` has a purified degradable extension of coherent information at most `c`. -/
def Piece (J : Op (R × B)) (c : ℝ) : Prop :=
  ∃ (F E : Type) (_ : Fintype F) (_ : DecidableEq F) (_ : Nonempty F)
    (_ : Fintype E) (_ : DecidableEq E) (_ : Nonempty E) (Z : Matrix ((B × F) × E) R ℂ),
    Degr Z ∧ jointR (dropF Z) = J ∧ coh Z ≤ c

lemma Piece.mk [Nonempty F] [Nonempty E] {J : Op (R × B)} {c : ℝ} (Z : Matrix ((B × F) × E) R ℂ)
    (hD : Degr Z) (hJ : jointR (dropF Z) = J) (hc : coh Z ≤ c) : Piece J c :=
  ⟨F, E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Z, hD, hJ, hc⟩

lemma Piece.mono {J : Op (R × B)} {c d : ℝ} (h : Piece J c) (hcd : c ≤ d) : Piece J d := by
  obtain ⟨F, E, _, _, _, _, _, _, Z, hD, hJ, hc⟩ := h
  exact .mk Z hD hJ (hc.trans hcd)

lemma Piece.cost_nonneg {J : Op (R × B)} {c : ℝ} (h : Piece J c) : 0 ≤ c := by
  obtain ⟨F, E, _, _, _, _, _, _, Z, hD, hJ, hc⟩ := h
  exact hD.coh_nonneg.trans hc

lemma Piece.scale {J : Op (R × B)} {c t : ℝ} (h : Piece J c) (ht : 0 ≤ t) :
    Piece ((t:ℂ) • J) (t * c) := by
  obtain ⟨F, E, _, _, _, _, _, _, Z, hD, hJ, hc⟩ := h
  have hn : Complex.normSq ((Real.sqrt t : ℝ) : ℂ) = t := by
    rw [Complex.normSq_ofReal, Real.mul_self_sqrt ht]
  refine .mk (((Real.sqrt t : ℝ) : ℂ) • Z) ?_ ?_ ?_
  · have := hD.mul (((Real.sqrt t : ℝ) : ℂ) • (1 : Op R))
    simpa using this
  · rw [← hJ]
    ext i j
    simp only [jointR, dropF, Matrix.of_apply, Matrix.smul_apply, Matrix.submatrix_apply,
      smul_eq_mul, map_mul, Complex.conj_ofReal, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    have hh : ((Real.sqrt t : ℝ) : ℂ) * ((Real.sqrt t : ℝ) : ℂ) = (t:ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht]
    rw [← hh]; ring
  · rw [coh_scale, hn]
    exact mul_le_mul_of_nonneg_left hc ht

/-- Block sum of two pieces, with orthogonal flags on both sides. -/
def glue {F₁ F₂ E₁ E₂ : Type} (Z : Matrix ((B × F₁) × E₁) R ℂ) (W : Matrix ((B × F₂) × E₂) R ℂ) :
    Matrix ((B × (F₁ ⊕ F₂)) × (E₁ ⊕ E₂)) R ℂ :=
  Matrix.of fun i r => match i with
    | ((b, Sum.inl f), Sum.inl e) => Z ((b,f),e) r
    | ((b, Sum.inr f), Sum.inr e) => W ((b,f),e) r
    | _ => 0

def glueD {F₁ F₂ E₁ E₂ G₁ G₂ : Type} [Fintype F₁] [Fintype F₂] [Fintype E₁] [Fintype E₂]
    [Fintype G₁] [Fintype G₂] [DecidableEq F₁] [DecidableEq F₂]
    (D : Chan (B × F₁) E₁ G₁) (P : Chan (B × F₂) E₂ G₂) :
    Chan (B × (F₁ ⊕ F₂)) (E₁ ⊕ E₂) (G₁ ⊕ G₂) where
  V := Matrix.of fun i x => match i, x with
    | (Sum.inl e, Sum.inl g), (b, Sum.inl f) => D.V (e,g) (b,f)
    | (Sum.inr e, Sum.inr g), (b, Sum.inr f) => P.V (e,g) (b,f)
    | _, _ => 0
  iso := by
    ext ⟨b,f⟩ ⟨c,g⟩
    rcases f with f | f <;> rcases g with g | g
    · have h := congrFun (congrFun D.iso (b,f)) (c,g)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type] at h
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] at h ⊢
      exact h
    · simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    · simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    · have h := congrFun (congrFun P.iso (b,f)) (c,g)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type] at h
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply] at h ⊢
      exact h

omit [Fintype E] [DecidableEq E] [DecidableEq R] in
lemma quad (Z : Matrix E R ℂ) (σ : Op R) (i j : E) :
    (Z * σ * Zᴴ) i j = ∑ s, ∑ r, Z i r * σ r s * star (Z j s) := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.conjTranspose_apply]

section Glue
variable {F₁ F₂ E₁ E₂ G₁ G₂ : Type} [Fintype F₁] [Fintype F₂] [Fintype E₁] [Fintype E₂]
    [Fintype G₁] [Fintype G₂] [DecidableEq F₁] [DecidableEq F₂]
    (Z : Matrix ((B × F₁) × E₁) R ℂ) (W : Matrix ((B × F₂) × E₂) R ℂ) (σ : Op R)

def blockB (S₁ : Op (B × F₁)) (T : Op (B × F₂)) : Op (B × (F₁ ⊕ F₂)) :=
  Matrix.of fun i j => match i, j with
      | (b, Sum.inl f), (c, Sum.inl g) => S₁ (b,f) (c,g)
      | (b, Sum.inr f), (c, Sum.inr g) => T (b,f) (c,g)
      | _, _ => 0

lemma glue_ll (b : B) (f) (e) (r : R) : glue Z W ((b,Sum.inl f),Sum.inl e) r = Z ((b,f),e) r := rfl
lemma glue_lr (b : B) (f) (e) (r : R) : glue Z W ((b,Sum.inl f),Sum.inr e) r = 0 := rfl
lemma glue_rl (b : B) (f) (e) (r : R) : glue Z W ((b,Sum.inr f),Sum.inl e) r = 0 := rfl
lemma glue_rr (b : B) (f) (e) (r : R) : glue Z W ((b,Sum.inr f),Sum.inr e) r = W ((b,f),e) r := rfl
lemma blockB_ll (S₁ : Op (B × F₁)) (T : Op (B × F₂)) (b c : B) (f) (g) :
    blockB S₁ T (b,Sum.inl f) (c,Sum.inl g) = S₁ (b,f) (c,g) := rfl
lemma blockB_lr (S₁ : Op (B × F₁)) (T : Op (B × F₂)) (b c : B) (f) (g) :
    blockB S₁ T (b,Sum.inl f) (c,Sum.inr g) = 0 := rfl
lemma blockB_rl (S₁ : Op (B × F₁)) (T : Op (B × F₂)) (b c : B) (f) (g) :
    blockB S₁ T (b,Sum.inr f) (c,Sum.inl g) = 0 := rfl
lemma blockB_rr (S₁ : Op (B × F₁)) (T : Op (B × F₂)) (b c : B) (f) (g) :
    blockB S₁ T (b,Sum.inr f) (c,Sum.inr g) = T (b,f) (c,g) := rfl
lemma glueD_lll (D : Chan (B × F₁) E₁ G₁) (P : Chan (B × F₂) E₂ G₂) (b : B) (e) (g) (f) :
    (glueD D P).V (Sum.inl e,Sum.inl g) (b,Sum.inl f) = D.V (e,g) (b,f) := rfl
lemma glueD_llr (D : Chan (B × F₁) E₁ G₁) (P : Chan (B × F₂) E₂ G₂) (b : B) (e) (g) (f) :
    (glueD D P).V (Sum.inl e,Sum.inl g) (b,Sum.inr f) = 0 := rfl
lemma glueD_lrl (D : Chan (B × F₁) E₁ G₁) (P : Chan (B × F₂) E₂ G₂) (b : B) (e) (g) (f) :
    (glueD D P).V (Sum.inl e,Sum.inr g) (b,Sum.inl f) = 0 := rfl
lemma glueD_lrr (D : Chan (B × F₁) E₁ G₁) (P : Chan (B × F₂) E₂ G₂) (b : B) (e) (g) (f) :
    (glueD D P).V (Sum.inl e,Sum.inr g) (b,Sum.inr f) = 0 := rfl
lemma glueD_rll (D : Chan (B × F₁) E₁ G₁) (P : Chan (B × F₂) E₂ G₂) (b : B) (e) (g) (f) :
    (glueD D P).V (Sum.inr e,Sum.inl g) (b,Sum.inl f) = 0 := rfl
lemma glueD_rlr (D : Chan (B × F₁) E₁ G₁) (P : Chan (B × F₂) E₂ G₂) (b : B) (e) (g) (f) :
    (glueD D P).V (Sum.inr e,Sum.inl g) (b,Sum.inr f) = 0 := rfl
lemma glueD_rrl (D : Chan (B × F₁) E₁ G₁) (P : Chan (B × F₂) E₂ G₂) (b : B) (e) (g) (f) :
    (glueD D P).V (Sum.inr e,Sum.inr g) (b,Sum.inl f) = 0 := rfl
lemma glueD_rrr (D : Chan (B × F₁) E₁ G₁) (P : Chan (B × F₂) E₂ G₂) (b : B) (e) (g) (f) :
    (glueD D P).V (Sum.inr e,Sum.inr g) (b,Sum.inr f) = P.V (e,g) (b,f) := rfl

omit [DecidableEq B] [DecidableEq R] [Fintype F₁] [Fintype F₂] [DecidableEq F₁] [DecidableEq F₂] [Fintype B] in
lemma glue_trR : trR (glue Z W * σ * (glue Z W)ᴴ) =
    blockB (trR (Z * σ * Zᴴ)) (trR (W * σ * Wᴴ)) := by
  ext ⟨b,f⟩ ⟨c,g⟩
  rcases f with f | f <;> rcases g with g | g <;>
    simp only [trR, Matrix.of_apply, quad, Fintype.sum_sum_type, glue_ll, glue_lr, glue_rl, glue_rr,
      blockB_ll, blockB_lr, blockB_rl, blockB_rr, star_zero, mul_zero,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add]

omit [DecidableEq B] [DecidableEq R] [DecidableEq F₁] [DecidableEq F₂] [Fintype E₁] [Fintype E₂] in
lemma glue_trL : trL (glue Z W * σ * (glue Z W)ᴴ) =
    Matrix.fromBlocks (trL (Z * σ * Zᴴ)) 0 0 (trL (W * σ * Wᴴ)) := by
  ext e f
  rcases e with e | e <;> rcases f with f | f <;>
    simp only [trL, Matrix.of_apply, quad, Fintype.sum_sum_type, Fintype.sum_prod_type, glue_ll, glue_lr, glue_rl, glue_rr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, star_zero, mul_zero, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add]

lemma glueD_out (D : Chan (B × F₁) E₁ G₁) (P : Chan (B × F₂) E₂ G₂)
    (S₁ : Op (B × F₁)) (T : Op (B × F₂)) :
    (glueD D P).out (blockB S₁ T) = Matrix.fromBlocks (D.out S₁) 0 0 (P.out T) := by
  ext e f
  rcases e with e | e <;> rcases f with f | f <;>
    simp only [Chan.out, trR, Matrix.of_apply, quad, Fintype.sum_sum_type, Fintype.sum_prod_type,
      glueD_lll, glueD_llr, glueD_lrl, glueD_lrr, glueD_rll, glueD_rlr, glueD_rrl, glueD_rrr,
      blockB_ll, blockB_lr, blockB_rl, blockB_rr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, star_zero, mul_zero, Matrix.zero_apply,
      zero_mul, Finset.sum_const_zero, add_zero, zero_add]
end Glue

theorem Piece.add {J K : Op (R × B)} {c d : ℝ} (h : Piece J c) (k : Piece K d) :
    Piece (J + K) (c + d) := by
  obtain ⟨F₁, E₁, _, _, _, _, _, _, Z, ⟨G₁, _, _, D, hD⟩, hJ, hc⟩ := h
  obtain ⟨F₂, E₂, _, _, _, _, _, _, W, ⟨G₂, _, _, P, hP⟩, hK, kc⟩ := k
  refine .mk (glue Z W) ⟨G₁ ⊕ G₂, inferInstance, inferInstance, glueD D P, fun σ => ?_⟩ ?_ ?_
  · rw [glue_trR, glue_trL, glueD_out, hD, hP]
  · rw [← hJ, ← hK]
    ext ⟨r,b⟩ ⟨s,c⟩
    simp [jointR, dropF, glue, Fintype.sum_prod_type]
  · let P₁ : Matrix (B × (F₁ ⊕ F₂)) (B × F₁) ℂ := basisMap (Prod.map id Sum.inl)
    let P₂ : Matrix (B × (F₁ ⊕ F₂)) (B × F₂) ℂ := basisMap (Prod.map id Sum.inr)
    let Q₁ : Matrix (E₁ ⊕ E₂) E₁ ℂ := basisMap Sum.inl
    let Q₂ : Matrix (E₁ ⊕ E₂) E₂ ℂ := basisMap Sum.inr
    have i₁ : Function.Injective (Prod.map id Sum.inl : B × F₁ → B × (F₁ ⊕ F₂)) :=
      Function.injective_id.prodMap Sum.inl_injective
    have i₂ : Function.Injective (Prod.map id Sum.inr : B × F₂ → B × (F₁ ⊕ F₂)) :=
      Function.injective_id.prodMap Sum.inr_injective
    have hsum : glue Z W = (P₁ ⊗ₖ Q₁) * Z + (P₂ ⊗ₖ Q₂) * W := by
      ext ⟨⟨b,f⟩,e⟩ r
      rcases f with f | f <;> rcases e with e | e <;>
        simp [glue, P₁, P₂, Q₁, Q₂, basisMap, Matrix.mul_apply, Fintype.sum_prod_type,
          kroneckerMap_apply, ite_and]
    have hap : Apart ((P₁ ⊗ₖ Q₁) * Z) ((P₂ ⊗ₖ Q₂) * W) := by
      rintro ⟨⟨b,f⟩,e⟩ ⟨⟨b',f'⟩,e'⟩ r s hu hv
      rcases f with f | f <;> rcases e with e | e <;> rcases f' with f' | f' <;>
        rcases e' with e' | e' <;>
        simp_all [P₁, P₂, Q₁, Q₂, basisMap, Matrix.mul_apply, Fintype.sum_prod_type,
          kroneckerMap_apply, ite_and]
    rw [hsum, hap.coh_add, coh_local _ (basisMap_iso i₁) (basisMap_iso Sum.inl_injective),
      coh_local _ (basisMap_iso i₂) (basisMap_iso Sum.inr_injective)]
    exact add_le_add hc kc

lemma Piece.sum {J : Type} [DecidableEq J] {T : J → Op (R × B)} {c : J → ℝ} (s : Finset J)
    (hs : s.Nonempty) (h : ∀ j ∈ s, Piece (T j) (c j)) : Piece (∑ j ∈ s, T j) (∑ j ∈ s, c j) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h a (by simp)
  | cons a s ha hs ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    exact (h a (by simp)).add (ih fun j hj => h j (by simp [hj]))

/-- A piece for `J = jointR (N.V * M)` with `M` invertible gives a cover of the channel. -/
theorem Piece.cover {N : Chan X B E} {M : Op X} (hM : IsUnit M.det) {c : ℝ}
    (h : Piece (jointR (N.V * M)) c) : Bd N (M * Mᴴ) c := by
  obtain ⟨F, E', _, _, _, _, _, _, Z, hD, hJ, hc⟩ := h
  have hMi : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
  have hiM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM
  have hZN (σ : Op X) : trR (trR (Z * σ * Zᴴ)) = trR (N.V * M * σ * (N.V * M)ᴴ) := by
    rw [← dropF_trR]
    have hlin {W : Type} [Fintype W] (V : Matrix (B × W) X ℂ) (b b' : B) :
        trR (V * σ * Vᴴ) b b' = ∑ r, ∑ s, σ r s * jointR V (r,b) (s,b') := by
      simp only [trR, jointR, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Finset.mul_sum, Finset.sum_mul, Complex.star_def]
      rw [Finset.sum_comm]
      rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset W))]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun e _ => ?_
      ring
    ext b b'
    rw [hlin, hlin, hJ]
  have htr (σ : Op X) : (Z * σ * Zᴴ).trace = (M * σ * Mᴴ).trace := by
    rw [← trace_trR, ← trace_trR, hZN, trace_trR]
    have hs : N.V * M * σ * (N.V * M)ᴴ = N.V * (M * σ * Mᴴ) * N.Vᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hs, trace_mul_cycle, N.iso, Matrix.one_mul]
  have hZZ : Zᴴ * Z = Mᴴ * M := by
    ext i j
    have h1 := htr (Matrix.single j i 1)
    rw [trace_mul_cycle Z, trace_mul_cycle M] at h1
    simpa [Matrix.trace_mul_single] using h1
  let H : Chan X (B × F) E' := ⟨Z * M⁻¹, by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Zᴴ, hZZ,
      Matrix.mul_assoc, hMi, Matrix.mul_one, ← Matrix.conjTranspose_mul, hMi,
      Matrix.conjTranspose_one]⟩
  refine ⟨F, E', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, H,
    hD.mul _, fun σ => ?_, ?_⟩
  · have hs : Z * M⁻¹ * σ * (Z * M⁻¹)ᴴ = Z * (M⁻¹ * σ * (M⁻¹)ᴴ) * Zᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    change trR (trR (Z * M⁻¹ * σ * (Z * M⁻¹)ᴴ)) = _
    rw [hs, hZN]
    have ht : N.V * M * (M⁻¹ * σ * (M⁻¹)ᴴ) * (N.V * M)ᴴ =
        N.V * ((M * M⁻¹) * σ * (M * M⁻¹)ᴴ) * N.Vᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [ht, hMi, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    rfl
  · rw [Chan.coherent]
    change coh (Z * M⁻¹ * M) ≤ c
    rw [Matrix.mul_assoc, hiM, Matrix.mul_one]
    exact hc

end InfoTheory.PaperProofs.QubitPrivateQuantumGap
