import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.CZdBounds
import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.SepCollapse

/-! Finite phase protocols for Schmidt rank two.
A Toeplitz certificate consists of three positive semidefinite coefficient matrices.
Their sum has zero sums on noncentral diagonals and trace c. The signed difference
of the first two matrices specifies the central and first off-diagonal moments. -/

open scoped BigOperators Matrix ComplexOrder
namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {n N : ℕ}

def LagIdentity (S : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) : Prop :=
  ∀ k : ℤ, (∑ i : Fin n, ∑ j : Fin n, if (i.val : ℤ) - j.val = k then S i j else 0) =
    if k = 0 then (c : ℂ) else 0

lemma LagIdentity.test {S : Matrix (Fin n) (Fin n) ℂ} {c : ℝ}
    (h : LagIdentity S c) (f : ℤ → ℂ) :
    ∑ i, ∑ j, S i j * f ((i.val : ℤ) - j.val) = (c : ℂ) * f 0 := by
  let T := Finset.Icc (-(n : ℤ)) n
  have hh : ∀ i j : Fin n, S i j * f ((i.val : ℤ) - j.val) =
      ∑ k ∈ T, (if (i.val : ℤ) - j.val = k then S i j else 0) * f k := by
    intro i j
    have hk : (i.val : ℤ) - j.val ∈ T := Finset.mem_Icc.mpr (by constructor <;> omega)
    simp [ite_mul,hk]
  simp_rw [hh]
  rw [show (∑ i : Fin n, ∑ j : Fin n, ∑ k ∈ T, (if (i.val : ℤ) - j.val = k then S i j else 0) * f k) =
      ∑ k ∈ T, (∑ i : Fin n, ∑ j : Fin n, if (i.val : ℤ) - j.val = k then S i j else 0) * f k by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm (s := T)]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
  have h0 : (0 : ℤ) ∈ T := Finset.mem_Icc.mpr (by constructor <;> omega)
  unfold LagIdentity at h; simp_rw [h]
  simp [ite_mul,h0]

def coefficientChoi (W : Fin n → Matrix β β ℂ) (S : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (β × β) (β × β) ℂ :=
  let A := Matrix.of fun x i => krausVec (W i) x
  A * S * Aᴴ

omit [Fintype β] [DecidableEq β] in
lemma coefficientChoi_apply (W : Fin n → Matrix β β ℂ) (S : Matrix (Fin n) (Fin n) ℂ)
    (x y : β × β) :
    coefficientChoi W S x y =
      ∑ i, ∑ j, S i j * (krausVec (W i) x * star (krausVec (W j) y)) := by
  simp only [coefficientChoi, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

private lemma coefficient_tp (W : Fin n → Matrix β β ℂ) {S : Matrix (Fin n) (Fin n) ℂ}
    {c : ℝ} (hs : LagIdentity S c) (L : ℤ → Matrix β β ℂ) (hl : L 0 = 1)
    (hw : ∀ i j, (W j)ᴴ * W i = L ((i.val : ℤ) - j.val)) :
    partialTraceOut (coefficientChoi W S) = (c : ℂ) • 1 := by
  ext a b
  have h : partialTraceOut (coefficientChoi W S) a b =
      ∑ i, ∑ j, S i j * (((W j)ᴴ * W i) b a) := by
    simp only [partialTraceOut, Matrix.of_apply, coefficientChoi_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, krausVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [h]
  simp_rw [hw]
  rw [hs.test (fun k => L k b a), hl]
  simp [Matrix.one_apply,eq_comm]

private lemma signed_phase_atom (A : Matrix α α ℂ) (ha : IsUnitary A)
    (W : Fin n → Matrix β β ℂ) (P Q T : Matrix (Fin n) (Fin n) ℂ)
    (hp : P.PosSemidef) (hq : Q.PosSemidef) (ht : T.PosSemidef)
    {c : ℝ} (hc : 0 < c) (hs : LagIdentity (P + Q + T) c)
    (L : ℤ → Matrix β β ℂ) (hl : L 0 = 1)
    (hw : ∀ i j, (W j)ᴴ * W i = L ((i.val : ℤ) - j.val)) :
    IsSignedLO (kron (krausChoi A) (((c⁻¹ : ℝ) : ℂ) • coefficientChoi W (P-Q))) := by
  let B := fun S => ((c⁻¹ : ℝ) : ℂ) • coefficientChoi W S
  have hb : ∀ S, S.PosSemidef → (B S).PosSemidef := by
    intro S h
    exact (posSemidef_mul_conj h _).smul (Complex.zero_le_real.mpr (by positivity))
  refine ⟨1,3,fun _ => krausChoi A, ![B P,B Q,B T],fun _ => ![1,-1,0],
    fun _ => krausChoi_posSemidef _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.sum_unique,partialTraceOut_krausChoi,ha,Matrix.transpose_one]
  · intro i; fin_cases i
    · exact hb P hp
    · exact hb Q hq
    · exact hb T ht
  · have he : ∑ i : Fin 3, ![B P,B Q,B T] i = B (P+Q+T) := by
      simp [Fin.sum_univ_succ,B,coefficientChoi,Matrix.mul_add,Matrix.add_mul,smul_add,add_assoc]
    rw [he,show partialTraceOut (B (P+Q+T)) =
        ((c⁻¹ : ℝ) : ℂ) • partialTraceOut (coefficientChoi W (P+Q+T)) by
          ext i j; simp [partialTraceOut,B,Finset.mul_sum],
        coefficient_tp W hs L hl hw, smul_smul, ← Complex.ofReal_mul,
        inv_mul_cancel₀ hc.ne', Complex.ofReal_one,one_smul]
  · intro i j; fin_cases j <;> norm_num
  · ext i j
    simp [Fin.sum_univ_succ,B,coefficientChoi,Matrix.mul_sub,Matrix.sub_mul,kron]
    ring

/-- The Fourier modes are centered at m and m+1. -/
noncomputable def laurentModes (V : Fin 2 → Matrix.unitaryGroup β ℂ) (m : ℕ) (i : Fin n) :
    Matrix β β ℂ :=
  (V 0 * ((V 0)⁻¹ * V 1) ^ ((i.val : ℤ) - m) : Matrix.unitaryGroup β ℂ).val

variable [NeZero N]

noncomputable def phaseModes (W : Fin n → Matrix β β ℂ) (x : ZMod N) (i : Fin n) :
    Matrix β β ℂ := charZMod N (i.val : ZMod N) x • W i

private lemma laurent_tp (V : Fin 2 → Matrix.unitaryGroup β ℂ) (m : ℕ) (x : ZMod N) :
    ∃ L : ℤ → Matrix β β ℂ, L 0 = 1 ∧ ∀ i j : Fin n,
      (phaseModes (laurentModes V m) x j)ᴴ * phaseModes (laurentModes V m) x i =
        L ((i.val : ℤ) - j.val) := by
  let G := (V 0)⁻¹ * V 1
  refine ⟨fun k => charZMod N (k : ZMod N) x • (G ^ k).val, ?_, ?_⟩
  · simp [charZMod_zero]
  intro i j
  have h : (laurentModes V m j)ᴴ * laurentModes V m i =
      (G ^ ((i.val : ℤ) - j.val)).val := by
    have e : (V 0 * G ^ ((j.val : ℤ) - m))⁻¹ * (V 0 * G ^ ((i.val : ℤ) - m)) =
        G ^ ((i.val : ℤ) - j.val) := by
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← zpow_neg, ← zpow_add]
      congr 1; omega
    exact congrArg Subtype.val e
  rw [phaseModes, phaseModes, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, h, ← charZMod_neg, ← charZMod_mul]
  simp only [Int.cast_add, Int.cast_neg, Int.cast_natCast, sub_eq_add_neg, add_comm]

noncomputable def phaseControl (P : Fin 2 → Matrix α α ℂ) (x : ZMod N) : Matrix α α ℂ :=
  ∑ a : Fin 2, star (charZMod N (a.val : ZMod N) x) • P a

private lemma phase_unitary (P : Fin 2 → Matrix α α ℂ) (hp : IsOrthogonalProjectors P)
    (x : ZMod N) : IsUnitary (phaseControl P x) := by
  unfold IsUnitary phaseControl
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul, ← hp.2.2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Finset.sum_eq_single i]
  · rw [Matrix.conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul,
      (hp.1 i).eq, hp.2.1, ite_eq_left rfl, smul_smul, ← charZMod_neg, ← charZMod_mul,
      add_neg_cancel, charZMod_zero, one_smul]
  · intro j _ hj
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, (hp.1 i).eq,
      hp.2.1, ite_eq_right (Ne.symm hj), smul_zero, smul_zero]
  · simp

/-- The first signed instrument selects a control projector and an independent fair target. -/
noncomputable def diagAtom (P : Fin 2 → Matrix α α ℂ) (V : Fin 2 → Matrix β β ℂ) :=
  ∑ i, ∑ j, (if i = j then (1 : ℂ) else -1) •
    kron (krausChoi (P i)) (((2 : ℂ)⁻¹) • krausChoi (V j))

private lemma diagAtom_signed (P : Fin 2 → Matrix α α ℂ) (V : Fin 2 → Matrix β β ℂ)
    (hp : IsOrthogonalProjectors P) (hv : ∀ i, IsUnitary (V i)) :
    IsSignedLO (diagAtom P V) := by
  refine ⟨2,2,fun i => krausChoi (P i),fun i => (2 : ℂ)⁻¹ • krausChoi (V i),
    fun i j => if i = j then 1 else -1,fun _ => krausChoi_posSemidef _,?_,
    fun i => (krausChoi_posSemidef _).smul (by simp),?_,?_,?_⟩
  · rw [partialTraceOut_sum]
    have h : ∀ i, partialTraceOut (krausChoi (P i)) = (P i)ᵀ := by
      intro i
      rw [partialTraceOut_krausChoi,(hp.1 i).eq,hp.2.1,ite_eq_left rfl]
    simp_rw [h]
    rw [← Matrix.transpose_sum,hp.2.2,Matrix.transpose_one]
  · rw [partialTraceOut_sum]
    have h : ∀ i, partialTraceOut ((2 : ℂ)⁻¹ • krausChoi (V i)) =
        (2 : ℂ)⁻¹ • (1 : Matrix β β ℂ) := by
      intro i
      rw [show partialTraceOut ((2 : ℂ)⁻¹ • krausChoi (V i)) =
          (2 : ℂ)⁻¹ • partialTraceOut (krausChoi (V i)) by
            ext a b; simp [partialTraceOut,Finset.mul_sum],
          partialTraceOut_krausChoi,hv i,Matrix.transpose_one]
    simp_rw [h]
    rw [Fin.sum_univ_two, ← add_smul]
    norm_num
  · intro i j; by_cases h : i = j <;> norm_num [h]
  · simp [diagAtom, apply_ite Complex.ofReal]

/-- A finite coefficient test. The cases i=j and |i-j|=1 are the only ones
seen when N>n. This also tests that there is no wrap-around at the endpoints. -/
def SignedMoments (N : ℕ) [NeZero N] (D : Matrix (Fin n) (Fin n) ℂ) (p : Fin 2 → Fin n) : Prop :=
  ∀ a b : Fin 2, ∀ i j : Fin n,
    (if (i.val : ZMod N) + b.val = (j.val : ZMod N) + a.val then D i j else 0) =
      if a = b then
        (if i = p 0 ∧ j = p 0 then (1 : ℂ)/4 else 0) +
        (if i = p 1 ∧ j = p 1 then (1 : ℂ)/4 else 0)
      else if i = p a ∧ j = p b then (1 : ℂ)/2 else 0

private lemma phase_orth (a b : Fin 2) (i j : Fin n) (t : ℂ) :
    (∑ x : ZMod N, (star (charZMod N a.val x) * charZMod N b.val x) *
      (charZMod N i.val x * star (charZMod N j.val x)) * t) =
        (N : ℂ) * (if (i.val : ZMod N) + b.val = (j.val : ZMod N) + a.val then t else 0) := by
  simp_rw [← charZMod_neg, ← charZMod_mul]
  rw [← Finset.sum_mul, charZMod_orth, ZMod.card]
  have h : -(a.val : ZMod N) + b.val + ((i.val : ZMod N) + -j.val) =
      ((i.val : ZMod N) + b.val) - ((j.val : ZMod N) + a.val) := by abel
  simp only [h, sub_eq_zero]
  split <;> simp

private lemma moment_eval {D : Matrix (Fin n) (Fin n) ℂ} {p : Fin 2 → Fin n}
    (hm : SignedMoments N D p) (a b : Fin 2) (g : Fin n → Fin n → ℂ) :
    (∑ x : ZMod N, (star (charZMod N a.val x) * charZMod N b.val x) *
      ∑ i : Fin n, ∑ j : Fin n, D i j *
        (charZMod N i.val x * star (charZMod N j.val x)) * g i j) =
      (N : ℂ) * (if a = b then (g (p 0) (p 0) + g (p 1) (p 1))/4 else g (p a) (p b)/2) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have eq : ∀ i, (∑ x : ZMod N, ∑ j : Fin n,
      star (charZMod N a.val x) * charZMod N b.val x *
        (D i j * (charZMod N i.val x * star (charZMod N j.val x)) * g i j)) =
      (N : ℂ) * ∑ j : Fin n,
        (if a = b then
          (if i = p 0 ∧ j = p 0 then (1 : ℂ)/4 else 0) +
          (if i = p 1 ∧ j = p 1 then (1 : ℂ)/4 else 0)
         else if i = p a ∧ j = p b then (1 : ℂ)/2 else 0) * g i j := by
    intro i
    rw [Finset.sum_comm,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hm a b i j, ite_mul, zero_mul]
    apply Eq.trans _ (phase_orth a b i j (D i j * g i j))
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  simp_rw [eq]
  rw [← Finset.mul_sum]
  split <;> simp [add_mul, ite_mul, ite_and, Finset.sum_add_distrib, Finset.sum_ite_irrel]
  <;> ring_nf <;> simp

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private lemma atom_moment {D : Matrix (Fin n) (Fin n) ℂ} {p : Fin 2 → Fin n}
    (hm : SignedMoments N D p) (W : Fin n → Matrix β β ℂ)
    (P : Fin 2 → Matrix α α ℂ) (a b : Fin 2)
    (i j : α × α) (k l : β × β) :
    (∑ x : ZMod N, ((star (charZMod N a.val x) * krausVec (P a) i) *
      star (star (charZMod N b.val x) * krausVec (P b) j)) *
        coefficientChoi (phaseModes W x) D k l) =
      (krausVec (P a) i * star (krausVec (P b) j)) * ((N : ℂ) *
        (if a = b then (krausChoi (W (p 0)) k l + krausChoi (W (p 1)) k l)/4
          else vecOuter (krausVec (W (p a))) (krausVec (W (p b))) k l/2)) := by
  let g := fun u v => krausVec (W u) k * star (krausVec (W v) l)
  change _ = _ * ((N : ℂ) * (if a = b then (g (p 0) (p 0) + g (p 1) (p 1))/4
    else g (p a) (p b)/2))
  rw [← moment_eval hm a b g, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [coefficientChoi_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  simp only [g, phaseModes, krausVec, Matrix.smul_apply, smul_eq_mul, star_mul,star_star]
  ring

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private lemma phase_identity {D : Matrix (Fin n) (Fin n) ℂ} {p : Fin 2 → Fin n}
    (hm : SignedMoments N D p) (W : Fin n → Matrix β β ℂ)
    (P : Fin 2 → Matrix α α ℂ) (V : Fin 2 → Matrix β β ℂ) (hw : ∀ a, W (p a) = V a) :
    (2 : ℂ) • (∑ x : ZMod N, kron (krausChoi (phaseControl P x))
      (coefficientChoi (phaseModes W x) D)) =
      (N : ℂ) • (choiMat (controlledUnitary P V) - diagAtom P V) := by
  ext ⟨i,k⟩ ⟨j,l⟩
  have he : ∀ x : ZMod N, krausChoi (phaseControl P x) i j =
      ∑ a : Fin 2, ∑ b : Fin 2, ((star (charZMod N a.val x) * krausVec (P a) i) *
        star (star (charZMod N b.val x) * krausVec (P b) j)) := by
    intro x
    simp only [phaseControl, krausChoi, ketbra, vecOuter, Matrix.of_apply, krausVec, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, star_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply,kron,Matrix.of_apply, he,Finset.sum_mul]
  conv_lhs =>
    arg 2
    rw [Finset.sum_comm]
    arg 2
    ext a
    rw [Finset.sum_comm]
  simp_rw [atom_moment hm W P,hw]
  rw [choiMat_controlledUnitary]
  simp [Fin.sum_univ_two,diagAtom,krausChoi,ketbra,vecOuter,kron]
  ring

/-- A certificate for a phase protocol. Its two central powers correspond to
the two target unitaries. -/
def PhaseCertificate (n N m : ℕ) [NeZero N] (c : ℝ) : Prop :=
  0 < c ∧ ∃ (B C T : Matrix (Fin n) (Fin n) ℂ) (p : Fin 2 → Fin n),
    B.PosSemidef ∧ C.PosSemidef ∧ T.PosSemidef ∧
    LagIdentity (B + C + T) c ∧ SignedMoments N (B - C) p ∧
    (p 0).val = m ∧ (p 1).val = m+1

/-- Theorem 5(b,c), analytic transfer of the finite certificates to arbitrary
projector ranks and arbitrary unitary targets. -/
theorem thm_phase_certificate {m : ℕ} {c : ℝ} (h : PhaseCertificate n N m c)
    (P : Fin 2 → Matrix α α ℂ) (V : Fin 2 → Matrix β β ℂ)
    (hp : IsOrthogonalProjectors P) (hv : ∀ i, IsUnitary (V i)) :
    (∃ M : ZMod N → Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ,
      (∀ x, IsSignedLO (M x)) ∧ IsSignedLO (diagAtom P V) ∧
      choiMat (controlledUnitary P V) = diagAtom P V +
        (((2*c/N : ℝ) : ℂ) • ∑ x, M x)) ∧
    gammaLO (controlledUnitary P V) ≤ 1 + 2*c := by
  obtain ⟨hc,B,C,T,p,hb,hq,ht,hs,hm,h0,h1⟩ := h
  let U : Fin 2 → Matrix.unitaryGroup β ℂ := fun i =>
    ⟨V i, Matrix.mem_unitaryGroup_iff'.mpr (hv i)⟩
  let W : Fin n → Matrix β β ℂ := laurentModes U m
  have hw : ∀ a, W (p a) = V a := by
    intro a
    fin_cases a
    · simp [W,laurentModes,h0,U]
    · change (U 0 * ((U 0)⁻¹ * U 1) ^ (((p 1).val : ℤ) - m)).val = (U 1).val
      rw [h1, show ((m+1 : ℕ) : ℤ) - m = 1 by omega, zpow_one,mul_inv_cancel_left]
  let M := fun x : ZMod N => kron (krausChoi (phaseControl P x))
      (((c⁻¹ : ℝ) : ℂ) • coefficientChoi (phaseModes W x) (B-C))
  have hM : ∀ x, IsSignedLO (M x) := by
    intro x
    obtain ⟨L,hl,hl'⟩ := laurent_tp (n := n) U m x
    exact signed_phase_atom _ (phase_unitary P hp x) _ B C T hb hq ht hc hs L hl hl'
  have hd := diagAtom_signed P V hp hv
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hj : choiMat (controlledUnitary P V) = diagAtom P V +
        (((2*c/N : ℝ) : ℂ) • ∑ x, M x) := by
    have he : ∑ x, M x = ((c⁻¹ : ℝ) : ℂ) •
        ∑ x : ZMod N, kron (krausChoi (phaseControl P x)) (coefficientChoi (phaseModes W x) (B-C)) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ext i j; simp [M,kron]; ring
    rw [he, smul_smul, show ((2*c/N : ℝ) : ℂ) * ((c⁻¹ : ℝ) : ℂ) = (N : ℂ)⁻¹ * 2 by
      push_cast; field_simp, ← smul_smul, phase_identity hm W P V hw, smul_smul,
      inv_mul_cancel₀ hN',one_smul,add_sub_cancel]
  refine ⟨⟨M,hM,hd,hj⟩,?_⟩
  let e := (Fintype.equivFin (ZMod N)).symm
  let a : Fin (Fintype.card (ZMod N) + 1) → ℝ := Fin.cons 1 (fun _ => 2*c/N)
  let K : Fin (Fintype.card (ZMod N) + 1) →
      Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ :=
    Fin.cons (diagAtom P V) (fun i => M (e i))
  have hk : ∀ i, IsSignedLO (K i) := by
    intro i; refine Fin.cases ?_ (fun j => ?_) i
    · exact hd
    · simpa [K] using hM (e j)
  apply le_trans (gammaOp_le_of_decomp a K hk ?_)
  · simp [a,Fin.sum_univ_succ,ZMod.card,abs_of_pos (show 0 < 2*c/N by positivity)]
    field_simp
    exact le_rfl
  · rw [Fin.sum_univ_succ]
    simp only [a,K,Fin.cons_zero,Fin.cons_succ,Complex.ofReal_one,one_smul, ← Finset.smul_sum]
    rw [Equiv.sum_comp e M]
    exact hj

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
