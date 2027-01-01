module
public import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.PhysicalCode
public import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.ShadowParity
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Spin-`L` enumerators of a permutation-invariant code

Derives the enumerator identities of Section II (`eq:AB_def` and the properties listed after it,
and the Racah--MacWilliams identity) for every PI `((n, K, d))` code on `n` qubits from a
spherical-tensor system whose tensors `T^{(L)}_M` are completely symmetric polynomials of degree
`L` in the spin operators. The existence of such a system for every `n ≥ 1` is the cited
representation theory `SphericalTensorTheory`.
-/

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
open Finset Matrix
open scoped ComplexOrder

variable {n : ℕ}

/-- Cited representation theory of Section II: for every `n ≥ 1` there is an orthonormal
spherical-tensor basis of `End(Sym^n(ℂ²))` with the Racah eigenvalues, orthogonality and
self-duality of `SphericalTensorSystem`, whose spin-`L` tensors are completely symmetric
polynomials of degree `L` in `(J_x, J_y, J_z)`. -/
def SphericalTensorTheory : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ S : SphericalTensorSystem n,
    ∀ (L : Fin (n + 1)) (M : Fin (2 * L.val + 1)), S.T L M ∈ symTensorSpan n L.val

/-! ### The Dicke isometry -/

/-- The isometry `ℂ^{n+1} → (ℂ²)^{⊗n}` with columns `|D^n_w⟩`. -/
def dickeMat (n : ℕ) : Matrix (Qubits n) (Fin (n + 1)) ℂ :=
  Matrix.of fun a w => dickeVec (Pi.single w 1) a

lemma dickeMat_mulVec (x : Fin (n + 1) → ℂ) : dickeMat n *ᵥ x = dickeVec x := by
  funext a
  have hw := qWeight_le a
  let w₀ : Fin (n + 1) := ⟨qWeight a, by omega⟩
  have hentry (w : Fin (n + 1)) : dickeMat n a w =
      (if w₀ = w then 1 else 0) / ((√(n.choose (qWeight a) : ℝ) : ℝ) : ℂ) := by
    rw [dickeMat, Matrix.of_apply, dickeVec, dickeAmp, extAmp, dif_pos (by omega : qWeight a < n + 1),
      Pi.single_apply]
  rw [Matrix.mulVec, dotProduct]
  simp_rw [hentry, ite_div, zero_div, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _), dickeVec, dickeAmp, extAmp,
    dif_pos (by omega : qWeight a < n + 1)]
  ring

lemma dickeMat_isometry (n : ℕ) : (dickeMat n)ᴴ * dickeMat n = 1 := by
  ext i j
  have h := dicke_inner (Pi.single j (1 : ℂ)) (Pi.single i (1 : ℂ) : Fin (n + 1) → ℂ)
  have h1 : ((dickeMat n)ᴴ * dickeMat n) i j =
      star (dickeVec (Pi.single i 1)) ⬝ᵥ dickeVec (Pi.single j (1 : ℂ) : Fin (n + 1) → ℂ) := rfl
  rw [h1, h, Matrix.one_apply, Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  · intro w _ hw
    simp [hw]
  · simp

lemma dickeMat_proj {ψ : Qubits n → ℂ} (h : IsPermInvariant ψ) :
    dickeMat n *ᵥ ((dickeMat n)ᴴ *ᵥ ψ) = ψ := by
  obtain ⟨x, rfl⟩ := h.exists_dicke
  rw [← dickeMat_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    dickeMat_isometry, Matrix.mul_one]

/-- If all columns of `E` are permutation invariant then `D Dᴴ E = E`. -/
lemma dickeMat_proj_mul {m : Type*} [Fintype m] [DecidableEq m] {E : Matrix (Qubits n) m ℂ}
    (h : ∀ x : m → ℂ, IsPermInvariant (E *ᵥ x)) : dickeMat n * ((dickeMat n)ᴴ * E) = E := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact dickeMat_proj (h _)

/-- Restriction of an operator to `Sym^n(ℂ²)` in the Dicke basis. -/
def compress (E : Matrix (Qubits n) (Qubits n) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  (dickeMat n)ᴴ * E * dickeMat n

/-- Operators that preserve permutation invariance. -/
def PreservesSym (E : Matrix (Qubits n) (Qubits n) ℂ) : Prop :=
  ∀ ψ, IsPermInvariant ψ → IsPermInvariant (E *ᵥ ψ)

lemma PreservesSym.intertwine {E : Matrix (Qubits n) (Qubits n) ℂ} (h : PreservesSym E) :
    dickeMat n * compress E = E * dickeMat n := by
  rw [compress, Matrix.mul_assoc]
  refine dickeMat_proj_mul fun x => ?_
  rw [← Matrix.mulVec_mulVec, dickeMat_mulVec]
  exact h _ (dickeVec_permInvariant x)

lemma PreservesSym.mul {E F : Matrix (Qubits n) (Qubits n) ℂ} (hE : PreservesSym E)
    (hF : PreservesSym F) : PreservesSym (E * F) := fun ψ hψ => by
  rw [← Matrix.mulVec_mulVec]; exact hE _ (hF _ hψ)

lemma compress_mul {E F : Matrix (Qubits n) (Qubits n) ℂ} (hF : PreservesSym F) :
    compress (E * F) = compress E * compress F := by
  have h := hF.intertwine
  calc compress (E * F) = (dickeMat n)ᴴ * E * (F * dickeMat n) := by
        simp only [compress, Matrix.mul_assoc]
    _ = (dickeMat n)ᴴ * E * (dickeMat n * compress F) := by rw [h]
    _ = compress E * compress F := by rw [← Matrix.mul_assoc]; rfl

lemma compress_one : compress (1 : Matrix (Qubits n) (Qubits n) ℂ) = 1 := by
  rw [compress, Matrix.mul_one, dickeMat_isometry]

lemma compress_add (E F : Matrix (Qubits n) (Qubits n) ℂ) :
    compress (E + F) = compress E + compress F := by
  simp only [compress, Matrix.mul_add, Matrix.add_mul]

lemma compress_smul (c : ℂ) (E : Matrix (Qubits n) (Qubits n) ℂ) :
    compress (c • E) = c • compress E := by
  simp only [compress, Matrix.mul_smul, Matrix.smul_mul]

lemma compress_sum {ι : Type*} (s : Finset ι) (E : ι → Matrix (Qubits n) (Qubits n) ℂ) :
    compress (∑ i ∈ s, E i) = ∑ i ∈ s, compress (E i) := by
  simp only [compress, Matrix.mul_sum, Matrix.sum_mul]

lemma compress_adjoint (E : Matrix (Qubits n) (Qubits n) ℂ) : compress Eᴴ = (compress E)ᴴ := by
  simp only [compress, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-! ### Collective operators -/

lemma collective_preservesSym (M : Matrix (Fin 2) (Fin 2) ℂ) :
    PreservesSym (collective n M) := by
  intro ψ hψ σ a
  simp only [collective, Matrix.sum_mulVec, Finset.sum_apply, siteOp_mulVec]
  refine Fintype.sum_equiv σ _ _ fun i => Finset.sum_congr rfl fun c _ => ?_
  have h : Function.update (a ∘ σ) i c = Function.update a (σ i) c ∘ σ := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · have : σ j ≠ σ i := fun h => hj (σ.injective h)
      simp [Function.update_of_ne hj, Function.update_of_ne this]
  rw [h, hψ σ]
  rfl

private lemma siteOp_entry (i : Fin n) (M : Matrix (Fin 2) (Fin 2) ℂ) (a b : Qubits n) :
    siteOp i M a b = M (a i) (b i) *
      ∏ j ∈ Finset.univ.erase i, (1 : Matrix (Fin 2) (Fin 2) ℂ) (a j) (b j) := by
  rw [siteOp, productOp_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma collective_add (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    collective n (M + N) = collective n M + collective n N := by
  rw [collective, collective, collective, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext a b
  simp only [siteOp_entry, Matrix.add_apply]
  ring

lemma collective_smul (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    collective n (c • M) = c • collective n M := by
  rw [collective, collective, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext a b
  simp only [siteOp_entry, Matrix.smul_apply, smul_eq_mul]
  ring

lemma collective_one : collective n 1 = (n : ℂ) • (1 : Matrix (Qubits n) (Qubits n) ℂ) := by
  have h (i : Fin n) : siteOp i (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    rw [siteOp, Function.update_eq_self_iff.mpr rfl, productOp_one]
  rw [collective, Finset.sum_congr rfl fun i _ => h i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]

lemma collective_adjoint (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (collective n M)ᴴ = collective n Mᴴ := by
  rw [collective, collective, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [siteOp, siteOp, productOp_conjTranspose]
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [Function.update_of_ne hj]

private lemma compress_entry (E : Matrix (Qubits n) (Qubits n) ℂ) (i j : Fin (n + 1)) :
    compress E i j = star (dickeVec (Pi.single i 1)) ⬝ᵥ
      (E *ᵥ dickeVec (Pi.single j (1 : ℂ) : Fin (n + 1) → ℂ)) := by
  rw [← dickeMat_mulVec, ← dickeMat_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  change compress E i j = star (Pi.single i 1) ⬝ᵥ (compress E *ᵥ Pi.single j 1)
  rw [Matrix.mulVec_single_one, ← Pi.single_star, star_one, single_one_dotProduct]
  rfl

lemma compress_raise : compress (collective n raiseQubit) = dickeJp n := by
  ext i j
  have h := dicke_collective_element (Pi.single j (1 : ℂ)) (Pi.single i (1 : ℂ)) 1 0 (n := n)
  rw [pow_one, pow_zero, mul_one] at h
  rw [compress_entry, h, collectiveShift, Finset.sum_eq_single j]
  · rw [dickeJp, Matrix.of_apply]
    by_cases hj : j.val + 1 ≤ n
    · rw [dif_pos hj]
      have hel : shiftElem n j.val 1 =
          √(((j.val + 1 : ℕ) : ℝ) * ((n - j.val : ℕ) : ℝ)) := by
        rw [shiftElem, shiftElemSq]
        simp only [Finset.Icc_self, Finset.prod_singleton]
        rw [show n - j.val - 1 + 1 = n - j.val by omega]
      by_cases hij : i.val = j.val + 1
      · have : (⟨j.val + 1, by omega⟩ : Fin (n + 1)) = i := Fin.ext hij.symm
        rw [this, if_pos hij, hel]
        simp
      · have : (⟨j.val + 1, by omega⟩ : Fin (n + 1)) ≠ i := fun h => hij (by rw [← h])
        rw [if_neg hij, Pi.single_eq_of_ne this]
        simp
    · rw [dif_neg hj, if_neg (by omega)]
  · intro w _ hw
    split_ifs
    · rw [Pi.single_eq_of_ne hw]; simp
    · rfl
  · simp

lemma compress_number : compress (collective n numberQubit) =
    Matrix.diagonal fun w : Fin (n + 1) => ((w.val : ℝ) : ℂ) := by
  ext i j
  have h := dicke_collective_element (Pi.single j (1 : ℂ)) (Pi.single i (1 : ℂ)) 0 1 (n := n)
  rw [pow_one, pow_zero, one_mul] at h
  rw [compress_entry, h, collectiveShift_zero, Finset.sum_eq_single j, Matrix.diagonal_apply]
  · by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij, Pi.single_eq_of_ne (Ne.symm hij)]; simp
  · intro w _ hw
    rw [Pi.single_eq_of_ne hw]; simp
  · simp

/-- Single-qubit generators `σ_x/2, σ_y/2, σ_z/2`. -/
def halfPauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![(1 / 2 : ℂ) • (raiseQubit + raiseQubitᴴ), (Complex.I / 2) • (raiseQubit + (-1 : ℂ) • raiseQubitᴴ),
    (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (-1 : ℂ) • numberQubit]

/-- The Dicke-basis spin operators are the restrictions of `½ ∑ᵢ σ_α^{(i)}`. -/
lemma compress_halfPauli (c : Fin 3) : compress (collective n (halfPauli c)) = spinOp n c := by
  have hlow : compress (collective n raiseQubitᴴ) = dickeJm n := by
    rw [← collective_adjoint, compress_adjoint, compress_raise]; rfl
  fin_cases c
  · change compress (collective n ((1 / 2 : ℂ) • (raiseQubit + raiseQubitᴴ))) = dickeJx n
    rw [collective_smul, collective_add, compress_smul, compress_add, compress_raise, hlow]; rfl
  · change compress (collective n ((Complex.I / 2) • (raiseQubit + (-1 : ℂ) • raiseQubitᴴ))) =
      dickeJy n
    rw [collective_smul, collective_add, collective_smul, compress_smul, compress_add,
      compress_smul, compress_raise, hlow, dickeJy, sub_eq_add_neg, neg_one_smul]
  · change compress (collective n ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (-1 : ℂ) • numberQubit)) = dickeJz n
    rw [collective_add, collective_smul, collective_smul, collective_one, compress_add,
      compress_smul, compress_smul, compress_smul, compress_one, compress_number, dickeJz]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
        smul_eq_mul]
      push_cast
      ring
    · simp [Matrix.one_apply_ne hij, Matrix.diagonal_apply_ne _ hij]

/-! ### Symmetric tensors of degree `L` are restrictions of local operators -/

private lemma word_data (l : List (Fin 3)) :
    let E := (l.map fun c => collective n (halfPauli c)).prod
    PreservesSym E ∧ E ∈ localSpan n l.length ∧ compress E = (l.map (spinOp n)).prod := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨fun ψ h => by simpa using h, ?_, by simpa using compress_one⟩
    exact Submodule.subset_span ⟨fun _ => 1, by simp [opWeight], by simpa using productOp_one⟩
  | append_singleton l c ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      List.length_append, List.length_singleton]
    refine ⟨h1.mul (collective_preservesSym _), localSpan_mul_collective h2 _, ?_⟩
    rw [compress_mul (collective_preservesSym _), h3, compress_halfPauli]

/-- Every completely symmetric polynomial of degree `L` in the spin operators is the restriction
of a combination of operators acting on at most `L` qubits. -/
lemma exists_local_of_symTensor {L : ℕ} {X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hX : X ∈ symTensorSpan n L) :
    ∃ E : Matrix (Qubits n) (Qubits n) ℂ, PreservesSym E ∧ E ∈ localSpan n L ∧ compress E = X := by
  refine Submodule.span_induction (p := fun X _ => ∃ E : Matrix (Qubits n) (Qubits n) ℂ,
    PreservesSym E ∧ E ∈ localSpan n L ∧ compress E = X) ?_ ?_ ?_ ?_ hX
  · rintro _ ⟨α, rfl⟩
    let E : Equiv.Perm (Fin L) → Matrix (Qubits n) (Qubits n) ℂ := fun σ =>
      ((List.ofFn fun i => α (σ i)).map fun c => collective n (halfPauli c)).prod
    refine ⟨∑ σ, E σ, ?_, ?_, ?_⟩
    · intro ψ hψ σ' a
      rw [Matrix.sum_mulVec, Finset.sum_apply, Finset.sum_apply]
      exact Finset.sum_congr rfl fun σ _ =>
        (word_data (n := n) (List.ofFn fun i => α (σ i))).1 ψ hψ σ' a
    · refine Submodule.sum_mem _ fun σ _ => ?_
      have h := (word_data (n := n) (List.ofFn fun i => α (σ i))).2.1
      rwa [List.length_ofFn] at h
    · change _ = symMonomial n α
      rw [compress_sum, symMonomial]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [(word_data (n := n) (List.ofFn fun i => α (σ i))).2.2, List.map_ofFn]
      rfl
  · refine ⟨0, fun ψ _ σ a => by simp, Submodule.zero_mem _, by simp [compress]⟩
  · rintro X Y _ _ ⟨E, h1, h2, h3⟩ ⟨F, k1, k2, k3⟩
    refine ⟨E + F, fun ψ hψ σ a => ?_, Submodule.add_mem _ h2 k2, by rw [compress_add, h3, k3]⟩
    rw [Matrix.add_mulVec, Pi.add_apply, Pi.add_apply, h1 ψ hψ σ a, k1 ψ hψ σ a]
  · rintro c X _ ⟨E, h1, h2, h3⟩
    refine ⟨c • E, fun ψ hψ σ a => ?_, Submodule.smul_mem _ c h2, by rw [compress_smul, h3]⟩
    rw [Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply, h1 ψ hψ σ a]

/-! ### The code projector in Dicke coordinates -/

/-- Operators with scalar compression to the range of `Q`. -/
private def scalarSpace {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℂ) :
    Submodule ℂ (Matrix ι ι ℂ) where
  carrier := {E | ∃ α : ℂ, Q * E * Q = α • Q}
  add_mem' := by
    rintro E F ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [mul_add, add_mul, ha, hb, add_smul]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c E ⟨a, ha⟩
    exact ⟨c * a, by rw [Matrix.mul_smul, Matrix.smul_mul, ha, smul_smul]⟩

/-- Facts about the restriction `P = Dᴴ Q D` of a PI-code projector to `Sym^n(ℂ²)`. -/
lemma IsPICode.compress_facts {K d : ℕ} {Q : Matrix (Qubits n) (Qubits n) ℂ}
    (hQ : IsPICode n K d Q) :
    (compress Q)ᴴ = compress Q ∧ compress Q * compress Q = compress Q ∧
      (compress Q).trace = K ∧
      ∀ L < d, ∀ X ∈ symTensorSpan n L, ∃ α : ℂ, compress Q * X * compress Q = α • compress Q := by
  have hDQ : dickeMat n * ((dickeMat n)ᴴ * Q) = Q := dickeMat_proj_mul hQ.symmetric
  have hQs : PreservesSym Q := fun ψ _ => hQ.symmetric ψ
  refine ⟨by rw [← compress_adjoint, hQ.hermitian], by rw [← compress_mul hQs, hQ.idempotent],
    ?_, ?_⟩
  · rw [compress, Matrix.trace_mul_comm, hDQ, hQ.dimension]
  · intro L hL X hX
    obtain ⟨E, hE1, hE2, rfl⟩ := exists_local_of_symTensor hX
    have hmem : localSpan n L ≤ scalarSpace Q := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨A, hA, rfl⟩
      exact productOp_mem_of_pauli (S := scalarSpace Q) (fun P hP => hQ.knill_laflamme P hP) A
        (lt_of_le_of_lt hA hL)
    obtain ⟨α, hα⟩ := hmem hE2
    refine ⟨α, ?_⟩
    rw [← compress_mul hE1, ← compress_mul hQs, hα, compress_smul]

/-! ### Enumerators -/

/-- `A_L = K⁻² ∑_M |Tr(Π T^{(L)}_M)|²` (`eq:AB_def`). -/
def codeA (S : SphericalTensorSystem n) (K : ℝ) (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Row n := fun L => (1 / K ^ 2) * ∑ M : Fin (2 * L.val + 1), ‖(P * S.T L M).trace‖ ^ 2

/-- `B_L = K⁻¹ ∑_M Tr(Π T^{(L)†}_M Π T^{(L)}_M)` (`eq:AB_def`). -/
def codeB (S : SphericalTensorSystem n) (K : ℝ) (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    Row n := fun L => (1 / K) * ∑ M : Fin (2 * L.val + 1), (P * (S.T L M)ᴴ * P * S.T L M).trace.re

section Projector

variable {P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}

private lemma trace_adjoint_mul_self (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    (Yᴴ * Y).trace = ((∑ i, ∑ j, ‖Y i j‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.trace, Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_apply, ← starRingEnd_apply, Complex.conj_mul']

private lemma sandwich_trace (hh : Pᴴ = P) (hi : P * P = P)
    (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    (P * Tᴴ * P * T).trace = ((P * T * P)ᴴ * (P * T * P)).trace := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hh]
  calc (P * Tᴴ * P * T).trace = ((P * P) * Tᴴ * (P * P) * T).trace := by rw [hi]
    _ = (P * (P * Tᴴ * (P * P) * T)).trace := by simp only [Matrix.mul_assoc]
    _ = ((P * Tᴴ * (P * P) * T) * P).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

private lemma trace_compressed (hi : P * P = P) (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    (P * T).trace = (P * (P * T * P)).trace := by
  symm
  calc (P * (P * T * P)).trace = ((P * T * P) * P).trace := Matrix.trace_mul_comm _ _
    _ = (P * T * (P * P)).trace := by simp only [Matrix.mul_assoc]
    _ = ((P * T) * P).trace := by rw [hi]
    _ = (P * (P * T)).trace := Matrix.trace_mul_comm _ _
    _ = ((P * P) * T).trace := by rw [Matrix.mul_assoc]
    _ = (P * T).trace := by rw [hi]

/-- Cauchy--Schwarz for the Hilbert--Schmidt inner product. -/
private lemma trace_cauchy (hh : Pᴴ = P) (Y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ‖(P * Y).trace‖ ^ 2 ≤ (Pᴴ * P).trace.re * (Yᴴ * Y).trace.re := by
  rw [trace_adjoint_mul_self, trace_adjoint_mul_self, Complex.ofReal_re, Complex.ofReal_re]
  have h1 : (P * Y).trace = ∑ p : Fin (n + 1) × Fin (n + 1), star (P p.1 p.2) * Y p.1 p.2 := by
    conv_lhs => rw [← hh]
    rw [Matrix.trace, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    rfl
  have h2 : ‖(P * Y).trace‖ ≤ ∑ p : Fin (n + 1) × Fin (n + 1), ‖P p.1 p.2‖ * ‖Y p.1 p.2‖ := by
    rw [h1]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_mul, norm_star]
  calc ‖(P * Y).trace‖ ^ 2
      ≤ (∑ p : Fin (n + 1) × Fin (n + 1), ‖P p.1 p.2‖ * ‖Y p.1 p.2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ ≤ (∑ p : Fin (n + 1) × Fin (n + 1), ‖P p.1 p.2‖ ^ 2) *
          ∑ p : Fin (n + 1) × Fin (n + 1), ‖Y p.1 p.2‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by rw [Fintype.sum_prod_type, Fintype.sum_prod_type]

private lemma trace_adjoint_swap (hh : Pᴴ = P) (T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    (P * T).trace = star ((Tᴴ * P).trace) := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hh]

private lemma star_mul_self_norm (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← starRingEnd_apply, Complex.conj_mul']; push_cast; rfl

private lemma sum_index_zero (f : Fin (2 * (0 : Fin (n + 1)).val + 1) → ℝ) :
    ∑ M, f M = f 0 :=
  Fintype.sum_eq_single 0 fun M hM => absurd (Fin.ext (by
    have h := M.isLt
    have h0 : (0 : Fin (n + 1)).val = 0 := rfl
    have h1 : (0 : Fin (2 * (0 : Fin (n + 1)).val + 1)).val = 0 := rfl
    omega)) hM

/-- Parseval: `∑_{L,M} |Tr(Π T^{(L)}_M)|² = Tr(Π²)`. -/
private lemma parseval (S : SphericalTensorSystem n) (hh : Pᴴ = P) (hi : P * P = P) :
    ((∑ L : Fin (n + 1), ∑ M : Fin (2 * L.val + 1), ‖(P * S.T L M).trace‖ ^ 2 : ℝ) : ℂ) =
      P.trace := by
  have h : (P * P).trace = ∑ L : Fin (n + 1), ∑ M : Fin (2 * L.val + 1),
      ((S.T L M)ᴴ * P).trace * (P * S.T L M).trace := by
    conv_lhs => rw [S.span P]
    conv_lhs => rw [show (∑ L : Fin (n + 1), ∑ M : Fin (2 * L.val + 1),
      ((S.T L M)ᴴ * P).trace • S.T L M) = P from (S.span P).symm]
    conv_lhs => enter [1, 2]; rw [S.span P]
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [hi] at h
  rw [h]
  push_cast
  refine Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun M _ => ?_
  rw [trace_adjoint_swap hh, norm_star, mul_comm, star_mul_self_norm]
  push_cast; rfl

/-- Completeness of the spherical-tensor basis: `∑_{L,M} Tᴴ X T = Tr(X) 1`. -/
private lemma completeness (S : SphericalTensorSystem n)
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    ∑ L : Fin (n + 1), ∑ M : Fin (2 * L.val + 1), (S.T L M)ᴴ * X * S.T L M = X.trace • 1 := by
  have hcomp (k l i j : Fin (n + 1)) : (∑ L : Fin (n + 1), ∑ M : Fin (2 * L.val + 1),
      star (S.T L M k l) * S.T L M i j) = if k = i ∧ l = j then 1 else 0 := by
    have h := congrFun (congrFun (S.span (Matrix.single k l 1)) i) j
    rw [Matrix.single_apply] at h
    rw [h, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.trace_mul_single]
    simp [Matrix.conjTranspose_apply]
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  calc (∑ L : Fin (n + 1), ∑ M : Fin (2 * L.val + 1), ∑ l, ∑ k,
        star (S.T L M k i) * X k l * S.T L M l j)
      = ∑ l, ∑ k, X k l * ∑ L : Fin (n + 1), ∑ M : Fin (2 * L.val + 1),
          star (S.T L M k i) * S.T L M l j := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_congr rfl fun L _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_congr rfl fun L _ => Finset.sum_comm, Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun L _ =>
          Finset.sum_congr rfl fun M _ => by ring
    _ = (X.trace • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) i j := by
        simp_rw [hcomp, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.trace,
          Matrix.diag_apply]
        by_cases hij : i = j
        · simp [hij]
        · simp [hij]

/-- **Racah--MacWilliams identity:** `B_L = K ∑_{L'} C_{L,L'} A_{L'}`. -/
lemma racah_macWilliams (S : SphericalTensorSystem n) (hh : Pᴴ = P) {K : ℝ} (hK0 : K ≠ 0)
    (L : Fin (n + 1)) :
    codeB S K P L = K * ∑ L' : Fin (n + 1), racahC n L L' * codeA S K P L' := by
  have hmap : spinMap S L P = ∑ L' : Fin (n + 1), ∑ M' : Fin (2 * L'.val + 1),
      ((racahC n L L' : ℂ) * ((S.T L' M')ᴴ * P).trace) • S.T L' M' := by
    conv_lhs => rw [S.span P]
    rw [spinMap_sum]
    refine Finset.sum_congr rfl fun L' _ => ?_
    rw [spinMap_sum]
    refine Finset.sum_congr rfl fun M' _ => ?_
    rw [spinMap_smul]
    unfold spinMap
    rw [S.eigen L L' M', smul_smul, mul_comm]
  have hB : (∑ M : Fin (2 * L.val + 1), (P * (S.T L M)ᴴ * P * S.T L M).trace) =
      ((∑ L' : Fin (n + 1), racahC n L L' * ∑ M' : Fin (2 * L'.val + 1),
        ‖(P * S.T L' M').trace‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : (∑ M : Fin (2 * L.val + 1), (P * (S.T L M)ᴴ * P * S.T L M).trace) =
        (P * spinMap S L P).trace := by
      rw [spinMap, Matrix.mul_sum, Matrix.trace_sum]
      exact Finset.sum_congr rfl fun M _ => by simp only [Matrix.mul_assoc]
    rw [h1, hmap, Matrix.mul_sum, Matrix.trace_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun L' _ => ?_
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun M' _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_adjoint_swap hh, norm_star,
      ← star_mul_self_norm]
    ring
  have hBre := congrArg Complex.re hB
  rw [Complex.re_sum, Complex.ofReal_re] at hBre
  simp only [codeA, codeB]
  rw [hBre, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L' _ => ?_
  field_simp

end Projector

/-- **Enumerator identities of Section II for PI codes.** With `P` the projector in Dicke
coordinates, `A_L` and `B_L` of `eq:AB_def` satisfy `A_0 = B_0 = 1/(n+1)`, `∑ A_L = 1/K`,
`∑ B_L = K`, `B_L = A_L` for `L < d`, `B_L ≥ A_L ≥ 0`, and the Racah--MacWilliams identity. -/
theorem IsPICode.enumerators (S : SphericalTensorSystem n)
    (hV : ∀ (L : Fin (n + 1)) (M : Fin (2 * L.val + 1)), S.T L M ∈ symTensorSpan n L.val)
    {K d : ℕ} (hK : 1 ≤ K) {Q : Matrix (Qubits n) (Qubits n) ℂ} (hQ : IsPICode n K d Q) :
    ∃ z : Enumerators n d (K : ℝ), z.A = codeA S K (compress Q) ∧ z.B = codeB S K (compress Q) ∧
      ∀ L : Fin (n + 1), z.B L = (K : ℝ) * ∑ L' : Fin (n + 1), racahC n L L' * z.A L' := by
  obtain ⟨hh, hi, htr, hKL⟩ := hQ.compress_facts
  set P := compress Q with hP
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hK0c : (K : ℂ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have htr2 : (Pᴴ * P).trace.re = K := by rw [hh, hi, htr]; simp
  -- termwise identities
  have hterm_le (L : Fin (n + 1)) (M : Fin (2 * L.val + 1)) :
      (1 / (K : ℝ) ^ 2) * ‖(P * S.T L M).trace‖ ^ 2 ≤
        (1 / (K : ℝ)) * (P * (S.T L M)ᴴ * P * S.T L M).trace.re := by
    have h := trace_cauchy hh (P * S.T L M * P)
    rw [← trace_compressed hi, ← sandwich_trace hh hi, htr2] at h
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1 / (K : ℝ) ^ 2)
    refine h'.trans_eq ?_
    field_simp
  have hscalar {T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {α : ℂ} (hα : P * T * P = α • P) :
      (1 / (K : ℝ) ^ 2) * ‖(P * T).trace‖ ^ 2 = ‖α‖ ^ 2 ∧
        (1 / (K : ℝ)) * (P * Tᴴ * P * T).trace.re = ‖α‖ ^ 2 := by
    constructor
    · rw [trace_compressed hi, hα, Matrix.mul_smul, hi, Matrix.trace_smul, htr, smul_eq_mul,
        norm_mul, Complex.norm_natCast]
      field_simp
    · rw [sandwich_trace hh hi, hα, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hh, hi, Matrix.trace_smul, htr, smul_eq_mul, star_mul_self_norm,
        ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
      field_simp
  -- `T^{(0)}_0` is a multiple of the identity
  have hzero : ∃ c : ℂ, S.T 0 0 = c • 1 ∧ ‖c‖ ^ 2 = 1 / ((n : ℝ) + 1) := by
    have hspan : symTensorSpan n 0 ≤ Submodule.span ℂ {1} := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨α, rfl⟩
      have : symMonomial n α = 1 := by
        rw [symMonomial, Fintype.sum_unique]
        simp
      change symMonomial n α ∈ _
      rw [this]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hspan (hV 0 0))
    refine ⟨c, hc.symm, ?_⟩
    have ho := S.ortho 0 0 0 0
    rw [← hc, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, one_mul,
      smul_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
      star_mul_self_norm, if_pos ⟨rfl, rfl⟩] at ho
    have hn0 : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [eq_div_iff hn0]
    exact_mod_cast ho
  obtain ⟨c, hc, hcn⟩ := hzero
  have hzeroP : P * S.T 0 0 * P = c • P := by
    rw [hc, Matrix.mul_smul, mul_one, Matrix.smul_mul, hi]
  have hsumA : (∑ L, codeA S K P L) = 1 / (K : ℝ) := by
    have h := parseval S hh hi
    rw [htr] at h
    have h' : (∑ L : Fin (n + 1), ∑ M : Fin (2 * L.val + 1), ‖(P * S.T L M).trace‖ ^ 2) =
        (K : ℝ) := by exact_mod_cast h
    simp only [codeA]
    rw [← Finset.mul_sum, h']
    field_simp
  have hsumB : (∑ L, codeB S K P L) = (K : ℝ) := by
    have h := congrArg (fun X => (P * X).trace) (completeness S P)
    simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, mul_one, Matrix.trace_smul,
      htr, smul_eq_mul] at h
    have h' : (∑ L : Fin (n + 1), ∑ M : Fin (2 * L.val + 1),
        (P * (S.T L M)ᴴ * P * S.T L M).trace.re) = (K : ℝ) * K := by
      have hre := congrArg Complex.re h
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.re_sum] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun M _ => by simp only [Matrix.mul_assoc]
    simp only [codeB]
    rw [← Finset.mul_sum, h']
    field_simp
  refine ⟨{
    A := codeA S K P
    B := codeB S K P
    nonneg := fun L => by unfold codeA; positivity
    dom := fun L => by
      simp only [codeA, codeB, Finset.mul_sum]
      exact Finset.sum_le_sum fun M _ => hterm_le L M
    low := fun L hL => by
      simp only [codeA, codeB, Finset.mul_sum]
      refine Finset.sum_congr rfl fun M _ => ?_
      obtain ⟨α, hα⟩ := hKL L.val hL _ (hV L M)
      obtain ⟨h1, h2⟩ := hscalar hα
      rw [h1, h2]
    a0 := by
      have h := (hscalar hzeroP).1
      simp only [codeA, Finset.mul_sum]
      rw [← hcn, ← h]
      exact sum_index_zero _
    b0 := by
      have h := (hscalar hzeroP).2
      simp only [codeB, Finset.mul_sum]
      rw [← hcn, ← h]
      exact sum_index_zero _
    sumA := hsumA
    sumB := hsumB }, rfl, rfl, fun L => ?_⟩
  exact racah_macWilliams S hh hK0 L

/-- A PI code of dimension `K ≥ 2` has at least one qubit. -/
lemma IsPICode.one_le_length {K d : ℕ} (hK : 2 ≤ K) {Q : Matrix (Qubits n) (Qubits n) ℂ}
    (hQ : IsPICode n K d Q) : 1 ≤ n := by
  by_contra hn
  have hn0 : n = 0 := by omega
  subst hn0
  let a : Qubits 0 := fun i => i.elim0
  have hsum (f : Qubits 0 → ℂ) : ∑ b, f b = f a :=
    Fintype.sum_eq_single a fun b hb => absurd (Subsingleton.elim b a) hb
  have h1 : Q a a = (K : ℂ) := by
    rw [← hQ.dimension, Matrix.trace, hsum]; rfl
  have h2 : (K : ℂ) * K = K := by
    have h := congrFun (congrFun hQ.idempotent a) a
    rw [Matrix.mul_apply, hsum] at h
    rw [← h1]
    exact h
  have h3 : K * K = K := by exact_mod_cast h2
  nlinarith

/-- **Theorem 3, Part 1, for a PI code on `n` qubits.** -/
theorem thm_shadow_part1_code (S : SphericalTensorSystem n)
    (hV : ∀ (L : Fin (n + 1)) (M : Fin (2 * L.val + 1)), S.T L M ∈ symTensorSpan n L.val)
    {K d : ℕ} (hK : 1 ≤ K) {Q : Matrix (Qubits n) (Qubits n) ℂ} (hQ : IsPICode n K d Q) :
    (∀ (L : Fin (n + 1)) (M : Fin (2 * L.val + 1)),
      tauMap n (S.T L M) = ((-1 : ℂ) ^ L.val) • S.T L M) ∧
    (tauMap n (compress Q)).PosSemidef ∧
    ∀ L : Fin (n + 1),
      (1 / ((K : ℝ) : ℂ)) * ∑ M : Fin (2 * L.val + 1),
          (compress Q * (S.T L M)ᴴ * tauMap n (compress Q) * S.T L M).trace =
        ((shadowEnum n K (codeA S K (compress Q)) L : ℝ) : ℂ) ∧
      0 ≤ shadowEnum n K (codeA S K (compress Q)) L := by
  obtain ⟨hh, hi, _, _⟩ := hQ.compress_facts
  exact thm_shadow_part1 S hV K (by exact_mod_cast hK) (compress Q) hh hi _ fun _ => rfl

end InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
