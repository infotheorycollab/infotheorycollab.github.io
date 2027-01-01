module
public import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.PhysicalCode
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Opening reduction of Lemma 3 and its converse

`hasPhasePICode_of_transversal`: a PI `((n, 2, d))` code on `n` qubits that implements
`Z^{1/m}` transversally by some `U ∈ U(2)` yields a residue-class code `HasPhasePICode n d m`.
`hasTransversalPICode_of_phase`: every residue-class code is a PI `((n, 2, d))` code on `n`
qubits satisfying the Knill--Laflamme conditions for all Paulis of weight `< d`, and it
implements `Z^{1/m}` transversally.
-/

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
open Finset Matrix

variable {n : ℕ}

/-! ### Diagonalization of a single-qubit unitary -/

private lemma exists_unit_eigenvector (U : Matrix (Fin 2) (Fin 2) ℂ) :
    ∃ (p q l : ℂ), star p * p + star q * q = 1 ∧
      U 0 0 * p + U 0 1 * q = l * p ∧ U 1 0 * p + U 1 1 * q = l * q := by
  -- an eigenvalue from the characteristic polynomial
  obtain ⟨l, hl⟩ : ∃ l : ℂ, (U 0 0 - l) * (U 1 1 - l) - U 0 1 * U 1 0 = 0 := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq
      ((U 0 0 - U 1 1) ^ 2 + 4 * (U 0 1 * U 1 0)) (by norm_num : 0 < 2)
    refine ⟨(U 0 0 + U 1 1 + s) / 2, ?_⟩
    linear_combination (1 / 4 : ℂ) * hs
  -- a nonzero eigenvector
  obtain ⟨p, q, hpq, h1, h2⟩ : ∃ p q : ℂ, (p ≠ 0 ∨ q ≠ 0) ∧
      U 0 0 * p + U 0 1 * q = l * p ∧ U 1 0 * p + U 1 1 * q = l * q := by
    by_cases hb : U 0 1 = 0
    · by_cases ha : U 1 1 - l = 0
      · exact ⟨0, 1, Or.inr one_ne_zero, by rw [hb]; ring, by linear_combination ha⟩
      · have ha' : U 0 0 - l = 0 := by
          rw [hb, zero_mul, sub_zero] at hl
          exact (mul_eq_zero.mp hl).resolve_right ha
        refine ⟨U 1 1 - l, -U 1 0, Or.inl ha, ?_, by ring⟩
        rw [hb]; linear_combination (U 1 1 - l) * ha'
    · exact ⟨U 0 1, l - U 0 0, Or.inl hb, by ring, by linear_combination -hl⟩
  let N : ℝ := Complex.normSq p + Complex.normSq q
  have hN : 0 < N := by
    rcases hpq with h | h
    · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr h) (Complex.normSq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr h)
  let c : ℂ := ((√N : ℝ) : ℂ)
  have hc : c ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hN).ne'
  have hcc : c * c = (N : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hN.le]
  have hstar : star c = c := Complex.conj_ofReal _
  refine ⟨p / c, q / c, l, ?_, ?_, ?_⟩
  · have hp : star p * p = (Complex.normSq p : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
    have hq : star q * q = (Complex.normSq q : ℂ) := by
      rw [Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
    have hsum : star p * p + star q * q = c * c := by
      rw [hcc, hp, hq]; push_cast [N]; ring
    rw [star_div₀, star_div₀, hstar]
    field_simp
    linear_combination hsum
  · field_simp
    linear_combination h1
  · field_simp
    linear_combination h2

/-- A single-qubit unitary is diagonalized by a single-qubit unitary. -/
lemma unitary_diagonalize {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ V ∈ Matrix.unitaryGroup (Fin 2) ℂ, ∃ l : Fin 2 → ℂ, (∀ c, ‖l c‖ = 1) ∧
      Vᴴ * U * V = Matrix.diagonal l := by
  obtain ⟨p, q, l0, hpq, h1, h2⟩ := exists_unit_eigenvector U
  let V : Matrix (Fin 2) (Fin 2) ℂ := !![p, -star q; q, star p]
  have hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · simpa [V] using hpq
    · simp [V]; ring
    · simp [V]; ring
    · simp [V]; linear_combination (norm := (simp only [starRingEnd_apply]; ring)) hpq
  let D := Vᴴ * U * V
  have hD : D ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    have h := mul_mem (mul_mem (Unitary.star_mem hV) hU) hV
    exact h
  have hVV : Vᴴ * V = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hV
    exact h
  have hUV (i : Fin 2) : (U * V) i 0 = l0 * V i 0 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i
    · simpa [V] using h1
    · simpa [V] using h2
  have hD0 (i : Fin 2) : D i 0 = l0 * (1 : Matrix (Fin 2) (Fin 2) ℂ) i 0 := by
    rw [← hVV]
    simp only [D, Matrix.mul_assoc]
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hUV]; ring
  have hD00 : D 0 0 = l0 := by rw [hD0]; simp
  have hD10 : D 1 0 = 0 := by rw [hD0]; simp
  have hleft := Matrix.mem_unitaryGroup_iff'.mp hD
  have hright := Matrix.mem_unitaryGroup_iff.mp hD
  rw [Matrix.star_eq_conjTranspose] at hleft hright
  have e00 := congrFun (congrFun hleft 0) 0
  have f00 := congrFun (congrFun hright 0) 0
  have f11 := congrFun (congrFun hright 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    hD10, mul_zero, star_zero, zero_mul, add_zero, zero_add] at e00 f00 f11
  have hns (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
  have hD01 : D 0 1 = 0 := by
    have h : D 0 1 * star (D 0 1) = 0 := by linear_combination f00 - e00
    rcases mul_eq_zero.mp h with h | h
    · exact h
    · exact star_eq_zero.mp h
  have hnorm (z : ℂ) (h : star z * z = 1) : ‖z‖ = 1 := by
    rw [hns] at h
    have h' : Complex.normSq z = 1 := by exact_mod_cast h
    rw [Complex.normSq_eq_norm_sq] at h'
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).mp h'
  refine ⟨V, hV, ![D 0 0, D 1 1], ?_, ?_⟩
  · intro c
    fin_cases c
    · exact hnorm _ e00
    · exact hnorm _ (by rw [mul_comm]; exact f11)
  · change D = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hD10, hD01]

/-! ### Tensor powers -/

lemma tensorPower_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    tensorPower n A * tensorPower n B = tensorPower n (A * B) := productOp_mul _ _

lemma tensorPower_adjoint (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorPower n A)ᴴ = tensorPower n Aᴴ := productOp_conjTranspose _

lemma tensorPower_one : tensorPower n 1 = 1 := productOp_one

lemma tensorPower_diagonal_mulVec (l : Fin 2 → ℂ) (ψ : Qubits n → ℂ) (a : Qubits n) :
    (tensorPower n (Matrix.diagonal l) *ᵥ ψ) a = l 0 ^ (n - qWeight a) * l 1 ^ qWeight a * ψ a := by
  have hentry (b : Qubits n) : tensorPower n (Matrix.diagonal l) a b =
      if a = b then ∏ i, l (a i) else 0 := by
    rw [tensorPower, productOp_apply]
    simp only [Matrix.diagonal_apply]
    rw [Fintype.prod_ite_zero]
    by_cases h : a = b
    · rw [if_pos h, if_pos (congrFun h)]
    · rw [if_neg h, if_neg fun hc => h (funext hc)]
  have hprod : (∏ i, l (a i)) = l 0 ^ (n - qWeight a) * l 1 ^ qWeight a := by
    have h (i : Fin n) : l (a i) = if a i = 1 then l 1 else l 0 := by
      split_ifs with hi
      · rw [hi]
      · rw [show a i = 0 by omega]
    simp_rw [h]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_comm]
    congr 2
    have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i => a i = 1)
    rw [Finset.card_univ, Fintype.card_fin] at hc
    have : #{i | a i = 1} = qWeight a := rfl
    omega
  rw [Matrix.mulVec, dotProduct]
  simp_rw [hentry, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ a), hprod]

lemma IsPermInvariant.tensor_mulVec {ψ : Qubits n → ℂ} (h : IsPermInvariant ψ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) : IsPermInvariant (tensorPower n A *ᵥ ψ) := by
  intro σ a
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin 2))) _ _ fun b => ?_
  have hb : (Equiv.arrowCongr σ (Equiv.refl (Fin 2))) b = b ∘ σ.symm := rfl
  rw [hb, h σ.symm b]
  congr 1
  rw [tensorPower,
    productOp_apply, productOp_apply]
  refine Fintype.prod_equiv σ _ _ fun i => ?_
  simp

/-! ### Forward direction: from `U^{⊗n}` to residue classes -/

lemma localSpan_le_klSpace {u v : Qubits n → ℂ} {d k : ℕ} (hk : k < d)
    (h : ∀ A : Fin n → Matrix (Fin 2) (Fin 2) ℂ, opWeight A < d → productOp A ∈ klSpace u v) :
    localSpan n k ≤ klSpace u v := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨A, hA, rfl⟩
  exact h A (lt_of_le_of_lt hA hk)

private lemma conj_form (T E : Matrix (Qubits n) (Qubits n) ℂ) (p q : Qubits n → ℂ) :
    star (Tᴴ *ᵥ p) ⬝ᵥ (E *ᵥ (Tᴴ *ᵥ q)) = star p ⬝ᵥ ((T * E * Tᴴ) *ᵥ q) := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- **Opening reduction of Lemma 3 (physical form).** A PI `((n, 2, d))` code implementing
`Z^{1/m}` by `U^{⊗n}` becomes, after a transversal change of basis, a pair of Dicke words
satisfying the collective Knill--Laflamme equations, with a diagonal physical gate. -/
theorem hasDiagonalTransversalPhase_of_transversal {d m : ℕ} (hm : 2 ≤ m)
    (h : HasTransversalPICode n d m) : HasDiagonalTransversalPhase n d (phaseRoot m) := by
  obtain ⟨Q, hQ, U, hU, φ, u, v, hu, hv, huv, hQuv, hUu, hUv⟩ := h
  have hvu : star v ⬝ᵥ u = 0 := by
    rw [Matrix.star_dotProduct, huv, star_zero]
  obtain ⟨V, hV, l, hl, hdiag⟩ := unitary_diagonalize hU
  have hVV' : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hV
  let T := tensorPower n V
  have hTT : T * Tᴴ = 1 := by
    rw [tensorPower_adjoint, tensorPower_mul, hVV', tensorPower_one]
  -- the code vectors are permutation invariant
  have hrank (a b c : Qubits n → ℂ) : vecMulVec a b *ᵥ c = (b ⬝ᵥ c) • a := by
    rw [Matrix.vecMulVec_mulVec]; ext i; simp [mul_comm]
  have hQu : Q *ᵥ u = u := by
    rw [hQuv, Matrix.add_mulVec, hrank, hrank, hu, hvu, one_smul, zero_smul, add_zero]
  have hQv : Q *ᵥ v = v := by
    rw [hQuv, Matrix.add_mulVec, hrank, hrank, hv, huv, one_smul, zero_smul, zero_add]
  have hsu : IsPermInvariant u := by rw [← hQu]; exact hQ.symmetric u
  have hsv : IsPermInvariant v := by rw [← hQv]; exact hQ.symmetric v
  obtain ⟨x, hx⟩ := (hsu.tensor_mulVec Vᴴ).exists_dicke
  obtain ⟨y, hy⟩ := (hsv.tensor_mulVec Vᴴ).exists_dicke
  rw [← tensorPower_adjoint] at hx hy
  change Tᴴ *ᵥ u = _ at hx
  change Tᴴ *ᵥ v = _ at hy
  -- inner products
  have hform (E : Matrix (Qubits n) (Qubits n) ℂ) (p q : Qubits n → ℂ) := conj_form T E p q
  have hinner (p q : Qubits n → ℂ) : star (Tᴴ *ᵥ p) ⬝ᵥ (Tᴴ *ᵥ q) = star p ⬝ᵥ q := by
    have h := hform 1 p q
    rwa [Matrix.one_mulVec, mul_one, hTT, Matrix.one_mulVec] at h
  -- Knill--Laflamme conditions for all local product operators, in both frames
  have hpauli : ∀ A : Fin n → Matrix (Fin 2) (Fin 2) ℂ, opWeight A < d →
      productOp A ∈ klSpace u v := fun A hA =>
    productOp_mem_of_pauli (fun P hP => (compression_iff hu hv huv _).mp
      (by rw [← hQuv]; exact hQ.knill_laflamme P hP)) A hA
  have hlocal : ∀ A : Fin n → Matrix (Fin 2) (Fin 2) ℂ, opWeight A < d →
      productOp A ∈ klSpace (Tᴴ *ᵥ u) (Tᴴ *ᵥ v) := by
    intro A hA
    have hconj : T * productOp A * Tᴴ = productOp fun i => V * A i * Vᴴ := by
      rw [tensorPower_adjoint]
      change productOp _ * _ * productOp _ = _
      rw [productOp_mul, productOp_mul]
    have hw : opWeight (fun i => V * A i * Vᴴ) < d := by
      refine lt_of_le_of_lt (Finset.card_le_card fun i hi => ?_) hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      intro h1
      exact hi (by rw [h1, mul_one, hVV'])
    have h := hpauli _ hw
    rw [← hconj] at h
    rw [mem_klSpace] at h ⊢
    rw [hform, hform, hform, hform]
    exact h
  have hKL : DickeKnillLaflamme d x y := by
    rw [dickeKnillLaflamme_iff, ← hx, ← hy]
    refine ⟨by rw [hinner, hu], by rw [hinner, hv], by rw [hinner, hvu], fun s r hsr => ?_⟩
    have hmem := localSpan_le_klSpace hsr hlocal
      (collective_pow_mem_localSpan raiseQubit numberQubit s r)
    rw [mem_klSpace, hx, hy, dicke_collective_element, dicke_collective_element,
      dicke_collective_element, dicke_collective_element] at hmem
    exact hmem
  -- eigenvalue equations
  have heig (w' : Qubits n → ℂ) (c : ℂ) (hc : tensorPower n U *ᵥ w' = c • w') :
      tensorPower n (Matrix.diagonal l) *ᵥ (Tᴴ *ᵥ w') = c • (Tᴴ *ᵥ w') := by
    have h1 : tensorPower n (Matrix.diagonal l) = Tᴴ * tensorPower n U * T := by
      rw [← hdiag, tensorPower_adjoint, tensorPower_mul, tensorPower_mul]
    rw [h1, Matrix.mulVec_mulVec, Matrix.mul_assoc, hTT, mul_one, ← Matrix.mulVec_mulVec, hc,
      Matrix.mulVec_smul]
  have hl0 : l 0 ≠ 0 := fun h => by have := hl 0; rw [h, norm_zero] at this; exact zero_ne_one this
  have hsupp (z : Fin (n + 1) → ℂ) (w' : Qubits n → ℂ) (c : ℂ)
      (hz : Tᴴ *ᵥ w' = dickeVec z) (hc : tensorPower n U *ᵥ w' = c • w') :
      ∀ w : Fin (n + 1), z w ≠ 0 → (l 1 / l 0) ^ w.val = c / l 0 ^ n := by
    intro w hw
    have hwn : w.val ≤ n := by omega
    have h := congrFun (heig w' c hc) (stdLabel n w.val)
    rw [hz, tensorPower_diagonal_mulVec, qWeight_stdLabel hwn, Pi.smul_apply, smul_eq_mul] at h
    have hne : dickeVec z (stdLabel n w.val) ≠ 0 := by
      rw [dickeVec, qWeight_stdLabel hwn, dickeAmp, extAmp_fin]
      refine div_ne_zero hw ?_
      have : (0 : ℝ) < n.choose w.val := by exact_mod_cast Nat.choose_pos hwn
      exact_mod_cast (Real.sqrt_pos.mpr this).ne'
    have h' := mul_right_cancel₀ hne h
    rw [div_pow, div_eq_div_iff (pow_ne_zero _ hl0) (pow_ne_zero _ hl0), ← h']
    have hsplit : l 0 ^ n = l 0 ^ (n - w.val) * l 0 ^ w.val := by
      rw [← pow_add, Nat.sub_add_cancel hwn]
    rw [hsplit]
    ring
  have hphase : Complex.exp (Real.pi / m * Complex.I) = phaseRoot m := by
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    rw [phaseRoot]
    congr 1
    push_cast
    field_simp
  refine ⟨x, y, l 1 / l 0, Complex.exp (φ * Complex.I) / l 0 ^ n, hKL, ?_, ?_, ?_⟩
  · rw [norm_div, hl 0, hl 1, div_one]
  · exact hsupp x u _ hx hUu
  · intro w hw
    rw [hsupp y v _ hy hUv w hw, hphase]
    ring

/-- A PI `((n, 2, d))` code implementing `Z^{1/m}` transversally has the residue-class form of
Lemma 3: `N = 2mk`, shift `a = jk`, `1 ≤ j < m`, `gcd(j, 2m) = 1`. -/
theorem hasPhasePICode_of_transversal {d m : ℕ} (hm : 2 ≤ m)
    (h : HasTransversalPICode n d m) : HasPhasePICode n d m :=
  hasPhasePICode_of_diagonal_transversal hm (hasDiagonalTransversalPhase_of_transversal hm h)

/-! ### Converse: matrix elements of products of matrix units -/

/-- Identity or a matrix unit on one qubit. -/
def unitLetter : Option (Fin 2 × Fin 2) → Matrix (Fin 2) (Fin 2) ℂ
  | none => 1
  | some c => Matrix.single c.1 c.2 1

/-- Sites on which a unit word acts. -/
def unitSupport (f : Fin n → Option (Fin 2 × Fin 2)) : Finset (Fin n) := {i | f i ≠ none}
/-- Output label on the support, zero elsewhere. -/
def unitOut (f : Fin n → Option (Fin 2 × Fin 2)) : Qubits n := fun i => (f i).elim 0 Prod.fst
/-- Input label on the support, zero elsewhere. -/
def unitIn (f : Fin n → Option (Fin 2 × Fin 2)) : Qubits n := fun i => (f i).elim 0 Prod.snd

private lemma unitOp_apply (f : Fin n → Option (Fin 2 × Fin 2)) (a b : Qubits n) :
    productOp (fun i => unitLetter (f i)) a b =
      if (∀ i ∈ unitSupport f, a i = unitOut f i) ∧
        b = (fun i => if i ∈ unitSupport f then unitIn f i else a i) then 1 else 0 := by
  have hentry (i : Fin n) : unitLetter (f i) (a i) (b i) =
      if (i ∈ unitSupport f → a i = unitOut f i) ∧
        b i = (if i ∈ unitSupport f then unitIn f i else a i) then 1 else 0 := by
    rcases hfi : f i with _ | c
    · have hns : i ∉ unitSupport f := by simp [unitSupport, hfi]
      simp only [unitLetter, hns, if_false, false_implies, true_and, Matrix.one_apply, eq_comm]
    · have hs : i ∈ unitSupport f := by simp [unitSupport, hfi]
      simp only [unitLetter, hs, if_true, true_implies, unitOut, unitIn, hfi, Option.elim_some,
        Matrix.single_apply, eq_comm]
  rw [productOp_apply]
  simp_rw [hentry]
  rw [Fintype.prod_boole]
  by_cases h : (∀ i ∈ unitSupport f, a i = unitOut f i) ∧
      b = (fun i => if i ∈ unitSupport f then unitIn f i else a i)
  · rw [if_pos h, if_pos fun i => ⟨h.1 i, congrFun h.2 i⟩]
  · rw [if_neg h, if_neg fun hc => h ⟨fun i => (hc i).1, funext fun i => (hc i).2⟩]

private lemma weight_split (S : Finset (Fin n)) (a α : Qubits n)
    (hS : ∀ i ∈ S, a i = α i) (hα : ∀ i, i ∉ S → α i = 0) :
    qWeight a = qWeight α + #{i ∈ Sᶜ | a i = 1} := by
  rw [qWeight, qWeight, ← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_compl]
    by_cases hi : i ∈ S
    · simp [hi, hS i hi]
    · simp [hi, hα i hi]
  · rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at hi hi'
    rw [hα i hi'.1] at hi
    exact zero_ne_one hi

/-- Matrix elements of a unit word between functions of the Hamming weight. -/
private lemma unitOp_element (f : Fin n → Option (Fin 2 × Fin 2)) (g h : ℕ → ℂ) :
    star (fun a : Qubits n => g (qWeight a)) ⬝ᵥ
      (productOp (fun i => unitLetter (f i)) *ᵥ fun b => h (qWeight b)) =
    ∑ k ∈ range (n - #(unitSupport f) + 1), ((n - #(unitSupport f)).choose k : ℂ) *
      (star (g (qWeight (unitOut f) + k)) * h (qWeight (unitIn f) + k)) := by
  rw [← sum_fixed_on (unitSupport f) (unitOut f)
    (fun k => star (g (qWeight (unitOut f) + k)) * h (qWeight (unitIn f) + k)), dotProduct]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hout : ∀ i, i ∉ unitSupport f → unitOut f i = 0 := fun i hi => by
    have : f i = none := by simpa [unitSupport] using hi
    simp [unitOut, this]
  have hin : ∀ i, i ∉ unitSupport f → unitIn f i = 0 := fun i hi => by
    have : f i = none := by simpa [unitSupport] using hi
    simp [unitIn, this]
  have hmul : (productOp (fun i => unitLetter (f i)) *ᵥ fun b => h (qWeight b)) a =
      if ∀ i ∈ unitSupport f, a i = unitOut f i then
        h (qWeight (unitIn f) + #{i ∈ (unitSupport f)ᶜ | a i = 1}) else 0 := by
    rw [Matrix.mulVec, dotProduct]
    simp_rw [unitOp_apply]
    by_cases hc : ∀ i ∈ unitSupport f, a i = unitOut f i
    · rw [if_pos hc, Finset.sum_eq_single
        (fun i => if i ∈ unitSupport f then unitIn f i else a i : Qubits n)
        (fun b _ hb => by rw [if_neg fun h => hb h.2, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨hc, rfl⟩, one_mul]
      congr 1
      rw [weight_split (unitSupport f) _ (unitIn f) (fun i hi => by simp [hi]) hin]
      congr 2
      ext i
      simp only [Finset.mem_filter, Finset.mem_compl]
      refine and_congr_right fun hi => ?_
      simp [hi]
    · rw [if_neg hc]
      exact Finset.sum_eq_zero fun b _ => by rw [if_neg fun h => hc h.1, zero_mul]
  rw [hmul]
  split_ifs with hc
  · rw [Pi.star_apply, ← weight_split (unitSupport f) a (unitOut f) hc hout]
  · rw [mul_zero]

/-- The polynomial `Q(w) = (n-ℓ)!/n! · w^{\underline q} (n-s-w)^{\underline{e}}`. -/
private def elementPoly (n l q s e : ℕ) : Polynomial ℂ :=
  Polynomial.C (((n - l).factorial : ℂ) / (n.factorial : ℂ)) *
    (descPochhammer ℂ q * (descPochhammer ℂ e).comp
      (Polynomial.C ((n - s : ℕ) : ℂ) - Polynomial.X))

private lemma elementPoly_natDegree_le (n l q s e : ℕ) :
    (elementPoly n l q s e).natDegree ≤ q + e := by
  unfold elementPoly
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_mul_le).trans ?_)
  rw [descPochhammer_natDegree]
  refine Nat.add_le_add_left ((Polynomial.natDegree_comp_le).trans ?_) _
  rw [descPochhammer_natDegree]
  have h : (Polynomial.C ((n - s : ℕ) : ℂ) - Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  exact (Nat.mul_le_mul_left e h).trans_eq (mul_one e)

private lemma elementPoly_eval {n l q s e w : ℕ} (hw : w + s ≤ n) :
    (elementPoly n l q s e).eval (w : ℂ) = ((n - l).factorial : ℂ) / (n.factorial : ℂ) *
      ((w.descFactorial q : ℂ) * ((n - s - w).descFactorial e : ℂ)) := by
  have h : ((n - s : ℕ) : ℂ) - (w : ℂ) = ((n - s - w : ℕ) : ℂ) := by
    rw [Nat.cast_sub (by omega : w ≤ n - s)]
  rw [elementPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, h,
    descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_descFactorial]

/-- Factorial identity behind the reduction of local to collective operators. -/
private lemma local_factorial_identity {n l p q s k : ℕ} (hps : p = q + s) (hpl : p ≤ l)
    (hln : l ≤ n) (hk : k ≤ n - l) :
    n.factorial * (n - l).choose k =
      n.choose (p + k) * (p + k).descFactorial s *
        ((n - l).factorial * ((q + k).descFactorial q * (n - s - (q + k)).descFactorial (l - p))) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hk
  have h2 := Nat.choose_mul_factorial_mul_factorial (show p + k ≤ n by omega)
  have h3 := Nat.factorial_mul_descFactorial (show s ≤ p + k by omega)
  have h4 := Nat.factorial_mul_descFactorial (show q ≤ q + k by omega)
  have h5 := Nat.factorial_mul_descFactorial (show l - p ≤ n - s - (q + k) by omega)
  rw [show p + k - s = q + k by omega] at h3
  rw [Nat.add_sub_cancel_left] at h4
  rw [show n - s - (q + k) - (l - p) = n - l - k by omega] at h5
  rw [show n - (p + k) = n - s - (q + k) by omega] at h2
  have hpos : 0 < k.factorial * (n - l - k).factorial :=
    Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc n.factorial * (n - l).choose k * (k.factorial * (n - l - k).factorial)
      = n.factorial * ((n - l).choose k * k.factorial * (n - l - k).factorial) := by ring
    _ = n.factorial * (n - l).factorial := by rw [h1]
    _ = (n.choose (p + k) * (p + k).factorial * (n - s - (q + k)).factorial) *
          (n - l).factorial := by rw [h2]
    _ = (n.choose (p + k) * ((k.factorial * (q + k).descFactorial q) * (p + k).descFactorial s) *
          ((n - l - k).factorial * (n - s - (q + k)).descFactorial (l - p))) *
          (n - l).factorial := by rw [h4, h3, h5]
    _ = _ := by ring

private lemma sum_shiftTerm_poly (x y : Fin (n + 1) → ℂ) (s : ℕ) (Q : Polynomial ℂ) :
    (∑ w ∈ range (n + 1), shiftTerm x y s (fun w => Q.eval (w : ℂ)) w) =
      ∑ j ∈ range (Q.natDegree + 1), Q.coeff j * collectiveShift x y s j := by
  simp_rw [collectiveShift_eq_range, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [shiftTerm]
  split_ifs
  · rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · simp

/-- A unit word that raises the weight by `s ≥ 0` has the matrix elements of a polynomial in
`W` of degree `≤ ℓ - s` followed by `J₊ˢ`. -/
private lemma unitOp_dicke_element (f : Fin n → Option (Fin 2 × Fin 2)) {s : ℕ}
    (hs : qWeight (unitOut f) = qWeight (unitIn f) + s) (x y : Fin (n + 1) → ℂ) :
    star (dickeVec y) ⬝ᵥ (productOp (fun i => unitLetter (f i)) *ᵥ dickeVec x) =
      ∑ w ∈ range (n + 1), shiftTerm x y s (fun w => (elementPoly n #(unitSupport f)
        (qWeight (unitIn f)) s (#(unitSupport f) - qWeight (unitOut f))).eval (w : ℂ)) w := by
  set l := #(unitSupport f) with hl
  set p := qWeight (unitOut f) with hp
  set q := qWeight (unitIn f) with hq
  have hln : l ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hpl : p ≤ l := by
    refine Finset.card_le_card fun i hi => ?_
    by_contra hns
    have hf : f i = none := by simpa [unitSupport] using hns
    have hi' := (Finset.mem_filter.mp hi).2
    simp [unitOut, hf] at hi'
  refine (unitOp_element f (dickeAmp y) (dickeAmp x)).trans ?_
  rw [← hl, ← hp, ← hq]
  refine Finset.sum_of_injOn (fun k => q + k) (fun a _ b _ h => by simpa using h) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.coe_range, Set.mem_Iio] at hk ⊢
    omega
  · intro w _ hnot
    simp only [shiftTerm]
    split_ifs with hwn
    · rw [elementPoly_eval hwn]
      by_cases hwq : w < q
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hwq]; simp
      · have hbig : n - s - w < l - p := by
          by_contra hc
          refine hnot ⟨w - q, ?_, by simp only; omega⟩
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hbig]; simp
    · rfl
  · intro k hk
    have hkl : k ≤ n - l := by simp only [Finset.mem_range] at hk; omega
    have hwn : q + k + s ≤ n := by omega
    have hpk : p + k = q + k + s := by omega
    simp only [shiftTerm]
    rw [if_pos hwn, elementPoly_eval hwn, hpk, dickeAmp, dickeAmp, star_div₀]
    have hid := local_factorial_identity hs hpl hln hkl
    rw [hpk] at hid
    have hpos1 : (0 : ℝ) < n.choose (q + k + s) := by exact_mod_cast Nat.choose_pos hwn
    have hpos2 : (0 : ℝ) < n.choose (q + k) := by
      exact_mod_cast Nat.choose_pos (show q + k ≤ n by omega)
    have h1 : ((√(n.choose (q + k + s) : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hpos1).ne'
    have h2 : ((√(n.choose (q + k) : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hpos2).ne'
    have hsq : ((√(n.choose (q + k + s) : ℝ) : ℝ) : ℂ) * ((√(n.choose (q + k + s) : ℝ) : ℝ) : ℂ) =
        (n.choose (q + k + s) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos1.le]; simp
    have hL : ((√(n.choose (q + k + s) : ℝ) : ℝ) : ℂ) * ((q + k + s).descFactorial s : ℂ) =
        (shiftElem n (q + k) s : ℂ) * ((√(n.choose (q + k) : ℝ) : ℝ) : ℂ) := by
      exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) (sqrt_choose_desc hwn)
    have h4 : star ((√(n.choose (q + k + s) : ℝ) : ℝ) : ℂ) =
        ((√(n.choose (q + k + s) : ℝ) : ℝ) : ℂ) := Complex.conj_ofReal _
    have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hid' : (n.factorial : ℂ) * ((n - l).choose k : ℂ) =
        (n.choose (q + k + s) : ℂ) * ((q + k + s).descFactorial s : ℂ) *
          (((n - l).factorial : ℂ) * (((q + k).descFactorial q : ℂ) *
            ((n - s - (q + k)).descFactorial (l - p) : ℂ))) := by exact_mod_cast hid
    -- the scalar identity
    have hscalar : ((n - l).choose k : ℂ) /
        (((√(n.choose (q + k + s) : ℝ) : ℝ) : ℂ) * ((√(n.choose (q + k) : ℝ) : ℝ) : ℂ)) =
        (shiftElem n (q + k) s : ℂ) * (((n - l).factorial : ℂ) / (n.factorial : ℂ) *
          (((q + k).descFactorial q : ℂ) * ((n - s - (q + k)).descFactorial (l - p) : ℂ))) := by
      rw [div_eq_iff (mul_ne_zero h1 h2)]
      apply mul_left_cancel₀ hfac
      rw [hid', ← hsq]
      field_simp
      linear_combination (((n - l).factorial : ℂ) *
        ((n - s - (q + k)).descFactorial (l - p) : ℂ)) * hL
    rw [h4]
    calc ((n - l).choose k : ℂ) * (star (extAmp y (q + k + s)) /
          ((√(n.choose (q + k + s) : ℝ) : ℝ) : ℂ) *
            (extAmp x (q + k) / ((√(n.choose (q + k) : ℝ) : ℝ) : ℂ)))
        = star (extAmp y (q + k + s)) * extAmp x (q + k) * (((n - l).choose k : ℂ) /
            (((√(n.choose (q + k + s) : ℝ) : ℝ) : ℂ) *
              ((√(n.choose (q + k) : ℝ) : ℝ) : ℂ))) := by
          rw [div_mul_div_comm]; ring
      _ = _ := by rw [hscalar]; ring

private lemma unitOp_mem_of_raise {d : ℕ} {x y : Fin (n + 1) → ℂ}
    (hKL : ∀ s r, s + r < d → collectiveShift x x s r = collectiveShift y y s r ∧
      collectiveShift x y s r = 0 ∧ collectiveShift y x s r = 0)
    (f : Fin n → Option (Fin 2 × Fin 2)) (hf : #(unitSupport f) < d)
    (hle : qWeight (unitIn f) ≤ qWeight (unitOut f)) :
    productOp (fun i => unitLetter (f i)) ∈ klSpace (dickeVec x) (dickeVec y) := by
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hle
  have hpl : qWeight (unitOut f) ≤ #(unitSupport f) := by
    refine Finset.card_le_card fun i hi => ?_
    by_contra hns
    have hfi : f i = none := by simpa [unitSupport] using hns
    have hi' := (Finset.mem_filter.mp hi).2
    simp [unitOut, hfi] at hi'
  have hdeg := elementPoly_natDegree_le n #(unitSupport f) (qWeight (unitIn f)) s
    (#(unitSupport f) - qWeight (unitOut f))
  have key : ∀ j ∈ range ((elementPoly n #(unitSupport f) (qWeight (unitIn f)) s
      (#(unitSupport f) - qWeight (unitOut f))).natDegree + 1), s + j < d := by
    intro j hj
    have := Finset.mem_range.mp hj
    omega
  rw [mem_klSpace]
  simp only [unitOp_dicke_element f hs, sum_shiftTerm_poly]
  refine ⟨Finset.sum_congr rfl fun j hj => by rw [(hKL s j (key j hj)).1],
    Finset.sum_eq_zero fun j hj => by rw [(hKL s j (key j hj)).2.1, mul_zero],
    Finset.sum_eq_zero fun j hj => by rw [(hKL s j (key j hj)).2.2, mul_zero]⟩

private lemma unitLetter_swap (c : Option (Fin 2 × Fin 2)) :
    (unitLetter c)ᴴ = unitLetter (c.map Prod.swap) := by
  rcases c with _ | c
  · simp [unitLetter]
  · simp [unitLetter, Matrix.conjTranspose_single]

/-- Unit words on fewer than `d` sites satisfy the Knill--Laflamme conditions. -/
private lemma unitOp_mem {d : ℕ} {x y : Fin (n + 1) → ℂ}
    (hKL : ∀ s r, s + r < d → collectiveShift x x s r = collectiveShift y y s r ∧
      collectiveShift x y s r = 0 ∧ collectiveShift y x s r = 0)
    (f : Fin n → Option (Fin 2 × Fin 2)) (hf : #(unitSupport f) < d) :
    productOp (fun i => unitLetter (f i)) ∈ klSpace (dickeVec x) (dickeVec y) := by
  rcases le_total (qWeight (unitIn f)) (qWeight (unitOut f)) with h | h
  · exact unitOp_mem_of_raise hKL f hf h
  · apply klSpace_adjoint
    rw [productOp_conjTranspose]
    simp_rw [unitLetter_swap]
    have hsup : unitSupport (fun i => (f i).map Prod.swap) = unitSupport f := by
      ext i; simp [unitSupport]
    have hout : unitOut (fun i => (f i).map Prod.swap) = unitIn f := by
      funext i; rcases hfi : f i with _ | c <;> simp [unitOut, unitIn, hfi]
    have hin : unitIn (fun i => (f i).map Prod.swap) = unitOut f := by
      funext i; rcases hfi : f i with _ | c <;> simp [unitOut, unitIn, hfi]
    exact unitOp_mem_of_raise hKL (fun i => (f i).map Prod.swap) (by rw [hsup]; exact hf)
      (by rw [hin, hout]; exact h)

/-- **The collective equations imply the Knill--Laflamme conditions** for every Pauli operator
of weight `< d`. -/
lemma pauliString_mem_of_dicke {d : ℕ} {x y : Fin (n + 1) → ℂ}
    (hKL : ∀ s r, s + r < d → collectiveShift x x s r = collectiveShift y y s r ∧
      collectiveShift x y s r = 0 ∧ collectiveShift y x s r = 0)
    (P : Fin n → Fin 4) (hP : pauliWeight P < d) :
    pauliString P ∈ klSpace (dickeVec x) (dickeVec y) := by
  let k : Fin n → Option (Fin 2 × Fin 2) → ℂ := fun i c =>
    c.elim (if P i = 0 then 1 else 0) fun c => if P i = 0 then 0 else pauli (P i) c.1 c.2
  have hexp : pauliString P = ∑ f : Fin n → Option (Fin 2 × Fin 2), (∏ i, k i (f i)) •
      productOp fun i => unitLetter (f i) := by
    rw [← productOp_expand k unitLetter, pauliString]
    refine congrArg productOp (funext fun i => ?_)
    rw [Fintype.sum_option]
    by_cases hi : P i = 0
    · have h0 : pauli 0 = 1 := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [pauli]
      simp [k, hi, h0, unitLetter]
    · simp only [k, hi, if_false, Option.elim_none, Option.elim_some, zero_smul, zero_add,
        unitLetter, Matrix.smul_single, smul_eq_mul, mul_one]
      rw [Fintype.sum_prod_type]
      exact Matrix.matrix_eq_sum_single _
  rw [hexp]
  refine Submodule.sum_mem _ fun f _ => ?_
  by_cases hz : ∃ i, P i = 0 ∧ f i ≠ none
  · obtain ⟨i, hi, hfi⟩ := hz
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hfi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [k, hc, hi]), zero_smul]
    exact Submodule.zero_mem _
  · push Not at hz
    refine Submodule.smul_mem _ _ (unitOp_mem hKL f
      (lt_of_le_of_lt (Finset.card_le_card fun i hi => ?_) hP))
    simp only [unitSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact fun h => hi (hz i h)

/-- **Converse of the reduction.** Dicke words satisfying the collective equations with a
diagonal phase gate span a PI `((n, 2, d))` code on `n` qubits implementing `Z^{1/m}`. -/
theorem hasTransversalPICode_of_diagonal {d m : ℕ} (hm : 2 ≤ m)
    (h : HasDiagonalTransversalPhase n d (phaseRoot m)) : HasTransversalPICode n d m := by
  obtain ⟨x, y, ζ, μ, hC, hζ, hx, hy⟩ := h
  obtain ⟨hu, hv, hvu, hKL⟩ := (dickeKnillLaflamme_iff x y).mp hC
  have huv : star (dickeVec x) ⬝ᵥ dickeVec y = 0 := by
    rw [Matrix.star_dotProduct, hvu, star_zero]
  set u := dickeVec x with hudef
  set v := dickeVec y with hvdef
  have hrank (a b c : Qubits n → ℂ) : vecMulVec a b *ᵥ c = (b ⬝ᵥ c) • a := by
    rw [Matrix.vecMulVec_mulVec]; ext i; simp [mul_comm]
  have htr (a : Qubits n → ℂ) : (vecMulVec a (star a)).trace = star a ⬝ᵥ a := by
    rw [Matrix.trace, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by simp [vecMulVec_apply, mul_comm]
  have hherm (a : Qubits n → ℂ) : (vecMulVec a (star a))ᴴ = vecMulVec a (star a) := by
    ext i j; simp [vecMulVec_apply, mul_comm]
  have hQ : IsPICode n 2 d (vecMulVec u (star u) + vecMulVec v (star v)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [Matrix.conjTranspose_add, hherm, hherm]
    · rw [add_mul, mul_add, mul_add, Matrix.vecMulVec_mul_vecMulVec,
        Matrix.vecMulVec_mul_vecMulVec, Matrix.vecMulVec_mul_vecMulVec,
        Matrix.vecMulVec_mul_vecMulVec, hu, hv, huv, hvu]
      ext i j
      simp [vecMulVec_apply]
    · rw [Matrix.trace_add, htr, htr, hu, hv]; norm_num
    · intro ψ σ a
      rw [Matrix.add_mulVec, hrank, hrank]
      simp only [Pi.add_apply, Pi.smul_apply]
      rw [hudef, hvdef, dickeVec_permInvariant x σ a, dickeVec_permInvariant y σ a]
    · intro P hP
      exact (compression_iff hu hv huv _).mpr (pauliString_mem_of_dicke hKL P hP)
  -- the diagonal gate
  let U : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, ζ]
  have hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext c
    fin_cases c
    · simp
    · have h : ζ * star ζ = 1 := by
        rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; simp
      simpa using h
  -- `μ` is a phase
  have hμ : ‖μ‖ = 1 := by
    obtain ⟨w, hw⟩ : ∃ w, x w ≠ 0 := by
      by_contra! h0
      have := hC.norm_x
      simp [h0] at this
    rw [← hx w hw, norm_pow, hζ, one_pow]
  have hμexp : Complex.exp ((μ.arg : ℝ) * Complex.I) = μ := by
    have h := Complex.norm_mul_exp_arg_mul_I μ
    rwa [hμ, Complex.ofReal_one, one_mul] at h
  have hact (z : Fin (n + 1) → ℂ) (c : ℂ) (hz : ∀ w, z w ≠ 0 → ζ ^ w.val = c) :
      tensorPower n U *ᵥ dickeVec z = c • dickeVec z := by
    funext a
    rw [tensorPower_diagonal_mulVec, Pi.smul_apply, smul_eq_mul]
    have hw := qWeight_le a
    by_cases h0 : z ⟨qWeight a, by omega⟩ = 0
    · have : dickeVec z a = 0 := by
        rw [dickeVec, dickeAmp, extAmp, dif_pos (by omega : qWeight a < n + 1), h0, zero_div]
      rw [this, mul_zero, mul_zero]
    · have h1 := hz _ h0
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul] at h1 ⊢
      rw [h1]
  have hphase : Complex.exp (Real.pi / m * Complex.I) = phaseRoot m := by
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    rw [phaseRoot]
    congr 1
    push_cast
    field_simp
  refine ⟨_, hQ, U, hU, μ.arg, u, v, hu, hv, huv, rfl, ?_, ?_⟩
  · rw [hμexp]; exact hact x μ hx
  · rw [hμexp, hphase]; exact hact y _ hy

/-- **Lemma 3, opening reduction, as an equivalence.** For `m ≥ 2`, a PI `((n, 2, d))` code on
`n` qubits implementing `Z^{1/m}` transversally exists if and only if a residue-class code with
`N = 2mk`, `a = jk`, `1 ≤ j < m`, `gcd(j, 2m) = 1` exists. -/
theorem hasTransversalPICode_iff {d m : ℕ} (hm : 2 ≤ m) :
    HasTransversalPICode n d m ↔ HasPhasePICode n d m :=
  ⟨hasPhasePICode_of_transversal hm, fun h => hasTransversalPICode_of_diagonal hm
    (hasDiagonalTransversalPhase_of_residue hm h)⟩

/-- The minimum blocklength of Section I equals the minimum over residue-class codes. -/
theorem nMinTransversal_eq {d m : ℕ} (hm : 2 ≤ m) : nMinTransversal d m = nMinPIPhase d m := by
  unfold nMinTransversal nMinPIPhase
  congr 1
  ext n
  exact hasTransversalPICode_iff hm

end InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
