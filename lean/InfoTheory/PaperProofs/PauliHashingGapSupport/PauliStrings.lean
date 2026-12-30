import InfoTheory.PaperProofs.PauliHashingGapSupport.GrowingBlocks
import InfoTheory.PaperProofs.PauliHashingGapSupport.QuantumBridge

/-!
# `n`-Qubit Pauli Strings, Parseval Orthogonality, and Channel Action

Provides the `n`-qubit Pauli algebra needed for **Theorem 3** (Item 6):
- `pauliString n k`: `n`-fold Kronecker product of single-qubit Pauli matrices.
- `pauliCoeff n M k`: real Pauli coefficient `Tr(P_k M).re`.
- Orthogonality (`pauliString_trace_mul`), Parseval identity (`pauli_parseval`),
  Pauli completeness (`pauli_reconstruct`), and channel action (`pauliCoeff_channelPowerApply`).
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-- `n`-qubit Pauli string `P_k = ⊗_{i : Fin n} P_{k i}`. -/
def pauliString (n : ℕ) (k : Fin n → Fin 4) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  kronPowerMat n (fun i => pauliMat (k i))

/-- Real Pauli coefficient `M_k = (Tr(P_k M)).re`. -/
def pauliCoeff (n : ℕ) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (k : Fin n → Fin 4) : ℝ :=
  ((pauliString n k * M).trace).re

theorem pauliString_isHermitian : ∀ (n : ℕ) (k : Fin n → Fin 4), (pauliString n k).IsHermitian
  | 0, _ => by
    ext a b
    have ha : a = ⟨0, by simp⟩ := Fin.ext (by have := a.2; simp at this; omega)
    have hb : b = ⟨0, by simp⟩ := Fin.ext (by have := b.2; simp at this; omega)
    subst ha; subst hb; simp [pauliString, kronPowerMat, Matrix.conjTranspose_apply]
  | n + 1, k => kronMat_isHermitian (pauliString_isHermitian n _) (pauliMat_isHermitian _)

theorem pauliString_mul_self : ∀ (n : ℕ) (k : Fin n → Fin 4),
    pauliString n k * pauliString n k = 1
  | 0, _ => by
    ext a b
    have ha : a = ⟨0, by simp⟩ := Fin.ext (by have := a.2; simp at this; omega)
    have hb : b = ⟨0, by simp⟩ := Fin.ext (by have := b.2; simp at this; omega)
    subst ha; subst hb; simp [pauliString, kronPowerMat, Matrix.mul_apply]
  | n + 1, k => by
    change kronMat (pauliString n _) (pauliMat _) * kronMat (pauliString n _) (pauliMat _) =
      (1 : Matrix (Fin (2 ^ n * 2)) (Fin (2 ^ n * 2)) ℂ)
    rw [kronMat_mul, pauliString_mul_self n, pauliMat_mul_self, kronMat_one]

theorem pauliString_zero : ∀ (n : ℕ), pauliString n (fun _ => 0) = 1
  | 0 => by
    ext a b
    have ha : a = ⟨0, by simp⟩ := Fin.ext (by have := a.2; simp at this; omega)
    have hb : b = ⟨0, by simp⟩ := Fin.ext (by have := b.2; simp at this; omega)
    subst ha; subst hb; simp [pauliString, kronPowerMat]
  | n + 1 => by
    change kronMat (pauliString n (fun _ => 0)) (pauliMat 0) =
      (1 : Matrix (Fin (2 ^ n * 2)) (Fin (2 ^ n * 2)) ℂ)
    rw [pauliString_zero n]; simpa [pauliMat, pauliI] using kronMat_one (2 ^ n) 2

theorem pauliString_trace_mul : ∀ (n : ℕ) (k l : Fin n → Fin 4),
    (pauliString n k * pauliString n l).trace = if k = l then (2 ^ n : ℂ) else 0
  | 0, k, l => by
    have hkl : k = l := funext fun i => Fin.elim0 i
    subst hkl
    rw [pauliString_mul_self 0]
    simp [Matrix.trace, Matrix.diag]
  | n + 1, k, l => by
    change (kronMat (pauliString n (fun i => k i.castSucc)) (pauliMat (k (Fin.last n))) *
            kronMat (pauliString n (fun i => l i.castSucc)) (pauliMat (l (Fin.last n)))).trace = _
    rw [kronMat_mul, kronMat_trace, pauliString_trace_mul n, pauliMat_trace_mul]
    by_cases hkl : k = l
    · subst hkl; simp [pow_succ]
    · rw [if_neg hkl]
      by_cases h1 : (fun i : Fin n => k i.castSucc) = (fun i : Fin n => l i.castSucc)
      · have h2 : k (Fin.last n) ≠ l (Fin.last n) := by
          intro hlast; apply hkl; funext i
          by_cases hi : i = Fin.last n
          · rw [hi]; exact hlast
          · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi; exact congrFun h1 j
        simp [h1, h2]
      · simp [h1]

/-- Pauli completeness: every `2^n × 2^n` complex matrix equals
`(1 / 2^n) ∑_k Tr(P_k M) P_k`. -/
theorem pauli_reconstruct : ∀ (n : ℕ) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
    M = (((1 / (2 ^ n : ℝ)) : ℝ) : ℂ) •
      ∑ k : Fin n → Fin 4, ((pauliString n k * M).trace) • pauliString n k
  | 0, M => by
    ext a b
    have ha : a = ⟨0, by simp⟩ := Fin.ext (by have := a.2; simp at this; omega)
    have hb : b = ⟨0, by simp⟩ := Fin.ext (by have := b.2; simp at this; omega)
    subst ha; subst hb
    have h1 : (Finset.univ : Finset (Fin 0 → Fin 4)) = {fun i => Fin.elim0 i} := by
      ext f; simp [funext_iff]
    rw [h1]
    simp only [Finset.sum_singleton, Matrix.smul_apply, smul_eq_mul, pow_zero, div_one,
      Complex.ofReal_one, one_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply]
    simp [pauliString, kronPowerMat]
  | n + 1, M => by
    let e : (Fin n → Fin 4) × Fin 4 ≃ (Fin (n + 1) → Fin 4) :=
      { toFun := fun ⟨f, x⟩ => Fin.snoc f x
        invFun := fun g => ⟨fun i => g i.castSucc, g (Fin.last n)⟩
        left_inv := fun ⟨f, x⟩ => by ext i <;> simp [Fin.snoc]
        right_inv := fun g => by
          ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc] }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have h2 : ∀ (A : Matrix (Fin 2) (Fin 2) ℂ),
        A = ((1 / 2 : ℝ) : ℂ) • ∑ x : Fin 4, (pauliMat x * A).trace • pauliMat x := by
      intro A; ext a b; fin_cases a <;> fin_cases b <;>
        simp [Fin.sum_univ_four, pauliMat, pauliI, pauliX, pauliY, pauliZ, Matrix.trace,
          Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply] <;>
        ring_nf <;> simp [Complex.I_sq] <;> ring
    let B : Fin 4 → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := fun x =>
      Matrix.of fun r_hi c_hi =>
        ∑ u : Fin 2, ∑ v : Fin 2, pauliMat x u v *
          M ⟨r_hi.1 * 2 + v.1, by have h1 := r_hi.2; have h2 := v.2; rw [pow_succ]; omega⟩
            ⟨c_hi.1 * 2 + u.1, by have h1 := c_hi.2; have h2 := u.2; rw [pow_succ]; omega⟩
    have hP_eq : ∀ (f : Fin n → Fin 4) (x : Fin 4),
        pauliString (n + 1) (e (f, x)) = kronMat (pauliString n f) (pauliMat x) := by
      intro f x
      show kronMat (kronPowerMat n (fun j => pauliMat (Fin.snoc (α := fun _ => Fin 4) f x j.castSucc)))
        (pauliMat (Fin.snoc (α := fun _ => Fin 4) f x (Fin.last n))) = _
      simp only [Fin.snoc_castSucc, Fin.snoc_last]; rfl
    have htr_eq : ∀ (f : Fin n → Fin 4) (x : Fin 4),
        (pauliString (n + 1) (e (f, x)) * M).trace = (pauliString n f * B x).trace := by
      intro f x
      rw [hP_eq f x]
      let M' : Matrix (Fin (2 ^ n * 2)) (Fin (2 ^ n * 2)) ℂ := M
      change (kronMat (pauliString n f) (pauliMat x) * M').trace = _
      let e2 : Fin (2 ^ n) × Fin 2 ≃ Fin (2 ^ n * 2) := finProdFinEquiv
      have hreidx : ∀ g : Fin (2 ^ n * 2) → ℂ,
          ∑ idx : Fin (2 ^ n * 2), g idx =
          ∑ r : Fin (2 ^ n), ∑ u : Fin 2, g ⟨r.1 * 2 + u.1, by have h1 := r.2; have h2 := u.2; omega⟩ := by
        intro g; rw [← Equiv.sum_comp e2, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun u _ => ?_
        congr 1; ext; simp [e2, finProdFinEquiv]; ring
      have hdm_div : ∀ (r : Fin (2 ^ n)) (u : Fin 2), (r.1 * 2 + u.1) / 2 = r.1 := fun r u => by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2), Nat.div_eq_of_lt u.2, zero_add]
      have hdm_mod : ∀ (r : Fin (2 ^ n)) (u : Fin 2), (r.1 * 2 + u.1) % 2 = u.1 := fun r u => by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt u.2]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, B, Matrix.of_apply]
      rw [hreidx]
      conv_lhs => arg 2; ext c_hi; arg 2; ext u; rw [hreidx]
      refine Finset.sum_congr rfl fun c_hi _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r_hi _ => ?_
      simp only [kronMat, Matrix.of_apply, hdm_div, hdm_mod, Fin.eta, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      refine Finset.sum_congr rfl fun v _ => ?_
      have hM' : M' ⟨r_hi.1 * 2 + v.1, by have h1 := r_hi.2; have h2 := v.2; omega⟩
          ⟨c_hi.1 * 2 + u.1, by have h1 := c_hi.2; have h2 := u.2; omega⟩ =
          M ⟨r_hi.1 * 2 + v.1, by have h1 := r_hi.2; have h2 := v.2; rw [pow_succ]; omega⟩
            ⟨c_hi.1 * 2 + u.1, by have h1 := c_hi.2; have h2 := u.2; rw [pow_succ]; omega⟩ := rfl
      rw [hM']; ring
    have hih : ∀ x : Fin 4,
        B x = (((1 / (2 ^ n : ℝ)) : ℝ) : ℂ) •
          ∑ f : Fin n → Fin 4, ((pauliString n f * B x).trace) • pauliString n f :=
      fun x => pauli_reconstruct n (B x)
    ext r c
    let r_hi : Fin (2 ^ n) := ⟨r.1 / 2, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq r.2 (pow_succ' 2 n))⟩
    let r_lo : Fin 2 := ⟨r.1 % 2, Nat.mod_lt _ (by norm_num)⟩
    let c_hi : Fin (2 ^ n) := ⟨c.1 / 2, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq c.2 (pow_succ' 2 n))⟩
    let c_lo : Fin 2 := ⟨c.1 % 2, Nat.mod_lt _ (by norm_num)⟩
    have hr_eq : r = ⟨r_hi.1 * 2 + r_lo.1, by have h1 := r_hi.2; have h2 := r_lo.2; rw [pow_succ]; omega⟩ := by
      ext; dsimp [r_hi, r_lo]; omega
    have hc_eq : c = ⟨c_hi.1 * 2 + c_lo.1, by have h1 := c_hi.2; have h2 := c_lo.2; rw [pow_succ]; omega⟩ := by
      ext; dsimp [c_hi, c_lo]; omega
    let M_block : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun u v =>
      M ⟨r_hi.1 * 2 + u.1, by have h1 := r_hi.2; have h2 := u.2; rw [pow_succ]; omega⟩
        ⟨c_hi.1 * 2 + v.1, by have h1 := c_hi.2; have h2 := v.2; rw [pow_succ]; omega⟩
    have hM_rc : M r c = M_block r_lo c_lo := by rw [hr_eq, hc_eq]; rfl
    rw [hM_rc]
    have h2rc := congrFun (congrFun (h2 M_block) r_lo) c_lo
    rw [h2rc]
    have hBx_eq : ∀ x : Fin 4, (pauliMat x * M_block).trace = B x r_hi c_hi := by
      intro x; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, M_block, B]
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, hBx_eq]
    rw [Finset.sum_comm]
    have hfactor : (((1 / (2 ^ (n + 1) : ℝ)) : ℝ) : ℂ) =
        ((1 / 2 : ℝ) : ℂ) * (((1 / (2 ^ n : ℝ)) : ℝ) : ℂ) := by
      push_cast; rw [pow_succ]; ring
    rw [hfactor, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hih_rc := congrFun (congrFun (hih x) r_hi) c_hi
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul] at hih_rc
    rw [hih_rc, mul_assoc]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [htr_eq f x]
    have hP_rc : pauliString (n + 1) (e (f, x)) r c = pauliString n f r_hi c_hi * pauliMat x r_lo c_lo := by
      rw [hP_eq f x]; rfl
    rw [hP_rc]; ring

/-- For Hermitian `M`, `Tr(P_k M)` is real (its imaginary part vanishes). -/
theorem pauliString_trace_mul_im_eq_zero {n : ℕ} {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    (hM : M.IsHermitian) (k : Fin n → Fin 4) :
    ((pauliString n k * M).trace).im = 0 := by
  have h1 : (pauliString n k * M).trace = star ((pauliString n k * M).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hM.eq,
      (pauliString_isHermitian n k).eq, Matrix.trace_mul_comm]
  have him := congrArg Complex.im h1
  simp [Complex.star_def] at him
  linarith

/-- **Parseval / Pauli orthogonality** for Hermitian `n`-qubit matrices:
`∑_k (pauliCoeff n M k)^2 = 2^n * Tr(M^2).re`. -/
theorem pauli_parseval {n : ℕ} {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hM : M.IsHermitian) :
    ∑ k : Fin n → Fin 4, pauliCoeff n M k ^ 2 = (2 ^ n : ℝ) * ((M * M).trace).re := by
  have hrec := pauli_reconstruct n M
  have htr : (M * M).trace =
      (((1 / (2 ^ n : ℝ)) : ℝ) : ℂ) * ∑ k : Fin n → Fin 4, ((pauliString n k * M).trace) ^ 2 := by
    conv_lhs => arg 1; rhs; rw [hrec]
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm M (pauliString n k), sq]
  have hre := congrArg Complex.re htr
  have hterm : ∀ k : Fin n → Fin 4,
      (((pauliString n k * M).trace) ^ 2).re = pauliCoeff n M k ^ 2 := by
    intro k
    have him := pauliString_trace_mul_im_eq_zero hM k
    rw [sq, Complex.mul_re, him, mul_zero, sub_zero, ← sq]; rfl
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum] at hre
  simp_rw [hterm] at hre
  have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
  rw [hre]; field_simp [h2n]

/-- **Channel action on Pauli coefficients** for `pauliQuantumChannel p`:
`pauliCoeff n (B^{⊗ n}(η)) k = (∏_i λ_{k_i}) * pauliCoeff n η k`. -/
theorem pauliCoeff_channelPowerApply (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) (n : ℕ) (η : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (k : Fin n → Fin 4) :
    pauliCoeff n (channelPowerApply (pauliQuantumChannel p hp_nn hp_sum) n η) k =
      (∏ i : Fin n, pauliMultiplier p (k i)) * pauliCoeff n η k := by
  let N := pauliQuantumChannel p hp_nn hp_sum
  let K : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun i => N.kraus i
  have hB_Pk : ∀ (m : ℕ) (f : Fin m → Fin 4),
      channelPowerApply N m (pauliString m f) =
        ((∏ i : Fin m, pauliMultiplier p (f i) : ℝ) : ℂ) • pauliString m f := by
    intro m
    induction m with
    | zero =>
      intro f
      unfold channelPowerApply
      rw [Finset.sum_eq_single Fin.elim0]
      · ext a b
        have ha : a = ⟨0, by simp⟩ := Fin.ext (by have := a.2; simp at this; omega)
        have hb : b = ⟨0, by simp⟩ := Fin.ext (by have := b.2; simp at this; omega)
        subst ha; subst hb; simp [pauliString, kronPowerMat, Matrix.mul_apply]
      · intro s _ hs; exact absurd (funext fun i => i.elim0) hs
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ m ih =>
      intro f
      let e : (Fin m → Fin 4) × Fin 4 ≃ (Fin (m + 1) → Fin 4) :=
        { toFun := fun ⟨g, x⟩ => Fin.snoc g x
          invFun := fun h => ⟨fun i => h i.castSucc, h (Fin.last m)⟩
          left_inv := fun ⟨g, x⟩ => by ext i <;> simp [Fin.snoc]
          right_inv := fun h => by
            ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc] }
      change ∑ s : Fin (m + 1) → Fin 4,
          kronPowerMat (m + 1) (fun i => K (s i)) * pauliString (m + 1) f *
            (kronPowerMat (m + 1) (fun i => K (s i)))ᴴ = _
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      have hterm : ∀ (g : Fin m → Fin 4) (x : Fin 4),
          kronPowerMat (m + 1) (fun i => K (e (g, x) i)) * pauliString (m + 1) f *
            (kronPowerMat (m + 1) (fun i => K (e (g, x) i)))ᴴ =
          kronMat (kronPowerMat m (fun i => K (g i)) * pauliString m (fun i => f i.castSucc) *
                    (kronPowerMat m (fun i => K (g i)))ᴴ)
                  (K x * pauliMat (f (Fin.last m)) * (K x)ᴴ) := by
        intro g x
        have hsnoc : (fun i : Fin m => K (e (g, x) i.castSucc)) = (fun i => K (g i)) :=
          funext fun i => by simp [e, Fin.snoc]
        have hlast : K (e (g, x) (Fin.last m)) = K x := by simp [e, Fin.snoc]
        change kronMat (kronPowerMat m (fun i => K (e (g, x) i.castSucc))) (K (e (g, x) (Fin.last m))) *
            kronMat (pauliString m (fun i => f i.castSucc)) (pauliMat (f (Fin.last m))) *
            (kronMat (kronPowerMat m (fun i => K (e (g, x) i.castSucc))) (K (e (g, x) (Fin.last m))))ᴴ = _
        rw [hsnoc, hlast, kronMat_conjTranspose, kronMat_mul, kronMat_mul]
      simp_rw [hterm]
      change ∑ g : Fin m → Fin 4, ∑ x : Fin 4,
          kronMat (kronPowerMat m (fun i => K (g i)) * pauliString m (fun i => f i.castSucc) *
                    (kronPowerMat m (fun i => K (g i)))ᴴ)
                  (K x * pauliMat (f (Fin.last m)) * (K x)ᴴ) = _
      have hsum_x : ∀ g : Fin m → Fin 4,
          ∑ x : Fin 4, kronMat (kronPowerMat m (fun i => K (g i)) *
              pauliString m (fun i => f i.castSucc) * (kronPowerMat m (fun i => K (g i)))ᴴ)
            (K x * pauliMat (f (Fin.last m)) * (K x)ᴴ) =
          kronMat (kronPowerMat m (fun i => K (g i)) *
              pauliString m (fun i => f i.castSucc) * (kronPowerMat m (fun i => K (g i)))ᴴ)
            ((pauliMultiplier p (f (Fin.last m)) : ℂ) • pauliMat (f (Fin.last m))) := by
        intro g
        have hB1 : ∑ x : Fin 4, K x * pauliMat (f (Fin.last m)) * (K x)ᴴ =
            (pauliMultiplier p (f (Fin.last m)) : ℂ) • pauliMat (f (Fin.last m)) := by
          rw [← pauliB_pauliMat hp_sum (f (Fin.last m)), ← pauliQuantumChannel_applyMat p hp_nn hp_sum]
          rfl
        rw [← hB1]
        ext r c; simp [kronMat, Matrix.sum_apply, Finset.mul_sum]
      simp_rw [hsum_x]
      have hsum_g : ∑ g : Fin m → Fin 4,
          kronMat (kronPowerMat m (fun i => K (g i)) *
              pauliString m (fun i => f i.castSucc) * (kronPowerMat m (fun i => K (g i)))ᴴ)
            ((pauliMultiplier p (f (Fin.last m)) : ℂ) • pauliMat (f (Fin.last m))) =
          kronMat (channelPowerApply N m (pauliString m (fun i => f i.castSucc)))
            ((pauliMultiplier p (f (Fin.last m)) : ℂ) • pauliMat (f (Fin.last m))) := by
        change _ = kronMat (∑ g : Fin m → Fin 4, kronPowerMat m (fun i => K (g i)) *
              pauliString m (fun i => f i.castSucc) * (kronPowerMat m (fun i => K (g i)))ᴴ) _
        ext r c; simp [kronMat, Matrix.sum_apply, Finset.sum_mul]
      change ∑ g : Fin m → Fin 4, kronMat _ _ =
        (((∏ i : Fin (m + 1), pauliMultiplier p (f i) : ℝ) : ℂ) •
          kronMat (pauliString m (fun i => f i.castSucc)) (pauliMat (f (Fin.last m))))
      rw [hsum_g, ih (fun i => f i.castSucc), Fin.prod_univ_castSucc]
      ext r c; simp [kronMat]; ring
  have htr : (pauliString n k * channelPowerApply N n η).trace =
      (channelPowerApply N n (pauliString n k) * η).trace := by
    unfold channelPowerApply
    rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hK_H : (kronPowerMat n (fun i => N.kraus (s i))).IsHermitian := by
      have hgen : ∀ (m : ℕ) (g : Fin m → Fin 4),
          (kronPowerMat m (fun i => K (g i))).IsHermitian := by
        intro m
        induction m with
        | zero =>
          intro _; ext a b
          have ha : a = ⟨0, by simp⟩ := Fin.ext (by have := a.2; simp at this; omega)
          have hb : b = ⟨0, by simp⟩ := Fin.ext (by have := b.2; simp at this; omega)
          subst ha; subst hb; simp [kronPowerMat, Matrix.conjTranspose_apply]
        | succ m ihm =>
          intro g
          refine kronMat_isHermitian (ihm _) ?_
          dsimp [K, N, pauliQuantumChannel]
          rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
            (pauliMat_isHermitian _).eq]
      exact hgen n s
    dsimp only
    rw [hK_H.eq]
    let Ks := kronPowerMat n (fun i => N.kraus (s i))
    calc (pauliString n k * (Ks * η * Ks)).trace
        = ((pauliString n k * Ks * η) * Ks).trace := by simp only [Matrix.mul_assoc]
      _ = (Ks * (pauliString n k * Ks * η)).trace := Matrix.trace_mul_comm _ _
      _ = (Ks * pauliString n k * Ks * η).trace := by simp only [Matrix.mul_assoc]
  unfold pauliCoeff
  rw [htr, hB_Pk n k, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

end

end InfoTheory.PaperProofs.PauliHashingGap
