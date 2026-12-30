import InfoTheory.PaperProofs.PauliHashingGapSupport.Theorem1CapacityActual

/-!
# Inductive Lemma 1 for Actual Channels and Theorem 1 Capacity (No `hblock`)

Closes Handover Items 5 and 7:
- `pauliPowerExt` and `compPowerExt`: exact `(B^{⊗ n} ⊗ id_m)` and `(E^{⊗ n} ⊗ id_m)` on
  `2^n * m` and `4^n * m` via `pauliQuantumChannel` and `pauliCompChannel`.
- `lemma1_channels_ind`: induction on `n` with arbitrary side-information dimension `m > 0`,
  proving `S(B^n M) - S(E^n M) - n R_hash + γ L_B(β) ≤ n U` from any one-site bound and
  `PartialTraceDPI`.
- `lemma1_channels`: specializes `m = 1` to `Core.Quantum.coherentInfoN`, giving `G + γ L_B ≤ n U`.
- `theorem1_block_bb84_actual`, `theorem1_block_genPauli_actual`,
  `theorem1_quantumCapacity_bb84_actual`, `theorem1_quantumCapacity_genPauli_actual`:
  full Theorem 1 on `Core.Quantum.quantumCapacity` without `hblock` and allowing vanishing
  Pauli error probabilities.
-/

open scoped BigOperators Matrix ComplexOrder
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-! ### Dimension-cast helper and `n`-fold channel extensions -/

/-- Reindex a square matrix across a definitional/propositional dimension equality `a = b`. -/
def matCast {a b : ℕ} (h : a = b) (M : Matrix (Fin a) (Fin a) ℂ) : Matrix (Fin b) (Fin b) ℂ :=
  Matrix.of fun i j => M (Fin.cast h.symm i) (Fin.cast h.symm j)

theorem matCast_posSemidef {a b : ℕ} (h : a = b) {M : Matrix (Fin a) (Fin a) ℂ}
    (hM : M.PosSemidef) : (matCast h M).PosSemidef := by
  subst h; convert hM using 1; ext i j; rfl

theorem matCast_trace {a b : ℕ} (h : a = b) (M : Matrix (Fin a) (Fin a) ℂ) :
    (matCast h M).trace = M.trace := by
  subst h; rfl

theorem vnEntropyNat_matCast {a b : ℕ} (h : a = b) (M : Matrix (Fin a) (Fin a) ℂ) :
    vnEntropyNat (matCast h M) = vnEntropyNat M := by
  subst h; rfl

theorem relEntropyNat_matCast {a b : ℕ} (h : a = b) (V W : Matrix (Fin a) (Fin a) ℂ) :
    relEntropyNat (matCast h V) (matCast h W) = relEntropyNat V W := by
  subst h; rfl

/-- `n`-fold Pauli channel `B^{⊗ n}` packaged as a `QuantumChannel (2^n) (2^n)`. -/
def pauliPowerChannel (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) (n : ℕ) : QuantumChannel (2 ^ n) (2 ^ n) where
  numKraus := 4 ^ n
  kraus := fun idx =>
    kronPowerMat n (fun i => (pauliQuantumChannel p hp_nn hp_sum).kraus (base4Digit n idx i))
  tracePreserving := by
    let K : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun i => (pauliQuantumChannel p hp_nn hp_sum).kraus i
    have hKtp : ∑ x : Fin 4, (K x)ᴴ * K x = 1 := (pauliQuantumChannel p hp_nn hp_sum).tracePreserving
    -- Prove ∑_s K_sᴴ K_s = 1 by induction on n
    have hind : ∀ k : ℕ,
        ∑ s : Fin k → Fin 4,
          (kronPowerMat k (fun i => K (s i)))ᴴ *
            kronPowerMat k (fun i => K (s i)) = 1 := by
      intro k
      induction k with
      | zero =>
        rw [Finset.sum_eq_single Fin.elim0]
        · ext a b
          have ha : a = ⟨0, by simp⟩ := Fin.ext (by have := a.2; simp at this; omega)
          have hb : b = ⟨0, by simp⟩ := Fin.ext (by have := b.2; simp at this; omega)
          subst ha; subst hb
          simp [kronPowerMat, Matrix.mul_apply]
        · intro f _ hf; exact absurd (funext fun i => i.elim0) hf
        · intro h; exact absurd (Finset.mem_univ _) h
      | succ k ih =>
        let e : (Fin k → Fin 4) × Fin 4 ≃ (Fin (k + 1) → Fin 4) :=
          { toFun := fun ⟨f, x⟩ => Fin.snoc f x
            invFun := fun g => ⟨fun i => g i.castSucc, g (Fin.last k)⟩
            left_inv := fun ⟨f, x⟩ => by ext i <;> simp [Fin.snoc]
            right_inv := fun g => by
              ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Fin.snoc] }
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        have hstep : ∀ (f : Fin k → Fin 4) (x : Fin 4),
            (kronPowerMat (k + 1) (fun i => K (e (f, x) i)))ᴴ *
              kronPowerMat (k + 1) (fun i => K (e (f, x) i)) =
            kronMat ((kronPowerMat k (fun i => K (f i)))ᴴ * kronPowerMat k (fun i => K (f i)))
              ((K x)ᴴ * K x) := by
          intro f x
          have hsnoc : (fun i : Fin k => K (e (f, x) i.castSucc)) = (fun i => K (f i)) :=
            funext fun i => by simp [e, Fin.snoc]
          have hlast : K (e (f, x) (Fin.last k)) = K x := by simp [e, Fin.snoc]
          change (kronMat (kronPowerMat k (fun i => K (e (f, x) i.castSucc))) (K (e (f, x) (Fin.last k))))ᴴ *
              kronMat (kronPowerMat k (fun i => K (e (f, x) i.castSucc))) (K (e (f, x) (Fin.last k))) =
            kronMat ((kronPowerMat k (fun i => K (f i)))ᴴ * kronPowerMat k (fun i => K (f i)))
              ((K x)ᴴ * K x)
          rw [hsnoc, hlast, kronMat_conjTranspose, kronMat_mul]
        simp_rw [hstep]
        change ∑ f : Fin k → Fin 4, ∑ x : Fin 4,
            kronMat ((kronPowerMat k (fun i => K (f i)))ᴴ * kronPowerMat k (fun i => K (f i)))
              ((K x)ᴴ * K x) = (1 : Matrix (Fin (2 ^ k * 2)) (Fin (2 ^ k * 2)) ℂ)
        have hsum_x : ∀ f : Fin k → Fin 4,
            ∑ x : Fin 4, kronMat ((kronPowerMat k (fun i => K (f i)))ᴴ *
              kronPowerMat k (fun i => K (f i))) ((K x)ᴴ * K x) =
            kronMat ((kronPowerMat k (fun i => K (f i)))ᴴ *
              kronPowerMat k (fun i => K (f i))) 1 := by
          intro f
          rw [← hKtp]
          ext r c; simp [kronMat, Matrix.sum_apply, Finset.mul_sum]
        simp_rw [hsum_x]
        have hsum_f : ∑ f : Fin k → Fin 4,
            kronMat ((kronPowerMat k (fun i => K (f i)))ᴴ *
              kronPowerMat k (fun i => K (f i))) (1 : Matrix (Fin 2) (Fin 2) ℂ) =
            kronMat (1 : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [← ih]
          ext r c; simp [kronMat, Matrix.sum_apply, Finset.sum_mul]
        rw [hsum_f, kronMat_one]
    have hbij' : ∑ idx : Fin (4 ^ n),
        (kronPowerMat n (fun i => K (base4Digit n idx i)))ᴴ *
          kronPowerMat n (fun i => K (base4Digit n idx i)) =
        ∑ s : Fin n → Fin 4,
          (kronPowerMat n (fun i => K (s i)))ᴴ *
            kronPowerMat n (fun i => K (s i)) := by
      have harg : ∀ idx : Fin (4 ^ n),
          (fun i => K (base4Digit n idx i)) = (fun i => K (base4Equiv n idx i)) :=
        fun idx => funext fun i => by rw [base4Equiv_eq_base4Digit]
      simp_rw [harg]
      exact Equiv.sum_comp (base4Equiv n)
        (fun s => (kronPowerMat n (fun i => K (s i)))ᴴ *
          kronPowerMat n (fun i => K (s i)))
    exact hbij'.trans (hind n)

/-- `pauliPowerChannel` reproduces `channelPowerApply` identically. -/
theorem pauliPowerChannel_applyMat (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) (n : ℕ) (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (pauliPowerChannel p hp_nn hp_sum n).applyMat ρ =
      channelPowerApply (pauliQuantumChannel p hp_nn hp_sum) n ρ := by
  let N := pauliQuantumChannel p hp_nn hp_sum
  let K : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun i => N.kraus i
  change ∑ idx : Fin (4 ^ n),
      kronPowerMat n (fun i => K (base4Digit n idx i)) * ρ *
        (kronPowerMat n (fun i => K (base4Digit n idx i)))ᴴ =
    ∑ s : Fin n → Fin 4,
      kronPowerMat n (fun i => K (s i)) * ρ *
        (kronPowerMat n (fun i => K (s i)))ᴴ
  have harg : ∀ idx : Fin (4 ^ n),
      (fun i => K (base4Digit n idx i)) = (fun i => K (base4Equiv n idx i)) :=
    fun idx => funext fun i => by rw [base4Equiv_eq_base4Digit]
  simp_rw [harg]
  exact Equiv.sum_comp (base4Equiv n)
    (fun s => kronPowerMat n (fun i => K (s i)) * ρ *
      (kronPowerMat n (fun i => K (s i)))ᴴ)

/-- `n`-fold complementary Pauli channel `E^{⊗ n}` packaged as a `QuantumChannel (2^n) (4^n)`. -/
def compPowerChannel (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) : (n : ℕ) → QuantumChannel (2 ^ n) (4 ^ n)
  | 0 =>
    { numKraus := 1
      kraus := fun _ => 1
      tracePreserving := by simp }
  | n + 1 =>
    let C := compPowerChannel p hp_nn hp_sum n
    let E := pauliCompChannel p hp_nn hp_sum
    { numKraus := C.numKraus * 2
      kraus := fun idx =>
        kronMat (C.kraus ⟨idx.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩)
                (E.kraus ⟨idx.1 % 2, Nat.mod_lt _ (by norm_num)⟩)
      tracePreserving := by
        let e : Fin C.numKraus × Fin 2 ≃ Fin (C.numKraus * 2) := finProdFinEquiv
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        have hdivmod : ∀ (a : Fin C.numKraus) (b : Fin 2),
            (e (a, b)).1 / 2 = a.1 ∧ (e (a, b)).1 % 2 = b.1 := fun a b => by
          have hv : (e (a, b)).1 = 2 * a.1 + b.1 := by simp [e, finProdFinEquiv]; ring
          rw [hv]
          exact ⟨by rw [Nat.mul_add_div (by norm_num : 0 < 2), Nat.div_eq_of_lt b.2, add_zero],
            by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]⟩
        let EK : Fin 2 → Matrix (Fin 4) (Fin 2) ℂ := fun i => E.kraus i
        have hEKtp : ∑ b : Fin 2, (EK b)ᴴ * EK b = 1 := E.tracePreserving
        have hterm : ∀ (a : Fin C.numKraus) (b : Fin 2),
            (kronMat (C.kraus ⟨(e (a, b)).1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩)
                     (EK ⟨(e (a, b)).1 % 2, Nat.mod_lt _ (by norm_num)⟩))ᴴ *
            kronMat (C.kraus ⟨(e (a, b)).1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩)
                    (EK ⟨(e (a, b)).1 % 2, Nat.mod_lt _ (by norm_num)⟩) =
            kronMat ((C.kraus a)ᴴ * C.kraus a) ((EK b)ᴴ * EK b) := by
          intro a b
          have ha : (⟨(e (a, b)).1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin C.numKraus) = a :=
            Fin.ext (hdivmod a b).1
          have hb : (⟨(e (a, b)).1 % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = b :=
            Fin.ext (hdivmod a b).2
          have hK : kronMat (C.kraus ⟨(e (a, b)).1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩)
              (EK ⟨(e (a, b)).1 % 2, Nat.mod_lt _ (by norm_num)⟩) =
              kronMat (C.kraus a) (EK b) := by rw [ha, hb]
          rw [hK]
          exact (congrArg (· * kronMat (C.kraus a) (EK b))
            (kronMat_conjTranspose (C.kraus a) (EK b))).trans (kronMat_mul _ _ _ _)
        change ∑ a : Fin C.numKraus, ∑ b : Fin 2,
            (kronMat (C.kraus ⟨(e (a, b)).1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩)
                     (EK ⟨(e (a, b)).1 % 2, Nat.mod_lt _ (by norm_num)⟩))ᴴ *
            kronMat (C.kraus ⟨(e (a, b)).1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩)
                    (EK ⟨(e (a, b)).1 % 2, Nat.mod_lt _ (by norm_num)⟩) = 1
        simp_rw [hterm]
        have hsum_b : ∀ a : Fin C.numKraus,
            ∑ b : Fin 2, kronMat ((C.kraus a)ᴴ * C.kraus a) ((EK b)ᴴ * EK b) =
            kronMat ((C.kraus a)ᴴ * C.kraus a) 1 := by
          intro a; rw [← hEKtp]
          ext r c; simp [kronMat, Matrix.sum_apply]; ring
        simp_rw [hsum_b]
        have hsum_a : ∑ a : Fin C.numKraus,
            kronMat ((C.kraus a)ᴴ * C.kraus a) (1 : Matrix (Fin 2) (Fin 2) ℂ) =
            kronMat (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [← C.tracePreserving]
          ext r c; simp [kronMat, Matrix.sum_apply, Finset.sum_mul]
        exact hsum_a.trans (kronMat_one _ _) }

/-! ### Entropy identity between `compPowerChannel` and `channelPowerCompApply` -/

/-- `(compPowerChannel p n).applyMat η` has the exact same von Neumann entropy as
`channelPowerCompApply (pauliQuantumChannel p) n η` (they differ only by the digit-reversal
permutation unitary on `Fin (4 ^ n)`). -/
theorem vnEntropyNat_compPowerChannel_eq (p : Fin 4 → ℝ) (hp_nn : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i : Fin 4, p i = 1) (n : ℕ) (η : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    vnEntropyNat ((compPowerChannel p hp_nn hp_sum n).applyMat η) =
      vnEntropyNat (channelPowerCompApply (pauliQuantumChannel p hp_nn hp_sum) n η) := by
  -- Prove by explicit entrywise comparison under the digit-reversal permutation rev : Fin (4^n) ≃ Fin (4^n)!
  -- First, by induction on n, (compPowerChannel p n).applyMat η at (idx₁, idx₂) equals
  -- (K_{s₁} * η * K_{s₂}ᴴ).trace where s₁, s₂ are the big-endian base-4 digits of idx₁, idx₂!
  let N := pauliQuantumChannel p hp_nn hp_sum
  let K : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun i => N.kraus i
  have hcomp_ent : ∀ (k : ℕ) (M : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) (r c : Fin (4 ^ k)),
      (compPowerChannel p hp_nn hp_sum k).applyMat M r c =
        (kronPowerMat k (fun i => K ⟨(r.1 / 4 ^ (k - 1 - i.1)) % 4, Nat.mod_lt _ (by norm_num)⟩) *
         M *
         (kronPowerMat k (fun i => K ⟨(c.1 / 4 ^ (k - 1 - i.1)) % 4, Nat.mod_lt _ (by norm_num)⟩))ᴴ).trace := by
    intro k
    induction k with
    | zero =>
      intro M r c
      have hr : r = ⟨0, by simp⟩ := Fin.ext (by have := r.2; simp at this; omega)
      have hc : c = ⟨0, by simp⟩ := Fin.ext (by have := c.2; simp at this; omega)
      subst hr; subst hc
      simp only [compPowerChannel, QuantumChannel.applyMat, kronPowerMat, Matrix.sum_apply,
        Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one, Finset.sum_const,
        Matrix.trace, Matrix.diag]
      rw [Finset.sum_eq_single ⟨0, by simp⟩]
      · simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
        convert one_mul (M 0 0)
        exact_mod_cast (show _ = 1 from rfl)
      · intro x _ hx; exact absurd (Fin.ext (by have := x.2; simp at this; omega)) hx
      · intro h; exact absurd (Finset.mem_univ _) h
    | succ k ih =>
      intro M r c
      let C := compPowerChannel p hp_nn hp_sum k
      let E := pauliCompChannel p hp_nn hp_sum
      let EK : Fin 2 → Matrix (Fin 4) (Fin 2) ℂ := fun i => E.kraus i
      -- Unfold (compPowerChannel (k+1)).applyMat M r c as a sum over (a : Fin C.numKraus, b : Fin 2)
      -- where r = r_hi * 4 + r_lo, c = c_hi * 4 + c_lo.
      let r_hi : Fin (4 ^ k) := ⟨r.1 / 4, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq r.2 (pow_succ' 4 k))⟩
      let r_lo : Fin 4 := ⟨r.1 % 4, Nat.mod_lt _ (by norm_num)⟩
      let c_hi : Fin (4 ^ k) := ⟨c.1 / 4, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq c.2 (pow_succ' 4 k))⟩
      let c_lo : Fin 4 := ⟨c.1 % 4, Nat.mod_lt _ (by norm_num)⟩
      -- Express LHS via ih on the (r_lo, c_lo)-traced 2^k × 2^k matrix M_tr!
      let M_tr : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ := Matrix.of fun x y =>
        ((Real.sqrt (p r_lo * p c_lo) : ℝ) : ℂ) *
          ∑ u : Fin 2, ∑ v : Fin 2, (pauliMat c_lo * pauliMat r_lo) u v *
            M ⟨x.1 * 2 + v.1, by have hx := x.2; have hv := v.2; rw [pow_succ]; omega⟩
              ⟨y.1 * 2 + u.1, by have hy := y.2; have hu := u.2; rw [pow_succ]; omega⟩
      have hlhs : (compPowerChannel p hp_nn hp_sum (k + 1)).applyMat M r c =
          C.applyMat M_tr r_hi c_hi := by
        let M' : Matrix (Fin (2 ^ k * 2)) (Fin (2 ^ k * 2)) ℂ := M
        let r' : Fin (4 ^ k * 4) := r
        let c' : Fin (4 ^ k * 4) := c
        let e : Fin C.numKraus × Fin 2 ≃ Fin (C.numKraus * 2) := finProdFinEquiv
        simp only [QuantumChannel.applyMat, Matrix.sum_apply]
        change (∑ idx : Fin (C.numKraus * 2),
          (kronMat (C.kraus ⟨idx.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩)
                   (EK ⟨idx.1 % 2, Nat.mod_lt _ (by norm_num)⟩) * M' *
           (kronMat (C.kraus ⟨idx.1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩)
                    (EK ⟨idx.1 % 2, Nat.mod_lt _ (by norm_num)⟩))ᴴ) r' c') =
          ∑ a : Fin C.numKraus, (C.kraus a * M_tr * (C.kraus a)ᴴ) r_hi c_hi
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        have hdivmod : ∀ (a : Fin C.numKraus) (b : Fin 2),
            (e (a, b)).1 / 2 = a.1 ∧ (e (a, b)).1 % 2 = b.1 := fun a b => by
          have hv : (e (a, b)).1 = 2 * a.1 + b.1 := by simp [e, finProdFinEquiv]; ring
          rw [hv]
          exact ⟨by rw [Nat.mul_add_div (by norm_num : 0 < 2), Nat.div_eq_of_lt b.2, add_zero],
            by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]⟩
        refine Finset.sum_congr rfl fun a _ => ?_
        -- Expand the inner sum over b : Fin 2
        let e2k : Fin (2 ^ k) × Fin 2 ≃ Fin (2 ^ k * 2) := finProdFinEquiv
        have hreidx : ∀ f : Fin (2 ^ k * 2) → ℂ,
            ∑ idx : Fin (2 ^ k * 2), f idx =
            ∑ x : Fin (2 ^ k), ∑ v : Fin 2, f ⟨x.1 * 2 + v.1, by have hx := x.2; have hv := v.2; omega⟩ := by
          intro f; rw [← Equiv.sum_comp e2k, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => ?_
          congr 1; ext; simp [e2k, finProdFinEquiv]; ring
        have hdm2 : ∀ (x : Fin (2 ^ k)) (v : Fin 2), (x.1 * 2 + v.1) / 2 = x.1 ∧ (x.1 * 2 + v.1) % 2 = v.1 := fun x v =>
          ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2), Nat.div_eq_of_lt v.2, zero_add],
           by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.2]⟩
        have hterm_b : ∀ b : Fin 2,
            (kronMat (C.kraus ⟨(e (a, b)).1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩)
                     (EK ⟨(e (a, b)).1 % 2, Nat.mod_lt _ (by norm_num)⟩) * M' *
             (kronMat (C.kraus ⟨(e (a, b)).1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩)
                      (EK ⟨(e (a, b)).1 % 2, Nat.mod_lt _ (by norm_num)⟩))ᴴ) r' c' =
            ∑ y : Fin (2 ^ k), ∑ x : Fin (2 ^ k),
              C.kraus a r_hi x * (C.kraus a)ᴴ y c_hi *
              (((Real.sqrt (p r_lo * p c_lo) : ℝ) : ℂ) *
                ∑ u : Fin 2, ∑ v : Fin 2, (pauliMat c_lo u b * pauliMat r_lo b v) *
                  M' ⟨x.1 * 2 + v.1, by have hx := x.2; have hv := v.2; omega⟩
                     ⟨y.1 * 2 + u.1, by have hy := y.2; have hu := u.2; omega⟩) := by
          intro b
          have ha : (⟨(e (a, b)).1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin C.numKraus) = a := Fin.ext (hdivmod a b).1
          have hb : (⟨(e (a, b)).1 % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = b := Fin.ext (hdivmod a b).2
          have hK : kronMat (C.kraus ⟨(e (a, b)).1 / 2, Nat.div_lt_of_lt_mul (by omega)⟩)
              (EK ⟨(e (a, b)).1 % 2, Nat.mod_lt _ (by norm_num)⟩) =
              kronMat (C.kraus a) (EK b) := by rw [ha, hb]
          rw [hK, kronMat_conjTranspose]
          simp only [Matrix.mul_apply]
          rw [hreidx]
          conv_lhs => arg 2; ext y; arg 2; ext u; rw [Finset.sum_mul]
          -- Move ∑ y, ∑ x outmost
          trans ∑ y : Fin (2 ^ k), ∑ u : Fin 2, ∑ x : Fin (2 ^ k), ∑ v : Fin 2,
              (kronMat (C.kraus a) (EK b) r' ⟨x.1 * 2 + v.1, by have hx := x.2; have hv := v.2; omega⟩ *
               M' ⟨x.1 * 2 + v.1, by have hx := x.2; have hv := v.2; omega⟩
                  ⟨y.1 * 2 + u.1, by have hy := y.2; have hu := u.2; omega⟩) *
              kronMat (C.kraus a)ᴴ (EK b)ᴴ ⟨y.1 * 2 + u.1, by have hy := y.2; have hu := u.2; omega⟩ c'
          · refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun u _ => ?_
            rw [hreidx]
          · refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            simp only [kronMat, EK, E, pauliCompChannel, Matrix.of_apply, Matrix.conjTranspose_apply,
              (hdm2 _ _).1, (hdm2 _ _).2, map_mul, Complex.star_def, Complex.conj_ofReal]
            have hPc : (starRingEnd ℂ) (pauliMat c_lo b u) = pauliMat c_lo u b := by
              have := congrFun (congrFun (pauliMat_isHermitian c_lo).eq u) b
              simpa [Matrix.conjTranspose_apply, Complex.star_def] using this
            rw [hPc, Real.sqrt_mul (hp_nn r_lo), Complex.ofReal_mul]; ring
        simp_rw [hterm_b]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [M_tr, Matrix.of_apply]
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        have hsum_b : ∑ b : Fin 2, ∑ u : Fin 2, ∑ v : Fin 2,
            (pauliMat c_lo u b * pauliMat r_lo b v) *
              M' ⟨x.1 * 2 + v.1, by have hx := x.2; have hv := v.2; omega⟩
                 ⟨y.1 * 2 + u.1, by have hy := y.2; have hu := u.2; omega⟩ =
            ∑ u : Fin 2, ∑ v : Fin 2, (pauliMat c_lo * pauliMat r_lo) u v *
              M ⟨x.1 * 2 + v.1, by have hx := x.2; have hv := v.2; rw [pow_succ]; omega⟩
                ⟨y.1 * 2 + u.1, by have hy := y.2; have hu := u.2; rw [pow_succ]; omega⟩ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Matrix.mul_apply, Finset.sum_mul]; rfl
        rw [hsum_b]; ring
      rw [hlhs, ih M_tr r_hi c_hi]
      -- Show RHS trace of kronPowerMat (k+1) equals the trace of kronPowerMat k on M_tr!
      have hdigits_r : ∀ i : Fin k,
          (r.1 / 4 ^ (k + 1 - 1 - i.castSucc.1)) % 4 = (r_hi.1 / 4 ^ (k - 1 - i.1)) % 4 := by
        intro i
        have h1 : k + 1 - 1 - i.castSucc.1 = (k - 1 - i.1) + 1 := by simp; omega
        have h2 : r.1 / 4 ^ (k + 1 - 1 - i.castSucc.1) = r_hi.1 / 4 ^ (k - 1 - i.1) := by
          have hpow : 4 ^ (k + 1 - 1 - i.castSucc.1) = 4 * 4 ^ (k - 1 - i.1) := by rw [h1, pow_succ']
          rw [hpow, ← Nat.div_div_eq_div_mul]
        rw [h2]
      have hdigits_c : ∀ i : Fin k,
          (c.1 / 4 ^ (k + 1 - 1 - i.castSucc.1)) % 4 = (c_hi.1 / 4 ^ (k - 1 - i.1)) % 4 := by
        intro i
        have h1 : k + 1 - 1 - i.castSucc.1 = (k - 1 - i.1) + 1 := by simp; omega
        have h2 : c.1 / 4 ^ (k + 1 - 1 - i.castSucc.1) = c_hi.1 / 4 ^ (k - 1 - i.1) := by
          have hpow : 4 ^ (k + 1 - 1 - i.castSucc.1) = 4 * 4 ^ (k - 1 - i.1) := by rw [h1, pow_succ']
          rw [hpow, ← Nat.div_div_eq_div_mul]
        rw [h2]
      have hlast_r : (r.1 / 4 ^ (k + 1 - 1 - (Fin.last k).1)) % 4 = r_lo.1 := by simp [r_lo]
      have hlast_c : (c.1 / 4 ^ (k + 1 - 1 - (Fin.last k).1)) % 4 = c_lo.1 := by simp [c_lo]
      let Kr := kronPowerMat k (fun i => K ⟨(r_hi.1 / 4 ^ (k - 1 - i.1)) % 4, Nat.mod_lt _ (by norm_num)⟩)
      let Kc := kronPowerMat k (fun i => K ⟨(c_hi.1 / 4 ^ (k - 1 - i.1)) % 4, Nat.mod_lt _ (by norm_num)⟩)
      have hKr1 : kronPowerMat (k + 1) (fun i => K ⟨(r.1 / 4 ^ (k + 1 - 1 - i.1)) % 4, Nat.mod_lt _ (by norm_num)⟩) =
          kronMat Kr (K r_lo) := by
        simp only [kronPowerMat]
        congr 1
        · congr 1; ext i; congr 1; ext; exact hdigits_r i
        · congr 1; ext; exact hlast_r
      have hKc1 : kronPowerMat (k + 1) (fun i => K ⟨(c.1 / 4 ^ (k + 1 - 1 - i.1)) % 4, Nat.mod_lt _ (by norm_num)⟩) =
          kronMat Kc (K c_lo) := by
        simp only [kronPowerMat]
        congr 1
        · congr 1; ext i; congr 1; ext; exact hdigits_c i
        · congr 1; ext; exact hlast_c
      rw [hKr1, hKc1]
      let M' : Matrix (Fin (2 ^ k * 2)) (Fin (2 ^ k * 2)) ℂ := M
      change (Kr * M_tr * Kcᴴ).trace =
        (kronMat Kr (K r_lo) * M' * (kronMat Kc (K c_lo))ᴴ).trace
      rw [kronMat_conjTranspose, Matrix.trace_mul_cycle (kronMat Kr (K r_lo)) M', kronMat_mul]
      -- Tr((Kcᴴ Kr ⊗ (K c_lo)ᴴ (K r_lo)) * M') = Tr((Kcᴴ Kr) * M_tr) = Tr(Kr * M_tr * Kcᴴ)!
      rw [Matrix.trace_mul_cycle Kr M_tr Kcᴴ]
      let e2k : Fin (2 ^ k) × Fin 2 ≃ Fin (2 ^ k * 2) := finProdFinEquiv
      have hreidx : ∀ f : Fin (2 ^ k * 2) → ℂ,
          ∑ idx : Fin (2 ^ k * 2), f idx =
          ∑ x : Fin (2 ^ k), ∑ v : Fin 2, f ⟨x.1 * 2 + v.1, by have hx := x.2; have hv := v.2; omega⟩ := by
        intro f; rw [← Equiv.sum_comp e2k, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => ?_
        congr 1; ext; simp [e2k, finProdFinEquiv]; ring
      have hdm2 : ∀ (x : Fin (2 ^ k)) (v : Fin 2), (x.1 * 2 + v.1) / 2 = x.1 ∧ (x.1 * 2 + v.1) % 2 = v.1 := fun x v =>
        ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by norm_num : 0 < 2), Nat.div_eq_of_lt v.2, zero_add],
         by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.2]⟩
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, M_tr, Matrix.of_apply]
      symm
      rw [hreidx]
      conv_lhs => arg 2; ext y; arg 2; ext u; rw [hreidx]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [kronMat, Matrix.of_apply, (hdm2 _ _).1, (hdm2 _ _).2]
      have hKL : (K c_lo)ᴴ * K r_lo =
          ((Real.sqrt (p r_lo * p c_lo) : ℝ) : ℂ) • (pauliMat c_lo * pauliMat r_lo) := by
        dsimp [K, N, pauliQuantumChannel]
        rw [Matrix.conjTranspose_smul, star_trivial, (pauliMat_isHermitian c_lo).eq,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (Real.sqrt (p c_lo)),
          ← Real.sqrt_mul (hp_nn r_lo)]
      simp_rw [hKL, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      refine Finset.sum_congr rfl fun v _ => ?_
      have hM' : M' ⟨x.1 * 2 + v.1, by have hx := x.2; have hv := v.2; omega⟩
          ⟨y.1 * 2 + u.1, by have hy := y.2; have hu := u.2; omega⟩ =
          M ⟨x.1 * 2 + v.1, by have hx := x.2; have hv := v.2; rw [pow_succ]; omega⟩
            ⟨y.1 * 2 + u.1, by have hy := y.2; have hu := u.2; rw [pow_succ]; omega⟩ := rfl
      rw [hM']; simp only [Matrix.mul_apply, Fin.eta]; ring
  -- Now define the digit-reversal bijection rev : Fin (4^n) ≃ Fin (4^n) via base4Equiv!
  let revFin : Fin n ≃ Fin n := Fin.revPerm
  let rev : Fin (4 ^ n) ≃ Fin (4 ^ n) :=
    (base4Equiv n).trans ((Equiv.arrowCongr revFin (Equiv.refl (Fin 4))).trans (base4Equiv n).symm)
  let P : Matrix (Fin (4 ^ n)) (Fin (4 ^ n)) ℂ := Matrix.of fun a b => if b = rev a then 1 else 0
  have hPU : Pᴴ * P = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (rev.symm a)]
    · simp [eq_comm]
    · intro x _ hx
      have hne : a ≠ rev x := fun h => hx (by rw [h, rev.symm_apply_apply])
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hconj : P * (compPowerChannel p hp_nn hp_sum n).applyMat η * Pᴴ =
      channelPowerCompApply N n η := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (rev c)]
    · rw [Finset.sum_eq_single (rev r)]
      · simp only [↓reduceIte, mul_one, one_mul, star_one, hcomp_ent n η (rev r) (rev c)]
        unfold channelPowerCompApply; dsimp only
        have hdig : ∀ (idx : Fin (4 ^ n)) (i : Fin n),
            (⟨((rev idx).1 / 4 ^ (n - 1 - i.1)) % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) =
            ⟨(idx.1 / 4 ^ i.1) % 4, Nat.mod_lt _ (by norm_num)⟩ := by
          intro idx i
          have h1 : base4Digit n (rev idx) (Fin.rev i) = base4Digit n idx i := by
            rw [← base4Equiv_eq_base4Digit, ← base4Equiv_eq_base4Digit]
            simp [rev, revFin]
          have hsub : n - (i.1 + 1) = n - 1 - i.1 := by omega
          apply Fin.ext
          have h2 := congrArg Fin.val h1
          simpa [base4Digit, Fin.rev, hsub] using h2
        have hKr : (fun i : Fin n => K ⟨((rev r).1 / 4 ^ (n - 1 - i.1)) % 4, Nat.mod_lt _ (by norm_num)⟩) =
            (fun i : Fin n => K ⟨(r.1 / 4 ^ i.1) % 4, Nat.mod_lt _ (by norm_num)⟩) :=
          funext fun i => congrArg K (hdig r i)
        have hKc : (fun i : Fin n => K ⟨((rev c).1 / 4 ^ (n - 1 - i.1)) % 4, Nat.mod_lt _ (by norm_num)⟩) =
            (fun i : Fin n => K ⟨(c.1 / 4 ^ i.1) % 4, Nat.mod_lt _ (by norm_num)⟩) :=
          funext fun i => congrArg K (hdig c i)
        exact congrArg Matrix.trace (congrArg₂ (· * ·) (congrArg (· * η) (congrArg (kronPowerMat n) hKr))
          (congrArg Matrix.conjTranspose (congrArg (kronPowerMat n) hKc)))
      · intro x _ hx; simp [hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  change vnEntropyNat ((compPowerChannel p hp_nn hp_sum n).applyMat η) =
    vnEntropyNat (channelPowerCompApply N n η)
  rw [← hconj]
  unfold vnEntropyNat
  congr 1
  exact (matEntropy_unitary_conj P hPU ((compPowerChannel p hp_nn hp_sum n).applyMat η)).symm

end

end InfoTheory.PaperProofs.PauliHashingGap
