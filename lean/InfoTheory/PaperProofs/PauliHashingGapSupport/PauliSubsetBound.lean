import InfoTheory.PaperProofs.PauliHashingGapSupport.PauliStrings

/-!
# Pauli Twirling and Marginal-Purity Subset Bound

Proves the marginal-purity bound `pauli_subset_sum_le`: for any `n`-qubit density matrix `ω`
and any subset `A : Finset (Fin n)`,
`∑_{k : supp k ⊆ A} (pauliCoeff n ω k)^2 ≤ 2^|A|`,
discharging the marginal-purity hypothesis in Theorem 3 (`random_subset_retention`).
-/

open scoped Matrix ComplexOrder BigOperators
open Matrix InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.PauliHashingGap

noncomputable section

/-- Type-aligned Kronecker step `Matrix (Fin (2^n)) → Matrix (Fin 2) → Matrix (Fin (2^(n+1)))`,
avoiding `2^(n+1)` vs `2^n * 2` implicit-transparency mismatches inside sums and products. -/
private def kronStep {n : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin (2 ^ (n + 1))) (Fin (2 ^ (n + 1))) ℂ :=
  kronMat A B

private theorem kronStep_mul {n : ℕ} (A C : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (B D : Matrix (Fin 2) (Fin 2) ℂ) :
    kronStep A B * kronStep C D = kronStep (A * C) (B * D) :=
  kronMat_mul A B C D

private theorem kronStep_one (n : ℕ) :
    kronStep (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 :=
  kronMat_one (2 ^ n) 2

private theorem kronStep_isHermitian {n : ℕ} {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ}
    {B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (kronStep A B).IsHermitian :=
  kronMat_isHermitian hA hB

private theorem kronStep_zero_left {n : ℕ} (B : Matrix (Fin 2) (Fin 2) ℂ) :
    kronStep (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) B = 0 := by
  change kronMat (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) B = 0
  ext r c; simp [kronMat]

private theorem kronStep_zero_right {n : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    kronStep A (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  change kronMat A (0 : Matrix (Fin 2) (Fin 2) ℂ) = 0
  ext r c; simp [kronMat]

private theorem kronStep_smul_left {n : ℕ} (c : ℂ) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    kronStep (c • A) B = c • kronStep A B := by
  change kronMat (c • A) B = c • kronMat A B
  ext r c'; simp [kronMat, mul_assoc]

private theorem kronStep_smul_right {n : ℕ} (c : ℂ) (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    kronStep A (c • B) = c • kronStep A B := by
  change kronMat A (c • B) = c • kronMat A B
  ext r c'; simp [kronMat]; ring

private theorem kronStep_add_left {n : ℕ} (A₁ A₂ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) :
    kronStep (A₁ + A₂) B = kronStep A₁ B + kronStep A₂ B := by
  change kronMat (A₁ + A₂) B = kronMat A₁ B + kronMat A₂ B
  ext r c; simp [kronMat, add_mul]

private theorem kronStep_add_right {n : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    kronStep A (B₁ + B₂) = kronStep A B₁ + kronStep A B₂ := by
  change kronMat A (B₁ + B₂) = kronMat A B₁ + kronMat A B₂
  ext r c; simp [kronMat, mul_add]

private theorem kronStep_sum_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ x ∈ s, kronStep (f x) B = kronStep (∑ x ∈ s, f x) B := by
  change ∑ x ∈ s, kronMat (f x) B = kronMat (∑ x ∈ s, f x) B
  ext r c; simp [kronMat, Matrix.sum_apply, Finset.sum_mul]

private theorem kronStep_sum_right {n : ℕ} {ι : Type*} (s : Finset ι)
    (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (g : ι → Matrix (Fin 2) (Fin 2) ℂ) :
    ∑ x ∈ s, kronStep A (g x) = kronStep A (∑ x ∈ s, g x) := by
  change ∑ x ∈ s, kronMat A (g x) = kronMat A (∑ x ∈ s, g x)
  ext r c; simp [kronMat, Matrix.sum_apply, Finset.mul_sum]

private def pauliBitXor (a b : Fin 4) : Fin 4 :=
  ⟨(a.1 ^^^ b.1) % 4, Nat.mod_lt _ (by norm_num)⟩

private theorem pauliBitXor_self (a : Fin 4) : pauliBitXor a a = 0 := by
  fin_cases a <;> decide

private theorem pauliBitXor_assoc (a b c : Fin 4) :
    pauliBitXor (pauliBitXor a b) c = pauliBitXor a (pauliBitXor b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private theorem pauliBitXor_zero_left (a : Fin 4) : pauliBitXor 0 a = a := by
  fin_cases a <;> decide

/-- `pauliMat` order in `Basic.lean` is `(0=I, 1=X, 2=Z, 3=Y)`. -/
private theorem pauliMat_mul_phase (a b : Fin 4) :
    ∃ c : ℂ, star c * c = 1 ∧ pauliMat a * pauliMat b = c • pauliMat (pauliBitXor a b) := by
  fin_cases a <;> fin_cases b
  · exact ⟨1, by simp, by simp [pauliBitXor, pauliMat, pauliI]⟩
  · exact ⟨1, by simp, by simp [pauliBitXor, pauliMat, pauliI]⟩
  · exact ⟨1, by simp, by simp [pauliBitXor, pauliMat, pauliI]⟩
  · exact ⟨1, by simp, by simp [pauliBitXor, pauliMat, pauliI]⟩
  · exact ⟨1, by simp, by simp [pauliBitXor, pauliMat, pauliI]⟩
  · exact ⟨1, by simp, by ext r c; fin_cases r <;> fin_cases c <;> simp [pauliBitXor, pauliMat, pauliI, pauliX, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨-Complex.I, by simp, by ext r c; fin_cases r <;> fin_cases c <;> simp [pauliBitXor, pauliMat, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨Complex.I, by simp, by ext r c; fin_cases r <;> fin_cases c <;> simp [pauliBitXor, pauliMat, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨1, by simp, by simp [pauliBitXor, pauliMat, pauliI]⟩
  · exact ⟨Complex.I, by simp, by ext r c; fin_cases r <;> fin_cases c <;> simp [pauliBitXor, pauliMat, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨1, by simp, by ext r c; fin_cases r <;> fin_cases c <;> simp [pauliBitXor, pauliMat, pauliI, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨-Complex.I, by simp, by ext r c; fin_cases r <;> fin_cases c <;> simp [pauliBitXor, pauliMat, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨1, by simp, by simp [pauliBitXor, pauliMat, pauliI]⟩
  · exact ⟨-Complex.I, by simp, by ext r c; fin_cases r <;> fin_cases c <;> simp [pauliBitXor, pauliMat, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨Complex.I, by simp, by ext r c; fin_cases r <;> fin_cases c <;> simp [pauliBitXor, pauliMat, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]⟩
  · exact ⟨1, by simp, by ext r c; fin_cases r <;> fin_cases c <;> simp [pauliBitXor, pauliMat, pauliI, pauliY, Matrix.mul_apply, Fin.sum_univ_two]⟩

private theorem pauliString_mul_phase : ∀ (n : ℕ) (s t : Fin n → Fin 4),
    ∃ c : ℂ, star c * c = 1 ∧
      pauliString n s * pauliString n t = c • pauliString n (fun i => pauliBitXor (s i) (t i))
  | 0, s, t => ⟨1, by simp, by
      ext a b; fin_cases a; fin_cases b; simp [pauliString, kronPowerMat, Matrix.mul_apply]⟩
  | n + 1, s, t => by
    obtain ⟨c1, hc1, h1⟩ := pauliString_mul_phase n (fun i => s i.castSucc) (fun i => t i.castSucc)
    obtain ⟨c2, hc2, h2⟩ := pauliMat_mul_phase (s (Fin.last n)) (t (Fin.last n))
    refine ⟨c1 * c2, ?_, ?_⟩
    · calc star (c1 * c2) * (c1 * c2) = (star c1 * c1) * (star c2 * c2) := by rw [star_mul]; ring
        _ = 1 := by rw [hc1, hc2, one_mul]
    · change kronStep (pauliString n (fun i => s i.castSucc)) (pauliMat (s (Fin.last n))) *
          kronStep (pauliString n (fun i => t i.castSucc)) (pauliMat (t (Fin.last n))) = _
      rw [kronStep_mul, h1, h2, kronStep_smul_left, kronStep_smul_right, smul_smul]; rfl

private theorem pauliString_conj_mul {n : ℕ} (s t : Fin n → Fin 4)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    pauliString n s * (pauliString n t * M * pauliString n t) * pauliString n s =
      pauliString n (fun i => pauliBitXor (s i) (t i)) * M *
        pauliString n (fun i => pauliBitXor (s i) (t i)) := by
  obtain ⟨c, hc, h1⟩ := pauliString_mul_phase n s t
  have h2 : pauliString n t * pauliString n s =
      (star c) • pauliString n (fun i => pauliBitXor (s i) (t i)) := by
    have := congrArg Matrix.conjTranspose h1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, (pauliString_isHermitian n s).eq,
      (pauliString_isHermitian n t).eq, (pauliString_isHermitian n _).eq] at this
    exact this
  calc pauliString n s * (pauliString n t * M * pauliString n t) * pauliString n s
      = (pauliString n s * pauliString n t) * M * (pauliString n t * pauliString n s) := by
        simp [Matrix.mul_assoc]
    _ = (c • pauliString n (fun i => pauliBitXor (s i) (t i))) * M *
        ((star c) • pauliString n (fun i => pauliBitXor (s i) (t i))) := by rw [h1, h2]
    _ = (star c * c) • (pauliString n (fun i => pauliBitXor (s i) (t i)) * M *
        pauliString n (fun i => pauliBitXor (s i) (t i))) := by
        simp [Matrix.smul_mul, smul_smul, mul_comm]
    _ = _ := by rw [hc, one_smul]

private def pauliSign (a b : Fin 4) : ℝ :=
  if a = 0 ∨ b = 0 ∨ a = b then 1 else -1

private theorem pauliMat_conj_pauliMat (a b : Fin 4) :
    pauliMat a * pauliMat b * pauliMat a = (pauliSign a b : ℂ) • pauliMat b := by
  fin_cases a <;> fin_cases b <;>
    ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [pauliSign, pauliMat, pauliI, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private theorem pauliString_conj_pauliString : ∀ (n : ℕ) (s k : Fin n → Fin 4),
    pauliString n s * pauliString n k * pauliString n s =
      ((∏ i : Fin n, pauliSign (s i) (k i) : ℝ) : ℂ) • pauliString n k
  | 0, s, k => by
      ext a b; fin_cases a; fin_cases b; simp [pauliString, kronPowerMat, Matrix.mul_apply]
  | n + 1, s, k => by
    change kronStep (pauliString n (fun i => s i.castSucc)) (pauliMat (s (Fin.last n))) *
        kronStep (pauliString n (fun i => k i.castSucc)) (pauliMat (k (Fin.last n))) *
        kronStep (pauliString n (fun i => s i.castSucc)) (pauliMat (s (Fin.last n))) = _
    rw [kronStep_mul, kronStep_mul, pauliString_conj_pauliString n, pauliMat_conj_pauliMat,
      kronStep_smul_left, kronStep_smul_right, smul_smul, Fin.prod_univ_castSucc,
      Complex.ofReal_mul]; rfl

private def twirlOn {n : ℕ} (B : Finset (Fin n)) (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (((1 / (4 ^ B.card : ℝ)) : ℝ) : ℂ) •
    ∑ s ∈ Finset.univ.filter (fun s : Fin n → Fin 4 => ∀ i, i ∉ B → s i = 0),
      pauliString n s * M * pauliString n s

private theorem twirlOn_posSemidef {n : ℕ} (B : Finset (Fin n))
    {M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hM : M.PosSemidef) :
    (twirlOn B M).PosSemidef := by
  unfold twirlOn
  have hsum : (∑ s ∈ Finset.univ.filter (fun s : Fin n → Fin 4 => ∀ i, i ∉ B → s i = 0),
      pauliString n s * M * pauliString n s).PosSemidef := by
    refine Matrix.posSemidef_sum _ fun s _ => ?_
    have h1 : pauliString n s * M * pauliString n s =
        pauliString n s * M * (pauliString n s)ᴴ := by
      rw [(pauliString_isHermitian n s).eq]
    rw [h1]
    exact hM.mul_mul_conjTranspose_same (pauliString n s)
  have hposC : (0 : ℂ) ≤ (((1 / (4 ^ B.card : ℝ)) : ℝ) : ℂ) := by simp
  exact hsum.smul hposC

private theorem twirlOn_trace {n : ℕ} (B : Finset (Fin n))
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    (twirlOn B M).trace = M.trace := by
  unfold twirlOn
  rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
  have hterm : ∀ s : Fin n → Fin 4, (pauliString n s * M * pauliString n s).trace = M.trace := by
    intro s
    rw [Matrix.trace_mul_cycle, pauliString_mul_self, Matrix.one_mul]
  rw [Finset.sum_congr rfl fun s _ => hterm s, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun s : Fin n → Fin 4 => ∀ i, i ∉ B → s i = 0)).card =
      4 ^ B.card := by
    let e : {s : Fin n → Fin 4 // ∀ i, i ∉ B → s i = 0} ≃ (B → Fin 4) :=
      { toFun := fun s i => s.1 i.1
        invFun := fun f => ⟨fun i => if h : i ∈ B then f ⟨i, h⟩ else 0, fun i hi => by simp [hi]⟩
        left_inv := fun ⟨s, hs⟩ => Subtype.ext <| funext fun i => by
          by_cases hi : i ∈ B <;> simp [hi, hs]
        right_inv := fun f => funext fun ⟨i, hi⟩ => by simp [hi] }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin]
  rw [hcard]
  have h4 : ((4 ^ B.card : ℕ) : ℂ) ≠ 0 := by positivity
  push_cast; field_simp [h4]

private theorem twirlOn_comm {n : ℕ} (B : Finset (Fin n))
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (s : Fin n → Fin 4)
    (hs : ∀ i, i ∉ B → s i = 0) :
    pauliString n s * twirlOn B M = twirlOn B M * pauliString n s := by
  have hconj : pauliString n s * twirlOn B M * pauliString n s = twirlOn B M := by
    let S := Finset.univ.filter (fun t : Fin n → Fin 4 => ∀ i, i ∉ B → t i = 0)
    change pauliString n s * ((((1 / (4 ^ B.card : ℝ)) : ℝ) : ℂ) •
        ∑ t ∈ S, pauliString n t * M * pauliString n t) * pauliString n s =
      (((1 / (4 ^ B.card : ℝ)) : ℝ) : ℂ) • ∑ t ∈ S, pauliString n t * M * pauliString n t
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    apply congrArg ((((1 / (4 ^ B.card : ℝ)) : ℝ) : ℂ) • ·)
    have hstep : ∑ t ∈ S, pauliString n s * (pauliString n t * M * pauliString n t) * pauliString n s =
        ∑ t ∈ S, pauliString n (fun i => pauliBitXor (s i) (t i)) * M *
          pauliString n (fun i => pauliBitXor (s i) (t i)) :=
      Finset.sum_congr rfl fun t _ => pauliString_conj_mul s t M
    rw [hstep]
    refine Finset.sum_bij (fun t _ => fun i => pauliBitXor (s i) (t i)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro t ht
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      intro i hi; rw [hs i hi, ht i hi]; rfl
    · intro t₁ _ t₂ _ heq
      funext i
      have h1 := congrFun heq i
      have := congrArg (pauliBitXor (s i)) h1
      simpa [← pauliBitXor_assoc, pauliBitXor_self, pauliBitXor_zero_left] using this
    · intro t ht
      refine ⟨fun i => pauliBitXor (s i) (t i), ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        intro i hi; rw [hs i hi, ht i hi]; rfl
      · funext i; simp [← pauliBitXor_assoc, pauliBitXor_self, pauliBitXor_zero_left]
  calc pauliString n s * twirlOn B M
      = (pauliString n s * twirlOn B M * pauliString n s) * pauliString n s := by
        rw [Matrix.mul_assoc, pauliString_mul_self, Matrix.mul_one]
    _ = twirlOn B M * pauliString n s := by rw [hconj]

private theorem pauliCoeff_twirlOn {n : ℕ} (B : Finset (Fin n))
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (k : Fin n → Fin 4) :
    pauliCoeff n (twirlOn B M) k =
      if ∀ i ∈ B, k i = 0 then pauliCoeff n M k else 0 := by
  unfold pauliCoeff twirlOn
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]
  have hterm : ∀ s : Fin n → Fin 4,
      (pauliString n k * (pauliString n s * M * pauliString n s)).trace =
        ((∏ i : Fin n, pauliSign (s i) (k i) : ℝ) : ℂ) * (pauliString n k * M).trace := by
    intro s
    calc (pauliString n k * (pauliString n s * M * pauliString n s)).trace
        = ((pauliString n k * pauliString n s * M) * pauliString n s).trace := by
          simp only [Matrix.mul_assoc]
      _ = (pauliString n s * (pauliString n k * pauliString n s * M)).trace :=
          Matrix.trace_mul_comm _ _
      _ = ((pauliString n s * pauliString n k * pauliString n s) * M).trace := by
          simp only [Matrix.mul_assoc]
      _ = (((∏ i : Fin n, pauliSign (s i) (k i) : ℝ) : ℂ) • pauliString n k * M).trace := by
          rw [pauliString_conj_pauliString]
      _ = _ := by rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [Finset.sum_congr rfl fun s _ => hterm s, ← Finset.sum_mul]
  have hsum_sign : ∑ s ∈ Finset.univ.filter (fun s : Fin n → Fin 4 => ∀ i, i ∉ B → s i = 0),
      (∏ i : Fin n, pauliSign (s i) (k i)) =
      if ∀ i ∈ B, k i = 0 then (4 ^ B.card : ℝ) else 0 := by
    have hbij : ∑ s ∈ Finset.univ.filter (fun s : Fin n → Fin 4 => ∀ i, i ∉ B → s i = 0),
        (∏ i : Fin n, pauliSign (s i) (k i)) =
        ∑ f : B → Fin 4, ∏ i : B, pauliSign (f i) (k i.1) := by
      refine Finset.sum_bij (fun s _ => fun i : B => s i.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro s₁ hs₁ s₂ hs₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
        funext i
        by_cases hi : i ∈ B
        · exact congrFun heq ⟨i, hi⟩
        · rw [hs₁ i hi, hs₂ i hi]
      · intro f _
        refine ⟨fun i => if h : i ∈ B then f ⟨i, h⟩ else 0, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro i hi; simp [hi]
        · funext ⟨i, hi⟩; simp [hi]
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        rw [← Finset.prod_subset (Finset.subset_univ B)]
        · exact (Finset.prod_coe_sort B (fun i => pauliSign (s i) (k i))).symm
        · intro i _ hi; simp [hs i hi, pauliSign]
    rw [hbij, ← Fintype.prod_sum (fun (i : B) (a : Fin 4) => pauliSign a (k i.1))]
    have hinner : ∀ x : Fin 4, (∑ a : Fin 4, pauliSign a x) = if x = 0 then 4 else 0 := by
      intro x; fin_cases x <;> simp [Fin.sum_univ_four, pauliSign] <;> norm_num
    simp_rw [hinner]
    by_cases hk : ∀ i ∈ B, k i = 0
    · rw [if_pos hk]
      have : ∀ i : B, (if k i.1 = 0 then (4 : ℝ) else 0) = 4 := fun i => if_pos (hk i.1 i.2)
      simp [this, Finset.prod_const]
    · rw [if_neg hk]
      push_neg at hk
      rcases hk with ⟨i, hi, hki⟩
      exact Finset.prod_eq_zero (Finset.mem_univ (⟨i, hi⟩ : B)) (if_neg hki)
  have hcast : ∑ s ∈ Finset.univ.filter (fun s : Fin n → Fin 4 => ∀ i, i ∉ B → s i = 0),
      ((∏ i : Fin n, pauliSign (s i) (k i) : ℝ) : ℂ) =
      (((if ∀ i ∈ B, k i = 0 then (4 ^ B.card : ℝ) else 0) : ℝ) : ℂ) := by
    rw [← hsum_sign, Complex.ofReal_sum]
  rw [hcast, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  by_cases hk : ∀ i ∈ B, k i = 0
  · rw [if_pos hk, if_pos hk]
    have h4 : (4 ^ B.card : ℝ) ≠ 0 := by positivity
    field_simp [h4]
  · rw [if_neg hk, if_neg hk]; simp

private def diagProj (b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if b = 0 then Matrix.of ![![1, 0], ![0, 0]] else Matrix.of ![![0, 0], ![0, 1]]

private def projB {n : ℕ} (B : Finset (Fin n)) (a : Fin n → Fin 2) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  kronPowerMat n (fun i => if i ∈ B then diagProj (a i) else 1)

private theorem diagProj_isHermitian (b : Fin 2) : (diagProj b).IsHermitian := by
  fin_cases b <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [diagProj, Matrix.conjTranspose_apply]

private theorem diagProj_mul (b c : Fin 2) :
    diagProj b * diagProj c = if b = c then diagProj b else 0 := by
  fin_cases b <;> fin_cases c <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [diagProj, Matrix.mul_apply, Fin.sum_univ_two]

private theorem diagProj_sum : diagProj 0 + diagProj 1 = 1 := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [diagProj]

private theorem diagProj_eq_half_I_Z (b : Fin 2) :
    diagProj b = ((1 / 2 : ℝ) : ℂ) • (pauliMat 0 + (if b = 0 then (1 : ℂ) else -1) • pauliMat 2) := by
  fin_cases b <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [diagProj, pauliMat, pauliI, pauliZ] <;> ring

private theorem pauliX_conj_diagProj (b : Fin 2) :
    pauliMat (if b = 0 then 0 else 1) * diagProj 0 * pauliMat (if b = 0 then 0 else 1) = diagProj b := by
  fin_cases b <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [diagProj, pauliMat, pauliI, pauliX, Matrix.mul_apply, Fin.sum_univ_two]

private theorem projB_succ {n : ℕ} (B : Finset (Fin (n + 1))) (a : Fin (n + 1) → Fin 2) :
    projB B a = kronStep
      (projB (B.preimage Fin.castSucc (Fin.castSucc_injective n).injOn) (fun i => a i.castSucc))
      (if Fin.last n ∈ B then diagProj (a (Fin.last n)) else 1) := by
  change kronStep (kronPowerMat n (fun i => if i.castSucc ∈ B then diagProj (a i.castSucc) else 1)) _ = _
  congr 1; unfold projB; congr 1; funext i; simp [Finset.mem_preimage]

private theorem projB_isHermitian : ∀ (n : ℕ) (B : Finset (Fin n)) (a : Fin n → Fin 2),
    (projB B a).IsHermitian
  | 0, _, _ => by ext r c; fin_cases r; fin_cases c; simp [projB, kronPowerMat, Matrix.conjTranspose_apply]
  | n + 1, B, a => by
    rw [projB_succ]
    refine kronStep_isHermitian (projB_isHermitian n _ _) ?_
    split_ifs
    · exact diagProj_isHermitian _
    · exact Matrix.isHermitian_one

private theorem projB_mul : ∀ (n : ℕ) (B : Finset (Fin n)) (a b : Fin n → Fin 2),
    projB B a * projB B b = if ∀ i ∈ B, a i = b i then projB B a else 0
  | 0, B, a, b => by
    have h : ∀ i ∈ B, a i = b i := fun i => Fin.elim0 i
    rw [if_pos h]; ext r c; fin_cases r; fin_cases c; simp [projB, kronPowerMat, Matrix.mul_apply]
  | n + 1, B, a, b => by
    let B' : Finset (Fin n) := B.preimage Fin.castSucc (Fin.castSucc_injective n).injOn
    have hih := projB_mul n B' (fun i => a i.castSucc) (fun i => b i.castSucc)
    rw [projB_succ B a, projB_succ B b, kronStep_mul, hih]
    by_cases hlast : Fin.last n ∈ B
    · simp only [hlast, ↓reduceIte, diagProj_mul]
      by_cases h1 : ∀ i ∈ B', a i.castSucc = b i.castSucc
      · by_cases h2 : a (Fin.last n) = b (Fin.last n)
        · have hall : ∀ i ∈ B, a i = b i := fun i hi =>
            Fin.lastCases (fun _ => h2) (fun j hj => h1 j (Finset.mem_preimage.mpr hj)) i hi
          rw [if_pos h1, if_pos h2, if_pos hall]
        · have hnot : ¬ ∀ i ∈ B, a i = b i := fun h => h2 (h _ hlast)
          rw [if_pos h1, if_neg h2, if_neg hnot, kronStep_zero_right]
      · have hnot : ¬ ∀ i ∈ B, a i = b i := fun h => h1 fun j hj => h _ (Finset.mem_preimage.mp hj)
        rw [if_neg h1, if_neg hnot, kronStep_zero_left]
    · simp only [hlast, ↓reduceIte, Matrix.mul_one]
      have hiff : (∀ i ∈ B', a i.castSucc = b i.castSucc) ↔ (∀ i ∈ B, a i = b i) := by
        constructor
        · intro h i hi
          exact Fin.lastCases (fun hl => absurd hl hlast) (fun j hj => h j (Finset.mem_preimage.mpr hj)) i hi
        · intro h j hj; exact h _ (Finset.mem_preimage.mp hj)
      by_cases h1 : ∀ i ∈ B', a i.castSucc = b i.castSucc
      · rw [if_pos h1, if_pos (hiff.mp h1)]
      · rw [if_neg h1, if_neg (mt hiff.mpr h1), kronStep_zero_left]

private theorem projB_conj_X : ∀ (n : ℕ) (B : Finset (Fin n)) (a : Fin n → Fin 2),
    let s : Fin n → Fin 4 := fun i => if i ∈ B then (if a i = 0 then 0 else 1) else 0
    pauliString n s * projB B (fun _ => 0) * pauliString n s = projB B a
  | 0, _, _ => by
      ext r c; fin_cases r; fin_cases c; simp [pauliString, projB, kronPowerMat, Matrix.mul_apply]
  | n + 1, B, a => by
    let B' : Finset (Fin n) := B.preimage Fin.castSucc (Fin.castSucc_injective n).injOn
    have hih := projB_conj_X n B' (fun i => a i.castSucc)
    dsimp only at hih ⊢
    rw [projB_succ B (fun _ => 0), projB_succ B a]
    have hP : pauliString (n + 1) (fun i => if i ∈ B then (if a i = 0 then 0 else 1) else 0) =
        kronStep (pauliString n (fun i => if i ∈ B' then (if a i.castSucc = 0 then 0 else 1) else 0))
          (pauliMat (if Fin.last n ∈ B then (if a (Fin.last n) = 0 then 0 else 1) else 0)) := by
      change kronStep (kronPowerMat n (fun i => pauliMat (if i.castSucc ∈ B then (if a i.castSucc = 0 then 0 else 1) else 0))) _ = _
      congr 1; unfold pauliString; congr 1; funext i; simp [B', Finset.mem_preimage]
    rw [hP, kronStep_mul, kronStep_mul, hih]
    congr 1
    by_cases hlast : Fin.last n ∈ B
    · simp only [hlast, ↓reduceIte]; exact pauliX_conj_diagProj _
    · simp [hlast, pauliMat, pauliI]

private theorem projB_sum_eq_one : ∀ (n : ℕ) (B : Finset (Fin n)),
    ∑ a : B → Fin 2, projB B (fun i => if h : i ∈ B then a ⟨i, h⟩ else 0) = 1
  | 0, B => by
    have huniq : (Finset.univ : Finset (B → Fin 2)) = {fun i => Fin.elim0 i.1} := by
      ext f; simp [funext_iff]
    rw [huniq]; ext r c; fin_cases r; fin_cases c; simp [projB, kronPowerMat]
  | n + 1, B => by
    let B' : Finset (Fin n) := B.preimage Fin.castSucc (Fin.castSucc_injective n).injOn
    have hih := projB_sum_eq_one n B'
    by_cases hlast : Fin.last n ∈ B
    · let e : (B' → Fin 2) × Fin 2 ≃ (B → Fin 2) :=
        { toFun := fun ⟨f, b⟩ ⟨i, hi⟩ =>
            Fin.lastCases (fun _ => b) (fun j hj => f ⟨j, Finset.mem_preimage.mpr hj⟩) i hi
          invFun := fun g => ⟨fun ⟨j, hj⟩ => g ⟨j.castSucc, Finset.mem_preimage.mp hj⟩, g ⟨Fin.last n, hlast⟩⟩
          left_inv := fun ⟨f, b⟩ => by
            apply Prod.ext
            · funext ⟨j, hj⟩; simp
            · simp
          right_inv := fun g => by
            funext ⟨i, hi⟩
            refine Fin.lastCases (fun _ => by simp) (fun j _ => by simp) i hi }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      have hterm : ∀ (f : B' → Fin 2) (b : Fin 2),
          projB B (fun i => if h : i ∈ B then e (f, b) ⟨i, h⟩ else 0) =
            kronStep (projB B' (fun j => if h : j ∈ B' then f ⟨j, h⟩ else 0)) (diagProj b) := by
        intro f b
        rw [projB_succ]
        congr 1
        · congr 1; funext j; by_cases hj : j ∈ B'
          · have hjB : j.castSucc ∈ B := Finset.mem_preimage.mp hj
            simp [hj, hjB, e]
          · have hjB : j.castSucc ∉ B := fun h => hj (Finset.mem_preimage.mpr h)
            simp [hj, hjB]
        · simp [hlast, e]
      simp_rw [hterm, kronStep_sum_right, Fin.sum_univ_two, diagProj_sum, kronStep_sum_left,
        hih, kronStep_one]
    · let e : (B' → Fin 2) ≃ (B → Fin 2) :=
        { toFun := fun f ⟨i, hi⟩ =>
            Fin.lastCases (fun hl => absurd hl hlast) (fun j hj => f ⟨j, Finset.mem_preimage.mpr hj⟩) i hi
          invFun := fun g ⟨j, hj⟩ => g ⟨j.castSucc, Finset.mem_preimage.mp hj⟩
          left_inv := fun f => by funext ⟨j, hj⟩; simp
          right_inv := fun g => by
            funext ⟨i, hi⟩
            exact Fin.lastCases (fun hl => absurd hl hlast) (fun j _ => by simp) i hi }
      rw [← Equiv.sum_comp e]
      have hterm : ∀ f : B' → Fin 2,
          projB B (fun i => if h : i ∈ B then e f ⟨i, h⟩ else 0) =
            kronStep (projB B' (fun j => if h : j ∈ B' then f ⟨j, h⟩ else 0)) 1 := by
        intro f
        rw [projB_succ]
        congr 1
        · congr 1; funext j; by_cases hj : j ∈ B'
          · have hjB : j.castSucc ∈ B := Finset.mem_preimage.mp hj
            simp [hj, hjB, e]
          · have hjB : j.castSucc ∉ B := fun h => hj (Finset.mem_preimage.mpr h)
            simp [hj, hjB]
        · simp [hlast]
      simp_rw [hterm, kronStep_sum_left, hih, kronStep_one]

private theorem projB_empty : ∀ (m : ℕ) (f : Fin m → Fin 2), projB (∅ : Finset (Fin m)) f = 1
  | 0, _ => by ext r c; fin_cases r; fin_cases c; simp [projB, kronPowerMat]
  | m + 1, f => by
      rw [projB_succ]
      simp [projB_empty m, kronStep_one]

private theorem projB_union_disjoint : ∀ (m : ℕ) (S₁ S₂ : Finset (Fin m)) (f : Fin m → Fin 2),
    Disjoint S₁ S₂ → projB (S₁ ∪ S₂) f = projB S₁ f * projB S₂ f
  | 0, _, _, _, _ => by
      ext r c; fin_cases r; fin_cases c; simp [projB, kronPowerMat, Matrix.mul_apply]
  | m + 1, S₁, S₂, f, hdisj => by
    let S₁' := S₁.preimage Fin.castSucc (Fin.castSucc_injective m).injOn
    let S₂' := S₂.preimage Fin.castSucc (Fin.castSucc_injective m).injOn
    have hdisj' : Disjoint S₁' S₂' := Finset.disjoint_left.mpr fun j hj1 hj2 =>
      Finset.disjoint_left.mp hdisj (Finset.mem_preimage.mp hj1) (Finset.mem_preimage.mp hj2)
    have hunion' : (S₁ ∪ S₂).preimage Fin.castSucc (Fin.castSucc_injective m).injOn = S₁' ∪ S₂' := by
      ext j; simp only [S₁', S₂', Finset.mem_union, Finset.mem_preimage]
    rw [projB_succ (S₁ ∪ S₂) f, projB_succ S₁ f, projB_succ S₂ f, kronStep_mul, hunion',
      projB_union_disjoint m S₁' S₂' _ hdisj']
    congr 1
    by_cases h1 : Fin.last m ∈ S₁
    · have h2 : Fin.last m ∉ S₂ := Finset.disjoint_left.mp hdisj h1
      simp [h1, h2]
    · by_cases h2 : Fin.last m ∈ S₂ <;> simp [h1, h2]

private theorem projB_singleton_eq : ∀ (m : ℕ) (i₀ : Fin m) (b : Fin 2),
    projB {i₀} (fun _ => b) =
      ((1 / 2 : ℝ) : ℂ) • (1 + (if b = 0 then (1 : ℂ) else -1) •
        pauliString m (fun j => if j = i₀ then 2 else 0))
  | 0, i₀, _ => Fin.elim0 i₀
  | m + 1, i₀, b => by
    refine Fin.lastCases ?_ (fun j₀ => ?_) i₀
    · rw [projB_succ]
      have hempty : ({Fin.last m} : Finset (Fin (m + 1))).preimage Fin.castSucc (Fin.castSucc_injective m).injOn = ∅ := by
        ext j; simp [Fin.castSucc_ne_last]
      rw [hempty, projB_empty, if_pos (Finset.mem_singleton_self _), diagProj_eq_half_I_Z]
      have hP : pauliString (m + 1) (fun j => if j = Fin.last m then 2 else 0) =
          kronStep (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) (pauliMat 2) := by
        change kronStep (pauliString m (fun j => if j.castSucc = Fin.last m then 2 else 0))
          (pauliMat (if Fin.last m = Fin.last m then 2 else 0)) = _
        have h0 : (fun j : Fin m => if j.castSucc = Fin.last m then (2 : Fin 4) else 0) = fun _ => 0 := by
          funext j; simp [Fin.castSucc_ne_last]
        rw [h0, pauliString_zero, if_pos rfl]
      rw [hP, kronStep_smul_right, kronStep_add_right, kronStep_smul_right,
        show pauliMat 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) by rfl, kronStep_one]
    · rw [projB_succ]
      have hpre : ({j₀.castSucc} : Finset (Fin (m + 1))).preimage Fin.castSucc (Fin.castSucc_injective m).injOn = {j₀} := by
        ext j; simp
      have hne : Fin.last m ∉ ({j₀.castSucc} : Finset (Fin (m + 1))) := by
        simp [Ne.symm (Fin.castSucc_ne_last j₀)]
      rw [hpre, if_neg hne, projB_singleton_eq m j₀ b]
      have hP : pauliString (m + 1) (fun j => if j = j₀.castSucc then 2 else 0) =
          kronStep (pauliString m (fun j => if j = j₀ then 2 else 0)) 1 := by
        change kronStep (pauliString m (fun j => if j.castSucc = j₀.castSucc then 2 else 0))
          (pauliMat (if Fin.last m = j₀.castSucc then 2 else 0)) = _
        have h0 : (fun j : Fin m => if j.castSucc = j₀.castSucc then (2 : Fin 4) else 0) =
            fun j => if j = j₀ then 2 else 0 := by funext j; simp
        rw [h0, if_neg (Ne.symm (Fin.castSucc_ne_last j₀))]; rfl
      rw [hP, kronStep_smul_left, kronStep_add_left, kronStep_smul_left, kronStep_one]

private theorem projB_comm_twirlOn {n : ℕ} (B : Finset (Fin n))
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (a : Fin n → Fin 2) :
    projB B a * twirlOn B M = twirlOn B M * projB B a := by
  have hsingle : ∀ i ∈ B,
      let z : Fin n → Fin 4 := fun j => if j = i then 2 else 0
      pauliString n z * twirlOn B M = twirlOn B M * pauliString n z := by
    intro i hi
    refine twirlOn_comm B M _ fun j hj => ?_
    have hne : j ≠ i := fun h => hj (h ▸ hi)
    simp [hne]
  have hgen : ∀ S : Finset (Fin n), S ⊆ B →
      projB S a * twirlOn B M = twirlOn B M * projB S a := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · intro _; rw [projB_empty, Matrix.one_mul, Matrix.mul_one]
    · intro i S hiS ih hsub
      have hiB : i ∈ B := hsub (Finset.mem_insert_self i S)
      have hSB : S ⊆ B := Finset.Subset.trans (Finset.subset_insert i S) hsub
      have hfac : projB (insert i S) a = projB S a * projB {i} a := by
        rw [← Finset.union_singleton]
        exact projB_union_disjoint n S {i} a (Finset.disjoint_singleton_right.mpr hiS)
      have hsing_eq : projB {i} a =
          ((1 / 2 : ℝ) : ℂ) • (1 + (if a i = 0 then (1 : ℂ) else -1) •
            pauliString n (fun j => if j = i then 2 else 0)) := by
        have heq : projB {i} a = projB {i} (fun _ => a i) := by
          unfold projB; congr 1; funext j; by_cases hj : j = i <;> simp [hj]
        rw [heq]; exact projB_singleton_eq n i (a i)
      have hcomm_sing : projB {i} a * twirlOn B M = twirlOn B M * projB {i} a := by
        rw [hsing_eq]
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
          Matrix.one_mul, Matrix.mul_one]
        rw [hsingle i hiB]
      rw [hfac, Matrix.mul_assoc, hcomm_sing, ← Matrix.mul_assoc, ih hSB, Matrix.mul_assoc]
  exact hgen B (Finset.Subset.refl B)

private theorem trace_sq_le_sq_trace_of_posSemidef {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℂ}
    (hQ : Q.PosSemidef) :
    ((Q * Q).trace).re ≤ (Q.trace.re) ^ 2 := by
  let hH := hQ.isHermitian
  have htr : Q.trace.re = ∑ i : Fin d, hH.eigenvalues i := by
    have := hH.trace_eq_sum_eigenvalues
    simpa [Complex.ofReal_sum] using congrArg Complex.re this
  have htr2 : ((Q * Q).trace).re = ∑ i : Fin d, (hH.eigenvalues i) ^ 2 := by
    let U : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary
    let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))
    have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    have hspec : Q = U * D * Uᴴ := by
      have hst := hH.spectral_theorem
      simpa [U, D, Matrix.mul_assoc, Matrix.star_eq_conjTranspose, Function.comp_def] using hst
    have hQQ : Q * Q = U * (D * D) * Uᴴ := by
      calc Q * Q = (U * D * Uᴴ) * (U * D * Uᴴ) := by rw [hspec]
        _ = U * D * (Uᴴ * U) * D * Uᴴ := by simp [Matrix.mul_assoc]
        _ = U * (D * D) * Uᴴ := by rw [hU, Matrix.mul_one]; simp [Matrix.mul_assoc]
    have hQ2 : (Q * Q).trace = (Matrix.diagonal (fun i => ((hH.eigenvalues i : ℂ) ^ 2))).trace := by
      rw [hQQ, Matrix.trace_mul_cycle, hU, Matrix.one_mul]
      dsimp only [D]
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext i; ring
    rw [hQ2, Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [htr, htr2]
  have hnn : ∀ i : Fin d, 0 ≤ hH.eigenvalues i := fun i => hQ.eigenvalues_nonneg i
  have hsq : (∑ i : Fin d, hH.eigenvalues i) ^ 2 =
      ∑ i : Fin d, (hH.eigenvalues i) ^ 2 +
        ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, hH.eigenvalues i * hH.eigenvalues j := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
  have hcross : 0 ≤ ∑ i : Fin d, ∑ j ∈ Finset.univ.erase i, hH.eigenvalues i * hH.eigenvalues j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (hnn i) (hnn j)
  linarith

private theorem pauliBitXor_eq_pauliXor (a b : Fin 4) : pauliBitXor a b = pauliXor a b := by
  fin_cases a <;> fin_cases b <;> decide

theorem pauliString_mul_phase_xor (n : ℕ) (s t : Fin n → Fin 4) :
    ∃ c : ℂ, star c * c = 1 ∧
      pauliString n s * pauliString n t = c • pauliString n (fun i => pauliXor (s i) (t i)) := by
  obtain ⟨c, hc, h⟩ := pauliString_mul_phase n s t
  refine ⟨c, hc, ?_⟩
  simpa [pauliBitXor_eq_pauliXor] using h

/-- **Marginal-purity bound** (discharging the hypothesis of `random_subset_retention`):
for any `n`-qubit density matrix `ω` and any subset `A : Finset (Fin n)`,
`∑_{k : ∀ i ∉ A, k i = 0} (pauliCoeff n ω k)^2 ≤ 2^|A|`. -/
theorem pauli_subset_sum_le {n : ℕ} (ω : DensityMatrix (2 ^ n)) (A : Finset (Fin n)) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin 4 => ∀ i : Fin n, i ∉ A → k i = 0),
      pauliCoeff n ω.mat k ^ 2 ≤ (2 : ℝ) ^ A.card := by
  let B : Finset (Fin n) := Aᶜ
  let T : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := twirlOn B ω.mat
  have hT_psd : T.PosSemidef := twirlOn_posSemidef B ω.posSemidef
  have hT_tr : T.trace = 1 := (twirlOn_trace B ω.mat).trans ω.trace_one
  have hparseval :
      ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin 4 => ∀ i : Fin n, i ∉ A → k i = 0),
        pauliCoeff n ω.mat k ^ 2 = (2 ^ n : ℝ) * ((T * T).trace).re := by
    rw [← pauli_parseval hT_psd.isHermitian]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun k : Fin n → Fin 4 => ∀ i : Fin n, i ∉ A → k i = 0)]
    have h1 : ∀ k ∈ Finset.univ.filter (fun k : Fin n → Fin 4 => ∀ i : Fin n, i ∉ A → k i = 0),
        pauliCoeff n T k ^ 2 = pauliCoeff n ω.mat k ^ 2 := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hkB : ∀ i ∈ B, k i = 0 := fun i hi => hk i (Finset.mem_compl.mp hi)
      rw [pauliCoeff_twirlOn, if_pos hkB]
    have h2 : ∑ k ∈ Finset.univ.filter (fun k : Fin n → Fin 4 => ¬ ∀ i : Fin n, i ∉ A → k i = 0),
        pauliCoeff n T k ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      have hnotB : ¬ ∀ i ∈ B, k i = 0 := fun h => hk fun i hi => h i (Finset.mem_compl.mpr hi)
      rw [pauliCoeff_twirlOn, if_neg hnotB]; simp
    rw [Finset.sum_congr rfl h1, h2, add_zero]
  let P : (B → Fin 2) → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := fun a =>
    projB B (fun i => if h : i ∈ B then a ⟨i, h⟩ else 0)
  let P0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := projB B (fun _ => 0)
  let Q : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := P0 * T * P0
  have hQ_psd : Q.PosSemidef := by
    have h1 : Q = P0 * T * P0ᴴ := by
      dsimp only [Q, P0]; rw [(projB_isHermitian n B (fun _ => 0)).eq]
    rw [h1]
    exact hT_psd.mul_mul_conjTranspose_same P0
  have hblock_cong : ∀ a : B → Fin 2,
      ∃ s : Fin n → Fin 4, pauliString n s * Q * pauliString n s = P a * T * P a := by
    intro a
    let aext : Fin n → Fin 2 := fun i => if h : i ∈ B then a ⟨i, h⟩ else 0
    let s : Fin n → Fin 4 := fun i => if i ∈ B then (if aext i = 0 then 0 else 1) else 0
    refine ⟨s, ?_⟩
    have hs_supp : ∀ i, i ∉ B → s i = 0 := fun i hi => if_neg hi
    have hself : pauliString n s * pauliString n s = 1 := pauliString_mul_self n s
    have hcomm_T : pauliString n s * T * pauliString n s = T := by
      rw [twirlOn_comm B ω.mat s hs_supp, Matrix.mul_assoc, hself, Matrix.mul_one]
    have hX : pauliString n s * P0 * pauliString n s = P a := by
      simpa [P0, P, aext, s] using projB_conj_X n B aext
    let Ps := pauliString n s
    calc Ps * (P0 * T * P0) * Ps
        = Ps * P0 * (Ps * Ps) * T * (Ps * Ps) * P0 * Ps := by
          rw [hself]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (Ps * P0 * Ps) * (Ps * T * Ps) * (Ps * P0 * Ps) := by
          simp only [Matrix.mul_assoc]
      _ = P a * T * P a := by rw [hX, hcomm_T]
  have htr_T : T.trace = ((2 ^ B.card : ℕ) : ℂ) * Q.trace := by
    have hsum1 : ∑ a : B → Fin 2, P a = 1 := projB_sum_eq_one n B
    have hdecomp : T = ∑ a : B → Fin 2, P a * T * P a := by
      calc T = 1 * T := (Matrix.one_mul T).symm
        _ = (∑ a : B → Fin 2, P a) * T := by rw [hsum1]
        _ = ∑ a : B → Fin 2, P a * T := Matrix.sum_mul _ _ _
        _ = ∑ a : B → Fin 2, P a * T * P a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have hP2 : P a * P a = P a := by
            dsimp [P]; rw [projB_mul, if_pos fun _ _ => rfl]
          have hcomm : P a * T = T * P a := projB_comm_twirlOn B ω.mat _
          calc P a * T = (P a * P a) * T := by rw [hP2]
            _ = P a * (P a * T) := Matrix.mul_assoc _ _ _
            _ = P a * (T * P a) := by rw [hcomm]
            _ = P a * T * P a := (Matrix.mul_assoc _ _ _).symm
    conv_lhs => rw [hdecomp]
    rw [Matrix.trace_sum]
    have htr_a : ∀ a : B → Fin 2, (P a * T * P a).trace = Q.trace := by
      intro a
      obtain ⟨s, hs⟩ := hblock_cong a
      rw [← hs, Matrix.trace_mul_cycle, pauliString_mul_self, Matrix.one_mul]
    rw [Finset.sum_congr rfl fun a _ => htr_a a, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul]
  have htr_T2 : (T * T).trace = ((2 ^ B.card : ℕ) : ℂ) * (Q * Q).trace := by
    have hsum1 : ∑ a : B → Fin 2, P a = 1 := projB_sum_eq_one n B
    have hdecomp : T * T = ∑ a : B → Fin 2, (P a * T * P a) * (P a * T * P a) := by
      calc T * T = 1 * (T * T) := (Matrix.one_mul _).symm
        _ = (∑ a : B → Fin 2, P a) * (T * T) := by rw [hsum1]
        _ = ∑ a : B → Fin 2, P a * (T * T) := Matrix.sum_mul _ _ _
        _ = ∑ a : B → Fin 2, (P a * T * P a) * (P a * T * P a) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          have hP2 : P a * P a = P a := by
            dsimp [P]; rw [projB_mul, if_pos fun _ _ => rfl]
          have hcomm : P a * T = T * P a := projB_comm_twirlOn B ω.mat _
          have hPT : P a * T * P a = P a * T := by
            rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, hP2]
          symm
          calc (P a * T * P a) * (P a * T * P a)
              = (P a * T) * (P a * T) := by rw [hPT]
            _ = P a * (T * P a) * T := by simp only [Matrix.mul_assoc]
            _ = P a * (P a * T) * T := by rw [← hcomm]
            _ = (P a * P a) * (T * T) := by simp only [Matrix.mul_assoc]
            _ = P a * (T * T) := by rw [hP2]
    conv_lhs => rw [hdecomp]
    rw [Matrix.trace_sum]
    have htr_a : ∀ a : B → Fin 2, ((P a * T * P a) * (P a * T * P a)).trace = (Q * Q).trace := by
      intro a
      obtain ⟨s, hs⟩ := hblock_cong a
      rw [← hs]
      let Ps := pauliString n s
      have hself : Ps * Ps = 1 := pauliString_mul_self n s
      have h1 : Ps * Q * Ps * (Ps * Q * Ps) = Ps * (Q * Q) * Ps := by
        calc Ps * Q * Ps * (Ps * Q * Ps)
            = Ps * Q * (Ps * Ps) * Q * Ps := by simp only [Matrix.mul_assoc]
          _ = Ps * (Q * Q) * Ps := by rw [hself, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_cycle, hself, Matrix.one_mul]
    rw [Finset.sum_congr rfl fun a _ => htr_a a, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, nsmul_eq_mul]
  have hQ_tr_re : Q.trace.re = (1 / (2 ^ B.card : ℝ)) := by
    have hre := congrArg Complex.re htr_T
    rw [hT_tr, Complex.one_re, Complex.mul_re] at hre
    have hnat : (((2 ^ B.card : ℕ) : ℂ)).re = (2 ^ B.card : ℝ) ∧
        (((2 ^ B.card : ℕ) : ℂ)).im = 0 := by
      rw [Complex.natCast_re, Complex.natCast_im]; simp
    rw [hnat.1, hnat.2, zero_mul, sub_zero] at hre
    have h2B : (2 ^ B.card : ℝ) ≠ 0 := by positivity
    field_simp [h2B]; linarith
  have hT2_re : ((T * T).trace).re = (2 ^ B.card : ℝ) * ((Q * Q).trace).re := by
    have hre := congrArg Complex.re htr_T2
    rw [Complex.mul_re] at hre
    have hnat : (((2 ^ B.card : ℕ) : ℂ)).re = (2 ^ B.card : ℝ) ∧
        (((2 ^ B.card : ℕ) : ℂ)).im = 0 := by
      rw [Complex.natCast_re, Complex.natCast_im]; simp
    rw [hnat.1, hnat.2, zero_mul, sub_zero] at hre
    exact hre
  have hQ2_le : ((Q * Q).trace).re ≤ (1 / (2 ^ B.card : ℝ)) ^ 2 := by
    rw [← hQ_tr_re]; exact trace_sq_le_sq_trace_of_posSemidef hQ_psd
  have hAB : A.card + B.card = n := by
    have := Finset.card_add_card_compl A
    simp [B]
  rw [hparseval, hT2_re]
  calc (2 ^ n : ℝ) * ((2 ^ B.card : ℝ) * ((Q * Q).trace).re)
      ≤ (2 ^ n : ℝ) * ((2 ^ B.card : ℝ) * (1 / (2 ^ B.card : ℝ)) ^ 2) := by
        gcongr
    _ = (2 : ℝ) ^ A.card := by
        have h2B : (2 ^ B.card : ℝ) ≠ 0 := by positivity
        have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ A.card * (2 : ℝ) ^ B.card := by
          rw [← pow_add, hAB]
        rw [hpow]
        field_simp [h2B]

end

end InfoTheory.PaperProofs.PauliHashingGap
