import InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunicationSupport.FactorizationSDP
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Theorem 1: Universal Additive-2 Separable Collapse and Exact Asymptotic Rate

Proves Theorem 1 of the manuscript:
- `thm_sep_collapse_single`: for every finite-dimensional bipartite unitary `U` with operator
  Schmidt rank `r = r_op(U) ≥ 1`,
  `L_e(U) ≤ γ_PPT(U) ≤ γ_SEP(U) ≤ L_e(U) + 2(1 - 1/r) < L_e(U) + 2`.
- `thm_sep_collapse_ncopy`: for every `n ≥ 1`,
  `2 S(U)^{2n} - 1 ≤ γ_PPT(U^{⊗ n}) ≤ γ_SEP(U^{⊗ n}) ≤ 2 S(U)^{2n} + 1 - 2 / r^n`.
- `thm_sep_collapse_rate`: `lim_{n→∞} γ_PPT(U^{⊗ n})^{1/n} = lim_{n→∞} γ_SEP(U^{⊗ n})^{1/n} = S(U)^2`.
- `thm_sep_collapse_exp_saving`: for `S(U) > 1`,
  `γ_SEP(U^{⊗ n}) / γ_SEP(U)^n ≤ 2 (S(U)^2 / (2 S(U)^2 - 1))^n + (2 S(U)^2 - 1)^{-n} → 0`.
-/

open scoped BigOperators Matrix ComplexOrder

namespace InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication

section SepCollapse

/-! ### Separable cone closure properties -/

lemma isSepCone_zero {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] :
    IsSepCone (0 : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ) :=
  ⟨0, Fin.elim0, Fin.elim0, fun z => z.elim0, by simp⟩

lemma isSepCone_kron {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : Matrix (α × α) (α × α) ℂ} {B : Matrix (β × β) (β × β) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    IsSepCone (kron A B) :=
  ⟨1, fun _ => A, fun _ => B, fun _ => ⟨hA, hB⟩, by simp⟩

lemma isSepCone_smul {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {J : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ}
    (hJ : IsSepCone J) {c : ℝ} (hc : 0 ≤ c) :
    IsSepCone ((c : ℂ) • J) := by
  rcases hJ with ⟨m, A, B, hAB, rfl⟩
  refine ⟨m, fun z => (c : ℂ) • A z, B,
    fun z => ⟨(hAB z).1.smul (Complex.zero_le_real.mpr hc), (hAB z).2⟩, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  ext ⟨a, b⟩ ⟨a', b'⟩; simp [kron, mul_assoc]

lemma isSepCone_add {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {J₁ J₂ : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ}
    (h₁ : IsSepCone J₁) (h₂ : IsSepCone J₂) :
    IsSepCone (J₁ + J₂) := by
  rcases h₁ with ⟨m₁, A₁, B₁, hAB₁, rfl⟩
  rcases h₂ with ⟨m₂, A₂, B₂, hAB₂, rfl⟩
  refine ⟨m₁ + m₂, Fin.append A₁ A₂, Fin.append B₁ B₂, ?_, ?_⟩
  · intro z
    refine Fin.addCases (fun i => ?_) (fun j => ?_) z
    · simpa [Fin.append_left] using hAB₁ i
    · simpa [Fin.append_right] using hAB₂ j
  · rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun j _ => by simp [Fin.append_right]

lemma isSepCone_sum {α β ι : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (s : Finset ι) (f : ι → Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ)
    (hf : ∀ i ∈ s, IsSepCone (f i)) :
    IsSepCone (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSepCone_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isSepCone_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isSepCone_posSemidef {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {J : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ} (hJ : IsSepCone J) :
    J.PosSemidef := by
  rcases hJ with ⟨m, A, B, hAB, rfl⟩
  exact posSemidef_sum _ _ fun z _ => kron_posSemidef (hAB z).1 (hAB z).2

lemma isSepCone_isSignedSEP_of_tp {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {J : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ}
    (hJ : IsSepCone J) (htp : partialTraceOutBip J = 1) :
    IsSignedSEP J := by
  rcases hJ with ⟨m, A, B, hAB, rfl⟩
  refine ⟨m, A, B, fun _ => 1, hAB, htp, fun _ => by norm_num, ?_⟩
  simp

/-- From a separable split `J_U = J_+ - J_-` with `J_± ∈ SEP` and
    `Tr_out(J_-) = s I`, `Tr_out(J_+) = (1 + s) I` (`s ≥ 0`), we get `γ_SEP(U) ≤ 1 + 2s`. -/
lemma gammaSEP_le_of_sep_split {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ)
    {Jp Jm : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ} {s : ℝ}
    (hs : 0 ≤ s) (hJp : IsSepCone Jp) (hJm : IsSepCone Jm)
    (hdiff : choiMat U = Jp - Jm)
    (htp_m : partialTraceOutBip Jm = (s : ℂ) • 1)
    (htp_p : partialTraceOutBip Jp = (((1 + s : ℝ)) : ℂ) • 1) :
    gammaSEP U ≤ 1 + 2 * s := by
  have hbdd : BddBelow { g : ℝ | ∃ (k : ℕ) (a : Fin k → ℝ)
      (M : Fin k → Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ),
      (∀ i, IsSignedSEP (M i)) ∧ choiMat U = ∑ i, (a i : ℂ) • M i ∧ g = ∑ i, |a i| } :=
    ⟨0, by rintro _ ⟨_, _, _, _, _, rfl⟩; exact Finset.sum_nonneg fun _ _ => abs_nonneg _⟩
  by_cases hs0 : s = 0
  · subst hs0
    have hJm0 : Jm = 0 := by
      have htr : Jm.trace = 0 := by
        have h1 : Jm.trace = (partialTraceOutBip Jm).trace := by
          simp only [Matrix.trace, Matrix.diag, partialTraceOutBip, Matrix.of_apply, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
        rw [h1, htp_m]; simp
      have hpsd := isSepCone_posSemidef hJm
      have heig0 : ∀ i, hpsd.isHermitian.eigenvalues i = 0 := by
        intro i
        have hsum := hpsd.isHermitian.trace_eq_sum_eigenvalues
        rw [htr] at hsum
        have hsum_re : ∑ j, hpsd.isHermitian.eigenvalues j = 0 := by
          have := congr_arg Complex.re hsum; simpa [Complex.re_sum] using this.symm
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hpsd.eigenvalues_nonneg j)).mp hsum_re i
          (Finset.mem_univ i)
      have hspec := hpsd.isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hspec
      rw [hspec]
      have hd0 : Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hpsd.isHermitian.eigenvalues) = 0 := by
        ext p q; by_cases h : p = q <;> simp [h, heig0]
      rw [hd0, Matrix.mul_zero, Matrix.zero_mul]
    rw [hJm0, sub_zero] at hdiff
    have hCp : IsSignedSEP Jp := isSepCone_isSignedSEP_of_tp hJp (by simpa using htp_p)
    have hmem : (1 : ℝ) ∈ { g : ℝ | ∃ (k : ℕ) (a : Fin k → ℝ)
        (M : Fin k → Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ),
        (∀ i, IsSignedSEP (M i)) ∧ choiMat U = ∑ i, (a i : ℂ) • M i ∧ g = ∑ i, |a i| } :=
      ⟨1, fun _ => 1, fun _ => Jp, fun _ => hCp, by simpa using hdiff, by simp⟩
    have hle := csInf_le hbdd hmem
    simpa [gammaSEP, gammaOp] using hle
  · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have h1s_pos : 0 < 1 + s := by linarith
    let Cp := (((1 + s)⁻¹ : ℝ) : ℂ) • Jp
    let Cm := ((s⁻¹ : ℝ) : ℂ) • Jm
    have hpt_smul : ∀ (c : ℂ) (M : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ),
        partialTraceOutBip (c • M) = c • partialTraceOutBip M := by
      intro c M; ext ⟨a, b⟩ ⟨a', b'⟩; simp [partialTraceOutBip, Finset.mul_sum]
    have hCp : IsSignedSEP Cp :=
      isSepCone_isSignedSEP_of_tp (isSepCone_smul hJp (inv_nonneg.mpr (le_of_lt h1s_pos))) (by
        dsimp only [Cp]; rw [hpt_smul, htp_p, smul_smul, ← Complex.ofReal_mul,
          inv_mul_cancel₀ (ne_of_gt h1s_pos), Complex.ofReal_one, one_smul])
    have hCm : IsSignedSEP Cm :=
      isSepCone_isSignedSEP_of_tp (isSepCone_smul hJm (inv_nonneg.mpr (le_of_lt hs_pos))) (by
        dsimp only [Cm]; rw [hpt_smul, htp_m, smul_smul, ← Complex.ofReal_mul,
          inv_mul_cancel₀ (ne_of_gt hs_pos), Complex.ofReal_one, one_smul])
    have hmem : (1 + 2 * s : ℝ) ∈ { g : ℝ | ∃ (k : ℕ) (a : Fin k → ℝ)
        (M : Fin k → Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ),
        (∀ i, IsSignedSEP (M i)) ∧ choiMat U = ∑ i, (a i : ℂ) • M i ∧ g = ∑ i, |a i| } := by
      refine ⟨2, ![1 + s, -s], ![Cp, Cm], ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> assumption
      · rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Cp, Cm, smul_smul,
          Complex.ofReal_neg, neg_mul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt h1s_pos),
          mul_inv_cancel₀ (ne_of_gt hs_pos), Complex.ofReal_one, one_smul, neg_smul, ← sub_eq_add_neg]
        exact hdiff
      · rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, abs_neg,
          abs_of_pos h1s_pos, abs_of_pos hs_pos]
        ring
    exact csInf_le hbdd hmem

/-! ### Explicit separable decompositions for `J_-` and `J_+` -/

/-- Pairwise separable block `M_{jk}^-` (4-term explicit separable sum). -/
lemma pair_sep_minus {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (aj ak : α × α → ℂ) (bj bk : β × β → ℂ) :
    IsSepCone (
      kron (ketbra aj) (ketbra bj) + kron (ketbra ak) (ketbra bk) +
      kron (ketbra aj) (ketbra bk) + kron (ketbra ak) (ketbra bj) -
      kron (vecOuter aj ak) (vecOuter bj bk) - kron (vecOuter ak aj) (vecOuter bk bj)) := by
  let t1 := kron (ketbra (aj + ak)) (ketbra (bj - bk))
  let t2 := kron (ketbra (aj - ak)) (ketbra (bj + bk))
  let t3 := kron (ketbra (aj + Complex.I • ak)) (ketbra (bj + Complex.I • bk))
  let t4 := kron (ketbra (aj - Complex.I • ak)) (ketbra (bj - Complex.I • bk))
  have hsep : IsSepCone ((((4 : ℝ)⁻¹ : ℝ) : ℂ) • (t1 + t2 + t3 + t4)) :=
    isSepCone_smul
      (isSepCone_add (isSepCone_add (isSepCone_add
        (isSepCone_kron (ketbra_posSemidef _) (ketbra_posSemidef _))
        (isSepCone_kron (ketbra_posSemidef _) (ketbra_posSemidef _)))
        (isSepCone_kron (ketbra_posSemidef _) (ketbra_posSemidef _)))
        (isSepCone_kron (ketbra_posSemidef _) (ketbra_posSemidef _)))
      (by norm_num)
  have heq : (((4 : ℝ)⁻¹ : ℝ) : ℂ) • (t1 + t2 + t3 + t4) =
      kron (ketbra aj) (ketbra bj) + kron (ketbra ak) (ketbra bk) +
      kron (ketbra aj) (ketbra bk) + kron (ketbra ak) (ketbra bj) -
      kron (vecOuter aj ak) (vecOuter bj bk) - kron (vecOuter ak aj) (vecOuter bk bj) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [t1, t2, t3, t4, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      kron, ketbra, vecOuter, Matrix.of_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, star_add, star_sub, star_mul, Complex.star_def, Complex.conj_I,
      Complex.ofReal_inv, Complex.ofReal_ofNat]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI4 : Complex.I ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
    ring_nf
    simp only [hI2, hI4]
    ring
  rwa [heq] at hsep

/-- Separable cone membership for `E_A ⊗ E_B - (1/r) |v⟩⟨v|`. -/
lemma sep_minus_decomp {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {r : ℕ} (hr : 1 ≤ r) (a : Fin r → α × α → ℂ) (b : Fin r → β × β → ℂ) :
    IsSepCone (
      kron (∑ j : Fin r, ketbra (a j)) (∑ k : Fin r, ketbra (b k)) -
      (((r : ℝ)⁻¹ : ℝ) : ℂ) • ketbra (fun p : (α × α) × (β × β) => ∑ j : Fin r, a j p.1 * b j p.2)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrC : ((r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hr_pos
  let Tdiag := (((((r : ℝ) - 1) / (r : ℝ) : ℝ)) : ℂ) •
      ∑ j : Fin r, ∑ k ∈ Finset.univ.filter (fun k => k ≠ j),
        kron (ketbra (a j)) (ketbra (b k))
  let Tpair := ((((2 * (r : ℝ))⁻¹ : ℝ)) : ℂ) •
      ∑ j : Fin r, ∑ k ∈ Finset.univ.filter (fun k => k ≠ j),
        (kron (ketbra (a j)) (ketbra (b j)) + kron (ketbra (a k)) (ketbra (b k)) +
         kron (ketbra (a j)) (ketbra (b k)) + kron (ketbra (a k)) (ketbra (b j)) -
         kron (vecOuter (a j) (a k)) (vecOuter (b j) (b k)) -
         kron (vecOuter (a k) (a j)) (vecOuter (b k) (b j)))
  have hTdiag : IsSepCone Tdiag :=
    isSepCone_smul
      (isSepCone_sum _ _ fun j _ => isSepCone_sum _ _ fun k _ =>
        isSepCone_kron (ketbra_posSemidef _) (ketbra_posSemidef _))
      (div_nonneg (sub_nonneg.mpr (by exact_mod_cast hr)) (le_of_lt hr_pos))
  have hTpair : IsSepCone Tpair :=
    isSepCone_smul
      (isSepCone_sum _ _ fun j _ => isSepCone_sum _ _ fun k _ =>
        pair_sep_minus (a j) (a k) (b j) (b k))
      (by positivity)
  have hsep : IsSepCone (Tdiag + Tpair) := isSepCone_add hTdiag hTpair
  have heq : Tdiag + Tpair =
      kron (∑ j : Fin r, ketbra (a j)) (∑ k : Fin r, ketbra (b k)) -
      (((r : ℝ)⁻¹ : ℝ) : ℂ) • ketbra (fun p : (α × α) × (β × β) => ∑ j : Fin r, a j p.1 * b j p.2) := by
    ext ⟨x, y⟩ ⟨x', y'⟩
    simp only [Tdiag, Tpair, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply,
      kron, ketbra, vecOuter, Matrix.of_apply, smul_eq_mul, star_sum, star_mul]
    let dA : Fin r → ℂ := fun j => a j x * star (a j x')
    let dB : Fin r → ℂ := fun k => b k y * star (b k y')
    let oAB : Fin r → Fin r → ℂ := fun j k => a j x * star (a k x') * (b j y * star (b k y'))
    have hcard_ne : ∀ j : Fin r, ((Finset.univ.filter (fun k : Fin r => k ≠ j)).card : ℂ) = (r : ℂ) - 1 := by
      intro j
      have h1 : Finset.univ.filter (fun k : Fin r => k ≠ j) = Finset.univ.erase j := by
        ext k; simp [Finset.mem_erase]
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hr, Nat.cast_one]
    have hsum_ne : ∀ f : Fin r → Fin r → ℂ,
        ∑ j : Fin r, ∑ k ∈ Finset.univ.filter (fun k => k ≠ j), f j k =
        (∑ j : Fin r, ∑ k : Fin r, f j k) - ∑ j : Fin r, f j j := by
      intro f
      have h1 : ∀ j : Fin r, ∑ k ∈ Finset.univ.filter (fun k => k ≠ j), f j k =
          (∑ k : Fin r, f j k) - f j j := by
        intro j
        have he : Finset.univ.filter (fun k : Fin r => k ≠ j) = Finset.univ.erase j := by
          ext k; simp [Finset.mem_erase]
        rw [he, Finset.sum_erase_eq_sub (Finset.mem_univ j)]
      simp_rw [h1, Finset.sum_sub_distrib]
    have hswap : ∀ f : Fin r → Fin r → ℂ,
        ∑ j : Fin r, ∑ k ∈ Finset.univ.filter (fun k => k ≠ j), f k j =
        ∑ j : Fin r, ∑ k ∈ Finset.univ.filter (fun k => k ≠ j), f j k := by
      intro f
      rw [hsum_ne (fun j k => f k j), hsum_ne f, Finset.sum_comm]
    have hdiag1 : ∑ j : Fin r, ∑ k ∈ Finset.univ.filter (fun k => k ≠ j), (dA j * dB j) =
        ((r : ℂ) - 1) * ∑ j : Fin r, dA j * dB j := by
      simp_rw [Finset.sum_const, nsmul_eq_mul, hcard_ne, ← Finset.mul_sum]
    have hdiag2 : ∑ j : Fin r, ∑ k ∈ Finset.univ.filter (fun k => k ≠ j), (dA k * dB k) =
        ((r : ℂ) - 1) * ∑ j : Fin r, dA j * dB j := by
      rw [hswap (fun j k => dA j * dB j), hdiag1]
    have hS1 : ∑ j : Fin r, ∑ k ∈ Finset.univ.filter (fun k => k ≠ j), (dA j * dB k) =
        (∑ j : Fin r, ∑ k : Fin r, dA j * dB k) - ∑ j : Fin r, dA j * dB j :=
      hsum_ne (fun j k => dA j * dB k)
    have hS2 : ∑ j : Fin r, ∑ k ∈ Finset.univ.filter (fun k => k ≠ j), (dA k * dB j) =
        (∑ j : Fin r, ∑ k : Fin r, dA j * dB k) - ∑ j : Fin r, dA j * dB j := by
      rw [hswap (fun j k => dA j * dB k), hS1]
    have hO1 : ∑ j : Fin r, ∑ k ∈ Finset.univ.filter (fun k => k ≠ j), oAB j k =
        (∑ j : Fin r, ∑ k : Fin r, oAB j k) - ∑ j : Fin r, dA j * dB j :=
      hsum_ne oAB
    have hO2 : ∑ j : Fin r, ∑ k ∈ Finset.univ.filter (fun k => k ≠ j), oAB k j =
        (∑ j : Fin r, ∑ k : Fin r, oAB j k) - ∑ j : Fin r, dA j * dB j := by
      rw [hswap oAB, hO1]
    -- Expand Tpair sum
    have hpair_val : ∑ j : Fin r, ∑ k ∈ Finset.univ.filter (fun k => k ≠ j),
        (dA j * dB j + dA k * dB k + dA j * dB k + dA k * dB j - oAB j k - oAB k j) =
        2 * (r : ℂ) * (∑ j : Fin r, dA j * dB j) +
        2 * (∑ j : Fin r, ∑ k : Fin r, dA j * dB k) -
        2 * (∑ j : Fin r, ∑ k : Fin r, oAB j k) -
        2 * (∑ j : Fin r, dA j * dB j) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hdiag1, hdiag2, hS1, hS2, hO1, hO2]
      ring
    have hrhs1 : (∑ j : Fin r, a j x * star (a j x')) * (∑ k : Fin r, b k y * star (b k y')) =
        ∑ j : Fin r, ∑ k : Fin r, dA j * dB k := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]; rfl
    have hrhs2 : (∑ j : Fin r, a j x * b j y) * (∑ k : Fin r, star (b k y') * star (a k x')) =
        ∑ j : Fin r, ∑ k : Fin r, oAB j k := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
        dsimp only [oAB]; ring
    rw [hrhs1, hrhs2]
    change (((((r : ℝ) - 1) / (r : ℝ) : ℝ)) : ℂ) *
        (∑ j : Fin r, ∑ k ∈ Finset.univ.filter (fun k => k ≠ j), dA j * dB k) +
      ((((2 * (r : ℝ))⁻¹ : ℝ)) : ℂ) *
        (∑ j : Fin r, ∑ k ∈ Finset.univ.filter (fun k => k ≠ j),
          (dA j * dB j + dA k * dB k + dA j * dB k + dA k * dB j - oAB j k - oAB k j)) =
      (∑ j : Fin r, ∑ k : Fin r, dA j * dB k) -
      (((r : ℝ)⁻¹ : ℝ) : ℂ) * (∑ j : Fin r, ∑ k : Fin r, oAB j k)
    rw [hS1, hpair_val]
    push_cast
    have hrC' : (r : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hr_pos
    field_simp [hrC']
    ring
  rwa [heq] at hsep

/-- Fourth root of unity `i^k` for `k : Fin 4`. -/
def iPow4 : Fin 4 → ℂ
  | 0 => 1
  | 1 => Complex.I
  | 2 => -1
  | 3 => -Complex.I

lemma iPow4_mul_star_self (k : Fin 4) : iPow4 k * star (iPow4 k) = 1 := by
  fin_cases k <;> simp [iPow4, Complex.star_def]

lemma sum_iPow4 : ∑ k : Fin 4, iPow4 k = 0 := by
  rw [Fin.sum_univ_four]; simp [iPow4]

lemma sum_iPow4_sq : ∑ k : Fin 4, (iPow4 k) ^ 2 = 0 := by
  rw [Fin.sum_univ_four]; simp [iPow4, sq]

lemma sum_iPow4_star : ∑ k : Fin 4, star (iPow4 k) = 0 := by
  rw [Fin.sum_univ_four]; simp [iPow4, Complex.star_def]

lemma sum_iPow4_star_sq : ∑ k : Fin 4, (star (iPow4 k)) ^ 2 = 0 := by
  rw [Fin.sum_univ_four]; simp [iPow4, Complex.star_def, sq]

/-- 4-phase orthogonality over `θ : Fin r → Fin 4`:
    `∑_θ i^{θ_j} conj(i^{θ_{j'}}) conj(i^{θ_k}) i^{θ_{k'}}` equals `4^r` if
    `(j = j' ∧ k = k') ∨ (j = k ∧ j' = k')` and `0` otherwise. -/
lemma phase4_moment_sum {r : ℕ} (j j' k k' : Fin r) :
    ∑ θ : Fin r → Fin 4, iPow4 (θ j) * star (iPow4 (θ j')) * star (iPow4 (θ k)) * iPow4 (θ k') =
      if (j = j' ∧ k = k') ∨ (j = k ∧ j' = k') then ((4 ^ r : ℕ) : ℂ) else 0 := by
  -- Helper: factor out coordinate m from a product over θ : Fin r → Fin 4
  have hfactor : ∀ (m : Fin r) (g : Fin 4 → ℂ) (h : (Fin r → Fin 4) → ℂ),
      (∀ θ₁ θ₂, (∀ i ≠ m, θ₁ i = θ₂ i) → h θ₁ = h θ₂) →
      (∑ x : Fin 4, g x = 0) →
      ∑ θ : Fin r → Fin 4, g (θ m) * h θ = 0 := by
    intro m g h hh hsum0
    let e : (Fin r → Fin 4) ≃ Fin 4 × ({ i : Fin r // i ≠ m } → Fin 4) :=
      { toFun := fun θ => (θ m, fun i => θ i.1)
        invFun := fun ⟨x, f⟩ i => if hi : i = m then x else f ⟨i, hi⟩
        left_inv := fun θ => by ext i; by_cases hi : i = m <;> simp [hi]
        right_inv := fun ⟨x, f⟩ => by
          apply Prod.ext
          · simp
          · ext i; simp [i.2] }
    rw [← Equiv.sum_comp e.symm]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_eq_zero fun f _ => ?_
    have hconst : ∀ x : Fin 4, h (e.symm (x, f)) = h (e.symm (0, f)) := fun x =>
      hh _ _ fun i hi => by simp [e, hi]
    have hvalm : ∀ x : Fin 4, (e.symm (x, f)) m = x := fun x => by dsimp [e]; simp
    simp_rw [hconst, hvalm]
    rw [← Finset.sum_mul, hsum0, zero_mul]
  split_ifs with hcond
  · rcases hcond with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h1 : ∀ θ : Fin r → Fin 4,
          iPow4 (θ j) * star (iPow4 (θ j)) * star (iPow4 (θ k)) * iPow4 (θ k) = 1 := fun θ => by
        calc iPow4 (θ j) * star (iPow4 (θ j)) * star (iPow4 (θ k)) * iPow4 (θ k)
            = (iPow4 (θ j) * star (iPow4 (θ j))) * (iPow4 (θ k) * star (iPow4 (θ k))) := by ring
          _ = 1 * 1 := by rw [iPow4_mul_star_self, iPow4_mul_star_self]
          _ = 1 := one_mul 1
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
    · have h1 : ∀ θ : Fin r → Fin 4,
          iPow4 (θ j) * star (iPow4 (θ j')) * star (iPow4 (θ j)) * iPow4 (θ j') = 1 := fun θ => by
        calc iPow4 (θ j) * star (iPow4 (θ j')) * star (iPow4 (θ j)) * iPow4 (θ j')
            = (iPow4 (θ j) * star (iPow4 (θ j))) * (iPow4 (θ j') * star (iPow4 (θ j'))) := by ring
          _ = 1 * 1 := by rw [iPow4_mul_star_self, iPow4_mul_star_self]
          _ = 1 := one_mul 1
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, mul_one]
  · push_neg at hcond
    -- Case analysis on whether j = j', j = k, j = k'
    by_cases h1 : j ≠ j' ∧ j ≠ k ∧ j ≠ k'
    · exact hfactor j iPow4 (fun θ => star (iPow4 (θ j')) * star (iPow4 (θ k)) * iPow4 (θ k'))
        (fun θ₁ θ₂ he => by rw [he j' h1.1.symm, he k h1.2.1.symm, he k' h1.2.2.symm])
        sum_iPow4 |>.symm ▸ (Finset.sum_congr rfl fun _ _ => by ring).trans rfl
    · by_cases h2 : j = k' ∧ j ≠ j' ∧ j ≠ k
      · have heq : ∀ θ : Fin r → Fin 4,
            iPow4 (θ j) * star (iPow4 (θ j')) * star (iPow4 (θ k)) * iPow4 (θ k') =
            (iPow4 (θ j)) ^ 2 * (star (iPow4 (θ j')) * star (iPow4 (θ k))) := fun θ => by
          rw [h2.1]; ring
        simp_rw [heq]
        exact hfactor j (fun x => (iPow4 x) ^ 2) (fun θ => star (iPow4 (θ j')) * star (iPow4 (θ k)))
          (fun θ₁ θ₂ he => by rw [he j' h2.2.1.symm, he k h2.2.2.symm]) sum_iPow4_sq
      · -- Otherwise j = j' or j = k!
        by_cases hjj : j = j'
        · have hkk : k ≠ k' := fun h => hcond.1 hjj h
          have heq : ∀ θ : Fin r → Fin 4,
              iPow4 (θ j) * star (iPow4 (θ j')) * star (iPow4 (θ k)) * iPow4 (θ k') =
              star (iPow4 (θ k)) * iPow4 (θ k') := fun θ => by
            rw [hjj, iPow4_mul_star_self, one_mul]
          simp_rw [heq]
          exact hfactor k (fun x => star (iPow4 x)) (fun θ => iPow4 (θ k'))
            (fun θ₁ θ₂ he => by rw [he k' hkk.symm]) sum_iPow4_star
        · have hjk : j = k := by
            by_contra hne
            by_cases hjk' : j = k'
            · exact h2 ⟨hjk', hjj, hne⟩
            · exact h1 ⟨hjj, hne, hjk'⟩
          have hj'k' : j' ≠ k' := fun h => hcond.2 hjk h
          have heq : ∀ θ : Fin r → Fin 4,
              iPow4 (θ j) * star (iPow4 (θ j')) * star (iPow4 (θ k)) * iPow4 (θ k') =
              star (iPow4 (θ j')) * iPow4 (θ k') := fun θ => by
            rw [hjk]
            calc iPow4 (θ k) * star (iPow4 (θ j')) * star (iPow4 (θ k)) * iPow4 (θ k')
                = (iPow4 (θ k) * star (iPow4 (θ k))) * (star (iPow4 (θ j')) * iPow4 (θ k')) := by ring
              _ = star (iPow4 (θ j')) * iPow4 (θ k') := by rw [iPow4_mul_star_self, one_mul]
          simp_rw [heq]
          exact hfactor j' (fun x => star (iPow4 x)) (fun θ => iPow4 (θ k'))
            (fun θ₁ θ₂ he => by rw [he k' hj'k'.symm]) sum_iPow4_star

/-- Separable cone membership for `E_A ⊗ E_B + |v⟩⟨v|` via 4-phase average. -/
lemma sep_plus_decomp {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {r : ℕ} (a : Fin r → α × α → ℂ) (b : Fin r → β × β → ℂ) :
    IsSepCone (
      kron (∑ j : Fin r, ketbra (a j)) (∑ k : Fin r, ketbra (b k)) +
      ketbra (fun p : (α × α) × (β × β) => ∑ j : Fin r, a j p.1 * b j p.2)) := by
  let Tavg := ((((4 ^ r : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) •
      ∑ θ : Fin r → Fin 4,
        kron (ketbra (fun x => ∑ j : Fin r, iPow4 (θ j) * a j x))
             (ketbra (fun y => ∑ k : Fin r, star (iPow4 (θ k)) * b k y))
  let Tdiag := ∑ j : Fin r, kron (ketbra (a j)) (ketbra (b j))
  have hsep : IsSepCone (Tavg + Tdiag) :=
    isSepCone_add
      (isSepCone_smul
        (isSepCone_sum _ _ fun _ _ => isSepCone_kron (ketbra_posSemidef _) (ketbra_posSemidef _))
        (by positivity))
      (isSepCone_sum _ _ fun _ _ => isSepCone_kron (ketbra_posSemidef _) (ketbra_posSemidef _))
  have heq : Tavg + Tdiag =
      kron (∑ j : Fin r, ketbra (a j)) (∑ k : Fin r, ketbra (b k)) +
      ketbra (fun p : (α × α) × (β × β) => ∑ j : Fin r, a j p.1 * b j p.2) := by
    ext ⟨x, y⟩ ⟨x', y'⟩
    simp only [Tavg, Tdiag, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, kron, ketbra,
      vecOuter, Matrix.of_apply, smul_eq_mul, star_sum, star_mul, star_star]
    have h4r : (((4 ^ r : ℕ) : ℝ) : ℂ) ≠ 0 := by positivity
    -- Expand Tavg entry using phase4_moment_sum
    have havg : ∑ θ : Fin r → Fin 4,
        ((∑ j : Fin r, iPow4 (θ j) * a j x) * (∑ j' : Fin r, star (iPow4 (θ j')) * star (a j' x'))) *
        ((∑ k : Fin r, star (iPow4 (θ k)) * b k y) * (∑ k' : Fin r, iPow4 (θ k') * star (b k' y'))) =
        ((4 ^ r : ℕ) : ℂ) * (
          (∑ j : Fin r, a j x * star (a j x')) * (∑ k : Fin r, b k y * star (b k y')) +
          (∑ j : Fin r, a j x * b j y) * (∑ j' : Fin r, star (a j' x') * star (b j' y')) -
          ∑ j : Fin r, a j x * star (a j x') * (b j y * star (b j y'))) := by
      have hexp : ∀ θ : Fin r → Fin 4,
          ((∑ j : Fin r, iPow4 (θ j) * a j x) * (∑ j' : Fin r, star (iPow4 (θ j')) * star (a j' x'))) *
          ((∑ k : Fin r, star (iPow4 (θ k)) * b k y) * (∑ k' : Fin r, iPow4 (θ k') * star (b k' y'))) =
          ∑ j : Fin r, ∑ j' : Fin r, ∑ k : Fin r, ∑ k' : Fin r,
            (iPow4 (θ j) * star (iPow4 (θ j')) * star (iPow4 (θ k)) * iPow4 (θ k')) *
            (a j x * star (a j' x') * b k y * star (b k' y')) := by
        intro θ
        have hA : (∑ j : Fin r, iPow4 (θ j) * a j x) * (∑ j' : Fin r, star (iPow4 (θ j')) * star (a j' x')) =
            ∑ j : Fin r, ∑ j' : Fin r, (iPow4 (θ j) * a j x) * (star (iPow4 (θ j')) * star (a j' x')) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
        have hB : (∑ k : Fin r, star (iPow4 (θ k)) * b k y) * (∑ k' : Fin r, iPow4 (θ k') * star (b k' y')) =
            ∑ k : Fin r, ∑ k' : Fin r, (star (iPow4 (θ k)) * b k y) * (iPow4 (θ k') * star (b k' y')) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
        rw [hA, hB, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ => by ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      trans (∑ j : Fin r, ∑ j' : Fin r, ∑ k : Fin r, ∑ k' : Fin r,
        (∑ θ : Fin r → Fin 4, iPow4 (θ j) * star (iPow4 (θ j')) * star (iPow4 (θ k)) * iPow4 (θ k')) *
        (a j x * star (a j' x') * b k y * star (b k' y')))
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k' _ => (Finset.sum_mul _ _ _).symm
      · simp_rw [phase4_moment_sum]
        -- Split indicator [(j = j' ∧ k = k') ∨ (j = k ∧ j' = k')] = 1[j=j' ∧ k=k'] + 1[j=k ∧ j'=k'] - 1[j=j'=k=k']
        have hind : ∀ j j' k k' : Fin r,
            (if (j = j' ∧ k = k') ∨ (j = k ∧ j' = k') then ((4 ^ r : ℕ) : ℂ) else 0) =
            ((4 ^ r : ℕ) : ℂ) * ((if j = j' ∧ k = k' then 1 else 0) +
              (if j = k ∧ j' = k' then 1 else 0) -
              (if j = j' ∧ j = k ∧ j = k' then 1 else 0)) := by
          intro j j' k k'
          by_cases h1 : j = j' ∧ k = k' <;> by_cases h2 : j = k ∧ j' = k'
          · have h3 : j = j' ∧ j = k ∧ j = k' := ⟨h1.1, h2.1, h1.1.trans h2.2⟩
            simp [h1, h2, h3]
          · have h3 : ¬ (j = j' ∧ j = k ∧ j = k') := fun h => h2 ⟨h.2.1, h.1.symm.trans h.2.2⟩
            simp [h1, h2, h3]
          · have h3 : ¬ (j = j' ∧ j = k ∧ j = k') := fun h => h1 ⟨h.1, h.2.1.symm.trans h.2.2⟩
            simp [h1, h2, h3]
          · have h3 : ¬ (j = j' ∧ j = k ∧ j = k') := fun h => h1 ⟨h.1, h.2.1.symm.trans h.2.2⟩
            simp [h1, h2, h3]
        simp_rw [hind, mul_assoc, ← Finset.mul_sum]
        congr 1
        simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hs1 : ∑ j : Fin r, ∑ j' : Fin r, ∑ k : Fin r, ∑ k' : Fin r,
            (if j = j' ∧ k = k' then (1 : ℂ) else 0) * (a j x * (star (a j' x') * (b k y * star (b k' y')))) =
            (∑ j : Fin r, a j x * star (a j x')) * (∑ k : Fin r, b k y * star (b k y')) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_eq_single k]
            · simp; ring
            · intro k' _ hk'; simp [Ne.symm hk']
            · intro h; exact absurd (Finset.mem_univ k) h
          · intro j' _ hj'; exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun k' _ => by
              simp [Ne.symm hj']
          · intro h; exact absurd (Finset.mem_univ j) h
        have hs2 : ∑ j : Fin r, ∑ j' : Fin r, ∑ k : Fin r, ∑ k' : Fin r,
            (if j = k ∧ j' = k' then (1 : ℂ) else 0) * (a j x * (star (a j' x') * (b k y * star (b k' y')))) =
            (∑ j : Fin r, a j x * b j y) * (∑ j' : Fin r, star (a j' x') * star (b j' y')) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j' _ => ?_
          rw [Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single j']
            · simp; ring
            · intro k' _ hk'; simp [Ne.symm hk']
            · intro h; exact absurd (Finset.mem_univ j') h
          · intro k _ hk; exact Finset.sum_eq_zero fun k' _ => by simp [Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ j) h
        have hs3 : ∑ j : Fin r, ∑ j' : Fin r, ∑ k : Fin r, ∑ k' : Fin r,
            (if j = j' ∧ j = k ∧ j = k' then (1 : ℂ) else 0) * (a j x * (star (a j' x') * (b k y * star (b k' y')))) =
            ∑ j : Fin r, a j x * star (a j x') * (b j y * star (b j y')) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single j]
          · rw [Finset.sum_eq_single j]
            · rw [Finset.sum_eq_single j]
              · simp; ring
              · intro k' _ hk'; simp [Ne.symm hk']
              · intro h; exact absurd (Finset.mem_univ j) h
            · intro k _ hk; exact Finset.sum_eq_zero fun k' _ => by simp [Ne.symm hk]
            · intro h; exact absurd (Finset.mem_univ j) h
          · intro j' _ hj'; exact Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun k' _ => by
              simp [Ne.symm hj']
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hs1, hs2, hs3]; ring
    have havg' : ∑ θ : Fin r → Fin 4,
        ((∑ j : Fin r, iPow4 (θ j) * a j x) * (∑ j' : Fin r, star (a j' x') * star (iPow4 (θ j')))) *
        ((∑ k : Fin r, star (iPow4 (θ k)) * b k y) * (∑ k' : Fin r, star (b k' y') * iPow4 (θ k'))) =
        ((4 ^ r : ℕ) : ℂ) * (
          (∑ j : Fin r, a j x * star (a j x')) * (∑ k : Fin r, b k y * star (b k y')) +
          (∑ j : Fin r, a j x * b j y) * (∑ j' : Fin r, star (a j' x') * star (b j' y')) -
          ∑ j : Fin r, a j x * star (a j x') * (b j y * star (b j y'))) := by
      simpa only [mul_comm (star (a _ _)) (star (iPow4 _)), mul_comm (star (b _ _)) (iPow4 _)] using havg
    rw [havg', ← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (by positivity : ((4 ^ r : ℕ) : ℝ) ≠ 0), Complex.ofReal_one, one_mul]
    have hstar_prod : (∑ j' : Fin r, star (b j' y') * star (a j' x')) =
        ∑ j' : Fin r, star (a j' x') * star (b j' y') :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hstar_prod]; ring
  rwa [heq] at hsep

private lemma svd_pos_card_le_rank {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix ι κ ℂ) :
    (Finset.univ.filter (fun j : κ => 0 < svdSigma M j)).card ≤ M.rank := by
  obtain ⟨hV_orth, hU_orth, hM_svd⟩ := matrix_svd M
  let Spos := Finset.univ.filter (fun j : κ => 0 < svdSigma M j)
  have hlin : LinearIndependent ℂ (fun j : Spos => M.mulVec (svdRight M j.1)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hdot : star (svdLeft M j.1) ⬝ᵥ (∑ i : Spos, c i • M.mulVec (svdRight M i.1)) = 0 := by
      rw [hc, dotProduct_zero]
    have hKu : ∀ i : Spos, M.mulVec (svdRight M i.1) = (svdSigma M i.1 : ℂ) • svdLeft M i.1 := by
      intro i
      ext p
      have hM : M.mulVec (svdRight M i.1) p =
          (∑ l : κ, (svdSigma M l : ℂ) • vecOuter (svdLeft M l) (svdRight M l)).mulVec (svdRight M i.1) p := by
        nth_rw 1 [hM_svd]
      rw [hM]
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, vecOuter,
        Matrix.of_apply, smul_eq_mul, Finset.sum_mul, Pi.smul_apply]
      rw [Finset.sum_comm, Finset.sum_eq_single i.1]
      · have : ∑ q : κ, (svdSigma M i.1 : ℂ) * (svdLeft M i.1 p * star (svdRight M i.1 q)) * svdRight M i.1 q =
            (svdSigma M i.1 : ℂ) * svdLeft M i.1 p * (star (svdRight M i.1) ⬝ᵥ svdRight M i.1) := by
          simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring
        rw [this, hV_orth i.1 i.1]; simp
      · intro l _ hl
        have : ∑ q : κ, (svdSigma M l : ℂ) * (svdLeft M l p * star (svdRight M l q)) * svdRight M i.1 q =
            (svdSigma M l : ℂ) * svdLeft M l p * (star (svdRight M l) ⬝ᵥ svdRight M i.1) := by
          simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring
        rw [this, hV_orth l i.1, if_neg hl, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i.1) h
    simp_rw [hKu, smul_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul] at hdot
    rw [Finset.sum_eq_single j] at hdot
    · have hj_pos : 0 < svdSigma M j.1 := (Finset.mem_filter.mp j.2).2
      have hu1 : star (svdLeft M j.1) ⬝ᵥ svdLeft M j.1 = 1 := by
        simpa [ne_of_gt hj_pos] using hU_orth j.1 j.1
      rw [hu1, mul_one] at hdot
      exact (mul_eq_zero.mp hdot).resolve_right (by exact_mod_cast ne_of_gt hj_pos)
    · intro i _ hij
      have hu0 : star (svdLeft M j.1) ⬝ᵥ svdLeft M i.1 = 0 := by
        have hne : j.1 ≠ i.1 := fun h => hij (Subtype.ext h.symm)
        simpa [hne] using hU_orth j.1 i.1
      rw [hu0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hspan := finrank_span_eq_card hlin
  simp only [Fintype.card_coe] at hspan
  have hsub : Submodule.span ℂ (Set.range (fun j : Spos => M.mulVec (svdRight M j.1))) ≤
      LinearMap.range M.mulVecLin :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun j => ⟨svdRight M j.1, rfl⟩)
  have hle := Submodule.finrank_mono hsub
  exact hspan ▸ hle

/-! ### Theorem 1 (Single-copy collapse) -/

/-- **Theorem 1 (Single-copy universal additive-2 separable collapse):**
    For every bipartite unitary `U` with operator Schmidt rank `r = r_op(U) ≥ 1`,
    `L_e(U) ≤ γ_PPT(U) ≤ γ_SEP(U) ≤ L_e(U) + 2(1 - 1/r) < L_e(U) + 2`. -/
theorem thm_sep_collapse_single {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β]
    {U : Matrix (α × β) (α × β) ℂ} (hU : IsUnitary U) :
    1 ≤ opSchmidtRank U ∧
    L_e U ≤ gammaPPT U ∧
    gammaPPT U ≤ gammaSEP U ∧
    gammaSEP U ≤ L_e U + 2 * (1 - 1 / (opSchmidtRank U : ℝ)) ∧
    L_e U + 2 * (1 - 1 / (opSchmidtRank U : ℝ)) < L_e U + 2 := by
  -- Show opSchmidtRank U ≥ 1 (since U is unitary on nonempty α × β)
  have hU_ne : realign U ≠ 0 := by
    intro h0
    let a0 := Classical.arbitrary α; let b0 := Classical.arbitrary β
    have h1 := congr_fun (congr_fun hU (a0, b0)) (a0, b0)
    have hU0 : ∀ p q, U p q = 0 := fun ⟨ao, bo⟩ ⟨ai, bi⟩ =>
      congr_fun (congr_fun h0 (ai, ao)) (bi, bo)
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hU0] at h1
  have hr_ge1 : 1 ≤ opSchmidtRank U := by
    unfold opSchmidtRank
    by_contra hlt
    have hr0 : (realign U).rank = 0 := by omega
    have hzero : realign U = 0 := by
      have hbot : LinearMap.range (Matrix.mulVecLin (realign U)) = ⊥ :=
        Submodule.finrank_eq_zero.mp hr0
      ext p q
      have hmem : (realign U).mulVec (Pi.single q (1 : ℂ)) ∈
          LinearMap.range (Matrix.mulVecLin (realign U)) :=
        ⟨Pi.single q (1 : ℂ), rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have hp := congr_fun hmem p
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hp
    exact hU_ne hzero
  have hr_pos : (0 : ℝ) < (opSchmidtRank U : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt2 : L_e U + 2 * (1 - 1 / (opSchmidtRank U : ℝ)) < L_e U + 2 := by
    have : (0 : ℝ) < 1 / (opSchmidtRank U : ℝ) := div_pos one_pos hr_pos
    linarith
  -- Extract optimal factorization U^Γ = √XA K0 √XB
  obtain ⟨XA, XB, hXA, hXB, K0, hfact, hK0_c1, hK0_c2, hAtp, hBtp, _, _, _, hK0_rank⟩ :=
    exists_optimal_factorization U
  -- Take SVD of K0 and restrict to nonzero singular values
  have hσ_nn : ∀ j, 0 ≤ svdSigma K0 j := fun j => Real.sqrt_nonneg _
  obtain ⟨hV_orth, hU_orth, hK0_svd⟩ := matrix_svd K0
  let Spos : Finset (β × β) := Finset.univ.filter (fun j => 0 < svdSigma K0 j)
  let r_eff := Spos.card
  have hσ_le1 : ∀ j : β × β, svdSigma K0 j ≤ 1 := by
    intro j
    let v : β × β → ℂ := svdRight K0 j
    have hv1 : star v ⬝ᵥ v = 1 := by simpa [v] using hV_orth j j
    have hK0v : (K0ᴴ * K0).mulVec v = (((svdSigma K0 j) ^ 2 : ℝ) : ℂ) • v := by
      have hspec := (Matrix.posSemidef_conjTranspose_mul_self K0).isHermitian.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hspec
      have hU' : ((Matrix.posSemidef_conjTranspose_mul_self K0).isHermitian.eigenvectorUnitary : Matrix (β × β) (β × β) ℂ)ᴴ *
          ((Matrix.posSemidef_conjTranspose_mul_self K0).isHermitian.eigenvectorUnitary : Matrix (β × β) (β × β) ℂ) = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff'.mp (Matrix.posSemidef_conjTranspose_mul_self K0).isHermitian.eigenvectorUnitary.prop
      have hmul : (K0ᴴ * K0) *
          ((Matrix.posSemidef_conjTranspose_mul_self K0).isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) =
          ((Matrix.posSemidef_conjTranspose_mul_self K0).isHermitian.eigenvectorUnitary : Matrix _ _ ℂ) *
            Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘
              (Matrix.posSemidef_conjTranspose_mul_self K0).isHermitian.eigenvalues) := by
        nth_rw 1 [hspec]
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.star_eq_conjTranspose, hU', Matrix.mul_one]
      ext k
      have h1 := congr_fun (congr_fun hmul k) j
      rw [Matrix.mul_diagonal] at h1
      have hsq : (svdSigma K0 j) ^ 2 =
          (Matrix.posSemidef_conjTranspose_mul_self K0).isHermitian.eigenvalues j :=
        Real.sq_sqrt ((Matrix.posSemidef_conjTranspose_mul_self K0).eigenvalues_nonneg j)
      rw [hsq]
      simpa [v, svdRight, Matrix.mulVec, dotProduct, Matrix.mul_apply, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal, Pi.smul_apply, smul_eq_mul, mul_comm] using h1
    have h0 := (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hK0_c1).2 v)).1
    simp only [Complex.zero_re] at h0
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hK0v, dotProduct_sub, dotProduct_smul, hv1,
      smul_eq_mul, mul_one, Complex.sub_re, Complex.one_re, Complex.ofReal_re] at h0
    nlinarith [hσ_nn j]
  -- Show 1 ≤ r_eff ≤ opSchmidtRank U
  have hr_eff_pos : 1 ≤ r_eff := by
    by_contra h0
    have hSempty : Spos = ∅ := Finset.card_eq_zero.mp (by omega)
    have hK0_zero : K0 = 0 := by
      rw [hK0_svd]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hnot : j ∉ Spos := by rw [hSempty]; simp
      have hle0 : svdSigma K0 j ≤ 0 := by simpa [Spos] using hnot
      have heq0 : svdSigma K0 j = 0 := le_antisymm hle0 (hσ_nn j)
      simp [heq0]
    rw [hK0_zero, Matrix.mul_zero, Matrix.zero_mul] at hfact
    exact hU_ne hfact
  have hr_eff_le : r_eff ≤ opSchmidtRank U := le_trans (svd_pos_card_le_rank K0) hK0_rank
  -- Index Spos by Fin r_eff and construct local vectors a_j, b_j
  let eS : Fin r_eff ≃ Spos :=
    (Equiv.cast (congrArg Fin (Fintype.card_coe Spos).symm)).trans (Fintype.equivFin Spos).symm
  let idx : Fin r_eff → β × β := fun j => (eS j).1
  have hidx_pos : ∀ j : Fin r_eff, 0 < svdSigma K0 (idx j) := fun j =>
    (Finset.mem_filter.mp (eS j).2).2
  have hidx_le1 : ∀ j : Fin r_eff, svdSigma K0 (idx j) ≤ 1 := fun j => hσ_le1 (idx j)
  let sA := posSemidefSqrt hXA
  let sB := posSemidefSqrt hXB
  let a : Fin r_eff → α × α → ℂ := fun j =>
    ((Real.sqrt (svdSigma K0 (idx j)) : ℝ) : ℂ) • sA.mulVec (svdLeft K0 (idx j))
  let b : Fin r_eff → β × β → ℂ := fun j =>
    ((Real.sqrt (svdSigma K0 (idx j)) : ℝ) : ℂ) • (fun q => star ((sB.mulVec (svdRight K0 (idx j))) q))
  -- Check choiVec U (p, q) = ∑ j, a j p * b j q
  have hchoi_eq : choiVec U = fun p : (α × α) × (β × β) => ∑ j : Fin r_eff, a j p.1 * b j p.2 := by
    ext ⟨p, q⟩
    have h1 : choiVec U (p, q) = (sA * K0 * sB) p q := congr_fun (congr_fun hfact p) q
    rw [h1, hK0_svd]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => 0 < svdSigma K0 j)]
    have hrest0 : ∑ x ∈ Finset.univ.filter (fun j => ¬ 0 < svdSigma K0 j),
        (svdSigma K0 x : ℂ) * (sA * vecOuter (svdLeft K0 x) (svdRight K0 x) * sB) p q = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx0 : svdSigma K0 x = 0 := le_antisymm (by simpa using (Finset.mem_filter.mp hx).2) (hσ_nn x)
      simp [hx0]
    rw [hrest0, add_zero]
    change ∑ x ∈ Spos, _ = _
    rw [← Finset.sum_coe_sort Spos, ← Equiv.sum_comp eS]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [a, b, idx, Pi.smul_apply, smul_eq_mul]
    have hsq : ((Real.sqrt (svdSigma K0 (eS j).1) : ℝ) : ℂ) *
        ((Real.sqrt (svdSigma K0 (eS j).1) : ℝ) : ℂ) = (svdSigma K0 (eS j).1 : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hidx_pos j))]
    have hentry : (sA * vecOuter (svdLeft K0 (eS j).1) (svdRight K0 (eS j).1) * sB) p q =
        sA.mulVec (svdLeft K0 (eS j).1) p * star (sB.mulVec (svdRight K0 (eS j).1) q) := by
      have hsB_h : ∀ r : β × β, star (sB q r) = sB r q := fun r => by
        have h := congr_fun (congr_fun (posSemidefSqrt_isHermitian hXB).eq r) q
        simpa [Matrix.conjTranspose_apply] using h
      simp only [Matrix.mul_apply, vecOuter, Matrix.of_apply, Matrix.mulVec, dotProduct,
        star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => ?_
      rw [hsB_h t]; ring
    rw [hentry]; linear_combination (sA.mulVec (svdLeft K0 (eS j).1) p *
      star (sB.mulVec (svdRight K0 (eS j).1) q)) * hsq.symm
  -- Define EA, EB and verify EA ⪯ XA, EB ⪯ XBᵀ
  let EA : Matrix (α × α) (α × α) ℂ := ∑ j : Fin r_eff, ketbra (a j)
  let EB : Matrix (β × β) (β × β) ℂ := ∑ k : Fin r_eff, ketbra (b k)
  have hEA_psd : EA.PosSemidef := posSemidef_sum _ _ fun _ _ => ketbra_posSemidef _
  have hEB_psd : EB.PosSemidef := posSemidef_sum _ _ fun _ _ => ketbra_posSemidef _
  have hEA_le : (XA - EA).PosSemidef := by
    have hD : (1 - ∑ j : Fin r_eff, (svdSigma K0 (idx j) : ℂ) • ketbra (svdLeft K0 (idx j))).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
          Matrix.conjTranspose_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by
          rw [Matrix.conjTranspose_smul, (ketbra_isHermitian _).eq, Complex.star_def,
            Complex.conj_ofReal],
        fun x => ?_⟩
      have hquad : star x ⬝ᵥ (∑ j : Fin r_eff, (svdSigma K0 (idx j) : ℂ) • ketbra (svdLeft K0 (idx j))).mulVec x =
          ((∑ j : Fin r_eff, svdSigma K0 (idx j) * ‖star (svdLeft K0 (idx j)) ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
          smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        have hq : star x ⬝ᵥ (ketbra (svdLeft K0 (idx j))).mulVec x =
            star (star (svdLeft K0 (idx j)) ⬝ᵥ x) * (star (svdLeft K0 (idx j)) ⬝ᵥ x) := by
          simp only [dotProduct, Matrix.mulVec, ketbra, vecOuter, Matrix.of_apply, Pi.star_apply,
            star_sum, star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
        rw [hq, complex_star_mul_self]
      have hbessel : ∑ j : Fin r_eff, ‖star (svdLeft K0 (idx j)) ⬝ᵥ x‖ ^ 2 ≤ ∑ p : α × α, ‖x p‖ ^ 2 := by
        let y : α × α → ℂ := x - ∑ j : Fin r_eff, (star (svdLeft K0 (idx j)) ⬝ᵥ x) • svdLeft K0 (idx j)
        have hy_nn : (0 : ℝ) ≤ ∑ p : α × α, ‖y p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hy_eq : ((∑ p : α × α, ‖y p‖ ^ 2 : ℝ) : ℂ) =
            ((∑ p : α × α, ‖x p‖ ^ 2 : ℝ) : ℂ) - ((∑ j : Fin r_eff, ‖star (svdLeft K0 (idx j)) ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
          have h1 : ((∑ p : α × α, ‖y p‖ ^ 2 : ℝ) : ℂ) = star y ⬝ᵥ y := by
            simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
            exact Finset.sum_congr rfl fun p _ => (complex_star_mul_self _).symm
          rw [h1]
          have horth : ∀ j l : Fin r_eff, star (svdLeft K0 (idx j)) ⬝ᵥ svdLeft K0 (idx l) =
              if j = l then 1 else 0 := fun j l => by
            have h := hU_orth (idx j) (idx l)
            have hinj : idx j = idx l ↔ j = l :=
              ⟨fun heq => eS.injective (Subtype.ext heq), fun heq => by rw [heq]⟩
            simpa [hinj, ne_of_gt (hidx_pos j)] using h
          let c : Fin r_eff → ℂ := fun j => star (svdLeft K0 (idx j)) ⬝ᵥ x
          have hxy : star x ⬝ᵥ (∑ j : Fin r_eff, c j • svdLeft K0 (idx j)) =
              ∑ j : Fin r_eff, star (c j) * c j := by
            simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hsc : star (c j) = star x ⬝ᵥ svdLeft K0 (idx j) := by
              simp only [c, dotProduct, Pi.star_apply, star_sum, star_mul, star_star]
            rw [← hsc, mul_comm]
          have hss : star (∑ j : Fin r_eff, c j • svdLeft K0 (idx j)) ⬝ᵥ
              (∑ l : Fin r_eff, c l • svdLeft K0 (idx l)) = ∑ j : Fin r_eff, star (c j) * c j := by
            simp only [star_sum, star_smul, sum_dotProduct, smul_dotProduct, dotProduct_sum,
              dotProduct_smul, smul_eq_mul, horth]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_eq_single j]
            · simp [mul_comm]
            · intro l _ hl; simp [hl]
            · intro h; exact absurd (Finset.mem_univ j) h
          have hxx : star x ⬝ᵥ x = ((∑ p : α × α, ‖x p‖ ^ 2 : ℝ) : ℂ) := by
            simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
            exact Finset.sum_congr rfl fun _ _ => complex_star_mul_self _
          have hsy : star (∑ j : Fin r_eff, c j • svdLeft K0 (idx j)) ⬝ᵥ x =
              ∑ j : Fin r_eff, star (c j) * c j := by
            simp only [star_sum, star_smul, sum_dotProduct, smul_dotProduct, smul_eq_mul, c]
          have hcc : ∑ j : Fin r_eff, star (c j) * c j =
              ((∑ j : Fin r_eff, ‖star (svdLeft K0 (idx j)) ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
            simp only [Complex.ofReal_sum, Complex.ofReal_pow, c]
            exact Finset.sum_congr rfl fun _ _ => complex_star_mul_self _
          dsimp only [y]
          rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hxx, hxy, hsy, hss, hcc]
          ring
        have hre := congr_arg Complex.re hy_eq
        simp only [Complex.sub_re, Complex.ofReal_re] at hre
        linarith
      have hle_sum : ∑ j : Fin r_eff, svdSigma K0 (idx j) * ‖star (svdLeft K0 (idx j)) ⬝ᵥ x‖ ^ 2 ≤
          ∑ p : α × α, ‖x p‖ ^ 2 := by
        calc ∑ j : Fin r_eff, svdSigma K0 (idx j) * ‖star (svdLeft K0 (idx j)) ⬝ᵥ x‖ ^ 2
            ≤ ∑ j : Fin r_eff, 1 * ‖star (svdLeft K0 (idx j)) ⬝ᵥ x‖ ^ 2 :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hidx_le1 j) (sq_nonneg _)
          _ = ∑ j : Fin r_eff, ‖star (svdLeft K0 (idx j)) ⬝ᵥ x‖ ^ 2 := by simp
          _ ≤ ∑ p : α × α, ‖x p‖ ^ 2 := hbessel
      have hxx : star x ⬝ᵥ x = ((∑ p : α × α, ‖x p‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
        exact Finset.sum_congr rfl fun _ _ => complex_star_mul_self _
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hxx, hquad, ← Complex.ofReal_sub]
      exact Complex.zero_le_real.mpr (sub_nonneg.mpr hle_sum)
    have hconj : XA - EA =
        sA * (1 - ∑ j : Fin r_eff, (svdSigma K0 (idx j) : ℂ) • ketbra (svdLeft K0 (idx j))) * sAᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, (posSemidefSqrt_isHermitian hXA).eq,
        posSemidefSqrt_mul_self hXA]
      congr 1
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      ext p q
      simp only [a, ketbra, vecOuter, Matrix.of_apply, Matrix.mul_apply, Matrix.smul_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, star_sum, star_mul,
        Complex.star_def, Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
      have hsq : ((Real.sqrt (svdSigma K0 (idx j)) : ℝ) : ℂ) *
          ((Real.sqrt (svdSigma K0 (idx j)) : ℝ) : ℂ) = (svdSigma K0 (idx j) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hidx_pos j))]
      have hsA_h : ∀ r, posSemidefSqrt hXA r q = star (sA q r) := fun r => by
        have h := congr_fun (congr_fun (posSemidefSqrt_isHermitian hXA).eq r) q
        simpa [sA, Matrix.conjTranspose_apply] using h.symm
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => ?_
      rw [hsA_h t, Complex.star_def]
      linear_combination (sA p r * svdLeft K0 (idx j) r * (starRingEnd ℂ) (sA q t) *
        (starRingEnd ℂ) (svdLeft K0 (idx j) t)) * hsq
    rw [hconj]; exact posSemidef_mul_conj hD sA
  have hEB_le : (entrywiseConj XB - EB).PosSemidef := by
    have hD : (1 - ∑ j : Fin r_eff, (svdSigma K0 (idx j) : ℂ) • ketbra (svdRight K0 (idx j))).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
          Matrix.conjTranspose_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ => by
          rw [Matrix.conjTranspose_smul, (ketbra_isHermitian _).eq, Complex.star_def,
            Complex.conj_ofReal],
        fun x => ?_⟩
      have hquad : star x ⬝ᵥ (∑ j : Fin r_eff, (svdSigma K0 (idx j) : ℂ) • ketbra (svdRight K0 (idx j))).mulVec x =
          ((∑ j : Fin r_eff, svdSigma K0 (idx j) * ‖star (svdRight K0 (idx j)) ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
          smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        have hq : star x ⬝ᵥ (ketbra (svdRight K0 (idx j))).mulVec x =
            star (star (svdRight K0 (idx j)) ⬝ᵥ x) * (star (svdRight K0 (idx j)) ⬝ᵥ x) := by
          simp only [dotProduct, Matrix.mulVec, ketbra, vecOuter, Matrix.of_apply, Pi.star_apply,
            star_sum, star_mul, star_star, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
        rw [hq, complex_star_mul_self]
      have hbessel : ∑ j : Fin r_eff, ‖star (svdRight K0 (idx j)) ⬝ᵥ x‖ ^ 2 ≤ ∑ p : β × β, ‖x p‖ ^ 2 := by
        let y : β × β → ℂ := x - ∑ j : Fin r_eff, (star (svdRight K0 (idx j)) ⬝ᵥ x) • svdRight K0 (idx j)
        have hy_nn : (0 : ℝ) ≤ ∑ p : β × β, ‖y p‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hy_eq : ((∑ p : β × β, ‖y p‖ ^ 2 : ℝ) : ℂ) =
            ((∑ p : β × β, ‖x p‖ ^ 2 : ℝ) : ℂ) - ((∑ j : Fin r_eff, ‖star (svdRight K0 (idx j)) ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
          have h1 : ((∑ p : β × β, ‖y p‖ ^ 2 : ℝ) : ℂ) = star y ⬝ᵥ y := by
            simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
            exact Finset.sum_congr rfl fun p _ => (complex_star_mul_self _).symm
          rw [h1]
          have horth : ∀ j l : Fin r_eff, star (svdRight K0 (idx j)) ⬝ᵥ svdRight K0 (idx l) =
              if j = l then 1 else 0 := fun j l => by
            have h := hV_orth (idx j) (idx l)
            have hinj : idx j = idx l ↔ j = l :=
              ⟨fun heq => eS.injective (Subtype.ext heq), fun heq => by rw [heq]⟩
            simpa [hinj] using h
          let c : Fin r_eff → ℂ := fun j => star (svdRight K0 (idx j)) ⬝ᵥ x
          have hxy : star x ⬝ᵥ (∑ j : Fin r_eff, c j • svdRight K0 (idx j)) =
              ∑ j : Fin r_eff, star (c j) * c j := by
            simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hsc : star (c j) = star x ⬝ᵥ svdRight K0 (idx j) := by
              simp only [c, dotProduct, Pi.star_apply, star_sum, star_mul, star_star]
            rw [← hsc, mul_comm]
          have hss : star (∑ j : Fin r_eff, c j • svdRight K0 (idx j)) ⬝ᵥ
              (∑ l : Fin r_eff, c l • svdRight K0 (idx l)) = ∑ j : Fin r_eff, star (c j) * c j := by
            simp only [star_sum, star_smul, sum_dotProduct, smul_dotProduct, dotProduct_sum,
              dotProduct_smul, smul_eq_mul, horth]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_eq_single j]
            · simp [mul_comm]
            · intro l _ hl; simp [hl]
            · intro h; exact absurd (Finset.mem_univ j) h
          have hxx : star x ⬝ᵥ x = ((∑ p : β × β, ‖x p‖ ^ 2 : ℝ) : ℂ) := by
            simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
            exact Finset.sum_congr rfl fun _ _ => complex_star_mul_self _
          have hsy : star (∑ j : Fin r_eff, c j • svdRight K0 (idx j)) ⬝ᵥ x =
              ∑ j : Fin r_eff, star (c j) * c j := by
            simp only [star_sum, star_smul, sum_dotProduct, smul_dotProduct, smul_eq_mul, c]
          have hcc : ∑ j : Fin r_eff, star (c j) * c j =
              ((∑ j : Fin r_eff, ‖star (svdRight K0 (idx j)) ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
            simp only [Complex.ofReal_sum, Complex.ofReal_pow, c]
            exact Finset.sum_congr rfl fun _ _ => complex_star_mul_self _
          dsimp only [y]
          rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hxx, hxy, hsy, hss, hcc]
          ring
        have hre := congr_arg Complex.re hy_eq
        simp only [Complex.sub_re, Complex.ofReal_re] at hre
        linarith
      have hle_sum : ∑ j : Fin r_eff, svdSigma K0 (idx j) * ‖star (svdRight K0 (idx j)) ⬝ᵥ x‖ ^ 2 ≤
          ∑ p : β × β, ‖x p‖ ^ 2 := by
        calc ∑ j : Fin r_eff, svdSigma K0 (idx j) * ‖star (svdRight K0 (idx j)) ⬝ᵥ x‖ ^ 2
            ≤ ∑ j : Fin r_eff, 1 * ‖star (svdRight K0 (idx j)) ⬝ᵥ x‖ ^ 2 :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hidx_le1 j) (sq_nonneg _)
          _ = ∑ j : Fin r_eff, ‖star (svdRight K0 (idx j)) ⬝ᵥ x‖ ^ 2 := by simp
          _ ≤ ∑ p : β × β, ‖x p‖ ^ 2 := hbessel
      have hxx : star x ⬝ᵥ x = ((∑ p : β × β, ‖x p‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
        exact Finset.sum_congr rfl fun _ _ => complex_star_mul_self _
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hxx, hquad, ← Complex.ofReal_sub]
      exact Complex.zero_le_real.mpr (sub_nonneg.mpr hle_sum)
    have hconj : XB - entrywiseConj EB =
        sB * (1 - ∑ j : Fin r_eff, (svdSigma K0 (idx j) : ℂ) • ketbra (svdRight K0 (idx j))) * sBᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, (posSemidefSqrt_isHermitian hXB).eq,
        posSemidefSqrt_mul_self hXB]
      congr 1
      rw [Matrix.mul_sum, Matrix.sum_mul]
      ext p q
      simp only [EB, b, entrywiseConj, ketbra, vecOuter, Matrix.of_apply, Matrix.sum_apply,
        Matrix.mul_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        star_sum, star_mul, star_star, Complex.star_def, Complex.conj_ofReal, Finset.sum_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsq : ((Real.sqrt (svdSigma K0 (idx j)) : ℝ) : ℂ) *
          ((Real.sqrt (svdSigma K0 (idx j)) : ℝ) : ℂ) = (svdSigma K0 (idx j) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (le_of_lt (hidx_pos j))]
      have hsB_h : ∀ r, posSemidefSqrt hXB r q = star (sB q r) := fun r => by
        have h := congr_fun (congr_fun (posSemidefSqrt_isHermitian hXB).eq r) q
        simpa [sB, Matrix.conjTranspose_apply] using h.symm
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => ?_
      rw [hsB_h t, Complex.star_def]
      simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, starRingEnd_self_apply]
      linear_combination (sB p r * svdRight K0 (idx j) r * (starRingEnd ℂ) (sB q t) *
        (starRingEnd ℂ) (svdRight K0 (idx j) t)) * hsq
    have hpsd1 : (XB - entrywiseConj EB).PosSemidef := hconj ▸ posSemidef_mul_conj hD sB
    have hconj2 : entrywiseConj (XB - entrywiseConj EB) = entrywiseConj XB - EB := by
      ext p q; simp [entrywiseConj]
    rw [← hconj2]
    exact entrywiseConj_posSemidef hpsd1
  -- Build separable slacks SA_sl and SB_sl
  let dA : ℝ := Fintype.card α
  let dB : ℝ := Fintype.card β
  have hdA_pos : 0 < dA := Nat.cast_pos.mpr Fintype.card_pos
  have hdB_pos : 0 < dB := Nat.cast_pos.mpr Fintype.card_pos
  let ΔA := (S_param U : ℂ) • (1 : Matrix α α ℂ) - partialTraceOut EA
  let ΔB := (S_param U : ℂ) • (1 : Matrix β β ℂ) - partialTraceOut EB
  have hΔA : ΔA.PosSemidef := by
    have heq : ΔA = ((S_param U : ℂ) • 1 - partialTraceOut XA) + partialTraceOut (XA - EA) := by
      ext i j; simp [ΔA, partialTraceOut, Finset.sum_sub_distrib]
    rw [heq]; exact hAtp.add (partialTraceOut_posSemidef hEA_le)
  have hΔB : ΔB.PosSemidef := by
    have hpt_conj : partialTraceOut (entrywiseConj XB) = entrywiseConj (partialTraceOut XB) := by
      ext i j; simp [partialTraceOut, entrywiseConj, star_sum]
    have hBtp_conj : ((S_param U : ℂ) • (1 : Matrix β β ℂ) - partialTraceOut (entrywiseConj XB)).PosSemidef := by
      have heq : (S_param U : ℂ) • (1 : Matrix β β ℂ) - partialTraceOut (entrywiseConj XB) =
          entrywiseConj ((S_param U : ℂ) • (1 : Matrix β β ℂ) - partialTraceOut XB) := by
        rw [hpt_conj]; ext i j
        by_cases h : i = j
        · subst h; simp [entrywiseConj]
        · simp [entrywiseConj, h]
      rw [heq]; exact entrywiseConj_posSemidef hBtp
    have heq : ΔB = ((S_param U : ℂ) • 1 - partialTraceOut (entrywiseConj XB)) +
        partialTraceOut (entrywiseConj XB - EB) := by
      ext i j; simp [ΔB, partialTraceOut, Finset.sum_sub_distrib]
    rw [heq]; exact hBtp_conj.add (partialTraceOut_posSemidef hEB_le)
  let SAsl : Matrix (α × α) (α × α) ℂ := kron ΔA (((dA⁻¹ : ℝ) : ℂ) • (1 : Matrix α α ℂ))
  let SBsl : Matrix (β × β) (β × β) ℂ := kron ΔB (((dB⁻¹ : ℝ) : ℂ) • (1 : Matrix β β ℂ))
  have hSAsl_psd : SAsl.PosSemidef :=
    kron_posSemidef hΔA (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by positivity)))
  have hSBsl_psd : SBsl.PosSemidef :=
    kron_posSemidef hΔB (Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (by positivity)))
  have hpt_SAsl : partialTraceOut SAsl = ΔA := by
    ext i j
    simp only [partialTraceOut, SAsl, kron, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, mul_comm (Fintype.card α : ℂ), mul_assoc, show (Fintype.card α : ℂ) = (dA : ℂ) by simp [dA],
      ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hdA_pos), Complex.ofReal_one, mul_one]
  have hpt_SBsl : partialTraceOut SBsl = ΔB := by
    ext i j
    simp only [partialTraceOut, SBsl, kron, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, mul_comm (Fintype.card β : ℂ), mul_assoc, show (Fintype.card β : ℂ) = (dB : ℂ) by simp [dB],
      ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt hdB_pos), Complex.ofReal_one, mul_one]
  -- Construct Jm, Jp ∈ SEP
  let Jm := (kron EA EB - (((r_eff : ℝ)⁻¹ : ℝ) : ℂ) • choiMat U) +
      kron EA SBsl + kron SAsl EB + kron SAsl SBsl
  let Jp := choiMat U + Jm
  have hJm_sep : IsSepCone Jm := by
    have h1 : IsSepCone (kron EA EB - (((r_eff : ℝ)⁻¹ : ℝ) : ℂ) • choiMat U) := by
      have hJU : choiMat U = ketbra (fun p : (α × α) × (β × β) => ∑ j : Fin r_eff, a j p.1 * b j p.2) := by
        unfold choiMat; rw [hchoi_eq]
      rw [hJU]; exact sep_minus_decomp hr_eff_pos a b
    exact isSepCone_add (isSepCone_add (isSepCone_add h1 (isSepCone_kron hEA_psd hSBsl_psd))
      (isSepCone_kron hSAsl_psd hEB_psd)) (isSepCone_kron hSAsl_psd hSBsl_psd)
  have hJp_sep : IsSepCone Jp := by
    have hJU : choiMat U = ketbra (fun p : (α × α) × (β × β) => ∑ j : Fin r_eff, a j p.1 * b j p.2) := by
      unfold choiMat; rw [hchoi_eq]
    have h1 : IsSepCone (kron EA EB + ((((1 : ℝ) - (r_eff : ℝ)⁻¹ : ℝ)) : ℂ) • choiMat U) := by
      have hsplit : kron EA EB + ((((1 : ℝ) - (r_eff : ℝ)⁻¹ : ℝ)) : ℂ) • choiMat U =
          (((r_eff : ℝ)⁻¹ : ℝ) : ℂ) • kron EA EB +
          ((((1 : ℝ) - (r_eff : ℝ)⁻¹ : ℝ)) : ℂ) • (kron EA EB + choiMat U) := by
        ext p q; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub,
          Complex.ofReal_one]; ring
      rw [hsplit, hJU]
      have h1r : 0 ≤ (1 : ℝ) - (r_eff : ℝ)⁻¹ := by
        have h1 : (1 : ℝ) ≤ (r_eff : ℝ) := Nat.one_le_cast.mpr hr_eff_pos
        have h2 : (r_eff : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
        linarith
      exact isSepCone_add
        (isSepCone_smul (isSepCone_kron hEA_psd hEB_psd) (inv_nonneg.mpr (Nat.cast_nonneg _)))
        (isSepCone_smul (sep_plus_decomp a b) h1r)
    have hJp_eq : Jp = (kron EA EB + ((((1 : ℝ) - (r_eff : ℝ)⁻¹ : ℝ)) : ℂ) • choiMat U) +
        kron EA SBsl + kron SAsl EB + kron SAsl SBsl := by
      dsimp only [Jp, Jm]
      ext p q; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_sub, Complex.ofReal_one]; ring
    rw [hJp_eq]
    exact isSepCone_add (isSepCone_add (isSepCone_add h1 (isSepCone_kron hEA_psd hSBsl_psd))
      (isSepCone_kron hSAsl_psd hEB_psd)) (isSepCone_kron hSAsl_psd hSBsl_psd)
  -- Compute partialTraceOutBip of Jm and Jp
  let s : ℝ := (S_param U) ^ 2 - (r_eff : ℝ)⁻¹
  have hs_nn : 0 ≤ s := by
    have hS1 := S_param_ge_one hU
    have hr1 : (r_eff : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hr_eff_pos)
    dsimp only [s]; nlinarith
  have hpt_add : ∀ M₁ M₂ : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ,
      partialTraceOutBip (M₁ + M₂) = partialTraceOutBip M₁ + partialTraceOutBip M₂ := by
    intro M₁ M₂; ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [partialTraceOutBip, Finset.sum_add_distrib]
  have hpt_sub : ∀ M₁ M₂ : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ,
      partialTraceOutBip (M₁ - M₂) = partialTraceOutBip M₁ - partialTraceOutBip M₂ := by
    intro M₁ M₂; ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [partialTraceOutBip, Finset.sum_sub_distrib]
  have hpt_smul : ∀ (c : ℂ) (M : Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ),
      partialTraceOutBip (c • M) = c • partialTraceOutBip M := by
    intro c M; ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [partialTraceOutBip, Finset.mul_sum]
  have hpt_Jm : partialTraceOutBip Jm = (s : ℂ) • 1 := by
    dsimp only [Jm]
    rw [hpt_add, hpt_add, hpt_add, hpt_sub, hpt_smul, partialTraceOutBip_choiMat hU,
      partialTraceOutBip_kron, partialTraceOutBip_kron, partialTraceOutBip_kron,
      partialTraceOutBip_kron, hpt_SAsl, hpt_SBsl]
    have hsum : kron (partialTraceOut EA) (partialTraceOut EB) + kron (partialTraceOut EA) ΔB +
        kron ΔA (partialTraceOut EB) + kron ΔA ΔB =
        kron (partialTraceOut EA + ΔA) (partialTraceOut EB + ΔB) := by
      ext ⟨a1, b1⟩ ⟨a2, b2⟩; simp [kron]; ring
    have hA_tot : partialTraceOut EA + ΔA = (S_param U : ℂ) • (1 : Matrix α α ℂ) := by
      dsimp only [ΔA]; abel
    have hB_tot : partialTraceOut EB + ΔB = (S_param U : ℂ) • (1 : Matrix β β ℂ) := by
      dsimp only [ΔB]; abel
    have hJm_simp : kron (partialTraceOut EA) (partialTraceOut EB) - (((r_eff : ℝ)⁻¹ : ℝ) : ℂ) • 1 +
        kron (partialTraceOut EA) ΔB + kron ΔA (partialTraceOut EB) + kron ΔA ΔB =
        kron (partialTraceOut EA + ΔA) (partialTraceOut EB + ΔB) - (((r_eff : ℝ)⁻¹ : ℝ) : ℂ) • 1 := by
      rw [← hsum]; abel
    rw [hJm_simp, hA_tot, hB_tot]
    ext ⟨a1, b1⟩ ⟨a2, b2⟩
    by_cases ha : a1 = a2 <;> by_cases hb : b1 = b2
    · subst ha; subst hb
      simp only [Matrix.sub_apply, Matrix.smul_apply, kron, Matrix.of_apply, Matrix.one_apply_eq,
        smul_eq_mul, mul_one, s, sq, Complex.ofReal_sub, Complex.ofReal_mul]
    · simp only [Matrix.sub_apply, Matrix.smul_apply, kron, Matrix.of_apply, Matrix.one_apply,
        ha, hb, Prod.mk.injEq, and_false, false_and, ↓reduceIte, mul_zero, zero_mul, sub_self, smul_eq_mul]
    · simp only [Matrix.sub_apply, Matrix.smul_apply, kron, Matrix.of_apply, Matrix.one_apply,
        ha, hb, Prod.mk.injEq, and_false, false_and, ↓reduceIte, mul_zero, zero_mul, sub_self, smul_eq_mul]
    · simp only [Matrix.sub_apply, Matrix.smul_apply, kron, Matrix.of_apply, Matrix.one_apply,
        ha, hb, Prod.mk.injEq, and_false, false_and, ↓reduceIte, mul_zero, zero_mul, sub_self, smul_eq_mul]
  have hpt_Jp : partialTraceOutBip Jp = (((1 + s : ℝ)) : ℂ) • 1 := by
    dsimp only [Jp]
    rw [hpt_add, partialTraceOutBip_choiMat hU, hpt_Jm]
    ext p q; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_one]; ring
  have hsep_le : gammaSEP U ≤ 1 + 2 * s :=
    gammaSEP_le_of_sep_split U hs_nn hJp_sep hJm_sep (by dsimp only [Jp]; abel) hpt_Jm hpt_Jp
  have hsep_le_r : gammaSEP U ≤ L_e U + 2 * (1 - 1 / (opSchmidtRank U : ℝ)) := by
    have hinv_le : 1 / (opSchmidtRank U : ℝ) ≤ (r_eff : ℝ)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ (Nat.cast_pos.mpr hr_eff_pos) (by exact_mod_cast hr_eff_le)
    have hcalc : 1 + 2 * s = L_e U + 2 * (1 - (r_eff : ℝ)⁻¹) := by unfold L_e; dsimp only [s]; ring
    linarith
  -- Hierarchy L_e ≤ γ_PPT ≤ γ_SEP
  have hLe_ppt : L_e U ≤ gammaPPT U := L_e_le_gammaPPT hU
  have hppt_sep : gammaPPT U ≤ gammaSEP U := by
    have hbdd_ppt : BddBelow { g : ℝ | ∃ (k : ℕ) (a : Fin k → ℝ)
        (M : Fin k → Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ),
        (∀ i, IsSignedPPT (M i)) ∧ choiMat U = ∑ i, (a i : ℂ) • M i ∧ g = ∑ i, |a i| } :=
      ⟨0, by rintro _ ⟨_, _, _, _, _, rfl⟩; exact Finset.sum_nonneg fun _ _ => abs_nonneg _⟩
    have hne_sep : { g : ℝ | ∃ (k : ℕ) (a : Fin k → ℝ)
        (M : Fin k → Matrix ((α × α) × (β × β)) ((α × α) × (β × β)) ℂ),
        (∀ i, IsSignedSEP (M i)) ∧ choiMat U = ∑ i, (a i : ℂ) • M i ∧ g = ∑ i, |a i| }.Nonempty := by
      by_cases hs0 : s = 0
      · have hJm0 : Jm = 0 := by
          have htr : Jm.trace = 0 := by
            have h1 : Jm.trace = (partialTraceOutBip Jm).trace := by
              simp only [Matrix.trace, Matrix.diag, partialTraceOutBip, Matrix.of_apply, Fintype.sum_prod_type]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
            rw [h1, hpt_Jm, hs0]; simp
          have hpsd := isSepCone_posSemidef hJm_sep
          have heig0 : ∀ i, hpsd.isHermitian.eigenvalues i = 0 := by
            intro i
            have hsum := hpsd.isHermitian.trace_eq_sum_eigenvalues
            rw [htr] at hsum
            have hsum_re : ∑ j, hpsd.isHermitian.eigenvalues j = 0 := by
              have := congr_arg Complex.re hsum; simpa [Complex.re_sum] using this.symm
            exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hpsd.eigenvalues_nonneg j)).mp hsum_re i
              (Finset.mem_univ i)
          have hspec := hpsd.isHermitian.spectral_theorem
          rw [Unitary.conjStarAlgAut_apply] at hspec; rw [hspec]
          have hd0 : Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hpsd.isHermitian.eigenvalues) = 0 := by
            ext p q; by_cases h : p = q <;> simp [h, heig0]
          rw [hd0, Matrix.mul_zero, Matrix.zero_mul]
        exact ⟨1, 1, fun _ => 1, fun _ => Jp, fun _ => isSepCone_isSignedSEP_of_tp hJp_sep (by simpa [hs0] using hpt_Jp),
          by dsimp only [Jp]; rw [hJm0, add_zero]; simp, by simp⟩
      · have hs_pos : 0 < s := lt_of_le_of_ne hs_nn (Ne.symm hs0)
        have h1s_pos : 0 < 1 + s := by linarith
        let Cp := (((1 + s)⁻¹ : ℝ) : ℂ) • Jp
        let Cm := ((s⁻¹ : ℝ) : ℂ) • Jm
        refine ⟨1 + 2 * s, 2, ![1 + s, -s], ![Cp, Cm], ?_, ?_, ?_⟩
        · intro i; fin_cases i
          · exact isSepCone_isSignedSEP_of_tp (isSepCone_smul hJp_sep (inv_nonneg.mpr (le_of_lt h1s_pos))) (by
              change partialTraceOutBip Cp = 1
              dsimp only [Cp]
              rw [hpt_smul, hpt_Jp, smul_smul, ← Complex.ofReal_mul,
                inv_mul_cancel₀ (ne_of_gt h1s_pos), Complex.ofReal_one, one_smul])
          · exact isSepCone_isSignedSEP_of_tp (isSepCone_smul hJm_sep (inv_nonneg.mpr (le_of_lt hs_pos))) (by
              change partialTraceOutBip Cm = 1
              dsimp only [Cm]
              rw [hpt_smul, hpt_Jm, smul_smul, ← Complex.ofReal_mul,
                inv_mul_cancel₀ (ne_of_gt hs_pos), Complex.ofReal_one, one_smul])
        · rw [Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Cp, Cm, smul_smul,
            Complex.ofReal_neg, neg_mul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt h1s_pos),
            mul_inv_cancel₀ (ne_of_gt hs_pos), Complex.ofReal_one, one_smul, neg_smul, ← sub_eq_add_neg]
          dsimp only [Jp]; abel
        · rw [Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg,
            abs_of_pos h1s_pos, abs_of_pos hs_pos]; ring
    exact csInf_le_csInf hbdd_ppt hne_sep fun g hg => by
      rcases hg with ⟨k, a, M, hM, hsum, hg_eq⟩
      exact ⟨k, a, M, fun i => isSignedSEP_imp_isSignedPPT (hM i), hsum, hg_eq⟩
  exact ⟨hr_ge1, hLe_ppt, hppt_sep, hsep_le_r, hlt2⟩

/-! ### Multi-copy tensor powers and Theorem 1 (n-copy, rate, exponential saving) -/

/-- Recursive `n`-fold Cartesian power of a Hilbert-space basis type. -/
abbrev TensorPow.{u} (α : Type u) : ℕ → Type u
  | 0 => PUnit.{u + 1}
  | n + 1 => α × TensorPow α n

instance instFintypeTensorPow.{u} (α : Type u) [Fintype α] : ∀ n, Fintype (TensorPow α n)
  | 0 => inferInstanceAs (Fintype PUnit.{u + 1})
  | n + 1 => @instFintypeProd α (TensorPow α n) _ (instFintypeTensorPow α n)

instance instDecidableEqTensorPow.{u} (α : Type u) [DecidableEq α] : ∀ n, DecidableEq (TensorPow α n)
  | 0 => inferInstanceAs (DecidableEq PUnit.{u + 1})
  | n + 1 => @instDecidableEqProd α (TensorPow α n) _ (instDecidableEqTensorPow α n)

instance instNonemptyTensorPow.{u} (α : Type u) [Nonempty α] : ∀ n, Nonempty (TensorPow α n)
  | 0 => inferInstanceAs (Nonempty PUnit.{u + 1})
  | n + 1 => @instNonemptyProd α (TensorPow α n) _ (instNonemptyTensorPow α n)

/-- `n`-fold parallel tensor power `U^{⊗ n}` of a bipartite unitary `U`. -/
def tensorPowUnitary.{u, v} {α : Type u} {β : Type v} (U : Matrix (α × β) (α × β) ℂ) :
    ∀ n : ℕ, Matrix (TensorPow α n × TensorPow β n) (TensorPow α n × TensorPow β n) ℂ
  | 0 => (1 : Matrix (PUnit.{u + 1} × PUnit.{v + 1}) (PUnit.{u + 1} × PUnit.{v + 1}) ℂ)
  | n + 1 => tensorBipUnitary U (tensorPowUnitary U n)

lemma tensorBipUnitary_isUnitary {α₁ β₁ α₂ β₂ : Type*}
    [Fintype α₁] [DecidableEq α₁] [Fintype β₁] [DecidableEq β₁]
    [Fintype α₂] [DecidableEq α₂] [Fintype β₂] [DecidableEq β₂]
    {U : Matrix (α₁ × β₁) (α₁ × β₁) ℂ} {V : Matrix (α₂ × β₂) (α₂ × β₂) ℂ}
    (hU : IsUnitary U) (hV : IsUnitary V) :
    IsUnitary (tensorBipUnitary U V) := by
  ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tensorBipUnitary,
    Matrix.of_apply, star_mul, Fintype.sum_prod_type]
  have hcalc : ∑ x₁ : α₁, ∑ x₂ : α₂, ∑ y₁ : β₁, ∑ y₂ : β₂,
      star (V (x₂, y₂) (a₂, b₂)) * star (U (x₁, y₁) (a₁, b₁)) *
        (U (x₁, y₁) (a₁', b₁') * V (x₂, y₂) (a₂', b₂')) =
      ((Uᴴ * U) (a₁, b₁) (a₁', b₁')) * ((Vᴴ * V) (a₂, b₂) (a₂', b₂')) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_mul]
    calc ∑ x₂ : α₂, ∑ y₁ : β₁, ∑ y₂ : β₂,
          star (V (x₂, y₂) (a₂, b₂)) * star (U (x₁, y₁) (a₁, b₁)) *
            (U (x₁, y₁) (a₁', b₁') * V (x₂, y₂) (a₂', b₂'))
        = ∑ y₁ : β₁, ∑ x₂ : α₂, ∑ y₂ : β₂,
          star (V (x₂, y₂) (a₂, b₂)) * star (U (x₁, y₁) (a₁, b₁)) *
            (U (x₁, y₁) (a₁', b₁') * V (x₂, y₂) (a₂', b₂')) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y₂ _ => by ring
  rw [hcalc, hU, hV]
  by_cases h1 : (a₁, b₁) = (a₁', b₁') <;> by_cases h2 : (a₂, b₂) = (a₂', b₂')
  · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; simp
  · have hne : ((a₁, a₂), (b₁, b₂)) ≠ ((a₁', a₂'), (b₁', b₂')) := fun h =>
      h2 (Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2 (Prod.mk.inj (Prod.mk.inj h).2).2)
    simp [Matrix.one_apply_ne h2, Matrix.one_apply_ne hne]
  · have hne : ((a₁, a₂), (b₁, b₂)) ≠ ((a₁', a₂'), (b₁', b₂')) := fun h =>
      h1 (Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
    simp [Matrix.one_apply_ne h1, Matrix.one_apply_ne hne]
  · have hne : ((a₁, a₂), (b₁, b₂)) ≠ ((a₁', a₂'), (b₁', b₂')) := fun h =>
      h1 (Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
    simp [Matrix.one_apply_ne h1, Matrix.one_apply_ne hne]

lemma tensorPowUnitary_isUnitary {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {U : Matrix (α × β) (α × β) ℂ} (hU : IsUnitary U) :
    ∀ n : ℕ, IsUnitary (tensorPowUnitary U n)
  | 0 => by unfold IsUnitary tensorPowUnitary; simp
  | n + 1 => tensorBipUnitary_isUnitary hU (tensorPowUnitary_isUnitary hU n)

lemma S_param_tensorPowUnitary.{u, v} {α : Type u} {β : Type v}
    [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β]
    {U : Matrix (α × β) (α × β) ℂ} (hU : IsUnitary U) :
    ∀ n : ℕ, S_param (tensorPowUnitary U n) = (S_param U) ^ n
  | 0 => by
    apply le_antisymm
    · rw [pow_zero, ← (prop_sdp_strong_duality_and_attainment (tensorPowUnitary U 0)).1]
      refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨zero_le_one, 1, 1, ?_, ?_, ?_⟩
      · have heq : realign (tensorPowUnitary U 0) =
            Matrix.of (fun (_ : PUnit.{u + 1} × PUnit.{u + 1}) (_ : PUnit.{v + 1} × PUnit.{v + 1}) => (1 : ℂ)) := by
          ext ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩; simp [realign, tensorPowUnitary, Matrix.one_apply]
        rw [heq]
        have h11 : Matrix.fromBlocks
            (1 : Matrix (PUnit.{u + 1} × PUnit.{u + 1}) (PUnit.{u + 1} × PUnit.{u + 1}) ℂ)
            (Matrix.of (fun _ _ => (1 : ℂ)))
            (Matrix.of (fun _ _ => (1 : ℂ)))ᴴ
            (1 : Matrix (PUnit.{v + 1} × PUnit.{v + 1}) (PUnit.{v + 1} × PUnit.{v + 1}) ℂ) =
            ketbra (fun _ : (PUnit.{u + 1} × PUnit.{u + 1}) ⊕ (PUnit.{v + 1} × PUnit.{v + 1}) => (1 : ℂ)) := by
          ext p q
          rcases p with ⟨⟨⟩, ⟨⟩⟩ | ⟨⟨⟩, ⟨⟩⟩ <;> rcases q with ⟨⟨⟩, ⟨⟩⟩ | ⟨⟨⟩, ⟨⟩⟩ <;>
            simp [Matrix.fromBlocks, ketbra, vecOuter]
        rw [h11]; exact ketbra_posSemidef _
      · have : (1 : ℂ) • (1 : Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ) -
            partialTraceOut (1 : Matrix (PUnit.{u + 1} × PUnit.{u + 1}) (PUnit.{u + 1} × PUnit.{u + 1}) ℂ) = 0 := by
          ext ⟨⟩ ⟨⟩; simp [partialTraceOut]
        rw [show ((1 : ℝ) : ℂ) = 1 by simp, this]; exact Matrix.PosSemidef.zero
      · have : (1 : ℂ) • (1 : Matrix PUnit.{v + 1} PUnit.{v + 1} ℂ) -
            partialTraceOut (1 : Matrix (PUnit.{v + 1} × PUnit.{v + 1}) (PUnit.{v + 1} × PUnit.{v + 1}) ℂ) = 0 := by
          ext ⟨⟩ ⟨⟩; simp [partialTraceOut]
        rw [show ((1 : ℝ) : ℂ) = 1 by simp, this]; exact Matrix.PosSemidef.zero
    · simpa using S_param_ge_one (tensorPowUnitary_isUnitary hU 0)
  | n + 1 => by
    change S_param (tensorBipUnitary U (tensorPowUnitary U n)) = (S_param U) ^ (n + 1)
    rw [prop_sdp_multiplicativity, S_param_tensorPowUnitary hU n, pow_succ']

lemma opSchmidtRank_tensorBipUnitary_le {α₁ β₁ α₂ β₂ : Type*}
    [Fintype α₁] [DecidableEq α₁] [Fintype β₁] [DecidableEq β₁]
    [Fintype α₂] [DecidableEq α₂] [Fintype β₂] [DecidableEq β₂]
    (U : Matrix (α₁ × β₁) (α₁ × β₁) ℂ) (V : Matrix (α₂ × β₂) (α₂ × β₂) ℂ) :
    opSchmidtRank (tensorBipUnitary U V) ≤ opSchmidtRank U * opSchmidtRank V := by
  -- Use SVD of realign U and realign V to express kron (realign U) (realign V) as a rank ≤ r_U * r_V product
  have hσU : ∀ j, 0 ≤ svdSigma (realign U) j := fun j => Real.sqrt_nonneg _
  have hσV : ∀ j, 0 ≤ svdSigma (realign V) j := fun j => Real.sqrt_nonneg _
  obtain ⟨hVU, hUU, hU_svd⟩ := matrix_svd (realign U)
  obtain ⟨hVV, hUV, hV_svd⟩ := matrix_svd (realign V)
  let SU := Finset.univ.filter (fun j : β₁ × β₁ => 0 < svdSigma (realign U) j)
  let SV := Finset.univ.filter (fun j : β₂ × β₂ => 0 < svdSigma (realign V) j)
  have hSU_le : SU.card ≤ (realign U).rank := svd_pos_card_le_rank (realign U)
  have hSV_le : SV.card ≤ (realign V).rank := svd_pos_card_le_rank (realign V)
  -- Express realign (tensorBipUnitary U V) = L * R with inner index SU × SV
  let L : Matrix ((α₁ × α₂) × (α₁ × α₂)) (SU × SV) ℂ := Matrix.of fun ⟨⟨ai1, ai2⟩, ⟨ao1, ao2⟩⟩ ⟨i, j⟩ =>
    (svdSigma (realign U) i.1 : ℂ) * svdLeft (realign U) i.1 (ai1, ao1) *
      ((svdSigma (realign V) j.1 : ℂ) * svdLeft (realign V) j.1 (ai2, ao2))
  let R : Matrix (SU × SV) ((β₁ × β₂) × (β₁ × β₂)) ℂ := Matrix.of fun ⟨i, j⟩ ⟨⟨bi1, bi2⟩, ⟨bo1, bo2⟩⟩ =>
    star (svdRight (realign U) i.1 (bi1, bo1)) * star (svdRight (realign V) j.1 (bi2, bo2))
  have hLR : realign (tensorBipUnitary U V) = L * R := by
    ext ⟨⟨ai1, ai2⟩, ⟨ao1, ao2⟩⟩ ⟨⟨bi1, bi2⟩, ⟨bo1, bo2⟩⟩
    have hU_e : U (ao1, bo1) (ai1, bi1) =
        ∑ i : SU, (svdSigma (realign U) i.1 : ℂ) * svdLeft (realign U) i.1 (ai1, ao1) *
          star (svdRight (realign U) i.1 (bi1, bo1)) := by
      have h : U (ao1, bo1) (ai1, bi1) =
          ∑ x : β₁ × β₁, (svdSigma (realign U) x : ℂ) *
            (svdLeft (realign U) x (ai1, ao1) * star (svdRight (realign U) x (bi1, bo1))) := by
        have h0 : U (ao1, bo1) (ai1, bi1) =
            (∑ j : β₁ × β₁, (svdSigma (realign U) j : ℂ) •
              vecOuter (svdLeft (realign U) j) (svdRight (realign U) j)) (ai1, ao1) (bi1, bo1) :=
          congr_fun (congr_fun hU_svd (ai1, ao1)) (bi1, bo1)
        simpa only [Matrix.sum_apply, Matrix.smul_apply, vecOuter, Matrix.of_apply, smul_eq_mul] using h0
      rw [h, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => 0 < svdSigma (realign U) j)]
      have h0 : ∑ x ∈ Finset.univ.filter (fun j => ¬ 0 < svdSigma (realign U) j),
          (svdSigma (realign U) x : ℂ) * (svdLeft (realign U) x (ai1, ao1) * star (svdRight (realign U) x (bi1, bo1))) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have : svdSigma (realign U) x = 0 := le_antisymm (by simpa using (Finset.mem_filter.mp hx).2) (hσU x)
          simp [this]
      rw [h0, add_zero]
      change ∑ x ∈ SU, _ = ∑ i : SU, _
      rw [← Finset.sum_coe_sort SU]
      refine Finset.sum_congr rfl fun _ _ => by ring
    have hV_e : V (ao2, bo2) (ai2, bi2) =
        ∑ j : SV, (svdSigma (realign V) j.1 : ℂ) * svdLeft (realign V) j.1 (ai2, ao2) *
          star (svdRight (realign V) j.1 (bi2, bo2)) := by
      have h : V (ao2, bo2) (ai2, bi2) =
          ∑ x : β₂ × β₂, (svdSigma (realign V) x : ℂ) *
            (svdLeft (realign V) x (ai2, ao2) * star (svdRight (realign V) x (bi2, bo2))) := by
        have h0 : V (ao2, bo2) (ai2, bi2) =
            (∑ j : β₂ × β₂, (svdSigma (realign V) j : ℂ) •
              vecOuter (svdLeft (realign V) j) (svdRight (realign V) j)) (ai2, ao2) (bi2, bo2) :=
          congr_fun (congr_fun hV_svd (ai2, ao2)) (bi2, bo2)
        simpa only [Matrix.sum_apply, Matrix.smul_apply, vecOuter, Matrix.of_apply, smul_eq_mul] using h0
      rw [h, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => 0 < svdSigma (realign V) j)]
      have h0 : ∑ x ∈ Finset.univ.filter (fun j => ¬ 0 < svdSigma (realign V) j),
          (svdSigma (realign V) x : ℂ) * (svdLeft (realign V) x (ai2, ao2) * star (svdRight (realign V) x (bi2, bo2))) = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have : svdSigma (realign V) x = 0 := le_antisymm (by simpa using (Finset.mem_filter.mp hx).2) (hσV x)
          simp [this]
      rw [h0, add_zero]
      change ∑ x ∈ SV, _ = ∑ j : SV, _
      rw [← Finset.sum_coe_sort SV]
      refine Finset.sum_congr rfl fun _ _ => by ring
    simp only [realign, tensorBipUnitary, Matrix.of_apply, hU_e, hV_e, Matrix.mul_apply, L, R,
      Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  unfold opSchmidtRank
  rw [hLR]
  have hL_le : L.rank ≤ Fintype.card (SU × SV) := by
    calc L.rank = Module.finrank ℂ (LinearMap.range L.mulVecLin) := rfl
      _ ≤ Module.finrank ℂ (SU × SV → ℂ) := LinearMap.finrank_range_le L.mulVecLin
      _ = Fintype.card (SU × SV) := Module.finrank_pi ℂ
  calc (L * R).rank ≤ L.rank := Matrix.rank_mul_le_left L R
    _ ≤ Fintype.card (SU × SV) := hL_le
    _ = SU.card * SV.card := by simp
    _ ≤ (realign U).rank * (realign V).rank := Nat.mul_le_mul hSU_le hSV_le

lemma opSchmidtRank_tensorPowUnitary_le.{u, v} {α : Type u} {β : Type v}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (U : Matrix (α × β) (α × β) ℂ) :
    ∀ n : ℕ, opSchmidtRank (tensorPowUnitary U n) ≤ (opSchmidtRank U) ^ n
  | 0 => by
    unfold opSchmidtRank tensorPowUnitary
    have hle : (realign (1 : Matrix (PUnit.{u + 1} × PUnit.{v + 1}) (PUnit.{u + 1} × PUnit.{v + 1}) ℂ)).rank ≤
        Fintype.card (PUnit.{v + 1} × PUnit.{v + 1}) := by
      calc (realign (1 : Matrix (PUnit.{u + 1} × PUnit.{v + 1}) (PUnit.{u + 1} × PUnit.{v + 1}) ℂ)).rank
          = Module.finrank ℂ (LinearMap.range (realign (1 : Matrix (PUnit.{u + 1} × PUnit.{v + 1}) (PUnit.{u + 1} × PUnit.{v + 1}) ℂ)).mulVecLin) := rfl
        _ ≤ Module.finrank ℂ (PUnit.{v + 1} × PUnit.{v + 1} → ℂ) := LinearMap.finrank_range_le _
        _ = Fintype.card (PUnit.{v + 1} × PUnit.{v + 1}) := Module.finrank_pi ℂ
    simpa using hle
  | n + 1 => by
    change opSchmidtRank (tensorBipUnitary U (tensorPowUnitary U n)) ≤ (opSchmidtRank U) ^ (n + 1)
    rw [pow_succ']
    exact le_trans (opSchmidtRank_tensorBipUnitary_le U (tensorPowUnitary U n))
      (Nat.mul_le_mul_left _ (opSchmidtRank_tensorPowUnitary_le U n))

/-- **Theorem 1 (Multi-copy bounds, eq. (11)):** For every `n ≥ 1`,
    `2 S(U)^{2n} - 1 ≤ γ_PPT(U^{⊗ n}) ≤ γ_SEP(U^{⊗ n}) ≤ 2 S(U)^{2n} + 1 - 2 / r^n`. -/
theorem thm_sep_collapse_ncopy {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β]
    {U : Matrix (α × β) (α × β) ℂ} (hU : IsUnitary U) (n : ℕ) (hn : 1 ≤ n) :
    2 * (S_param U) ^ (2 * n) - 1 ≤ gammaPPT (tensorPowUnitary U n) ∧
    gammaPPT (tensorPowUnitary U n) ≤ gammaSEP (tensorPowUnitary U n) ∧
    gammaSEP (tensorPowUnitary U n) ≤
      2 * (S_param U) ^ (2 * n) + 1 - 2 / ((opSchmidtRank U : ℝ) ^ n) := by
  obtain ⟨hrn_ge1, hLe, hppt_sep, hsep, _⟩ :=
    thm_sep_collapse_single (tensorPowUnitary_isUnitary hU n)
  have hSn : S_param (tensorPowUnitary U n) = (S_param U) ^ n := S_param_tensorPowUnitary hU n
  have hLen : L_e (tensorPowUnitary U n) = 2 * (S_param U) ^ (2 * n) - 1 := by
    unfold L_e; rw [hSn, ← pow_mul, mul_comm n 2]
  have hrn_le : (opSchmidtRank (tensorPowUnitary U n) : ℝ) ≤ (opSchmidtRank U : ℝ) ^ n := by
    exact_mod_cast opSchmidtRank_tensorPowUnitary_le U n
  have hrn_pos : (0 : ℝ) < (opSchmidtRank (tensorPowUnitary U n) : ℝ) :=
    Nat.cast_pos.mpr (by omega)
  have hinv_le : 1 / ((opSchmidtRank U : ℝ) ^ n) ≤ 1 / (opSchmidtRank (tensorPowUnitary U n) : ℝ) :=
    one_div_le_one_div_of_le hrn_pos hrn_le
  rw [hLen] at hLe hsep
  rw [mul_sub, mul_one, mul_one_div] at hsep
  have h2inv : 2 / ((opSchmidtRank U : ℝ) ^ n) ≤ 2 / (opSchmidtRank (tensorPowUnitary U n) : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hrn_pos hrn_le
  refine ⟨hLe, hppt_sep, ?_⟩
  linarith

/-- **Theorem 1 (Exact asymptotic rate, eq. (12)):**
    `lim_{n→∞} γ_PPT(U^{⊗ n})^{1/n} = lim_{n→∞} γ_SEP(U^{⊗ n})^{1/n} = S(U)^2 = (L_e(U) + 1)/2`. -/
theorem thm_sep_collapse_rate {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β]
    {U : Matrix (α × β) (α × β) ℂ} (hU : IsUnitary U) :
    Filter.Tendsto (fun n : ℕ => (gammaPPT (tensorPowUnitary U n)) ^ ((1 : ℝ) / (n : ℝ)))
      Filter.atTop (nhds ((S_param U) ^ 2)) ∧
    Filter.Tendsto (fun n : ℕ => (gammaSEP (tensorPowUnitary U n)) ^ ((1 : ℝ) / (n : ℝ)))
      Filter.atTop (nhds ((S_param U) ^ 2)) ∧
    (S_param U) ^ 2 = (L_e U + 1) / 2 := by
  have hS1 : 1 ≤ S_param U := S_param_ge_one hU
  have hS2_pos : 0 < (S_param U) ^ 2 := by positivity
  -- Squeeze between ((S^2)^n)^{1/n} = S^2 and (3 * (S^2)^n)^{1/n} = 3^{1/n} * S^2
  have hlo : ∀ᶠ n : ℕ in Filter.atTop,
      (S_param U) ^ 2 ≤ (gammaPPT (tensorPowUnitary U n)) ^ ((1 : ℝ) / (n : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨h1, _, _⟩ := thm_sep_collapse_ncopy hU n hn
    have hSn_ge1 : (1 : ℝ) ≤ ((S_param U) ^ 2) ^ n := one_le_pow₀ (by nlinarith)
    have hpow : (S_param U) ^ (2 * n) = ((S_param U) ^ 2) ^ n := by rw [pow_mul]
    have hge : ((S_param U) ^ 2) ^ n ≤ gammaPPT (tensorPowUnitary U n) := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    calc (S_param U) ^ 2
        = (((S_param U) ^ 2) ^ n) ^ ((1 : ℝ) / (n : ℝ)) := by
            rw [← Real.rpow_natCast ((S_param U) ^ 2) n, ← Real.rpow_mul (le_of_lt hS2_pos),
              mul_one_div_cancel (ne_of_gt hn_pos), Real.rpow_one]
      _ ≤ (gammaPPT (tensorPowUnitary U n)) ^ ((1 : ℝ) / (n : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hge (by positivity)
  have hhi : ∀ᶠ n : ℕ in Filter.atTop,
      (gammaSEP (tensorPowUnitary U n)) ^ ((1 : ℝ) / (n : ℝ)) ≤
        (3 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * (S_param U) ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨h1, h2, h3⟩ := thm_sep_collapse_ncopy hU n hn
    have hSn_ge1 : (1 : ℝ) ≤ ((S_param U) ^ 2) ^ n := one_le_pow₀ (by nlinarith)
    have hpow : (S_param U) ^ (2 * n) = ((S_param U) ^ 2) ^ n := by rw [pow_mul]
    have hr_nn : (0 : ℝ) ≤ 2 / ((opSchmidtRank U : ℝ) ^ n) := by positivity
    have hle : gammaSEP (tensorPowUnitary U n) ≤ 3 * ((S_param U) ^ 2) ^ n := by linarith
    have hnn : 0 ≤ gammaSEP (tensorPowUnitary U n) := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    calc (gammaSEP (tensorPowUnitary U n)) ^ ((1 : ℝ) / (n : ℝ))
        ≤ (3 * ((S_param U) ^ 2) ^ n) ^ ((1 : ℝ) / (n : ℝ)) :=
            Real.rpow_le_rpow hnn hle (by positivity)
      _ = (3 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * (((S_param U) ^ 2) ^ n) ^ ((1 : ℝ) / (n : ℝ)) :=
            Real.mul_rpow (by norm_num) (by positivity)
      _ = (3 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * (S_param U) ^ 2 := by
            rw [← Real.rpow_natCast ((S_param U) ^ 2) n, ← Real.rpow_mul (le_of_lt hS2_pos),
              mul_one_div_cancel (ne_of_gt hn_pos), Real.rpow_one]
  have hmid : ∀ᶠ n : ℕ in Filter.atTop,
      (gammaPPT (tensorPowUnitary U n)) ^ ((1 : ℝ) / (n : ℝ)) ≤
        (gammaSEP (tensorPowUnitary U n)) ^ ((1 : ℝ) / (n : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    obtain ⟨h1, h2, _⟩ := thm_sep_collapse_ncopy hU n hn
    have hSn_ge1 : (1 : ℝ) ≤ (S_param U) ^ (2 * n) := one_le_pow₀ hS1
    exact Real.rpow_le_rpow (by linarith) h2 (by positivity)
  have h3_tend : Filter.Tendsto (fun n : ℕ => (3 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) * (S_param U) ^ 2)
      Filter.atTop (nhds ((S_param U) ^ 2)) := by
    have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
      have h := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa only [Function.comp_def, one_div] using h
    have h3 : Filter.Tendsto (fun n : ℕ => (3 : ℝ) ^ ((1 : ℝ) / (n : ℝ))) Filter.atTop (nhds 1) := by
      have h := (Real.continuousAt_const_rpow (show (3 : ℝ) ≠ 0 by norm_num)).tendsto.comp hinv
      simpa only [Function.comp_def, Real.rpow_zero] using h
    simpa [one_mul] using h3.mul tendsto_const_nhds
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3_tend hlo
      (hmid.mp (hhi.mono fun n h1 h2 => le_trans h2 h1)),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3_tend
      (hlo.mp (hmid.mono fun n h1 h2 => le_trans h2 h1)) hhi,
    by unfold L_e; ring⟩

/-- **Theorem 1 (Exponential multi-copy saving for entangling unitaries `S(U) > 1`):**
    `γ_SEP(U^{⊗ n}) / γ_SEP(U)^n ≤ 2 (S^2 / (2 S^2 - 1))^n + (2 S^2 - 1)^{-n} → 0`. -/
theorem thm_sep_collapse_exp_saving {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    [Fintype β] [DecidableEq β] [Nonempty β]
    {U : Matrix (α × β) (α × β) ℂ} (hU : IsUnitary U) (hS : 1 < S_param U) :
    (∀ n : ℕ, 1 ≤ n →
      gammaSEP (tensorPowUnitary U n) / (gammaSEP U) ^ n ≤
        2 * ((S_param U) ^ 2 / (2 * (S_param U) ^ 2 - 1)) ^ n +
        ((2 * (S_param U) ^ 2 - 1)⁻¹) ^ n) ∧
    Filter.Tendsto (fun n : ℕ =>
        2 * ((S_param U) ^ 2 / (2 * (S_param U) ^ 2 - 1)) ^ n +
        ((2 * (S_param U) ^ 2 - 1)⁻¹) ^ n)
      Filter.atTop (nhds 0) := by
  have hS2_gt1 : 1 < (S_param U) ^ 2 := by nlinarith
  have hL_gt1 : 1 < 2 * (S_param U) ^ 2 - 1 := by linarith
  have hL_pos : 0 < 2 * (S_param U) ^ 2 - 1 := by linarith
  obtain ⟨_, hLe, hppt_sep, _, _⟩ := thm_sep_collapse_single hU
  have hg_ge : 2 * (S_param U) ^ 2 - 1 ≤ gammaSEP U := by
    have : L_e U = 2 * (S_param U) ^ 2 - 1 := rfl
    linarith
  constructor
  · intro n hn
    obtain ⟨h1, h2, h3⟩ := thm_sep_collapse_ncopy hU n hn
    have hpow : (S_param U) ^ (2 * n) = ((S_param U) ^ 2) ^ n := by rw [pow_mul]
    have hnum : gammaSEP (tensorPowUnitary U n) ≤ 2 * ((S_param U) ^ 2) ^ n + 1 := by
      have : (0 : ℝ) ≤ 2 / ((opSchmidtRank U : ℝ) ^ n) := by positivity
      linarith
    have hden : (2 * (S_param U) ^ 2 - 1) ^ n ≤ (gammaSEP U) ^ n :=
      pow_le_pow_left₀ (le_of_lt hL_pos) hg_ge n
    have hden_pos : 0 < (2 * (S_param U) ^ 2 - 1) ^ n := pow_pos hL_pos n
    calc gammaSEP (tensorPowUnitary U n) / (gammaSEP U) ^ n
        ≤ (2 * ((S_param U) ^ 2) ^ n + 1) / (gammaSEP U) ^ n :=
          div_le_div_of_nonneg_right hnum (by linarith)
      _ ≤ (2 * ((S_param U) ^ 2) ^ n + 1) / (2 * (S_param U) ^ 2 - 1) ^ n :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden
      _ = 2 * ((S_param U) ^ 2 / (2 * (S_param U) ^ 2 - 1)) ^ n + ((2 * (S_param U) ^ 2 - 1)⁻¹) ^ n := by
          rw [add_div, mul_div_assoc, ← div_pow, one_div, inv_pow]
  · have hr1_lt1 : (S_param U) ^ 2 / (2 * (S_param U) ^ 2 - 1) < 1 :=
      (div_lt_one hL_pos).mpr (by linarith)
    have hr1_nn : 0 ≤ (S_param U) ^ 2 / (2 * (S_param U) ^ 2 - 1) := by positivity
    have hr2_lt1 : (2 * (S_param U) ^ 2 - 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL_gt1
    have hr2_nn : 0 ≤ (2 * (S_param U) ^ 2 - 1)⁻¹ := by positivity
    have ht1 := tendsto_pow_atTop_nhds_zero_of_lt_one hr1_nn hr1_lt1
    have ht2 := tendsto_pow_atTop_nhds_zero_of_lt_one hr2_nn hr2_lt1
    simpa using (tendsto_const_nhds.mul ht1).add ht2

end SepCollapse

end InfoTheory.PaperProofs.BipartiteUnitaryKnittingCommunication
