import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.OuterCount
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.FactorialAndCoshTilt
import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.InnerCodeExistence

/-!
# Theorem 1 (Low-Rate Polynomial-Alphabet Scaled AG Concatenation)

Formalizes Theorem 1 (`thm:low-rate`) over the abstract one-point AG code / tower interface:
- Part (a): Finite-blocklength and asymptotic two-sided Hamming-weight balance failure bounds
  under independent uniform nonzero multipliers `α ~ Unif((F^×)^n)`, plus injectivity and
  GMD decoding distance `d_in (n - μ)`.
- Part (b): Exact `t_max`-wise independence of a second one-point AG code `C_mult` on the same
  tower level (`agCode_tWiseIndep`), finite-blocklength and asymptotic failure bounds via
  Lemma 3 + Lemma 2, zero-seed conditioning monotonicity, injectivity, and pre-erased GMD
  decoding distance `d_in (n - μ - μ_mult)`.
-/

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Finset BigOperators
open scoped Classical

noncomputable section

/-! ### Part (a): Independent Nonzero Multipliers -/

/-- Exact moment of `z^{W_f(α)}` under independent uniform nonzero multipliers `α ∈ (F^×)^n`. -/
lemma indep_nonzero_mgf {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n : ℕ} (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (s : ℝ) (f : Fin n → F) :
    let FinMap : F → Fin m → ZMod 2 := fun a => innerEncode G (iso a)
    let Q : ℕ := Fintype.card F
    let M : ℝ := ((Q : ℝ) * ZVal G s - 1) / ((Q : ℝ) - 1)
    (((Q : ℝ) - 1) ^ n)⁻¹ *
      ∑ α : Fin n → {x : F // x ≠ 0}, (zParam s) ^ concatWt FinMap (fun i => (α i).1) f =
      M ^ hammingWt f := by
  intro FinMap Q M
  have hQ_eq : Q = 2 ^ k := by
    simp only [Q]
    rw [Fintype.card_congr iso.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hQ2 : 2 ≤ Q := Fintype.one_lt_card
  have hQm1_pos : (0 : ℝ) < (Q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
    linarith
  have hFinMap0 : FinMap 0 = 0 := by simp [FinMap, innerEncode, map_zero, Matrix.zero_vecMul]
  -- Factor `z^{W_f(α)} = ∏_i z^{wt(FinMap (α_i f_i))}`
  have hprod : ∀ α : Fin n → {x : F // x ≠ 0},
      (zParam s) ^ concatWt FinMap (fun i => (α i).1) f =
        ∏ i : Fin n, (zParam s) ^ hammingWt (FinMap ((α i).1 * f i)) := by
    intro α; rw [concatWt, Finset.prod_pow_eq_pow_sum]
  simp_rw [hprod]
  rw [(Fintype.prod_sum (fun (i : Fin n) (x : {x : F // x ≠ 0}) =>
    (zParam s) ^ hammingWt (FinMap (x.1 * f i)))).symm]
  -- Evaluate each coordinate factor
  have hcoord : ∀ i : Fin n,
      ((Q : ℝ) - 1)⁻¹ * ∑ x : {x : F // x ≠ 0}, (zParam s) ^ hammingWt (FinMap (x.1 * f i)) =
        if f i ≠ 0 then M else 1 := by
    intro i
    by_cases hfi : f i ≠ 0
    · rw [if_pos hfi]
      -- Bijection `x ↦ x * f i` on `F^×`
      let e : {x : F // x ≠ 0} ≃ {x : F // x ≠ 0} :=
        { toFun := fun x => ⟨x.1 * f i, mul_ne_zero x.2 hfi⟩
          invFun := fun y => ⟨y.1 * (f i)⁻¹, mul_ne_zero y.2 (inv_ne_zero hfi)⟩
          left_inv := fun x => by ext; simp [mul_assoc, hfi]
          right_inv := fun y => by ext; simp [mul_assoc, hfi] }
      have hsum_eq : ∑ x : {x : F // x ≠ 0}, (zParam s) ^ hammingWt (FinMap (x.1 * f i)) =
          ∑ y : {x : F // x ≠ 0}, (zParam s) ^ hammingWt (FinMap y.1) :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      rw [hsum_eq]
      -- `∑_{y ≠ 0} z^{wt(F(y))} = Q * ZVal G s - 1`
      have htot : ∑ a : F, (zParam s) ^ hammingWt (FinMap a) = (Q : ℝ) * ZVal G s := by
        rw [ZVal, hQ_eq]; push_cast
        rw [mul_inv_cancel_left₀ (by positivity)]
        exact Fintype.sum_equiv iso.toEquiv _ _ (fun _ => rfl)
      have hsplit : ∑ y : {x : F // x ≠ 0}, (zParam s) ^ hammingWt (FinMap y.1) =
          (Q : ℝ) * ZVal G s - 1 := by
        have h1 := (Finset.add_sum_erase Finset.univ
          (fun a : F => (zParam s) ^ hammingWt (FinMap a)) (Finset.mem_univ (0 : F))).symm
        rw [hFinMap0, hammingWt_zero, pow_zero] at h1
        have h2 : ∑ y : {x : F // x ≠ 0}, (zParam s) ^ hammingWt (FinMap y.1) =
            ∑ a ∈ Finset.univ.erase (0 : F), (zParam s) ^ hammingWt (FinMap a) := by
          refine Finset.sum_nbij (fun y => y.1) ?_ ?_ ?_ ?_
          · intro y _; simp [y.2]
          · intro y₁ _ y₂ _ h; exact Subtype.ext h
          · intro a ha
            have hne : a ≠ 0 := (Finset.mem_erase.mp (Finset.mem_coe.mp ha)).1
            exact ⟨⟨a, hne⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
          · intro _ _; rfl
        linarith
      rw [hsplit, inv_mul_eq_div]
    · push Not at hfi
      simp only [hfi, ne_eq, not_true_eq_false, ite_false, mul_zero, hFinMap0, hammingWt_zero,
        pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_subtype_compl,
        show Fintype.card {x : F // x = 0} = 1 from Fintype.card_unique, nsmul_eq_mul, mul_one]
      have hcast : ((Q - 1 : ℕ) : ℝ) = (Q : ℝ) - 1 := Nat.cast_sub (by omega)
      rw [hcast, inv_mul_cancel₀ hQm1_pos.ne']
  have hprod_inv : (((Q : ℝ) - 1) ^ n)⁻¹ *
      ∏ i : Fin n, ∑ x : {x : F // x ≠ 0}, (zParam s) ^ hammingWt (FinMap (x.1 * f i)) =
      ∏ i : Fin n, (((Q : ℝ) - 1)⁻¹ *
        ∑ x : {x : F // x ≠ 0}, (zParam s) ^ hammingWt (FinMap (x.1 * f i))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  rw [hprod_inv]
  simp_rw [hcoord]
  have hpow : ∏ i : Fin n, (if f i ≠ 0 then M else 1) = M ^ hammingWt f := by
    rw [hammingWt, ← Finset.prod_filter]
    simp
  exact hpow

/-- Complemented moment `E[z^{N - W_f(α)}]` under independent uniform nonzero multipliers. -/
lemma indep_nonzero_mgf_comp {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n : ℕ} (iso : F ≃+ (Fin k → ZMod 2)) (G : Matrix (Fin k) (Fin m) (ZMod 2))
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (f : Fin n → F) :
    let FinMap : F → Fin m → ZMod 2 := fun a => innerEncode G (iso a)
    let Q : ℕ := Fintype.card F
    let Mbar : ℝ := ((Q : ℝ) * ZBarVal G s - (zParam s) ^ m) / ((Q : ℝ) - 1)
    (((Q : ℝ) - 1) ^ n)⁻¹ *
      ∑ α : Fin n → {x : F // x ≠ 0},
        (zParam s) ^ (n * m - concatWt FinMap (fun i => (α i).1) f) =
      (zParam s) ^ ((n - hammingWt f) * m) * Mbar ^ hammingWt f := by
  intro FinMap Q Mbar
  have hQ_eq : Q = 2 ^ k := by
    simp only [Q]
    rw [Fintype.card_congr iso.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hQ2 : 2 ≤ Q := Fintype.one_lt_card
  have hQm1_pos : (0 : ℝ) < (Q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
    linarith
  have hFinMap0 : FinMap 0 = 0 := by simp [FinMap, innerEncode, map_zero, Matrix.zero_vecMul]
  have hsub_eq : ∀ α : Fin n → {x : F // x ≠ 0},
      n * m - concatWt FinMap (fun i => (α i).1) f =
        ∑ i : Fin n, (m - hammingWt (FinMap ((α i).1 * f i))) := by
    intro α
    have hsum : ∑ i : Fin n, (hammingWt (FinMap ((α i).1 * f i)) +
        (m - hammingWt (FinMap ((α i).1 * f i)))) = n * m := by
      have h1 : ∀ i : Fin n, hammingWt (FinMap ((α i).1 * f i)) +
          (m - hammingWt (FinMap ((α i).1 * f i))) = m :=
        fun i => Nat.add_sub_of_le (hammingWt_le _)
      simp [h1]
    rw [Finset.sum_add_distrib] at hsum
    rw [concatWt]; omega
  have hprod : ∀ α : Fin n → {x : F // x ≠ 0},
      (zParam s) ^ (n * m - concatWt FinMap (fun i => (α i).1) f) =
        ∏ i : Fin n, (zParam s) ^ (m - hammingWt (FinMap ((α i).1 * f i))) := by
    intro α; rw [hsub_eq α, Finset.prod_pow_eq_pow_sum]
  simp_rw [hprod]
  rw [(Fintype.prod_sum (fun (i : Fin n) (x : {x : F // x ≠ 0}) =>
    (zParam s) ^ (m - hammingWt (FinMap (x.1 * f i))))).symm]
  have hcoord : ∀ i : Fin n,
      ((Q : ℝ) - 1)⁻¹ * ∑ x : {x : F // x ≠ 0},
        (zParam s) ^ (m - hammingWt (FinMap (x.1 * f i))) =
        if f i ≠ 0 then Mbar else (zParam s) ^ m := by
    intro i
    by_cases hfi : f i ≠ 0
    · rw [if_pos hfi]
      let e : {x : F // x ≠ 0} ≃ {x : F // x ≠ 0} :=
        { toFun := fun x => ⟨x.1 * f i, mul_ne_zero x.2 hfi⟩
          invFun := fun y => ⟨y.1 * (f i)⁻¹, mul_ne_zero y.2 (inv_ne_zero hfi)⟩
          left_inv := fun x => by ext; simp [mul_assoc, hfi]
          right_inv := fun y => by ext; simp [mul_assoc, hfi] }
      have hsum_eq : ∑ x : {x : F // x ≠ 0}, (zParam s) ^ (m - hammingWt (FinMap (x.1 * f i))) =
          ∑ y : {x : F // x ≠ 0}, (zParam s) ^ (m - hammingWt (FinMap y.1)) :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      rw [hsum_eq]
      have htot : ∑ a : F, (zParam s) ^ (m - hammingWt (FinMap a)) = (Q : ℝ) * ZBarVal G s := by
        rw [ZBarVal, hQ_eq]; push_cast
        rw [mul_inv_cancel_left₀ (by positivity)]
        exact Fintype.sum_equiv iso.toEquiv _ _ (fun _ => rfl)
      have hsplit : ∑ y : {x : F // x ≠ 0}, (zParam s) ^ (m - hammingWt (FinMap y.1)) =
          (Q : ℝ) * ZBarVal G s - (zParam s) ^ m := by
        have h1 := (Finset.add_sum_erase Finset.univ
          (fun a : F => (zParam s) ^ (m - hammingWt (FinMap a))) (Finset.mem_univ (0 : F))).symm
        rw [hFinMap0, hammingWt_zero, Nat.sub_zero] at h1
        have h2 : ∑ y : {x : F // x ≠ 0}, (zParam s) ^ (m - hammingWt (FinMap y.1)) =
            ∑ a ∈ Finset.univ.erase (0 : F), (zParam s) ^ (m - hammingWt (FinMap a)) := by
          refine Finset.sum_nbij (fun y => y.1) ?_ ?_ ?_ ?_
          · intro y _; simp [y.2]
          · intro y₁ _ y₂ _ h; exact Subtype.ext h
          · intro a ha
            have hne : a ≠ 0 := (Finset.mem_erase.mp (Finset.mem_coe.mp ha)).1
            exact ⟨⟨a, hne⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
          · intro _ _; rfl
        linarith
      rw [hsplit, inv_mul_eq_div]
    · push Not at hfi
      simp only [hfi, ne_eq, not_true_eq_false, ite_false, mul_zero, hFinMap0, hammingWt_zero,
        Nat.sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_subtype_compl,
        show Fintype.card {x : F // x = 0} = 1 from Fintype.card_unique, nsmul_eq_mul]
      have hcast : ((Q - 1 : ℕ) : ℝ) = (Q : ℝ) - 1 := Nat.cast_sub (by omega)
      rw [hcast, inv_mul_cancel_left₀ hQm1_pos.ne']
  have hprod_inv : (((Q : ℝ) - 1) ^ n)⁻¹ *
      ∏ i : Fin n, ∑ x : {x : F // x ≠ 0}, (zParam s) ^ (m - hammingWt (FinMap (x.1 * f i))) =
      ∏ i : Fin n, (((Q : ℝ) - 1)⁻¹ *
        ∑ x : {x : F // x ≠ 0}, (zParam s) ^ (m - hammingWt (FinMap (x.1 * f i)))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  rw [hprod_inv]
  simp_rw [hcoord]
  -- Split product over `f i ≠ 0` and `f i = 0`
  have hsplit_prod : ∏ i : Fin n, (if f i ≠ 0 then Mbar else (zParam s) ^ m) =
      (∏ _i ∈ Finset.univ.filter (fun i => f i ≠ 0), Mbar) *
      (∏ _i ∈ Finset.univ.filter (fun i => ¬ f i ≠ 0), (zParam s) ^ m) := by
    rw [Finset.prod_ite]
  rw [hsplit_prod, Finset.prod_const, Finset.prod_const]
  have hcard0 : (Finset.univ.filter (fun i : Fin n => ¬ f i ≠ 0)).card = n - hammingWt f := by
    have hcomp : Finset.univ.filter (fun i : Fin n => ¬ f i ≠ 0) =
        (Finset.univ.filter (fun i : Fin n => f i ≠ 0))ᶜ := by ext i; simp
    rw [hcomp, Finset.card_compl, Fintype.card_fin, hammingWt]
  rw [hcard0, ← pow_mul, mul_comm m (n - hammingWt f), mul_comm]
  rfl

/-- Exact algebraic identity: `Ztilde Q M = Z(s)` for `M = (Q Z(s) - 1) / (Q - 1)`. -/
lemma Ztilde_M_eq_Z {Q : ℕ} (hQ : 2 ≤ Q) (Z : ℝ) :
    Ztilde Q (((Q : ℝ) * Z - 1) / ((Q : ℝ) - 1)) = Z := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hQm1_pos : (0 : ℝ) < (Q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    linarith
  rw [Ztilde]
  field_simp [hQ_pos.ne', hQm1_pos.ne']
  ring

/-- `q0Param Q` is antitone in `β ∈ (0, 1)`. -/
lemma q0Param_antitone {Q : ℕ} (hQ : 2 ≤ Q) {β₁ β₂ : ℝ}
    (h1 : 0 < β₁) (h12 : β₁ ≤ β₂) (h2 : β₂ < 1) :
    q0Param Q β₂ ≤ q0Param Q β₁ := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hZ1 := Ztilde_pos hQ h1 (lt_of_le_of_lt h12 h2)
  have hZ2 := Ztilde_pos hQ (lt_of_lt_of_le h1 h12) h2
  rw [q0Param, q0Param, div_le_div_iff₀ (mul_pos hQ_pos hZ2) (mul_pos hQ_pos hZ1)]
  rw [Ztilde, Ztilde]
  have hQne : (Q : ℝ) ≠ 0 := hQ_pos.ne'
  have h1' : (Q : ℝ) * (β₁ + (1 - β₁) / (Q : ℝ)) = (Q : ℝ) * β₁ + (1 - β₁) := by field_simp [hQne]
  have h2' : (Q : ℝ) * (β₂ + (1 - β₂) / (Q : ℝ)) = (Q : ℝ) * β₂ + (1 - β₂) := by field_simp [hQne]
  rw [h1', h2']
  nlinarith

/-- **Theorem 1(a) (Finite-Blocklength Two-Sided Failure Bound, Independent Nonzero Multipliers).** -/
theorem theorem1a_finite_failure {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g : ℕ} (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C : AbstractAGCode F n K g)
    {s δ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hM_pos : 0 < ((Fintype.card F : ℝ) * ZVal G s - 1) / ((Fintype.card F : ℝ) - 1))
    (hM'_lt1 : ((Fintype.card F : ℝ) * ZVal G s - 1) / ((Fintype.card F : ℝ) - 1) +
      ((Fintype.card F : ℝ) - 1)⁻¹ < 1) :
    let FinMap : F → Fin m → ZMod 2 := fun a => innerEncode G (iso a)
    let Q : ℕ := Fintype.card F
    let N : ℝ := (n : ℝ) * (m : ℝ)
    let M : ℝ := ((Q : ℝ) * ZVal G s - 1) / ((Q : ℝ) - 1)
    (((Q : ℝ) - 1) ^ n)⁻¹ *
      ((Finset.univ.filter (fun α : Fin n → {x : F // x ≠ 0} =>
        ∃ f ∈ C.code, f ≠ 0 ∧
          ((concatWt FinMap (fun i => (α i).1) f : ℝ) ≤ δ * N ∨
           (1 - δ) * N ≤ (concatWt FinMap (fun i => (α i).1) f : ℝ)))).card : ℝ) ≤
      2 * (zParam s) ^ (-(δ * N)) * (Q : ℝ) ^ K * (ZVal G s + (Q : ℝ)⁻¹) ^ n *
        (1 + (Q : ℝ) ^ g * binTailGt n (q0Param Q M) (K - g)) := by
  intro FinMap Q N M
  have hQ2 : 2 ≤ Q := Fintype.one_lt_card
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hQm1_pos : (0 : ℝ) < (Q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
    linarith
  have hz0 : 0 < zParam s := div_pos (by linarith) (by linarith)
  have hz1 : zParam s < 1 := by
    rw [zParam, div_lt_one (by linarith)]; linarith
  set M' : ℝ := M + ((Q : ℝ) - 1)⁻¹
  have hM_lt1 : M < 1 := by linarith [inv_pos.mpr hQm1_pos]
  have hM'_pos : 0 < M' := by linarith [inv_pos.mpr hQm1_pos]
  -- Union bound over `f ∈ C.code \ {0}` and Markov on lower and upper tails
  set nzCode := Finset.univ.filter (fun f : Fin n → F => f ∈ C.code ∧ f ≠ 0)
  set badSet := Finset.univ.filter (fun α : Fin n → {x : F // x ≠ 0} =>
    ∃ f ∈ C.code, f ≠ 0 ∧
      ((concatWt FinMap (fun i => (α i).1) f : ℝ) ≤ δ * N ∨
       (1 - δ) * N ≤ (concatWt FinMap (fun i => (α i).1) f : ℝ)))
  have hunion : (badSet.card : ℝ) ≤
      ∑ f ∈ nzCode,
        (((Finset.univ.filter (fun α : Fin n → {x : F // x ≠ 0} =>
            (concatWt FinMap (fun i => (α i).1) f : ℝ) ≤ δ * N)).card : ℝ) +
         ((Finset.univ.filter (fun α : Fin n → {x : F // x ≠ 0} =>
            (1 - δ) * N ≤ (concatWt FinMap (fun i => (α i).1) f : ℝ))).card : ℝ)) := by
    have hpt : ∀ α : Fin n → {x : F // x ≠ 0},
        (if α ∈ badSet then (1 : ℝ) else 0) ≤
          ∑ f ∈ nzCode,
            ((if (concatWt FinMap (fun i => (α i).1) f : ℝ) ≤ δ * N then (1 : ℝ) else 0) +
             (if (1 - δ) * N ≤ (concatWt FinMap (fun i => (α i).1) f : ℝ) then (1 : ℝ) else 0)) := by
      intro α
      by_cases hα : α ∈ badSet
      · simp only [hα, ite_true]
        obtain ⟨f, hfC, hfne, htail⟩ := (Finset.mem_filter.mp hα).2
        have hfmem : f ∈ nzCode := Finset.mem_filter.mpr ⟨Finset.mem_univ f, hfC, hfne⟩
        have hsingle := Finset.single_le_sum (f := fun g : Fin n → F =>
            (if (concatWt FinMap (fun i => (α i).1) g : ℝ) ≤ δ * N then (1 : ℝ) else 0) +
            (if (1 - δ) * N ≤ (concatWt FinMap (fun i => (α i).1) g : ℝ) then (1 : ℝ) else 0))
          (fun _ _ => by split_ifs <;> norm_num) hfmem
        rcases htail with h1 | h2
        · have : (1 : ℝ) ≤ (if (concatWt FinMap (fun i => (α i).1) f : ℝ) ≤ δ * N then 1 else 0) +
              (if (1 - δ) * N ≤ (concatWt FinMap (fun i => (α i).1) f : ℝ) then 1 else 0) := by
            simp only [h1, ite_true]; split_ifs <;> norm_num
          linarith
        · have : (1 : ℝ) ≤ (if (concatWt FinMap (fun i => (α i).1) f : ℝ) ≤ δ * N then 1 else 0) +
              (if (1 - δ) * N ≤ (concatWt FinMap (fun i => (α i).1) f : ℝ) then 1 else 0) := by
            simp only [h2, ite_true]; split_ifs <;> norm_num
          linarith
      · simp only [hα, ite_false]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun α _ => hpt α
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter] at hsum
    rw [Finset.sum_comm] at hsum
    refine le_trans hsum (le_of_eq ?_)
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
  -- Markov on each `f ∈ nzCode`
  have hmarkov_low : ∀ f ∈ nzCode,
      (((Q : ℝ) - 1) ^ n)⁻¹ *
        ((Finset.univ.filter (fun α : Fin n → {x : F // x ≠ 0} =>
          (concatWt FinMap (fun i => (α i).1) f : ℝ) ≤ δ * N)).card : ℝ) ≤
        (zParam s) ^ (-(δ * N)) * M ^ hammingWt f := by
    intro f _
    set E := Finset.univ.filter (fun α : Fin n → {x : F // x ≠ 0} =>
      (concatWt FinMap (fun i => (α i).1) f : ℝ) ≤ δ * N)
    have hle : (E.card : ℝ) * (zParam s) ^ (δ * N) ≤
        ∑ α : Fin n → {x : F // x ≠ 0}, (zParam s) ^ concatWt FinMap (fun i => (α i).1) f := by
      calc (E.card : ℝ) * (zParam s) ^ (δ * N)
          = ∑ _α ∈ E, (zParam s) ^ (δ * N) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ α ∈ E, (zParam s) ^ concatWt FinMap (fun i => (α i).1) f := by
            apply Finset.sum_le_sum
            intro α hα
            rw [← Real.rpow_natCast (zParam s)]
            exact Real.rpow_le_rpow_of_exponent_ge hz0 hz1.le (Finset.mem_filter.mp hα).2
        _ ≤ ∑ α : Fin n → {x : F // x ≠ 0}, (zParam s) ^ concatWt FinMap (fun i => (α i).1) f :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => pow_nonneg hz0.le _)
    have hmul : (((Q : ℝ) - 1) ^ n)⁻¹ * (E.card : ℝ) * (zParam s) ^ (δ * N) ≤ M ^ hammingWt f := by
      calc (((Q : ℝ) - 1) ^ n)⁻¹ * (E.card : ℝ) * (zParam s) ^ (δ * N)
          = (((Q : ℝ) - 1) ^ n)⁻¹ * ((E.card : ℝ) * (zParam s) ^ (δ * N)) := by ring
        _ ≤ (((Q : ℝ) - 1) ^ n)⁻¹ *
              ∑ α : Fin n → {x : F // x ≠ 0}, (zParam s) ^ concatWt FinMap (fun i => (α i).1) f :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = M ^ hammingWt f := indep_nonzero_mgf iso G s f
    conv_rhs => rw [Real.rpow_neg hz0.le, inv_mul_eq_div]
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hz0 _)]
    exact hmul
  have hmarkov_hi : ∀ f ∈ nzCode,
      (((Q : ℝ) - 1) ^ n)⁻¹ *
        ((Finset.univ.filter (fun α : Fin n → {x : F // x ≠ 0} =>
          (1 - δ) * N ≤ (concatWt FinMap (fun i => (α i).1) f : ℝ))).card : ℝ) ≤
        (zParam s) ^ (-(δ * N)) * M' ^ hammingWt f := by
    intro f _
    set E := Finset.univ.filter (fun α : Fin n → {x : F // x ≠ 0} =>
      (1 - δ) * N ≤ (concatWt FinMap (fun i => (α i).1) f : ℝ))
    have hle : (E.card : ℝ) * (zParam s) ^ (δ * N) ≤
        ∑ α : Fin n → {x : F // x ≠ 0},
          (zParam s) ^ (n * m - concatWt FinMap (fun i => (α i).1) f) := by
      calc (E.card : ℝ) * (zParam s) ^ (δ * N)
          = ∑ _α ∈ E, (zParam s) ^ (δ * N) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ α ∈ E, (zParam s) ^ (n * m - concatWt FinMap (fun i => (α i).1) f) := by
            apply Finset.sum_le_sum
            intro α hα
            have hge := (Finset.mem_filter.mp hα).2
            have hWle : concatWt FinMap (fun i => (α i).1) f ≤ n * m := by
              calc concatWt FinMap (fun i => (α i).1) f
                  ≤ ∑ _i : Fin n, m := Finset.sum_le_sum fun i _ => hammingWt_le _
                _ = n * m := by simp
            have hsub : ((n * m - concatWt FinMap (fun i => (α i).1) f : ℕ) : ℝ) ≤ δ * N := by
              rw [Nat.cast_sub hWle, Nat.cast_mul]; simp only [N] at hge ⊢; linarith
            rw [← Real.rpow_natCast (zParam s)]
            exact Real.rpow_le_rpow_of_exponent_ge hz0 hz1.le hsub
        _ ≤ ∑ α : Fin n → {x : F // x ≠ 0},
              (zParam s) ^ (n * m - concatWt FinMap (fun i => (α i).1) f) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => pow_nonneg hz0.le _)
    set Mbar : ℝ := ((Q : ℝ) * ZBarVal G s - (zParam s) ^ m) / ((Q : ℝ) - 1)
    have hMbar_nn : 0 ≤ Mbar := by
      -- Since `∑_{y ≠ 0} z^{m - wt(F(y))} ≥ 0`
      have htot : ((Q : ℝ) * ZBarVal G s - (zParam s) ^ m) =
          ∑ y : {x : F // x ≠ 0}, (zParam s) ^ (m - hammingWt (FinMap y.1)) := by
        have h1 := (Finset.add_sum_erase Finset.univ
          (fun a : F => (zParam s) ^ (m - hammingWt (FinMap a))) (Finset.mem_univ (0 : F))).symm
        have hFinMap0 : FinMap 0 = 0 := by simp [FinMap, innerEncode, map_zero, Matrix.zero_vecMul]
        rw [hFinMap0, hammingWt_zero, Nat.sub_zero] at h1
        have hQ_eq : Q = 2 ^ k := by
          simp only [Q]
          rw [Fintype.card_congr iso.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
        have hsumF : ∑ a : F, (zParam s) ^ (m - hammingWt (FinMap a)) = (Q : ℝ) * ZBarVal G s := by
          rw [ZBarVal, hQ_eq]; push_cast
          rw [mul_inv_cancel_left₀ (by positivity)]
          exact Fintype.sum_equiv iso.toEquiv _ _ (fun _ => rfl)
        have h2 : ∑ y : {x : F // x ≠ 0}, (zParam s) ^ (m - hammingWt (FinMap y.1)) =
            ∑ a ∈ Finset.univ.erase (0 : F), (zParam s) ^ (m - hammingWt (FinMap a)) := by
          refine Finset.sum_nbij (fun y => y.1) ?_ ?_ ?_ ?_
          · intro y _; simp [y.2]
          · intro y₁ _ y₂ _ h; exact Subtype.ext h
          · intro a ha
            have hne : a ≠ 0 := (Finset.mem_erase.mp (Finset.mem_coe.mp ha)).1
            exact ⟨⟨a, hne⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
          · intro _ _; rfl
        linarith
      rw [show Mbar = ((Q : ℝ) * ZBarVal G s - (zParam s) ^ m) / ((Q : ℝ) - 1) from rfl, htot]
      exact div_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg hz0.le _) hQm1_pos.le
    have hMbar_le : Mbar ≤ M' := by
      have hZbar := (lemma1_walsh_ineqs G hs0).2.2
      have hzm_nn : 0 ≤ (zParam s) ^ m := pow_nonneg hz0.le m
      simp only [Mbar, M', M]
      rw [← one_div, ← add_div]
      apply div_le_div_of_nonneg_right _ hQm1_pos.le
      nlinarith
    have hmul : (((Q : ℝ) - 1) ^ n)⁻¹ * (E.card : ℝ) * (zParam s) ^ (δ * N) ≤ M' ^ hammingWt f := by
      calc (((Q : ℝ) - 1) ^ n)⁻¹ * (E.card : ℝ) * (zParam s) ^ (δ * N)
          = (((Q : ℝ) - 1) ^ n)⁻¹ * ((E.card : ℝ) * (zParam s) ^ (δ * N)) := by ring
        _ ≤ (((Q : ℝ) - 1) ^ n)⁻¹ *
              ∑ α : Fin n → {x : F // x ≠ 0},
                (zParam s) ^ (n * m - concatWt FinMap (fun i => (α i).1) f) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (zParam s) ^ ((n - hammingWt f) * m) * Mbar ^ hammingWt f :=
            indep_nonzero_mgf_comp iso G hs0 hs1 f
        _ ≤ 1 * M' ^ hammingWt f :=
            mul_le_mul (pow_le_one₀ hz0.le hz1.le) (pow_le_pow_left₀ hMbar_nn hMbar_le _)
              (pow_nonneg hMbar_nn _) zero_le_one
        _ = M' ^ hammingWt f := one_mul _
    conv_rhs => rw [Real.rpow_neg hz0.le, inv_mul_eq_div]
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hz0 _)]
    exact hmul
  -- Combine with Lemma 2 (`lemma2_outer_count`) on `M` and `M'`
  have hL2_M := (lemma2_outer_count C hM_pos hM_lt1 (Nat.zero_le (K - g))).2
  have hL2_M' := (lemma2_outer_count C hM'_pos hM'_lt1 (Nat.zero_le (K - g))).2
  have hZtM : Ztilde Q M = ZVal G s := Ztilde_M_eq_Z hQ2 (ZVal G s)
  have hZtM' : Ztilde Q M' ≤ ZVal G s + (Q : ℝ)⁻¹ := by
    have h1 : Ztilde Q M' = Ztilde Q M + (1 - (Q : ℝ)⁻¹) * ((Q : ℝ) - 1)⁻¹ := by
      simp only [Ztilde, M']; field_simp [hQ_pos.ne', hQm1_pos.ne']; ring
    rw [h1, hZtM]
    have h2 : (1 - (Q : ℝ)⁻¹) * ((Q : ℝ) - 1)⁻¹ = (Q : ℝ)⁻¹ := by
      field_simp [hQ_pos.ne', hQm1_pos.ne']
    linarith
  have hq0_le : q0Param Q M' ≤ q0Param Q M :=
    q0Param_antitone hQ2 hM_pos (by linarith [inv_pos.mpr hQm1_pos]) hM'_lt1
  have htail_le : binTailGt n (q0Param Q M') (K - g) ≤ binTailGt n (q0Param Q M) (K - g) := by
    -- `binTailGt n p k₀ = 1 - binTailLe n p k₀` (when `k₀ < n`, which holds since `K - g ≤ K + g - 1 < n`)
    have hgt_eq : ∀ p : ℝ, binTailGt n p (K - g) = 1 - binTailLe n p (K - g) := by
      intro p
      have hKgn : K - g ≤ n := by have := C.hmu_lt; omega
      have hsplit : Finset.Icc 0 n = Finset.Icc 0 (K - g) ∪ Finset.Icc (K - g + 1) n := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 0 (K - g)) (Finset.Icc (K - g + 1) n) := by
        rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      have h1 := sum_binProb_eq_one n p
      rw [hsplit, Finset.sum_union hdisj] at h1
      change ∑ j ∈ Finset.Icc (K - g + 1) n, binProb n p j = 1 - ∑ j ∈ Finset.Icc 0 (K - g), binProb n p j
      linarith
    rw [hgt_eq, hgt_eq]
    have hanti := binTailLe_antitone_p n (K - g)
      (q0Param_pos hQ2 hM'_pos hM'_lt1).le hq0_le (q0Param_lt_one hQ2 hM_pos hM_lt1).le
    linarith
  have hsum_M : ∑ f ∈ nzCode, M ^ hammingWt f ≤
      (Q : ℝ) ^ K * (ZVal G s + (Q : ℝ)⁻¹) ^ n *
        (1 + (Q : ℝ) ^ g * binTailGt n (q0Param Q M) (K - g)) := by
    have hZ_pos : 0 < ZVal G s := by rw [← hZtM]; exact Ztilde_pos hQ2 hM_pos hM_lt1
    have hden_pos : 0 < (Q : ℝ) ^ K * (Ztilde Q M) ^ n := by rw [hZtM]; positivity
    have h1 := (div_le_iff₀ hden_pos).mp hL2_M
    rw [hZtM] at h1
    calc ∑ f ∈ nzCode, M ^ hammingWt f
        ≤ (1 + (Q : ℝ) ^ g * binTailGt n (q0Param Q M) (K - g)) * ((Q : ℝ) ^ K * (ZVal G s) ^ n) := h1
      _ ≤ (1 + (Q : ℝ) ^ g * binTailGt n (q0Param Q M) (K - g)) *
            ((Q : ℝ) ^ K * (ZVal G s + (Q : ℝ)⁻¹) ^ n) := by
          apply mul_le_mul_of_nonneg_left
          · exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hZ_pos.le (by linarith [inv_pos.mpr hQ_pos]) n) (by positivity)
          · have hgt_nn : 0 ≤ binTailGt n (q0Param Q M) (K - g) :=
              Finset.sum_nonneg fun j _ => by
                rw [binProb]
                have h1 := (q0Param_pos hQ2 hM_pos hM_lt1).le
                have h2 : 0 ≤ 1 - q0Param Q M := by linarith [q0Param_lt_one hQ2 hM_pos hM_lt1]
                positivity
            positivity
      _ = _ := by ring
  have hsum_M' : ∑ f ∈ nzCode, M' ^ hammingWt f ≤
      (Q : ℝ) ^ K * (ZVal G s + (Q : ℝ)⁻¹) ^ n *
        (1 + (Q : ℝ) ^ g * binTailGt n (q0Param Q M) (K - g)) := by
    have hZM'_pos : 0 < Ztilde Q M' := Ztilde_pos hQ2 hM'_pos hM'_lt1
    have hden_pos : 0 < (Q : ℝ) ^ K * (Ztilde Q M') ^ n := by positivity
    have h1 := (div_le_iff₀ hden_pos).mp hL2_M'
    have hgt_nn : 0 ≤ binTailGt n (q0Param Q M') (K - g) :=
      Finset.sum_nonneg fun j _ => by
        rw [binProb]
        have h1 := (q0Param_pos hQ2 hM'_pos hM'_lt1).le
        have h2 : 0 ≤ 1 - q0Param Q M' := by linarith [q0Param_lt_one hQ2 hM'_pos hM'_lt1]
        positivity
    calc ∑ f ∈ nzCode, M' ^ hammingWt f
        ≤ (1 + (Q : ℝ) ^ g * binTailGt n (q0Param Q M') (K - g)) * ((Q : ℝ) ^ K * (Ztilde Q M') ^ n) := h1
      _ ≤ (1 + (Q : ℝ) ^ g * binTailGt n (q0Param Q M) (K - g)) *
            ((Q : ℝ) ^ K * (ZVal G s + (Q : ℝ)⁻¹) ^ n) := by
          apply mul_le_mul
          · gcongr
          · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hZM'_pos.le hZtM' n) (by positivity)
          · positivity
          · have hgt_nn_M : 0 ≤ binTailGt n (q0Param Q M) (K - g) := le_trans hgt_nn htail_le
            linarith [mul_nonneg (pow_nonneg hQ_pos.le g) hgt_nn_M]
      _ = _ := by ring
  calc (((Q : ℝ) - 1) ^ n)⁻¹ * (badSet.card : ℝ)
      ≤ (((Q : ℝ) - 1) ^ n)⁻¹ * ∑ f ∈ nzCode,
          (((Finset.univ.filter (fun α : Fin n → {x : F // x ≠ 0} =>
              (concatWt FinMap (fun i => (α i).1) f : ℝ) ≤ δ * N)).card : ℝ) +
           ((Finset.univ.filter (fun α : Fin n → {x : F // x ≠ 0} =>
              (1 - δ) * N ≤ (concatWt FinMap (fun i => (α i).1) f : ℝ))).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hunion (by positivity)
    _ = ∑ f ∈ nzCode,
          ((((Q : ℝ) - 1) ^ n)⁻¹ * ((Finset.univ.filter (fun α : Fin n → {x : F // x ≠ 0} =>
              (concatWt FinMap (fun i => (α i).1) f : ℝ) ≤ δ * N)).card : ℝ) +
           (((Q : ℝ) - 1) ^ n)⁻¹ * ((Finset.univ.filter (fun α : Fin n → {x : F // x ≠ 0} =>
              (1 - δ) * N ≤ (concatWt FinMap (fun i => (α i).1) f : ℝ))).card : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => mul_add _ _ _
    _ ≤ ∑ f ∈ nzCode, ((zParam s) ^ (-(δ * N)) * M ^ hammingWt f +
          (zParam s) ^ (-(δ * N)) * M' ^ hammingWt f) :=
        Finset.sum_le_sum fun f hf => add_le_add (hmarkov_low f hf) (hmarkov_hi f hf)
    _ = (zParam s) ^ (-(δ * N)) * (∑ f ∈ nzCode, M ^ hammingWt f) +
        (zParam s) ^ (-(δ * N)) * (∑ f ∈ nzCode, M' ^ hammingWt f) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * (zParam s) ^ (-(δ * N)) * (Q : ℝ) ^ K * (ZVal G s + (Q : ℝ)⁻¹) ^ n *
          (1 + (Q : ℝ) ^ g * binTailGt n (q0Param Q M) (K - g)) := by
        have hz_nn : 0 ≤ (zParam s) ^ (-(δ * N)) := (Real.rpow_pos_of_pos hz0 _).le
        have h1 := mul_le_mul_of_nonneg_left hsum_M hz_nn
        have h2 := mul_le_mul_of_nonneg_left hsum_M' hz_nn
        linarith

/-! ### Part (b): Dual-Tower `t`-Wise Independent AG Multiplier Code -/

/-- Uniform distribution on any `AbstractAGCode F n K g` with `t_max ≤ K - g` (so `d_out^⊥ ≥ t_max + 1`)
    is `t_max`-wise independent and uniform over `F^n`. -/
def agCode_tWiseIndep {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n K g t_max : ℕ} (C : AbstractAGCode F n K g) (ht : t_max ≤ K - g) :
    TWiseIndepUnif F n t_max where
  pmf α := if α ∈ C.code then ((Fintype.card F : ℝ) ^ K)⁻¹ else 0
  nonneg α := by split_ifs <;> positivity
  sum_eq_one := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun α : Fin n → F => α ∈ C.code)).card = (Fintype.card F) ^ K := by
      have hbij : (Finset.univ.filter (fun α : Fin n → F => α ∈ C.code)).card = Fintype.card C.code := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun f hf => ⟨f, (Finset.mem_filter.mp hf).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
      rw [hbij, Module.card_eq_pow_finrank (K := F), C.finrank_eq]
    rw [hcard]
    have hQpos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    push_cast
    exact mul_inv_cancel₀ (pow_ne_zero K hQpos.ne')
  t_wise S hS y := by
    have hSKg : S.card ≤ K - g := le_trans hS ht
    -- By `zeroSetCount_eq_small` (surjectivity of `codeRestrict C S`), the fiber over `y` is a coset
    -- of `ker (codeRestrict C S)` of size `Q^(K - S.card)`!
    have hsurj : Function.Surjective (codeRestrict C S) := by
      -- Same proof as `zeroSetCount_eq_small`: `range (codeRestrict C S) = ⊤`
      have htop : LinearMap.range (codeRestrict C S) = ⊤ := by
        by_contra hne
        have hlt : LinearMap.range (codeRestrict C S) < ⊤ := lt_top_iff_ne_top.mpr hne
        obtain ⟨φ, hφ_ne, hφ_le⟩ := Submodule.exists_le_ker_of_lt_top (LinearMap.range (codeRestrict C S)) hlt
        let u : Fin n → F := fun i => if hi : i ∈ S then φ (Pi.single ⟨i, hi⟩ 1) else 0
        have hu_orth : ∀ f ∈ C.code, ∑ i : Fin n, u i * f i = 0 := by
          intro f hf
          have hsum : ∑ i : Fin n, u i * f i = ∑ i ∈ S, u i * f i := by
            symm; apply Finset.sum_subset (Finset.subset_univ S); intro i _ hi; simp [u, hi]
          rw [hsum, ← Finset.sum_attach S]
          have hterm : ∀ i : S, u i.1 * f i.1 = φ (f i.1 • Pi.single i (1 : F)) := by
            intro i; rw [map_smul, smul_eq_mul, mul_comm]; simp [u, i.2]
          simp_rw [hterm, ← map_sum]
          have hvec : ∑ i : S, f i.1 • Pi.single i (1 : F) = codeRestrict C S ⟨f, hf⟩ := by
            ext j; simp [codeRestrict, Finset.sum_apply, Pi.single_apply]
          change φ (∑ i : S, f i.1 • Pi.single i (1 : F)) = 0
          rw [hvec]
          exact LinearMap.mem_ker.mp (hφ_le (LinearMap.mem_range_self (codeRestrict C S) ⟨f, hf⟩))
        have hu_ne : u ≠ 0 := by
          intro hu0; apply hφ_ne; apply LinearMap.ext; intro v
          have hv : v = ∑ i : S, v i • Pi.single i (1 : F) := by
            ext j; simp [Finset.sum_apply, Pi.single_apply]
          rw [hv, map_sum]; simp only [map_smul, smul_eq_mul, LinearMap.zero_apply]
          apply Finset.sum_eq_zero; intro i _
          have := congrFun hu0 i.1; simp [u, i.2] at this; simp [this]
        have hu_wt : hammingWt u ≤ S.card := by
          apply Finset.card_le_card; intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          by_contra hnot; exact hi (by simp [u, hnot])
        have hdual := C.dual_dist u hu_orth hu_ne
        omega
      intro z
      have hz : z ∈ LinearMap.range (codeRestrict C S) := htop.symm ▸ Submodule.mem_top
      exact hz
    obtain ⟨α₀, hα₀⟩ := hsurj y
    -- Bijection between `{α ∈ C.code | ∀ i : S, α i = y i}` and `ker (codeRestrict C S)` via `α ↦ α - α₀`
    have hfiber_card : (Finset.univ.filter (fun α : Fin n → F =>
        α ∈ C.code ∧ ∀ i : S, α i.1 = y i)).card = (Fintype.card F) ^ (K - S.card) := by
      have hker_card : Fintype.card (LinearMap.ker (codeRestrict C S)) = (Fintype.card F) ^ (K - S.card) := by
        have h1 := zeroSetCount_eq_card_ker_sub_one C S
        have h2 := zeroSetCount_eq_small C S hSKg
        have h3 : 1 ≤ Fintype.card (LinearMap.ker (codeRestrict C S)) := Fintype.card_pos
        have h4 : 1 ≤ (Fintype.card F) ^ (K - S.card) := Nat.one_le_pow _ _ Fintype.card_pos
        omega
      rw [← hker_card, ← Finset.card_univ]
      refine Finset.card_bij
        (fun α hα => ⟨⟨α - α₀.1, C.code.sub_mem (Finset.mem_filter.mp hα).2.1 α₀.2⟩, ?_⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · rw [LinearMap.mem_ker]
        ext i
        have h1 := (Finset.mem_filter.mp hα).2.2 i
        have h2 := congrFun hα₀ i
        simp only [codeRestrict, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.zero_apply] at h2 ⊢
        rw [h1, h2, sub_self]
      · intro α₁ _ α₂ _ h
        have h' : α₁ - α₀.1 = α₂ - α₀.1 := congrArg (fun x => x.1.1) h
        exact sub_left_inj.mp h'
      · intro z _
        refine ⟨z.1.1 + α₀.1, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨C.code.add_mem z.1.2 α₀.2, fun i => ?_⟩
          have hz := congrFun (LinearMap.mem_ker.mp z.2) i
          have h2 := congrFun hα₀ i
          simp only [codeRestrict, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.zero_apply] at hz h2 ⊢
          rw [hz, zero_add, h2]
        · ext i; simp
    -- Evaluate the sum
    have hsum : ∑ α ∈ Finset.univ.filter (fun α : Fin n → F => ∀ i : S, α i.1 = y i),
        (if α ∈ C.code then ((Fintype.card F : ℝ) ^ K)⁻¹ else 0) =
        ((Fintype.card F : ℝ) ^ (K - S.card)) * ((Fintype.card F : ℝ) ^ K)⁻¹ := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt : (Finset.univ.filter (fun α : Fin n → F => ∀ i : S, α i.1 = y i)).filter
          (fun α => α ∈ C.code) =
          Finset.univ.filter (fun α : Fin n → F => α ∈ C.code ∧ ∀ i : S, α i.1 = y i) := by
        ext α; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [hfilt, hfiber_card]
      push_cast; rfl
    rw [hsum]
    have hQpos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hSK : S.card ≤ K := by have := C.hKg; omega
    have hQpow : (Fintype.card F : ℝ) ^ (K - S.card) * (Fintype.card F : ℝ) ^ S.card =
        (Fintype.card F : ℝ) ^ K := by rw [← pow_add, Nat.sub_add_cancel hSK]
    rw [← hQpow]
    field_simp [hQpos.ne']

/-- **Theorem 1(b) (Finite-Blocklength Failure Bound, Dual-Tower `t`-Wise AG Multipliers).** -/
theorem theorem1b_finite_failure {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g K_mult t_max : ℕ} (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C_out : AbstractAGCode F n K g)
    (C_mult : AbstractAGCode F n K_mult g)
    (ht_even : Even t_max) (ht_ge2 : 2 ≤ t_max) (ht_dual : t_max ≤ K_mult - g)
    {s δ : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2)
    (hZ_lt1 : ZVal G s < 1)
    (hT_range : ∀ w : ℕ, n - (K + g - 1) ≤ w → w ≤ n →
      2 ≤ thetaParam s * ((w : ℝ) * (m : ℝ) / 2 - δ * ((n : ℝ) * (m : ℝ))) ∧
      thetaParam s * ((w : ℝ) * (m : ℝ) / 2 - δ * ((n : ℝ) * (m : ℝ))) ≤ (t_max : ℝ) ∧
      2 ≤ thetaParam s * ((1 - δ) * ((n : ℝ) * (m : ℝ)) - (w : ℝ) * (m : ℝ) / 2) ∧
      thetaParam s * ((1 - δ) * ((n : ℝ) * (m : ℝ)) - (w : ℝ) * (m : ℝ) / 2) ≤ (t_max : ℝ)) :
    let FinMap : F → Fin m → ZMod 2 := fun a => innerEncode G (iso a)
    let Q : ℕ := Fintype.card F
    let N : ℝ := (n : ℝ) * (m : ℝ)
    let μ := agCode_tWiseIndep C_mult ht_dual
    ∑ α ∈ Finset.univ.filter (fun α : Fin n → F =>
      ∃ f ∈ C_out.code, f ≠ 0 ∧
        ((concatWt FinMap α f : ℝ) ≤ δ * N ∨ (1 - δ) * N ≤ (concatWt FinMap α f : ℝ))), μ.pmf α ≤
      2 * Real.exp 3 * Real.sqrt (t_max : ℝ) * (zParam s) ^ (-(δ * N)) *
        (Q : ℝ) ^ K * (Ztilde Q (ZVal G s)) ^ n *
        (1 + (Q : ℝ) ^ g * binTailGt n (q0Param Q (ZVal G s)) (K - g)) := by
  intro FinMap Q N μ
  have hQ2 : 2 ≤ Q := Fintype.one_lt_card
  have hZ_pos : 0 < ZVal G s := by
    have hU : 0 < UParam m s := by rw [UParam]; positivity
    exact lt_of_lt_of_le hU (lemma1_walsh_ineqs G hs0).1
  set nzCode := Finset.univ.filter (fun f : Fin n → F => f ∈ C_out.code ∧ f ≠ 0)
  set badSet := Finset.univ.filter (fun α : Fin n → F =>
    ∃ f ∈ C_out.code, f ≠ 0 ∧
      ((concatWt FinMap α f : ℝ) ≤ δ * N ∨ (1 - δ) * N ≤ (concatWt FinMap α f : ℝ)))
  -- Union bound over `f ∈ nzCode`
  have hunion : ∑ α ∈ badSet, μ.pmf α ≤
      ∑ f ∈ nzCode,
        ((∑ α ∈ Finset.univ.filter (fun α : Fin n → F => (concatWt FinMap α f : ℝ) ≤ δ * N), μ.pmf α) +
         (∑ α ∈ Finset.univ.filter (fun α : Fin n → F => (1 - δ) * N ≤ (concatWt FinMap α f : ℝ)), μ.pmf α)) := by
    have hpt : ∀ α : Fin n → F,
        (if α ∈ badSet then μ.pmf α else 0) ≤
          ∑ f ∈ nzCode,
            ((if (concatWt FinMap α f : ℝ) ≤ δ * N then μ.pmf α else 0) +
             (if (1 - δ) * N ≤ (concatWt FinMap α f : ℝ) then μ.pmf α else 0)) := by
      intro α
      by_cases hα : α ∈ badSet
      · simp only [hα, ite_true]
        obtain ⟨f, hfC, hfne, htail⟩ := (Finset.mem_filter.mp hα).2
        have hfmem : f ∈ nzCode := Finset.mem_filter.mpr ⟨Finset.mem_univ f, hfC, hfne⟩
        have hsingle := Finset.single_le_sum (f := fun g : Fin n → F =>
            (if (concatWt FinMap α g : ℝ) ≤ δ * N then μ.pmf α else 0) +
            (if (1 - δ) * N ≤ (concatWt FinMap α g : ℝ) then μ.pmf α else 0))
          (fun _ _ => by split_ifs <;> linarith [μ.nonneg α]) hfmem
        rcases htail with h1 | h2
        · have : μ.pmf α ≤ (if (concatWt FinMap α f : ℝ) ≤ δ * N then μ.pmf α else 0) +
              (if (1 - δ) * N ≤ (concatWt FinMap α f : ℝ) then μ.pmf α else 0) := by
            simp only [h1, ite_true]; split_ifs <;> linarith [μ.nonneg α]
          linarith
        · have : μ.pmf α ≤ (if (concatWt FinMap α f : ℝ) ≤ δ * N then μ.pmf α else 0) +
              (if (1 - δ) * N ≤ (concatWt FinMap α f : ℝ) then μ.pmf α else 0) := by
            simp only [h2, ite_true]; split_ifs <;> linarith [μ.nonneg α]
          linarith
      · simp only [hα, ite_false]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> linarith [μ.nonneg α]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun α _ => hpt α
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at hsum
    rw [Finset.sum_comm] at hsum
    refine le_trans hsum (le_of_eq ?_)
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  -- Apply Lemma 3 (`lemma3_cosh_tilt`) to each `f ∈ nzCode`
  have hper_f : ∀ f ∈ nzCode,
      (∑ α ∈ Finset.univ.filter (fun α : Fin n → F => (concatWt FinMap α f : ℝ) ≤ δ * N), μ.pmf α) +
      (∑ α ∈ Finset.univ.filter (fun α : Fin n → F => (1 - δ) * N ≤ (concatWt FinMap α f : ℝ)), μ.pmf α) ≤
        2 * Real.exp 3 * Real.sqrt (t_max : ℝ) * (zParam s) ^ (-(δ * N)) * (ZVal G s) ^ hammingWt f := by
    intro f hf
    obtain ⟨hfC, hfne⟩ := (Finset.mem_filter.mp hf).2
    have hpd := C_out.primal_dist f hfC hfne
    have hwn := hammingWt_le f
    obtain ⟨h1, h2, h3, h4⟩ := hT_range (hammingWt f) hpd hwn
    have hL3 := lemma3_cosh_tilt (δ := δ) iso G hs0 hs1 ht_even ht_ge2 μ f hfne
    have hlow := hL3.1 h1 h2
    have hhi := hL3.2 h3 h4
    linarith
  -- Apply Lemma 2 (`lemma2_outer_count`) with `β = ZVal G s`
  have hL2 := (lemma2_outer_count C_out hZ_pos hZ_lt1 (Nat.zero_le (K - g))).2
  have hZt_pos : 0 < Ztilde Q (ZVal G s) := Ztilde_pos hQ2 hZ_pos hZ_lt1
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hsum_Z : ∑ f ∈ nzCode, (ZVal G s) ^ hammingWt f ≤
      (Q : ℝ) ^ K * (Ztilde Q (ZVal G s)) ^ n *
        (1 + (Q : ℝ) ^ g * binTailGt n (q0Param Q (ZVal G s)) (K - g)) := by
    have h1 := (div_le_iff₀ (show 0 < (Q : ℝ) ^ K * (Ztilde Q (ZVal G s)) ^ n by positivity)).mp hL2
    linarith
  calc ∑ α ∈ badSet, μ.pmf α
      ≤ ∑ f ∈ nzCode, 2 * Real.exp 3 * Real.sqrt (t_max : ℝ) * (zParam s) ^ (-(δ * N)) *
          (ZVal G s) ^ hammingWt f := le_trans hunion (Finset.sum_le_sum hper_f)
    _ = 2 * Real.exp 3 * Real.sqrt (t_max : ℝ) * (zParam s) ^ (-(δ * N)) *
          ∑ f ∈ nzCode, (ZVal G s) ^ hammingWt f := by rw [← Finset.mul_sum]
    _ ≤ 2 * Real.exp 3 * Real.sqrt (t_max : ℝ) * (zParam s) ^ (-(δ * N)) *
          ((Q : ℝ) ^ K * (Ztilde Q (ZVal G s)) ^ n *
            (1 + (Q : ℝ) ^ g * binTailGt n (q0Param Q (ZVal G s)) (K - g))) := by
        apply mul_le_mul_of_nonneg_left hsum_Z
        have hz0 : 0 < zParam s := div_pos (by linarith) (by linarith)
        have : 0 ≤ (zParam s) ^ (-(δ * N)) := (Real.rpow_pos_of_pos hz0 _).le
        positivity
    _ = _ := by ring

/-- **Theorem 1(a),(b) (Injectivity and Pre-Erased GMD Distance Guarantee).**
    For any multiplier vector `α ∈ F^n` with at most `e_zero` zero coordinates (so `e_zero = 0`
    in Part (a) and `e_zero = μ_mult = K_mult + g - 1` for every nonzero `α ∈ C_mult` in Part (b)),
    if `K + g - 1 + e_zero < n` and every nonzero inner codeword has weight `≥ d_in ≥ 1`, then
    every nonzero `f ∈ C_out` encodes to a binary vector of weight `≥ d_in * (n - (K + g - 1) - e_zero)`
    (in particular, the concatenated encoder is injective). -/
theorem theorem1_injective_and_gmd_dist {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g d_in e_zero : ℕ} (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C_out : AbstractAGCode F n K g)
    (hd_in : ∀ a : Fin k → ZMod 2, a ≠ 0 → d_in ≤ hammingWt (innerEncode G a))
    (α : Fin n → F) (hzeros : n - hammingWt α ≤ e_zero) :
    let FinMap : F → Fin m → ZMod 2 := fun a => innerEncode G (iso a)
    ∀ f ∈ C_out.code, f ≠ 0 →
      d_in * (n - (K + g - 1) - e_zero) ≤ concatWt FinMap α f := by
  intro FinMap f hfC hfne
  have hpd := C_out.primal_dist f hfC hfne
  -- Let `S = {i | α i ≠ 0 ∧ f i ≠ 0}`; then `|S| ≥ wt(f) - (n - wt(α)) ≥ n - (K + g - 1) - e_zero`
  set S := Finset.univ.filter (fun i : Fin n => α i ≠ 0 ∧ f i ≠ 0)
  have hS_ge : n - (K + g - 1) - e_zero ≤ S.card := by
    have hsub : Finset.univ.filter (fun i : Fin n => f i ≠ 0) ⊆
        S ∪ Finset.univ.filter (fun i : Fin n => α i = 0) := by
      intro i hi
      simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_cases hα : α i = 0
      · right; exact hα
      · left; exact ⟨hα, hi⟩
    have hcard0 : (Finset.univ.filter (fun i : Fin n => α i = 0)).card = n - hammingWt α := by
      have hcomp : Finset.univ.filter (fun i : Fin n => α i = 0) =
          (Finset.univ.filter (fun i : Fin n => α i ≠ 0))ᶜ := by ext i; simp
      rw [hcomp, Finset.card_compl, Fintype.card_fin, hammingWt]
    have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    rw [hcard0] at hle
    change hammingWt f ≤ S.card + (n - hammingWt α) at hle
    omega
  calc d_in * (n - (K + g - 1) - e_zero)
      ≤ d_in * S.card := Nat.mul_le_mul_left d_in hS_ge
    _ = ∑ _i ∈ S, d_in := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ S, hammingWt (FinMap (α i * f i)) := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hαi, hfi⟩ := (Finset.mem_filter.mp hi).2
        have hne : iso (α i * f i) ≠ 0 := by
          intro h0
          exact mul_ne_zero hαi hfi (iso.injective (by simpa using h0))
        exact hd_in (iso (α i * f i)) hne
    _ ≤ concatWt FinMap α f := Finset.sum_le_sum_of_subset (Finset.subset_univ S)

/-- Conditioning on `α ≠ 0` under `α ~ Unif(C_mult)` only decreases the failure probability
    (Theorem 1(b)), because `α = 0` lies in the bad event `W_f(0) = 0 ≤ δN`. -/
theorem theorem1b_cond_nonzero_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k m n K g K_mult t_max : ℕ} (iso : F ≃+ (Fin k → ZMod 2))
    (G : Matrix (Fin k) (Fin m) (ZMod 2))
    (C_out : AbstractAGCode F n K g)
    (C_mult : AbstractAGCode F n K_mult g)
    (ht_dual : t_max ≤ K_mult - g)
    {δ : ℝ} (hδ0 : 0 ≤ δ) :
    let FinMap : F → Fin m → ZMod 2 := fun a => innerEncode G (iso a)
    let Q : ℕ := Fintype.card F
    let N : ℝ := (n : ℝ) * (m : ℝ)
    let bad := Finset.univ.filter (fun α : Fin n → F =>
      α ∈ C_mult.code ∧ ∃ f ∈ C_out.code, f ≠ 0 ∧
        ((concatWt FinMap α f : ℝ) ≤ δ * N ∨ (1 - δ) * N ≤ (concatWt FinMap α f : ℝ)))
    let bad_nz := bad.filter (fun α => α ≠ 0)
    (bad_nz.card : ℝ) / ((Q : ℝ) ^ K_mult - 1) ≤ (bad.card : ℝ) / (Q : ℝ) ^ K_mult := by
  intro FinMap Q N bad bad_nz
  have hQ2 : 2 ≤ Q := Fintype.one_lt_card
  have hKpos := C_mult.hK_pos
  have hQK_ge2 : 2 ≤ Q ^ K_mult := le_trans hQ2 (Nat.le_self_pow (by omega) Q)
  have hQK_pos : (0 : ℝ) < (Q : ℝ) ^ K_mult := by positivity
  have hQKm1_pos : (0 : ℝ) < (Q : ℝ) ^ K_mult - 1 := by
    have : (2 : ℝ) ≤ (Q : ℝ) ^ K_mult := by exact_mod_cast hQK_ge2
    linarith
  -- Show `0 ∈ bad` (since `C_out` has a nonzero codeword `f₀` and `concatWt FinMap 0 f₀ = 0 ≤ δ N`)
  have h0_mem : (0 : Fin n → F) ∈ bad := by
    have hex_f : ∃ f ∈ C_out.code, f ≠ 0 := by
      have hcard : Fintype.card C_out.code = Q ^ K := by
        rw [Module.card_eq_pow_finrank (K := F), C_out.finrank_eq]
      have hgt1 : 1 < Fintype.card C_out.code := by
        rw [hcard]
        exact lt_of_lt_of_le (by norm_num) (le_trans hQ2 (Nat.le_self_pow (by have := C_out.hK_pos; omega) Q))
      obtain ⟨x, hx⟩ := Fintype.exists_ne_of_one_lt_card hgt1 (0 : C_out.code)
      exact ⟨x.1, x.2, fun h0 => hx (Subtype.ext h0)⟩
    obtain ⟨f₀, hf₀C, hf₀ne⟩ := hex_f
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, C_mult.code.zero_mem, f₀, hf₀C, hf₀ne, Or.inl ?_⟩
    have hFinMap0 : FinMap 0 = 0 := by simp [FinMap, innerEncode, map_zero, Matrix.zero_vecMul]
    have hW0 : concatWt FinMap 0 f₀ = 0 := by simp [concatWt, hFinMap0, hammingWt_zero]
    rw [hW0, Nat.cast_zero]
    have : 0 ≤ N := by positivity
    nlinarith
  have hbad_nz_eq : bad_nz = bad.erase 0 := by
    ext α; simp only [bad_nz, Finset.mem_filter, Finset.mem_erase]; tauto
  have hbad_card_le : bad.card ≤ Q ^ K_mult := by
    have hsub : bad ⊆ Finset.univ.filter (fun α : Fin n → F => α ∈ C_mult.code) := by
      intro α hα; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hα).2.1⟩
    have hcard_mult : (Finset.univ.filter (fun α : Fin n → F => α ∈ C_mult.code)).card = Q ^ K_mult := by
      have hbij : (Finset.univ.filter (fun α : Fin n → F => α ∈ C_mult.code)).card = Fintype.card C_mult.code := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun f hf => ⟨f, (Finset.mem_filter.mp hf).2⟩)
          (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
      rw [hbij, Module.card_eq_pow_finrank (K := F), C_mult.finrank_eq]
    exact (Finset.card_le_card hsub).trans_eq hcard_mult
  rw [hbad_nz_eq, Finset.card_erase_of_mem h0_mem]
  have h1le : 1 ≤ bad.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
  rw [Nat.cast_sub h1le, Nat.cast_one, div_le_div_iff₀ hQKm1_pos hQK_pos]
  have hcast : (bad.card : ℝ) ≤ (Q : ℝ) ^ K_mult := by exact_mod_cast hbad_card_le
  nlinarith

end

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation
