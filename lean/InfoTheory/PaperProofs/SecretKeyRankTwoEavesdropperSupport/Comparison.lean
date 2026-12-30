import InfoTheory.Solutions.IntrinsicVsSecretKeyGap

/-!
# Lemma 1 (zero form): a less-noisy decoupling certificate forces zero secret-key capacity

For a finite source `P : ProbDist (X × Y × Z)` let `Ω = {(x, y) : P_XY(x, y) > 0}` and let `W` be
(a version of) Eve's channel `P_{Z|XY}`. A channel `V : X × Y → J` is a *less-noisy decoupling
certificate* if

* `W` is less noisy than `V` on `Ω`: `I(U; J) ≤ I(U; Z)` for every finite `U` and every joint law
  of `(U, (X, Y))` with `(X, Y)` supported on `Ω` (Definition 1 of the paper), and
* `X ⊥ Y | J` under `P_XY V`.

`secretKeyCapacity_eq_zero_of_certificate` proves `S(X; Y ‖ Z) = 0` (Core `secretKeyCapacity`).

The proof generalizes the PGR-specific converse of
`InfoTheory.Solutions.IntrinsicVsSecretKeyGap`: hybrid tensorization (now with a support
restriction, since the certificate is only less noisy on `Ω`), the rectangle property of
public-discussion transcripts, conditional independence of the keys given `(Jⁿ, T)`, and Fano.
Both channels are embedded into the common output alphabet `Z ⊕ J`.
-/

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper

open InfoTheory InfoTheory.Bridge InfoTheory.Solutions.IntrinsicVsSecretKeyGap

/-! ## Definitions -/

section Defs

variable {X Y Z J : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]

/-- The honest marginal `P_XY(x, y) = Σ_z P(x, y, z)`. -/
def pxy (P : ProbDist (X × Y × Z)) (s : X × Y) : ℝ := ∑ z, P.pmf (s.1, s.2, z)

lemma pxy_nonneg (P : ProbDist (X × Y × Z)) (s : X × Y) : 0 ≤ pxy P s :=
  Finset.sum_nonneg fun z _ => P.nonneg _

lemma pxy_sum (P : ProbDist (X × Y × Z)) : ∑ s, pxy P s = 1 := by
  unfold pxy
  rw [Fintype.sum_prod_type, ← P.sum_one, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]

/-- `P_XY` as a distribution. -/
def pxyDist (P : ProbDist (X × Y × Z)) : ProbDist (X × Y) where
  pmf := pxy P
  nonneg := pxy_nonneg P
  sum_one := pxy_sum P

/-- The joint law of `(U, output)` when `(U, S) ~ Q` and the output is produced from `S` by `W`. -/
def outJoint {K S O : Type*} [Fintype K] [Fintype S] [Fintype O] (Q : ProbDist (K × S))
    (W : DMC S O) : ProbDist (K × O) where
  pmf p := ∑ s, Q.pmf (p.1, s) * W.trans s p.2
  nonneg p := Finset.sum_nonneg fun s _ => mul_nonneg (Q.nonneg _) (W.nonneg _ _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    calc ∑ k, ∑ o, ∑ s, Q.pmf (k, s) * W.trans s o
        = ∑ k, ∑ s, ∑ o, Q.pmf (k, s) * W.trans s o := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ k, ∑ s, Q.pmf (k, s) := by
          simp_rw [← Finset.mul_sum, W.sum_one, mul_one]
      _ = 1 := by rw [← Fintype.sum_prod_type']; exact Q.sum_one

/-- **Definition 1 (less-noisy order on a support).** `W ⪰ V` on `Ω`: for every finite `U` and
    every joint law of `(U, S)` with `S` supported on `Ω`, `I(U; V-output) ≤ I(U; W-output)`. -/
def LessNoisyOn {S O O' : Type*} [Fintype S] [Fintype O] [Fintype O'] (Ω : S → Prop)
    (W : DMC S O) (V : DMC S O') : Prop :=
  ∀ (K : Type) [Fintype K] (Q : ProbDist (K × S)), (∀ k s, ¬ Ω s → Q.pmf (k, s) = 0) →
    mutualInfo (outJoint Q V) ≤ mutualInfo (outJoint Q W)

/-- The joint mass `P_XY(x, y) V(j | x, y)` of `(X, Y, J)`. -/
def certJoint (P : ProbDist (X × Y × Z)) (V : DMC (X × Y) J) (x : X) (y : Y) (j : J) : ℝ :=
  pxy P (x, y) * V.trans (x, y) j

lemma certJoint_nonneg (P : ProbDist (X × Y × Z)) (V : DMC (X × Y) J) (x : X) (y : Y) (j : J) :
    0 ≤ certJoint P V x y j := mul_nonneg (pxy_nonneg P _) (V.nonneg _ _)

/-- `X ⊥ Y | J` under `P_XY V`, in pmf form: `Q(x, y, j) Q(j) = Q(x, j) Q(y, j)`. -/
def IsDecoupling (P : ProbDist (X × Y × Z)) (V : DMC (X × Y) J) : Prop :=
  ∀ x y j, certJoint P V x y j * (∑ x', ∑ y', certJoint P V x' y' j) =
    (∑ y', certJoint P V x y' j) * (∑ x', certJoint P V x' y j)

/-- `W` is a version of Eve's channel `P_{Z|XY}`. -/
def IsEveChannel (P : ProbDist (X × Y × Z)) (W : DMC (X × Y) Z) : Prop :=
  ∀ x y z, P.pmf (x, y, z) = pxy P (x, y) * W.trans (x, y) z

/-- **Less-noisy decoupling certificate** (Definition 1). Every version of Eve's channel agrees
    on `Ω`, so it does not matter which version is used. -/
def IsCertificate (P : ProbDist (X × Y × Z)) (V : DMC (X × Y) J) : Prop :=
  ∃ W : DMC (X × Y) Z, IsEveChannel P W ∧ LessNoisyOn (fun s => 0 < pxy P s) W V ∧
    IsDecoupling P V

end Defs

/-! ## Column form of the less-noisy order -/

section ColumnForm

variable {S O O' : Type*} [Fintype S] [Fintype O] [Fintype O']

lemma mutualInfo_eq_sub {α β : Type*} [Fintype α] [Fintype β] (Q : ProbDist (α × β)) :
    mutualInfo Q = shannonEntropy Q.fst - condEntropy Q := by
  unfold mutualInfo condEntropy; ring

lemma outJoint_fst_pmf {K U : Type*} [Fintype K] [Fintype U] (Q : ProbDist (K × S))
    (T : DMC S U) (k : K) : (outJoint Q T).fst.pmf k = ∑ s, Q.pmf (k, s) := by
  show ∑ o, ∑ s, Q.pmf (k, s) * T.trans s o = _
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, T.sum_one, mul_one]

lemma outJoint_fst_entropy {K : Type*} [Fintype K] (Q : ProbDist (K × S)) (W : DMC S O)
    (V : DMC S O') : shannonEntropy (outJoint Q W).fst = shannonEntropy (outJoint Q V).fst := by
  unfold shannonEntropy
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [outJoint_fst_pmf Q W k, outJoint_fst_pmf Q V k]

lemma col_zero_of {K U : Type*} [Fintype K] [Fintype U] (P : K → S → ℝ)
    (hz : ∀ k s, P k s = 0) (T : DMC S U) (o : U) :
    colEnt (fun k => ∑ s, P k s * T.trans s o) = 0 := by
  rw [colEnt_congr (w := fun _ => (0 : ℝ)) (fun k => by simp [hz]), colEnt_zero]

lemma col_scale {K U : Type*} [Fintype K] [Fintype U] (Q : ProbDist (K × S)) (P : K → S → ℝ)
    {M : ℝ} (hM : 0 < M) (hQ : ∀ k s, Q.pmf (k, s) = P k s / M) (T : DMC S U) (o : U) :
    colEnt (fun k => ∑ s, P k s * T.trans s o) =
      M * colEnt (fun k => (outJoint Q T).pmf (k, o)) := by
  rw [← colEnt_smul hM.le _ (fun k => (outJoint Q T).nonneg _)]
  refine colEnt_congr fun k => ?_
  show _ = M * ∑ s, Q.pmf (k, s) * T.trans s o
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hQ]
  field_simp

/-- **Column form.** If `W ⪰ V` on `Ω`, then for every nonnegative unnormalized `P(k, s)`
    vanishing off `Ω`, `Σ_o colEnt (P · W(·, o)) ≤ Σ_o colEnt (P · V(·, o))`, i.e.
    `H(U | Z) ≤ H(U | J)`. -/
theorem lessNoisyOn_column {Ω : S → Prop} {W : DMC S O} {V : DMC S O'}
    (h : LessNoisyOn Ω W V) (K : Type) [Fintype K] (P : K → S → ℝ) (hP : ∀ k s, 0 ≤ P k s)
    (hΩ : ∀ k s, ¬ Ω s → P k s = 0) :
    ∑ o, colEnt (fun k => ∑ s, P k s * W.trans s o) ≤
      ∑ o, colEnt (fun k => ∑ s, P k s * V.trans s o) := by
  set M := ∑ k, ∑ s, P k s with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun s _ => hP k s
  rcases hM0.eq_or_lt with hM0' | hMpos
  · -- all masses vanish
    have hz : ∀ k s, P k s = 0 := by
      intro k s
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        Finset.sum_nonneg fun s _ => hP k s)).1 hM0'.symm k (Finset.mem_univ _)
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hP k s)).1 h1 s (Finset.mem_univ _)
    simp only [col_zero_of P hz W, col_zero_of P hz V, Finset.sum_const_zero, le_refl]
  · let Q : ProbDist (K × S) :=
      { pmf := fun p => P p.1 p.2 / M
        nonneg := fun p => div_nonneg (hP _ _) hMpos.le
        sum_one := by
          rw [Fintype.sum_prod_type]
          simp_rw [← Finset.sum_div]
          rw [← hM]; exact div_self hMpos.ne' }
    have hQ := h K Q (fun k s hs => by show P k s / M = 0; rw [hΩ k s hs, zero_div])
    rw [mutualInfo_eq_sub, mutualInfo_eq_sub, outJoint_fst_entropy Q V W,
      ivsk_condEntropy_eq, ivsk_condEntropy_eq] at hQ
    have hQd : ∀ k s, Q.pmf (k, s) = P k s / M := fun k s => rfl
    simp only [col_scale Q P hMpos hQd W, col_scale Q P hMpos hQd V, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (by linarith) hMpos.le

end ColumnForm

/-! ## Support-restricted hybrid tensorization -/

section Hybrid

open Classical

variable {Ω S O K F : Type*} [Fintype Ω] [Fintype S] [Fintype O] [Fintype K] [Fintype F]

/-- One hybrid step, when the comparison is only known for inputs supported on `sup` and the
    world law only produces such inputs. -/
theorem skrHC_step {m : ℕ} (μ : ProbDist Ω) (src : Ω → Fin (m + 1) → S)
    (W : Bool → DMC S O) (κ : Ω → K) (φ : Ω → F) (sup : S → Prop)
    (hsupp : ∀ ω i, ¬ sup (src ω i) → μ.pmf ω = 0)
    (hLN : ∀ P : K → S → ℝ, (∀ k s, 0 ≤ P k s) → (∀ k s, ¬ sup s → P k s = 0) →
      ∑ a, colEnt (fun k => ∑ s, P k s * (W true).trans s a) ≤
        ∑ a, colEnt (fun k => ∑ s, P k s * (W false).trans s a))
    (c c' : Fin (m + 1) → Bool) (i : Fin (m + 1)) (hc : c i = false) (hc' : c' i = true)
    (hcc : ∀ j, j ≠ i → c j = c' j) :
    ivskHC μ src W κ φ c' ≤ ivskHC μ src W κ φ c := by
  rw [ivskHC_eq, ivskHC_eq, Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset _))
    (t := (Finset.univ : Finset F))]
  refine Finset.sum_le_sum fun f _ => ?_
  have hre : ∀ g : (Fin (m + 1) → O) → ℝ,
      ∑ o, g o = ∑ o' : Fin m → O, ∑ a : O, g (Fin.insertNth i a o') := by
    intro g
    rw [← (Fin.insertNthEquiv (fun _ => O) i).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [hre, hre]
  refine Finset.sum_le_sum fun o' _ => ?_
  have hPf : ∀ k s, ivskPf μ src W κ φ c' i o' f k s = ivskPf μ src W κ φ c i o' f k s := by
    intro k s
    unfold ivskPf
    refine Finset.sum_congr rfl fun ω _ => ?_
    have : ∀ j : Fin m, c' (i.succAbove j) = c (i.succAbove j) :=
      fun j => (hcc _ (Fin.succAbove_ne i j)).symm
    simp only [this]
  simp only [ivskCol_insertNth, hPf, hc, hc']
  refine hLN _ (ivskPf_nonneg μ src W κ φ c i o' f) ?_
  intro k s hs
  unfold ivskPf
  refine Finset.sum_eq_zero fun ω _ => ?_
  split_ifs with h
  · rw [hsupp ω i (by rw [h.2]; exact hs), zero_mul]
  · rfl

/-- **Support-restricted hybrid tensorization.** -/
theorem skrHC_mono {n : ℕ} (μ : ProbDist Ω) (src : Ω → Fin n → S) (W : Bool → DMC S O)
    (κ : Ω → K) (φ : Ω → F) (sup : S → Prop)
    (hsupp : ∀ ω i, ¬ sup (src ω i) → μ.pmf ω = 0)
    (hLN : ∀ P : K → S → ℝ, (∀ k s, 0 ≤ P k s) → (∀ k s, ¬ sup s → P k s = 0) →
      ∑ a, colEnt (fun k => ∑ s, P k s * (W true).trans s a) ≤
        ∑ a, colEnt (fun k => ∑ s, P k s * (W false).trans s a)) :
    ivskHC μ src W κ φ (fun _ => true) ≤ ivskHC μ src W κ φ (fun _ => false) := by
  cases n with
  | zero =>
    have : (fun _ : Fin 0 => true) = (fun _ => false) := funext fun i => Fin.elim0 i
    rw [this]
  | succ m =>
    let cc : ℕ → Fin (m + 1) → Bool := fun k j => decide (j.val < k)
    have hall : ∀ k, ivskHC μ src W κ φ (cc k) ≤ ivskHC μ src W κ φ (cc 0) := by
      intro k
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        refine le_trans ?_ ih
        by_cases hk : k < m + 1
        · refine skrHC_step μ src W κ φ sup hsupp hLN (cc k) (cc (k + 1)) ⟨k, hk⟩ ?_ ?_ ?_
          · simp [cc]
          · simp [cc]
          · intro j hj
            have : j.val ≠ k := fun h => hj (Fin.ext h)
            show decide (j.val < k) = decide (j.val < k + 1)
            rw [decide_eq_decide]
            constructor <;> intro <;> omega
        · have : cc (k + 1) = cc k := by
            funext j
            have := j.isLt
            show decide (j.val < k + 1) = decide (j.val < k)
            rw [decide_eq_decide]
            constructor <;> intro <;> omega
          rw [this]
    have h1 : cc (m + 1) = fun _ => true := by funext j; exact decide_eq_true j.isLt
    have h0 : cc 0 = fun _ => false := by funext j; exact decide_eq_false (Nat.not_lt_zero _)
    have := hall (m + 1)
    rwa [h1, h0] at this

end Hybrid

end InfoTheory.PaperProofs.SecretKeyRankTwoEavesdropper
