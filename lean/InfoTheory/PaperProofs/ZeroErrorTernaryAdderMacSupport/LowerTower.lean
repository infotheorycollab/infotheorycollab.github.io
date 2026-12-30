import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Finset.Sort
import InfoTheory.PaperProofs.ZeroErrorTernaryAdderMacSupport.Defs

/-!
# Adaptive Interval Splitting and Unit-Step Path Tower (Lemma 2 & Theorem 3)

Formalizes Section V of
"Two-Sided Bounds and Small-Blocklength Optima for the Zero-Error Ternary Adder Channel":
- Definition 1 (`UnitStepCode N U`): Unit-Step Path Invariant `𝓤_U`, score polynomial `Q`,
  allowance polynomial `H`, and window operator `win W P`.
- `UnitStepCode.isUD`: every pair satisfying `𝓤_U` is uniquely decodable (`u = u' = 0`).
- `seedUnitStep`: length-1 seed `(A_0, B_0) = ({0, 2}, {0, 1})` satisfying `𝓤_2` with
  `Q = 1 + X`, `H = 1 + X`.
- Lemma 2 (`unitStep_lifting`): inductive unit-step path lifting for any `j ≥ 1`, `U' ≥ 1`
  producing exact polynomials `Q' = win U' (Q^j)` and `H'` matching (8).
- Coordinatewise monotonicity of `win` and the lifting allowance recurrence (`win_mono`,
  `liftAllow_mono`), justifying Stage 4's floor-truncated mantissa lower bound.
- Theorem 3(a) (`adaptive_splitting_6_3`): two-level adaptive interval splitting at `(6, 3)`
  for any `n, T ≥ 1`, yielding a `UnitStepCode (6 * n) T` with exact polynomials
  `Q^(2) = win T ((15 + 20X + 15X^2)^n)` and `H^(2)` matching the DP recurrence (9).
-/

open scoped BigOperators
open InfoTheory Polynomial

namespace InfoTheory.PaperProofs.ZeroErrorTernaryAdderMac

private lemma poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℕ) (r : ℕ) :
    (∑ i ∈ s, f i).coeff r = ∑ i ∈ s, (f i).coeff r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

private lemma poly_eval_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℕ) (x : ℕ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

private lemma list_map_sum_eq_toFinset_sum {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (l : List α) (f : α → β) (hnodup : l.Nodup) :
    ∑ x ∈ l.toFinset, f x = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnodup
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hnodup.1), List.map_cons, List.sum_cons, ih hnodup.2]

/-! ### Definition 1: Unit-Step Path Invariant `𝓤_U` -/

/-- A ternary code pair `(A, B) ⊆ {0, 1, 2}^N × {0, 1, 2}^N` satisfying the Unit-Step Path
    Invariant `𝓤_U` (Definition 1). -/
structure UnitStepCode (N U : ℕ) where
  A : Finset (Fin N → Fin 3)
  B : Finset (Fin N → Fin 3)
  A_nonempty : A.Nonempty
  B_nonempty : B.Nonempty
  q : (Fin N → Fin 3) → ℕ
  al : (Fin N → Fin 3) → ℕ
  path : (Fin N → Fin 3) → ℕ → (Fin N → Fin 3)
  q_lt : ∀ a ∈ A, q a < U
  al_lt : ∀ w ∈ B, al w < U
  path_zero : ∀ w ∈ B, path w 0 = w
  inv : ∀ a ∈ A, ∀ a' ∈ A, ∀ w ∈ B, ∀ w' ∈ B, ∀ u ≤ al w, ∀ u' ≤ al w',
    (∀ i : Fin N, (a i).val + (path w u i).val = (a' i).val + (path w' u' i).val) →
    w = w' ∧ (q a : ℤ) - (q a' : ℤ) = (u' : ℤ) - (u : ℤ) ∧ (u = u' → a = a')

/-- Setting `u = u' = 0` shows every `UnitStepCode` is uniquely decodable. -/
theorem UnitStepCode.isUD {N U : ℕ} (C : UnitStepCode N U) : IsUD 3 N C.A C.B := by
  refine ⟨C.A_nonempty, C.B_nonempty, ?_⟩
  intro a ha a' ha' w hw w' hw' heq
  have heq' : ∀ i : Fin N, (a i).val + (C.path w 0 i).val = (a' i).val + (C.path w' 0 i).val := by
    rw [C.path_zero w hw, C.path_zero w' hw']; exact heq
  obtain ⟨hw_eq, _, ha_eq⟩ := C.inv a ha a' ha' w hw w' hw' 0 (Nat.zero_le _) 0 (Nat.zero_le _) heq'
  exact ⟨ha_eq rfl, hw_eq⟩

/-- Score polynomial `Q(X) = ∑_{r=0}^{U-1} |{a ∈ A : q(a) = r}| X^r`. -/
noncomputable def UnitStepCode.scorePoly {N U : ℕ} (C : UnitStepCode N U) : Polynomial ℕ :=
  ∑ r ∈ Finset.range U, Polynomial.C (C.A.filter (fun a => C.q a = r)).card * Polynomial.X ^ r

/-- Allowance polynomial `H(X) = ∑_{r=0}^{U-1} |{w ∈ B : al(w) = r}| X^r`. -/
noncomputable def UnitStepCode.allowPoly {N U : ℕ} (C : UnitStepCode N U) : Polynomial ℕ :=
  ∑ r ∈ Finset.range U, Polynomial.C (C.B.filter (fun w => C.al w = r)).card * Polynomial.X ^ r

lemma UnitStepCode.scorePoly_coeff {N U : ℕ} (C : UnitStepCode N U) (r : ℕ) :
    C.scorePoly.coeff r = if r < U then (C.A.filter (fun a => C.q a = r)).card else 0 := by
  unfold UnitStepCode.scorePoly
  rw [poly_coeff_sum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

lemma UnitStepCode.allowPoly_coeff {N U : ℕ} (C : UnitStepCode N U) (r : ℕ) :
    C.allowPoly.coeff r = if r < U then (C.B.filter (fun w => C.al w = r)).card else 0 := by
  unfold UnitStepCode.allowPoly
  rw [poly_coeff_sum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

lemma UnitStepCode.scorePoly_eval_one {N U : ℕ} (C : UnitStepCode N U) :
    C.scorePoly.eval 1 = C.A.card := by
  unfold UnitStepCode.scorePoly
  rw [poly_eval_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
  rw [← Finset.card_biUnion]
  · congr 1; ext a; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun ⟨_, _, ha, _⟩ => ha, fun ha => ⟨C.q a, C.q_lt a ha, ha, rfl⟩⟩
  · intro r₁ _ r₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    simp only [Finset.mem_filter] at ha₁ ha₂
    exact hne (ha₁.2.symm.trans ha₂.2)

lemma UnitStepCode.allowPoly_eval_one {N U : ℕ} (C : UnitStepCode N U) :
    C.allowPoly.eval 1 = C.B.card := by
  unfold UnitStepCode.allowPoly
  rw [poly_eval_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]
  rw [← Finset.card_biUnion]
  · congr 1; ext w; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hw, _⟩ => hw, fun hw => ⟨C.al w, C.al_lt w hw, hw, rfl⟩⟩
  · intro r₁ _ r₂ _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_filter] at hw₁ hw₂
    exact hne (hw₁.2.symm.trans hw₂.2)

/-! ### Window operator `win_W(P)` and allowance lifting operator -/

/-- Sum of `W` consecutive coefficients of `P` starting at `L`. -/
def windowSum (W : ℕ) (P : Polynomial ℕ) (L : ℕ) : ℕ :=
  ∑ r ∈ Finset.range W, P.coeff (L + r)

/-- Optimal left endpoint `L` maximizing `windowSum W P L` over `0 ≤ L ≤ P.natDegree`
    (breaking ties by smallest `L`). -/
noncomputable def bestWindowStart (W : ℕ) (P : Polynomial ℕ) : ℕ :=
  (List.range (P.natDegree + 1)).foldl
    (fun best L => if windowSum W P L > windowSum W P best then L else best) 0

/-- Window polynomial `win_W(P) = ∑_{r=0}^{W-1} [X^{L+r}]P · X^r` at `L = bestWindowStart W P`. -/
noncomputable def winPoly (W : ℕ) (P : Polynomial ℕ) : Polynomial ℕ :=
  let L := bestWindowStart W P
  ∑ r ∈ Finset.range W, Polynomial.C (P.coeff (L + r)) * Polynomial.X ^ r

lemma bestWindowStart_ge (W : ℕ) (P : Polynomial ℕ) (L : ℕ) (hL : L ≤ P.natDegree) :
    windowSum W P L ≤ windowSum W P (bestWindowStart W P) := by
  unfold bestWindowStart
  suffices ∀ (xs : List ℕ) (init : ℕ),
      (∀ x ∈ xs, windowSum W P x ≤ windowSum W P
        (xs.foldl (fun best k => if windowSum W P k > windowSum W P best then k else best) init)) ∧
      windowSum W P init ≤ windowSum W P
        (xs.foldl (fun best k => if windowSum W P k > windowSum W P best then k else best) init) by
    exact (this (List.range (P.natDegree + 1)) 0).1 L (List.mem_range.mpr (Nat.lt_succ_of_le hL))
  intro xs
  induction xs with
  | nil => intro init; exact ⟨fun _ h => by simp at h, le_rfl⟩
  | cons a rest ih =>
    intro init
    simp only [List.foldl_cons]
    set init' := if windowSum W P a > windowSum W P init then a else init
    have hinit : windowSum W P init ≤ windowSum W P init' := by
      dsimp [init']; split_ifs <;> omega
    have ha : windowSum W P a ≤ windowSum W P init' := by
      dsimp [init']; split_ifs <;> omega
    obtain ⟨hrest, hfold⟩ := ih init'
    refine ⟨?_, hinit.trans hfold⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha.trans hfold
    · exact hrest x hx'

lemma winPoly_eval_one (W : ℕ) (P : Polynomial ℕ) :
    (winPoly W P).eval 1 = windowSum W P (bestWindowStart W P) := by
  unfold winPoly windowSum
  rw [poly_eval_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]

/-- Coordinatewise monotonicity of `winPoly` at `X = 1` (for Stage 4 floor-truncated mantissas). -/
theorem winPoly_eval_one_mono {W : ℕ} {P Q : Polynomial ℕ} (hPQ : ∀ i, P.coeff i ≤ Q.coeff i) :
    (winPoly W P).eval 1 ≤ (winPoly W Q).eval 1 := by
  rw [winPoly_eval_one, winPoly_eval_one]
  set L := bestWindowStart W P
  by_cases hL : L ≤ Q.natDegree
  · calc windowSum W P L ≤ windowSum W Q L :=
          Finset.sum_le_sum (fun r _ => hPQ (L + r))
      _ ≤ windowSum W Q (bestWindowStart W Q) := bestWindowStart_ge W Q L hL
  · -- If L > Q.natDegree, then windowSum W Q L = 0, so windowSum W P L ≤ 0
    have hzero : windowSum W Q L = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hP0 : windowSum W P L ≤ windowSum W Q L :=
      Finset.sum_le_sum (fun r _ => hPQ (L + r))
    omega

/-- Allowance-lifting polynomial operator `liftAllow U' P` from Lemma 2 (equation (8)). -/
noncomputable def liftAllow (U' : ℕ) (P : Polynomial ℕ) : Polynomial ℕ :=
  ∑ r ∈ Finset.range U',
    Polynomial.C (
      (∑ i ∈ Finset.range (P.natDegree + 1), if i % U' = r then P.coeff i else 0) +
      (if r = 0 then ∑ i ∈ Finset.range (P.natDegree + 1), (i / U') * P.coeff i else 0)
    ) * Polynomial.X ^ r

lemma liftAllow_coeff (U' : ℕ) (P : Polynomial ℕ) (r : ℕ) (hr : r < U') :
    (liftAllow U' P).coeff r =
      (∑ i ∈ Finset.range (P.natDegree + 1), if i % U' = r then P.coeff i else 0) +
      (if r = 0 then ∑ i ∈ Finset.range (P.natDegree + 1), (i / U') * P.coeff i else 0) := by
  unfold liftAllow
  rw [poly_coeff_sum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp [hr]

/-- Coordinatewise monotonicity of `liftAllow` (for Stage 4 floor-truncated mantissas). -/
theorem liftAllow_coeff_mono {U' : ℕ} {P Q : Polynomial ℕ} (hPQ : ∀ i, P.coeff i ≤ Q.coeff i)
    (r : ℕ) : (liftAllow U' P).coeff r ≤ (liftAllow U' Q).coeff r := by
  by_cases hr : r < U'
  · rw [liftAllow_coeff U' P r hr, liftAllow_coeff U' Q r hr]
    let M := max P.natDegree Q.natDegree + 1
    have hsum_ext : ∀ (R : Polynomial ℕ) (hR : R.natDegree + 1 ≤ M) (f : ℕ → ℕ → ℕ), (∀ i, f i 0 = 0) →
        ∑ i ∈ Finset.range (R.natDegree + 1), f i (R.coeff i) =
        ∑ i ∈ Finset.range M, f i (R.coeff i) := by
      intro R hR f hf0
      apply Finset.sum_subset (Finset.range_mono hR)
      intro i _ hi
      rw [Finset.mem_range] at hi
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), hf0]
    apply Nat.add_le_add
    · rw [hsum_ext P (by omega) (fun i c => if i % U' = r then c else 0) (fun i => by split_ifs <;> rfl),
          hsum_ext Q (by omega) (fun i c => if i % U' = r then c else 0) (fun i => by split_ifs <;> rfl)]
      exact Finset.sum_le_sum (fun i _ => by split_ifs; exact hPQ i; exact le_rfl)
    · split_ifs
      · rw [hsum_ext P (by omega) (fun i c => (i / U') * c) (fun i => Nat.mul_zero _),
            hsum_ext Q (by omega) (fun i c => (i / U') * c) (fun i => Nat.mul_zero _)]
        exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (hPQ i))
      · exact le_rfl
  · have h0 : (liftAllow U' P).coeff r = 0 := by
      unfold liftAllow
      rw [poly_coeff_sum]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      simp [hr]
    rw [h0]; exact Nat.zero_le _

/-! ### Canonical coordinate-by-coordinate unit-step path -/

/-- Prefix sum `∑_{k < c} al k`. -/
def prefSum {j : ℕ} (al : Fin j → ℕ) (c : Fin j) : ℕ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin j => k < c), al k

/-- Canonical coordinate-by-coordinate unit-step path from `0` to `al` at step `ℓ`. -/
def canonPath {j : ℕ} (al : Fin j → ℕ) (ℓ : ℕ) (c : Fin j) : ℕ :=
  min (al c) (ℓ - prefSum al c)

lemma canonPath_le {j : ℕ} (al : Fin j → ℕ) (ℓ : ℕ) (c : Fin j) :
    canonPath al ℓ c ≤ al c := min_le_left _ _

lemma canonPath_zero {j : ℕ} (al : Fin j → ℕ) (c : Fin j) :
    canonPath al 0 c = 0 := by simp [canonPath]

/-- The coordinate sum of `canonPath al ℓ` is exactly `ℓ` whenever `ℓ ≤ ∑ c, al c`. -/
lemma sum_canonPath {j : ℕ} (al : Fin j → ℕ) {ℓ : ℕ} (hℓ : ℓ ≤ ∑ c : Fin j, al c) :
    ∑ c : Fin j, canonPath al ℓ c = ℓ := by
  induction j with
  | zero => simp at hℓ; simp [hℓ]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc] at hℓ ⊢
    set pref_last : ℕ := ∑ k : Fin m, al k.castSucc
    have hpref_cast : ∀ k : Fin m, prefSum al k.castSucc = prefSum (fun i : Fin m => al i.castSucc) k := by
      intro k
      unfold prefSum
      apply Finset.sum_bij (fun (i : Fin (m + 1)) (hi : i ∈ _) =>
        (⟨i.val, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hi
          omega⟩ : Fin m))
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hi ⊢
        exact hi
      · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i hi
        refine ⟨i.castSucc, ?_, by ext; rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hi ⊢
        exact hi
      · intro i _; rfl
    have hpref_last : prefSum al (Fin.last m) = pref_last := by
      unfold prefSum pref_last
      apply Finset.sum_bij (fun (i : Fin (m + 1)) (hi : i ∈ _) =>
        (⟨i.val, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_last] at hi
          exact hi⟩ : Fin m))
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro i _
        refine ⟨i.castSucc, ?_, by ext; rfl⟩
        simp [Fin.lt_def]
      · intro i _; rfl
    by_cases hle : ℓ ≤ pref_last
    · have hlast : canonPath al ℓ (Fin.last m) = 0 := by
        unfold canonPath; rw [hpref_last]; omega
      rw [hlast, add_zero]
      have hcongr : ∑ k : Fin m, canonPath al ℓ k.castSucc =
          ∑ k : Fin m, canonPath (fun i : Fin m => al i.castSucc) ℓ k :=
        Finset.sum_congr rfl (fun k _ => by unfold canonPath; rw [hpref_cast k])
      rw [hcongr]
      exact ih (fun i => al i.castSucc) hle
    · have hge : pref_last ≤ ℓ := by omega
      have hlast : canonPath al ℓ (Fin.last m) = ℓ - pref_last := by
        unfold canonPath; rw [hpref_last]; exact min_eq_right (by dsimp [pref_last] at *; omega)
      have hfirst : ∀ k : Fin m, canonPath al ℓ k.castSucc = al k.castSucc := by
        intro k
        unfold canonPath
        rw [hpref_cast k]
        -- prefSum (al ∘ castSucc) k + al k.castSucc ≤ pref_last ≤ ℓ
        have hle_sum : prefSum (fun i : Fin m => al i.castSucc) k + al k.castSucc ≤ pref_last := by
          unfold prefSum pref_last
          have hsub : insert k (Finset.univ.filter (fun i : Fin m => i < k)) ⊆ Finset.univ :=
            Finset.subset_univ _
          have hnotmem : k ∉ Finset.univ.filter (fun i : Fin m => i < k) := by simp
          have hsum_ins := Finset.sum_insert (f := fun i : Fin m => al i.castSucc) hnotmem
          have hle2 := Finset.sum_le_sum_of_subset (f := fun i : Fin m => al i.castSucc) hsub
          change (∑ i ∈ Finset.univ.filter (fun i : Fin m => i < k), al i.castSucc) + al k.castSucc ≤
            ∑ i : Fin m, al i.castSucc
          omega
        omega
      rw [Finset.sum_congr rfl (fun k _ => hfirst k), hlast]
      change pref_last + (ℓ - pref_last) = ℓ
      omega

/-! ### Length-1 seed `(A_0, B_0) = ({0, 2}, {0, 1})` satisfying `𝓤_2` -/

/-- Length-1 seed `({0, 2}, {0, 1})` satisfying `𝓤_2` with `Q(X) = 1 + X`, `H(X) = 1 + X`. -/
def seedUnitStep : UnitStepCode 1 2 where
  A := {fun _ => 0, fun _ => 2}
  B := {fun _ => 0, fun _ => 1}
  A_nonempty := ⟨fun _ => 0, by simp⟩
  B_nonempty := ⟨fun _ => 0, by simp⟩
  q := fun a => (a 0).val / 2
  al := fun w => if (w 0).val = 0 then 1 else 0
  path := fun w u => if u = 0 then w else (fun _ => 2)
  q_lt := by
    intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> decide
  al_lt := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> decide
  path_zero := fun w _ => rfl
  inv := by
    intro a ha a' ha' w hw w' hw' u hu u' hu' heq
    have h0 := heq 0
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha ha' hw hw'
    rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl <;>
      rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl <;>
      dsimp at hu hu' h0 <;> interval_cases u <;> interval_cases u' <;>
      simp_all <;> try omega
    all_goals first | decide | exact ⟨rfl, by omega, fun _ => rfl⟩

/-! ### Helper: polynomial power coefficient counts tuples with given sum -/

lemma poly_pow_coeff_eq_card {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → ℕ) (U : ℕ) (hf : ∀ x ∈ S, f x < U) (j : ℕ) (s : ℕ) :
    ((∑ r ∈ Finset.range U, Polynomial.C (S.filter (fun x => f x = r)).card * Polynomial.X ^ r) ^ j).coeff s =
      ((Fintype.piFinset (fun _ : Fin j => S)).filter (fun t => ∑ c : Fin j, f (t c) = s)).card := by
  induction j generalizing s with
  | zero =>
    simp only [pow_zero, Polynomial.coeff_one]
    have huniv : Fintype.piFinset (fun _ : Fin 0 => S) = {Fin.elim0} := by
      ext t
      have ht : t = Fin.elim0 := funext (fun i => i.elim0)
      subst ht
      simp only [Fintype.mem_piFinset, Finset.mem_singleton, iff_true]
      intro i; exact i.elim0
    rw [huniv]
    by_cases hs : s = 0 <;> simp [hs, eq_comm]
  | succ m ih =>
    set P : Polynomial ℕ :=
      ∑ r ∈ Finset.range U, Polynomial.C (S.filter (fun x => f x = r)).card * Polynomial.X ^ r
    rw [pow_succ, Polynomial.coeff_mul]
    -- Rewrite RHS by splitting off the last coordinate `Fin.last m`
    let e : (Fin (m + 1) → α) ≃ (Fin m → α) × α :=
      { toFun := fun t => (fun i => t i.castSucc, t (Fin.last m))
        invFun := fun p => Fin.snoc (α := fun _ => α) p.1 p.2
        left_inv := fun t => Fin.snoc_init_self t
        right_inv := fun ⟨t, x⟩ => Prod.ext (by funext i; simp) (by simp) }
    have hcard_eq :
        ((Fintype.piFinset (fun _ : Fin (m + 1) => S)).filter (fun t => ∑ c : Fin (m + 1), f (t c) = s)).card =
        ∑ ab ∈ Finset.antidiagonal s,
          ((Fintype.piFinset (fun _ : Fin m => S)).filter (fun t => ∑ c : Fin m, f (t c) = ab.1)).card *
          (S.filter (fun x => f x = ab.2)).card := by
      have h1 :
          ((Fintype.piFinset (fun _ : Fin (m + 1) => S)).filter (fun t => ∑ c : Fin (m + 1), f (t c) = s)).card =
          (((Fintype.piFinset (fun _ : Fin m => S)) ×ˢ S).filter
            (fun p => (∑ c : Fin m, f (p.1 c)) + f p.2 = s)).card := by
        apply Finset.card_bij (fun t _ => e t)
        · intro t ht
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_product] at ht ⊢
          refine ⟨⟨fun i => ht.1 i.castSucc, ht.1 (Fin.last m)⟩, ?_⟩
          have hsum := ht.2
          rw [Fin.sum_univ_castSucc] at hsum
          exact hsum
        · intro t₁ _ t₂ _ h; exact e.injective h
        · intro p hp
          refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
          simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_product] at hp ⊢
          refine ⟨fun i => ?_, ?_⟩
          · refine Fin.lastCases ?_ ?_ i
            · change Fin.snoc (α := fun _ => α) p.1 p.2 (Fin.last m) ∈ S
              rw [Fin.snoc_last]; exact hp.1.2
            · intro k
              change Fin.snoc (α := fun _ => α) p.1 p.2 k.castSucc ∈ S
              rw [Fin.snoc_castSucc]; exact hp.1.1 k
          · rw [Fin.sum_univ_castSucc]
            change (∑ i : Fin m, f (Fin.snoc (α := fun _ => α) p.1 p.2 i.castSucc)) +
              f (Fin.snoc (α := fun _ => α) p.1 p.2 (Fin.last m)) = s
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            exact hp.2
      rw [h1]
      -- Partition by `ab ∈ antidiagonal s`
      have hbi :
          ((Fintype.piFinset (fun _ : Fin m => S)) ×ˢ S).filter
            (fun p => (∑ c : Fin m, f (p.1 c)) + f p.2 = s) =
          (Finset.antidiagonal s).biUnion (fun ab =>
            ((Fintype.piFinset (fun _ : Fin m => S)).filter (fun t => ∑ c : Fin m, f (t c) = ab.1)) ×ˢ
            (S.filter (fun x => f x = ab.2))) := by
        ext ⟨t, x⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
          Finset.mem_antidiagonal]
        constructor
        · rintro ⟨⟨ht, hx⟩, hsum⟩
          exact ⟨(∑ c, f (t c), f x), hsum, ⟨ht, rfl⟩, ⟨hx, rfl⟩⟩
        · rintro ⟨⟨a, b⟩, hab, ⟨ht, h1⟩, ⟨hx, h2⟩⟩
          exact ⟨⟨ht, hx⟩, by omega⟩
      rw [hbi, Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro ab _
        rw [Finset.card_product]
      · intro ab₁ _ ab₂ _ hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro ⟨t, x⟩ h₁ h₂
        simp only [Finset.mem_product, Finset.mem_filter] at h₁ h₂
        apply hne
        exact Prod.ext (h₁.1.2.symm.trans h₂.1.2) (h₁.2.2.symm.trans h₂.2.2)
    rw [hcard_eq]
    apply Finset.sum_congr rfl
    intro ab _
    rw [ih ab.1]
    congr 1
    -- P.coeff ab.2 = (S.filter (f x = ab.2)).card
    have hPc : P.coeff ab.2 = if ab.2 < U then (S.filter (fun x => f x = ab.2)).card else 0 := by
      unfold P
      rw [poly_coeff_sum]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      simp
    rw [hPc]
    split_ifs with hlt
    · rfl
    · symm; apply Finset.card_eq_zero.mpr
      rw [Finset.filter_eq_empty_iff]
      intro x hx hfx
      have := hf x hx
      omega

/-! ### Lemma 2: Inductive unit-step path lifting -/

/-- Lemma 2 (`lem:lifting`): Inductive unit-step path lifting.
    Given a `UnitStepCode N U` and integers `j ≥ 1`, `U' ≥ 1`, constructs a
    `UnitStepCode (j * N) U'` with exact score polynomial `winPoly U' (Q^j)` and
    exact allowance polynomial `liftAllow U' (H^j)`. -/
theorem unitStep_lifting {N U : ℕ} (C : UnitStepCode N U) {j U' : ℕ}
    (hj : 1 ≤ j) (hU' : 1 ≤ U') :
    ∃ C' : UnitStepCode (j * N) U',
      C'.scorePoly = winPoly U' (C.scorePoly ^ j) ∧
      C'.allowPoly = liftAllow U' (C.allowPoly ^ j) := by
  classical
  let e : Fin (j * N) ≃ Fin j × Fin N := finProdFinEquiv.symm
  let pack : (Fin j → (Fin N → Fin 3)) → (Fin (j * N) → Fin 3) :=
    fun f k => f (e k).1 (e k).2
  let unpack : (Fin (j * N) → Fin 3) → (Fin j → (Fin N → Fin 3)) :=
    fun w c i => w (e.symm (c, i))
  have hpack_unpack : ∀ w, pack (unpack w) = w := by
    intro w; funext k; simp [pack, unpack]
  have hunpack_pack : ∀ f, unpack (pack f) = f := by
    intro f; funext c i; simp [pack, unpack]
  have hpack_inj : Function.Injective pack := Function.LeftInverse.injective hunpack_pack

  -- Score window left endpoint L
  let L := bestWindowStart U' (C.scorePoly ^ j)
  let A_tup := (Fintype.piFinset (fun _ : Fin j => C.A)).filter
    (fun t => L ≤ ∑ c : Fin j, C.q (t c) ∧ ∑ c : Fin j, C.q (t c) < L + U')
  let A' : Finset (Fin (j * N) → Fin 3) := A_tup.image pack

  -- Verify A' is nonempty (since C.A is nonempty, scorePoly^j has positive sum so best window is > 0)
  have hA'_nonempty : A'.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := C.A_nonempty
    let t₀ : Fin j → (Fin N → Fin 3) := fun _ => a₀
    let s₀ : ℕ := ∑ c : Fin j, C.q (t₀ c)
    have hcoeff_pos : 0 < (C.scorePoly ^ j).coeff s₀ := by
      rw [UnitStepCode.scorePoly, poly_pow_coeff_eq_card C.A C.q U C.q_lt j s₀]
      exact Finset.card_pos.mpr ⟨t₀, Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr (fun _ => ha₀), rfl⟩⟩
    have hs₀_le : s₀ ≤ (C.scorePoly ^ j).natDegree :=
      Polynomial.le_natDegree_of_ne_zero (Nat.ne_of_gt hcoeff_pos)
    have hwin_pos : 0 < windowSum U' (C.scorePoly ^ j) L := by
      have h1 : (C.scorePoly ^ j).coeff s₀ ≤ windowSum U' (C.scorePoly ^ j) s₀ := by
        unfold windowSum
        exact Finset.single_le_sum (f := fun r => (C.scorePoly ^ j).coeff (s₀ + r))
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hU')
      exact lt_of_lt_of_le (lt_of_lt_of_le hcoeff_pos h1)
        (bestWindowStart_ge U' (C.scorePoly ^ j) s₀ hs₀_le)
    -- Some r < U' has (scorePoly^j).coeff (L + r) > 0
    obtain ⟨r, hr, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hwin_pos)
    rw [Finset.mem_range] at hr
    rw [UnitStepCode.scorePoly, poly_pow_coeff_eq_card C.A C.q U C.q_lt j (L + r)] at hpos
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)
    rw [Finset.mem_filter] at ht
    exact ⟨pack t, Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht.1, by omega, by omega⟩, rfl⟩⟩

  -- Canonical path word for a tuple `w_tup ∈ B^j` at step `ℓ`
  let pathWord (w_tup : Fin j → (Fin N → Fin 3)) (ℓ : ℕ) : Fin (j * N) → Fin 3 :=
    pack (fun c => C.path (w_tup c) (canonPath (fun c => C.al (w_tup c)) ℓ c))

  -- Distinctness of pathWord across tuples and valid path indices
  have hpathWord_inj :
      ∀ w₁ ∈ Fintype.piFinset (fun _ : Fin j => C.B),
      ∀ w₂ ∈ Fintype.piFinset (fun _ : Fin j => C.B),
      ∀ ℓ₁ ≤ ∑ c : Fin j, C.al (w₁ c),
      ∀ ℓ₂ ≤ ∑ c : Fin j, C.al (w₂ c),
      pathWord w₁ ℓ₁ = pathWord w₂ ℓ₂ → w₁ = w₂ ∧ ℓ₁ = ℓ₂ := by
    intro w₁ hw₁ w₂ hw₂ ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
    rw [Fintype.mem_piFinset] at hw₁ hw₂
    obtain ⟨a₀, ha₀⟩ := C.A_nonempty
    have hcoord : ∀ c : Fin j, w₁ c = w₂ c ∧
        canonPath (fun c => C.al (w₁ c)) ℓ₁ c = canonPath (fun c => C.al (w₂ c)) ℓ₂ c := by
      intro c
      have hpw : C.path (w₁ c) (canonPath (fun c => C.al (w₁ c)) ℓ₁ c) =
          C.path (w₂ c) (canonPath (fun c => C.al (w₂ c)) ℓ₂ c) := by
        have h1 := congrArg unpack heq
        simpa [unpack, pack, pathWord] using congr_fun h1 c
      have hinv := C.inv a₀ ha₀ a₀ ha₀ (w₁ c) (hw₁ c) (w₂ c) (hw₂ c)
        (canonPath (fun c => C.al (w₁ c)) ℓ₁ c) (canonPath_le _ _ _)
        (canonPath (fun c => C.al (w₂ c)) ℓ₂ c) (canonPath_le _ _ _)
        (fun i => by rw [hpw])
      exact ⟨hinv.1, by omega⟩
    have hw_eq : w₁ = w₂ := funext (fun c => (hcoord c).1)
    subst hw_eq
    have hℓ_eq : ℓ₁ = ℓ₂ := by
      rw [← sum_canonPath (fun c => C.al (w₁ c)) hℓ₁,
          ← sum_canonPath (fun c => C.al (w₁ c)) hℓ₂]
      exact Finset.sum_congr rfl (fun c _ => (hcoord c).2)
    exact ⟨rfl, hℓ_eq⟩

  -- Emit pairs `(w_tup, k)` for `0 ≤ k ≤ (∑ c, al (w_tup c)) / U'`:
  -- `k < S / U'` gives singleton base word `pathWord w_tup (k * U')` with allowance `0`;
  -- `k = S / U'` gives terminal base word `pathWord w_tup (k * U')` with allowance `S % U'`.
  let S_of (w_tup : Fin j → (Fin N → Fin 3)) : ℕ := ∑ c : Fin j, C.al (w_tup c)
  let B_idx : Finset ((Fin j → (Fin N → Fin 3)) × ℕ) :=
    (Fintype.piFinset (fun _ : Fin j => C.B)).sigma (fun w_tup => Finset.range (S_of w_tup / U' + 1))
      |>.map ⟨fun p => (p.1, p.2), fun _ _ h => Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))⟩
  let emitWord (p : (Fin j → (Fin N → Fin 3)) × ℕ) : Fin (j * N) → Fin 3 :=
    pathWord p.1 (p.2 * U')
  let emitAl (p : (Fin j → (Fin N → Fin 3)) × ℕ) : ℕ :=
    if p.2 < S_of p.1 / U' then 0 else S_of p.1 % U'

  have hemit_inj : Set.InjOn emitWord (B_idx : Set _) := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [B_idx, Finset.mem_coe, Finset.mem_map, Finset.mem_sigma,
      Finset.mem_range, Function.Embedding.coeFn_mk] at hp₁ hp₂
    rcases hp₁ with ⟨⟨w₁, k₁⟩, ⟨hw₁, hk₁⟩, rfl⟩
    rcases hp₂ with ⟨⟨w₂, k₂⟩, ⟨hw₂, hk₂⟩, rfl⟩
    have hle₁ : k₁ * U' ≤ S_of w₁ := by
      have : k₁ ≤ S_of w₁ / U' := Nat.lt_succ_iff.mp hk₁
      exact (Nat.mul_le_mul_right U' this).trans (Nat.div_mul_le_self _ _)
    have hle₂ : k₂ * U' ≤ S_of w₂ := by
      have : k₂ ≤ S_of w₂ / U' := Nat.lt_succ_iff.mp hk₂
      exact (Nat.mul_le_mul_right U' this).trans (Nat.div_mul_le_self _ _)
    obtain ⟨hw_eq, hk_eq⟩ := hpathWord_inj w₁ hw₁ w₂ hw₂ (k₁ * U') hle₁ (k₂ * U') hle₂ heq
    have hk : k₁ = k₂ := Nat.eq_of_mul_eq_mul_right hU' hk_eq
    exact Prod.ext hw_eq hk

  let B' : Finset (Fin (j * N) → Fin 3) := B_idx.image emitWord
  have hB'_nonempty : B'.Nonempty := by
    obtain ⟨w₀, hw₀⟩ := C.B_nonempty
    refine ⟨emitWord (fun _ => w₀, 0), Finset.mem_image.mpr ⟨(fun _ => w₀, 0), ?_, rfl⟩⟩
    simp only [B_idx, Finset.mem_map, Finset.mem_sigma, Finset.mem_range,
      Fintype.mem_piFinset, Function.Embedding.coeFn_mk]
    exact ⟨⟨fun _ => w₀, 0⟩, ⟨fun _ => hw₀, Nat.zero_lt_succ _⟩, rfl⟩

  -- Inverse decoding from `w ∈ B'` to its unique `p ∈ B_idx`
  let decodeB (w : Fin (j * N) → Fin 3) : (Fin j → (Fin N → Fin 3)) × ℕ :=
    if h : ∃ p ∈ B_idx, emitWord p = w then h.choose else (fun _ => fun _ => 0, 0)

  have hdecodeB_spec : ∀ p ∈ B_idx, decodeB (emitWord p) = p := by
    intro p hp
    have hex : ∃ p' ∈ B_idx, emitWord p' = emitWord p := ⟨p, hp, rfl⟩
    dsimp [decodeB]
    rw [dif_pos hex]
    exact hemit_inj hex.choose_spec.1 hp hex.choose_spec.2

  -- Construct the lifted UnitStepCode
  let C' : UnitStepCode (j * N) U' :=
    { A := A'
      B := B'
      A_nonempty := hA'_nonempty
      B_nonempty := hB'_nonempty
      q := fun a => (∑ c : Fin j, C.q (unpack a c)) - L
      al := fun w => emitAl (decodeB w)
      path := fun w u => pathWord (decodeB w).1 ((decodeB w).2 * U' + u)
      q_lt := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨t, ht, rfl⟩
        rw [hunpack_pack]
        rw [Finset.mem_filter] at ht
        omega
      al_lt := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨p, hp, rfl⟩
        rw [hdecodeB_spec p hp]
        dsimp [emitAl]
        split_ifs
        · exact hU'
        · exact Nat.mod_lt _ hU'
      path_zero := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨p, hp, rfl⟩
        rw [hdecodeB_spec p hp, add_zero]
      inv := by
        intro a ha a' ha' w hw w' hw' u hu u' hu' heq
        rcases Finset.mem_image.mp ha with ⟨ta, hta, rfl⟩
        rcases Finset.mem_image.mp ha' with ⟨ta', hta', rfl⟩
        rcases Finset.mem_image.mp hw with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.mp hw' with ⟨p', hp', rfl⟩
        rw [hdecodeB_spec p hp] at hu heq
        rw [hdecodeB_spec p' hp'] at hu' heq
        rw [hunpack_pack, hunpack_pack]
        simp only [A_tup, Finset.mem_filter, Fintype.mem_piFinset] at hta hta'
        have hp_mem := hp; have hp'_mem := hp'
        simp only [B_idx, Finset.mem_map, Finset.mem_sigma, Finset.mem_range,
          Fintype.mem_piFinset, Function.Embedding.coeFn_mk] at hp_mem hp'_mem
        rcases hp_mem with ⟨⟨wb, kb⟩, ⟨hwb, hkb⟩, hp_eq⟩
        rcases hp'_mem with ⟨⟨wb', kb'⟩, ⟨hwb', hkb'⟩, hp'_eq⟩
        have hpe : (wb, kb) = p := hp_eq
        have hp'e : (wb', kb') = p' := hp'_eq
        subst hpe; subst hp'e
        dsimp [emitAl] at hu hu'
        -- Path indices ℓ = kb * U' + u and ℓ' = kb' * U' + u' are ≤ S_of wb, S_of wb'
        have hℓ_le : kb * U' + u ≤ S_of wb := by
          split_ifs at hu with hlt
          · have : u = 0 := Nat.le_zero.mp hu
            subst this; rw [add_zero]
            exact (Nat.mul_le_mul_right U' (Nat.le_of_lt hlt)).trans (Nat.div_mul_le_self _ _)
          · have hkeq : kb = S_of wb / U' := by
              have : kb < S_of wb / U' + 1 := hkb; omega
            rw [hkeq]
            have hdiv := Nat.div_add_mod' (S_of wb) U'
            omega
        have hℓ'_le : kb' * U' + u' ≤ S_of wb' := by
          split_ifs at hu' with hlt
          · have : u' = 0 := Nat.le_zero.mp hu'
            subst this; rw [add_zero]
            exact (Nat.mul_le_mul_right U' (Nat.le_of_lt hlt)).trans (Nat.div_mul_le_self _ _)
          · have hkeq : kb' = S_of wb' / U' := by
              have : kb' < S_of wb' / U' + 1 := hkb'; omega
            rw [hkeq]
            have hdiv := Nat.div_add_mod' (S_of wb') U'
            omega
        -- Apply C.inv independently to every block c : Fin j
        have hblock : ∀ c : Fin j,
            wb c = wb' c ∧
            (C.q (ta c) : ℤ) - (C.q (ta' c) : ℤ) =
              (canonPath (fun c => C.al (wb' c)) (kb' * U' + u') c : ℤ) -
              (canonPath (fun c => C.al (wb c)) (kb * U' + u) c : ℤ) ∧
            (canonPath (fun c => C.al (wb c)) (kb * U' + u) c =
             canonPath (fun c => C.al (wb' c)) (kb' * U' + u') c → ta c = ta' c) := by
          intro c
          exact C.inv (ta c) (hta.1 c) (ta' c) (hta'.1 c) (wb c) (hwb c) (wb' c) (hwb' c)
            (canonPath (fun c => C.al (wb c)) (kb * U' + u) c) (canonPath_le _ _ _)
            (canonPath (fun c => C.al (wb' c)) (kb' * U' + u') c) (canonPath_le _ _ _)
            (fun i => by
              have hci := heq (e.symm (c, i))
              dsimp only [pack, pathWord] at hci
              simp only [Equiv.apply_symm_apply] at hci
              exact hci)
        have hwb_eq : wb = wb' := funext (fun c => (hblock c).1)
        subst hwb_eq
        -- Sum the score differences over c : Fin j
        have hsum_diff :
            (∑ c : Fin j, (C.q (ta c) : ℤ)) - (∑ c : Fin j, (C.q (ta' c) : ℤ)) =
            ((kb' * U' + u' : ℕ) : ℤ) - ((kb * U' + u : ℕ) : ℤ) := by
          have h1 : ∑ c : Fin j, ((C.q (ta c) : ℤ) - (C.q (ta' c) : ℤ)) =
              ∑ c : Fin j, ((canonPath (fun c => C.al (wb c)) (kb' * U' + u') c : ℤ) -
                            (canonPath (fun c => C.al (wb c)) (kb * U' + u) c : ℤ)) :=
            Finset.sum_congr rfl (fun c _ => (hblock c).2.1)
          simp only [Finset.sum_sub_distrib] at h1
          have hs1 := sum_canonPath (fun c => C.al (wb c)) hℓ_le
          have hs2 := sum_canonPath (fun c => C.al (wb c)) hℓ'_le
          have hs1' : ∑ c : Fin j, (canonPath (fun c => C.al (wb c)) (kb * U' + u) c : ℤ) =
              ((kb * U' + u : ℕ) : ℤ) := by exact_mod_cast hs1
          have hs2' : ∑ c : Fin j, (canonPath (fun c => C.al (wb c)) (kb' * U' + u') c : ℤ) =
              ((kb' * U' + u' : ℕ) : ℤ) := by exact_mod_cast hs2
          rw [hs1', hs2'] at h1
          exact h1
        -- Since |q'(a) - q'(a')| < U', we have |ℓ' - ℓ| < U', forcing kb = kb'!
        have hq_range : (-(U' : ℤ)) < ((kb' * U' + u' : ℕ) : ℤ) - ((kb * U' + u : ℕ) : ℤ) ∧
            ((kb' * U' + u' : ℕ) : ℤ) - ((kb * U' + u : ℕ) : ℤ) < (U' : ℤ) := by
          have hta_lo := hta.2.1; have hta_hi := hta.2.2
          have hta'_lo := hta'.2.1; have hta'_hi := hta'.2.2
          have hsum_ta : (∑ c : Fin j, (C.q (ta c) : ℤ)) = ((∑ c : Fin j, C.q (ta c) : ℕ) : ℤ) := by
            push_cast; rfl
          have hsum_ta' : (∑ c : Fin j, (C.q (ta' c) : ℤ)) = ((∑ c : Fin j, C.q (ta' c) : ℕ) : ℤ) := by
            push_cast; rfl
          rw [hsum_ta, hsum_ta'] at hsum_diff
          omega
        have hu_lt : u < U' := by
          split_ifs at hu <;> [omega; exact lt_of_le_of_lt hu (Nat.mod_lt _ hU')]
        have hu'_lt : u' < U' := by
          split_ifs at hu' <;> [omega; exact lt_of_le_of_lt hu' (Nat.mod_lt _ hU')]
        have hkb_eq : kb = kb' := by
          have hkb_le : kb ≤ S_of wb / U' := Nat.lt_succ_iff.mp hkb
          have hkb'_le : kb' ≤ S_of wb / U' := Nat.lt_succ_iff.mp hkb'
          rcases lt_trichotomy kb kb' with hlt | heq_k | hgt
          · have hu0 : u = 0 := by
              have hlt' : kb < S_of wb / U' := lt_of_lt_of_le hlt hkb'_le
              rw [if_pos hlt'] at hu; omega
            have hstep : (kb + 1) * U' ≤ kb' * U' := Nat.mul_le_mul_right U' hlt
            push_cast at hq_range
            nlinarith
          · exact heq_k
          · have hu'0 : u' = 0 := by
              have hlt' : kb' < S_of wb / U' := lt_of_lt_of_le hgt hkb_le
              rw [if_pos hlt'] at hu'; omega
            have hstep : (kb' + 1) * U' ≤ kb * U' := Nat.mul_le_mul_right U' hgt
            push_cast at hq_range
            nlinarith
        subst hkb_eq
        refine ⟨rfl, ?_, ?_⟩
        · have hsum_ta : (∑ c : Fin j, (C.q (ta c) : ℤ)) = ((∑ c : Fin j, C.q (ta c) : ℕ) : ℤ) := by
            push_cast; rfl
          have hsum_ta' : (∑ c : Fin j, (C.q (ta' c) : ℤ)) = ((∑ c : Fin j, C.q (ta' c) : ℕ) : ℤ) := by
            push_cast; rfl
          rw [hsum_ta, hsum_ta'] at hsum_diff
          have hta_lo := hta.2.1; have hta'_lo := hta'.2.1
          push_cast at hsum_diff ⊢
          omega
        · intro hu_eq
          subst hu_eq
          congr 1
          funext c
          exact (hblock c).2.2 rfl }

  refine ⟨C', ?_, ?_⟩
  · -- Verify C'.scorePoly = winPoly U' (C.scorePoly ^ j)
    ext r
    rw [UnitStepCode.scorePoly_coeff]
    unfold winPoly
    rw [poly_coeff_sum]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range]
    split_ifs with hr
    · have hcoeff : (C.scorePoly ^ j).coeff (bestWindowStart U' (C.scorePoly ^ j) + r) =
          ((Fintype.piFinset (fun _ : Fin j => C.A)).filter
            (fun t => ∑ c : Fin j, C.q (t c) = bestWindowStart U' (C.scorePoly ^ j) + r)).card := by
        rw [UnitStepCode.scorePoly]
        exact poly_pow_coeff_eq_card C.A C.q U C.q_lt j (bestWindowStart U' (C.scorePoly ^ j) + r)
      rw [hcoeff]
      -- Bijection between `A'.filter (q' = r)` and `piFinset.filter (sum q = L + r)`
      apply Finset.card_bij (fun a _ => unpack a)
      · intro a ha
        simp only [C', A', A_tup, Finset.mem_filter, Finset.mem_image] at ha
        rcases ha with ⟨⟨t, ⟨ht, hlo, hhi⟩, rfl⟩, hq⟩
        rw [hunpack_pack] at hq ⊢
        exact Finset.mem_filter.mpr ⟨ht, by omega⟩
      · intro a₁ _ a₂ _ h
        rw [← hpack_unpack a₁, ← hpack_unpack a₂, h]
      · intro t ht
        rw [Finset.mem_filter] at ht
        refine ⟨pack t, ?_, hunpack_pack t⟩
        simp only [C', A', A_tup, Finset.mem_filter, Finset.mem_image]
        refine ⟨⟨t, ⟨ht.1, by omega, by omega⟩, rfl⟩, ?_⟩
        rw [hunpack_pack]; omega
    · rfl
  · -- Verify C'.allowPoly = liftAllow U' (C.allowPoly ^ j)
    ext r
    rw [UnitStepCode.allowPoly_coeff]
    by_cases hr : r < U'
    · rw [if_pos hr, liftAllow_coeff U' (C.allowPoly ^ j) r hr]
      -- Pull back from `B'` to `B_idx` via `emitWord` (injective on `B_idx`)
      have hcard_B : (C'.B.filter (fun w => C'.al w = r)).card =
          (B_idx.filter (fun p => emitAl p = r)).card := by
        apply Finset.card_bij (fun w _ => decodeB w)
        · intro w hw
          simp only [C', B', Finset.mem_filter, Finset.mem_image] at hw
          rcases hw with ⟨⟨p, hp, rfl⟩, hal⟩
          rw [hdecodeB_spec p hp] at hal ⊢
          exact Finset.mem_filter.mpr ⟨hp, hal⟩
        · intro w₁ hw₁ w₂ hw₂ h
          simp only [C', B', Finset.mem_filter, Finset.mem_image] at hw₁ hw₂
          rcases hw₁ with ⟨⟨p₁, hp₁, rfl⟩, _⟩
          rcases hw₂ with ⟨⟨p₂, hp₂, rfl⟩, _⟩
          rw [hdecodeB_spec p₁ hp₁, hdecodeB_spec p₂ hp₂] at h
          rw [h]
        · intro p hp
          rw [Finset.mem_filter] at hp
          refine ⟨emitWord p, ?_, hdecodeB_spec p hp.1⟩
          simp only [C', B', Finset.mem_filter, Finset.mem_image]
          exact ⟨⟨p, hp.1, rfl⟩, by rw [hdecodeB_spec p hp.1]; exact hp.2⟩
      rw [hcard_B]
      -- Partition `B_idx.filter (emitAl = r)` by `S_of p.1 = i` over `i ≤ (allowPoly^j).natDegree`
      have hS_le : ∀ w_tup ∈ Fintype.piFinset (fun _ : Fin j => C.B),
          S_of w_tup ≤ (C.allowPoly ^ j).natDegree := by
        intro w_tup hw_tup
        apply Polynomial.le_natDegree_of_ne_zero
        rw [UnitStepCode.allowPoly, poly_pow_coeff_eq_card C.B C.al U C.al_lt j (S_of w_tup)]
        exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨w_tup, Finset.mem_filter.mpr ⟨hw_tup, rfl⟩⟩)
      -- Split `B_idx.filter (emitAl = r)` into terminal (`p.2 = S/U'`) and non-terminal (`p.2 < S/U'`)
      have hsplit : (B_idx.filter (fun p => emitAl p = r)).card =
          (B_idx.filter (fun p => p.2 = S_of p.1 / U' ∧ S_of p.1 % U' = r)).card +
          (B_idx.filter (fun p => p.2 < S_of p.1 / U' ∧ r = 0)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext ⟨w, k⟩
          simp only [Finset.mem_filter, Finset.mem_union, emitAl]
          constructor
          · rintro ⟨hp, hal⟩
            split_ifs at hal with hlt
            · right; exact ⟨hp, hlt, hal.symm⟩
            · left
              have hk : k ≤ S_of w / U' := by
                simp only [B_idx, Finset.mem_map, Finset.mem_sigma, Finset.mem_range,
                  Function.Embedding.coeFn_mk] at hp
                rcases hp with ⟨⟨w', k'⟩, ⟨_, hk'⟩, heq⟩
                dsimp only at hk'
                have hpe : (w', k') = (w, k) := heq
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpe
                omega
              exact ⟨hp, by omega, hal⟩
          · rintro (⟨hp, hkeq, hmod⟩ | ⟨hp, hlt, rfl⟩)
            · refine ⟨hp, ?_⟩; rw [if_neg (by omega)]; exact hmod
            · refine ⟨hp, ?_⟩; rw [if_pos hlt]
        · rw [Finset.disjoint_left]
          intro p h1 h2
          simp only [Finset.mem_filter] at h1 h2
          omega
      rw [hsplit]
      congr 1
      · -- Terminal count = ∑ i, if i % U' = r then (H^j).coeff i else 0
        have hterm : (B_idx.filter (fun p => p.2 = S_of p.1 / U' ∧ S_of p.1 % U' = r)).card =
            ((Fintype.piFinset (fun _ : Fin j => C.B)).filter (fun w => S_of w % U' = r)).card := by
          apply Finset.card_bij (fun p _ => p.1)
          · intro p hp
            simp only [B_idx, Finset.mem_filter, Finset.mem_map, Finset.mem_sigma,
              Finset.mem_range, Function.Embedding.coeFn_mk] at hp ⊢
            rcases hp with ⟨⟨⟨w, k⟩, ⟨hw, _⟩, rfl⟩, _, hmod⟩
            exact ⟨hw, hmod⟩
          · intro p₁ hp₁ p₂ hp₂ heq
            simp only [Finset.mem_filter] at hp₁ hp₂
            exact Prod.ext heq (by rw [hp₁.2.1, hp₂.2.1, heq])
          · intro w hw
            rw [Finset.mem_filter] at hw
            refine ⟨(w, S_of w / U'), ?_, rfl⟩
            simp only [B_idx, Finset.mem_filter, Finset.mem_map, Finset.mem_sigma,
              Finset.mem_range, Function.Embedding.coeFn_mk]
            exact ⟨⟨⟨w, S_of w / U'⟩, ⟨hw.1, Nat.lt_succ_self _⟩, rfl⟩, trivial, hw.2⟩
        rw [hterm]
        -- Partition by `S_of w = i`
        have hbi : (Fintype.piFinset (fun _ : Fin j => C.B)).filter (fun w => S_of w % U' = r) =
            (Finset.range ((C.allowPoly ^ j).natDegree + 1)).biUnion (fun i =>
              if i % U' = r then
                (Fintype.piFinset (fun _ : Fin j => C.B)).filter (fun w => S_of w = i)
              else ∅) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
          constructor
          · rintro ⟨hw, hmod⟩
            refine ⟨S_of w, Nat.lt_succ_of_le (hS_le w hw), ?_⟩
            rw [if_pos hmod]; exact Finset.mem_filter.mpr ⟨hw, rfl⟩
          · rintro ⟨i, _, hi⟩
            split_ifs at hi with hmod
            · rw [Finset.mem_filter] at hi
              exact ⟨hi.1, by rw [hi.2]; exact hmod⟩
            · simp at hi
        rw [hbi, Finset.card_biUnion]
        · apply Finset.sum_congr rfl
          intro i _
          split_ifs
          · rw [UnitStepCode.allowPoly, poly_pow_coeff_eq_card C.B C.al U C.al_lt j i]
          · simp
        · intro i₁ _ i₂ _ hne
          simp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro w h1 h2
          split_ifs at h1 h2
          · exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
          · exact Finset.notMem_empty _ h2
          · exact Finset.notMem_empty _ h1
          · exact Finset.notMem_empty _ h1
      · -- Non-terminal count = if r = 0 then ∑ i, (i / U') * (H^j).coeff i else 0
        split_ifs with hr0
        · subst hr0
          -- Partition `B_idx.filter (p.2 < S_of p.1 / U')` by `S_of p.1 = i`
          have hbi : B_idx.filter (fun p => p.2 < S_of p.1 / U' ∧ True) =
              (Finset.range ((C.allowPoly ^ j).natDegree + 1)).biUnion (fun i =>
                ((Fintype.piFinset (fun _ : Fin j => C.B)).filter (fun w => S_of w = i)) ×ˢ
                Finset.range (i / U')) := by
            ext ⟨w, k⟩
            simp only [B_idx, Finset.mem_filter, Finset.mem_map, Finset.mem_sigma,
              Finset.mem_range, Finset.mem_biUnion, Finset.mem_product,
              Function.Embedding.coeFn_mk, and_true]
            constructor
            · rintro ⟨⟨⟨w', k'⟩, ⟨hw', _⟩, heq⟩, hlt⟩
              have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
              dsimp at h1 h2; subst h1; subst h2
              exact ⟨S_of w', Nat.lt_succ_of_le (hS_le w' hw'), ⟨hw', rfl⟩, hlt⟩
            · rintro ⟨i, _, ⟨hw, hSi⟩, hk⟩
              refine ⟨⟨⟨w, k⟩, ⟨hw, ?_⟩, rfl⟩, ?_⟩
              · dsimp only; rw [hSi]; omega
              · rw [hSi]; exact hk
          simp only [eq_self_iff_true] at hbi ⊢
          rw [hbi, Finset.card_biUnion]
          · apply Finset.sum_congr rfl
            intro i _
            rw [Finset.card_product, Finset.card_range, Nat.mul_comm,
              UnitStepCode.allowPoly, poly_pow_coeff_eq_card C.B C.al U C.al_lt j i]
          · intro i₁ _ i₂ _ hne
            simp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro ⟨w, k⟩ h1 h2
            simp only [Finset.mem_product, Finset.mem_filter] at h1 h2
            exact hne (h1.1.2.symm.trans h2.1.2)
        · apply Finset.card_eq_zero.mpr
          rw [Finset.filter_eq_empty_iff]
          intro p _ h; exact hr0 h.2
    · rw [if_neg hr]
      symm
      unfold liftAllow
      rw [poly_coeff_sum]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
      simp [hr]

/-! ### Theorem 3(a): Two-level adaptive interval splitting at `(m, t) = (6, 3)` -/

/-- Lexicographic preference between two polynomials `P₁, P₂` by `(P(1), P'(1))`,
    breaking ties in favor of the first. -/
noncomputable def chooseBestPoly (P₁ P₂ : Polynomial ℕ) : Bool :=
  (P₁.eval 1 > P₂.eval 1) ||
  ((P₁.eval 1 == P₂.eval 1) && (P₁.derivative.eval 1 ≥ P₂.derivative.eval 1))

/-- DP polynomial `F_T(b, s)` from Theorem 3(a) (equation (9)). -/
noncomputable def adaptiveDP (T : ℕ) : ℕ → ℕ → Polynomial ℕ
  | 0, s => Polynomial.C (s / T) + Polynomial.X ^ (s % T)
  | b + 1, s =>
    let P1 := adaptiveDP T b s + adaptiveDP T b (s + 2)
    let P2 := Polynomial.C 2 * adaptiveDP T b (s + 1)
    if chooseBestPoly P1 P2 then P1 else P2

/-- Deterministic group interval decomposition for `j = 6 - |S|` non-`1` positions in `Fin 6`:
    returns list of `(lo, hi)` switch intervals separated by gap `≥ 3`.
    For `j = 5` (branching class), `split02 = true` selects `{[0,0], [3,5]}` (slacks `0, 2`)
    and `split02 = false` selects `{[0,1], [4,5]}` (slacks `1, 1`). -/
def groupIntervals (j : ℕ) (split02 : Bool) : List (ℕ × ℕ) :=
  match j with
  | 0 => [(0, 0)]
  | 1 => [(0, 1)]
  | 2 => [(0, 2)]
  | 3 => [(0, 0), (3, 3)]
  | 4 => [(0, 0), (3, 4)]
  | 5 => if split02 then [(0, 0), (3, 5)] else [(0, 1), (4, 5)]
  | _ => [(0, 0), (3, 3), (6, 6)]

lemma groupIntervals_valid (j : ℕ) (hj : j ≤ 6) (b : Bool) :
    ∀ iv ∈ groupIntervals j b, iv.1 ≤ iv.2 ∧ iv.2 ≤ j := by
  interval_cases j <;> cases b <;> decide

/-- Distinct intervals in `groupIntervals j b` are separated by gap `≥ 3`:
    if `x ∈ [lo₁, hi₁]` and `x' ∈ [lo₂, hi₂]` with `|x - x'| < 3`, then `(lo₁, hi₁) = (lo₂, hi₂)`. -/
lemma groupIntervals_gap3 (j : ℕ) (b : Bool) {iv₁ iv₂ : ℕ × ℕ}
    (h₁ : iv₁ ∈ groupIntervals j b) (h₂ : iv₂ ∈ groupIntervals j b)
    {x x' : ℕ} (hx : iv₁.1 ≤ x ∧ x ≤ iv₁.2) (hx' : iv₂.1 ≤ x' ∧ x' ≤ iv₂.2)
    (hdiff : (x : ℤ) - x' < 3 ∧ (x' : ℤ) - x < 3) : iv₁ = iv₂ := by
  have hmem_gap : ∀ (l : List (ℕ × ℕ)),
      (∀ p ∈ l, ∀ q ∈ l, p ≠ q → (q.1 : ℤ) ≥ p.2 + 3 ∨ (p.1 : ℤ) ≥ q.2 + 3) →
      iv₁ ∈ l → iv₂ ∈ l → iv₁ = iv₂ := by
    intro l hsep hm1 hm2
    by_contra hne
    rcases hsep iv₁ hm1 iv₂ hm2 hne with h | h <;> omega
  rcases Nat.lt_or_ge j 7 with hlt | hge
  · apply hmem_gap (groupIntervals j b) _ h₁ h₂
    interval_cases j <;> cases b <;> decide
  · have : groupIntervals j b = [(0, 0), (3, 3), (6, 6)] := by
      cases j with | zero => omega | succ k =>
      cases k with | zero => omega | succ k =>
      cases k with | zero => omega | succ k =>
      cases k with | zero => omega | succ k =>
      cases k with | zero => omega | succ k =>
      cases k with | zero => omega | succ k => rfl
    rw [this] at h₁ h₂
    exact hmem_gap [(0, 0), (3, 3), (6, 6)] (by decide) h₁ h₂

/-- Construct a length-6 block `b(S, x) ∈ {0, 1, 2}^6` by placing `1` on `S`, `2` on the first `x`
    positions of `S^c`, and `0` on the remaining `6 - |S| - x` positions. -/
def blockWord6 (S : Finset (Fin 6)) (x : ℕ) : Fin 6 → Fin 3 :=
  fun i =>
    if i ∈ S then 1
    else if ((Finset.univ.filter (fun k : Fin 6 => k ∉ S ∧ k < i)).card) < x then 2
    else 0

lemma blockWord6_one_iff (S : Finset (Fin 6)) (x : ℕ) (i : Fin 6) :
    (blockWord6 S x i).val = 1 ↔ i ∈ S := by
  unfold blockWord6
  split_ifs with h1 h2 <;> simp [h1]

lemma blockWord6_sum (S : Finset (Fin 6)) {x : ℕ} (hx : x ≤ 6 - S.card) :
    ∑ i : Fin 6, (blockWord6 S x i).val = S.card + 2 * x := by
  -- The `non1` positions `S^c` have size `6 - S.card`, and their ranks `|{k ∉ S : k < i}|`
  -- biject with `Finset.range (6 - S.card)`, so exactly `x` of them have rank `< x`.
  let Sc := Finset.univ.filter (fun i : Fin 6 => i ∉ S)
  have hSc_card : Sc.card = 6 - S.card := by
    have : Sc = Sᶜ := by ext i; simp [Sc]
    rw [this, Finset.card_compl, Fintype.card_fin]
  have hsplit : ∑ i : Fin 6, (blockWord6 S x i).val =
      ∑ i ∈ S, (blockWord6 S x i).val + ∑ i ∈ Sc, (blockWord6 S x i).val := by
    rw [← Finset.sum_union]
    · congr 1; ext i; simp [Sc, em]
    · rw [Finset.disjoint_left]; intro i hi hni; simp [Sc] at hni; exact hni hi
  rw [hsplit]
  have hS_sum : ∑ i ∈ S, (blockWord6 S x i).val = S.card := by
    calc ∑ i ∈ S, (blockWord6 S x i).val = ∑ _i ∈ S, 1 :=
          Finset.sum_congr rfl (fun i hi => by simp [blockWord6, hi])
      _ = S.card := by simp
  rw [hS_sum]
  congr 1
  -- Bijection `rank : Sc → range Sc.card` via `orderIsoOfFin` / `Finset.orderEmbOfFin`
  have hrank_bij : (Sc.filter (fun i => (Finset.univ.filter (fun k : Fin 6 => k ∉ S ∧ k < i)).card < x)).card = x := by
    let e := Sc.orderEmbOfFin rfl
    have hrank_eq : ∀ idx : Fin Sc.card,
        (Finset.univ.filter (fun k : Fin 6 => k ∉ S ∧ k < e idx)).card = idx.val := by
      intro idx
      have hset : Finset.univ.filter (fun k : Fin 6 => k ∉ S ∧ k < e idx) =
          (Finset.univ.filter (fun j : Fin Sc.card => j < idx)).image e := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨hkS, hklt⟩
          have hkSc : k ∈ Sc := by simp [Sc, hkS]
          have hkmem : k ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hkSc
          rcases hkmem with ⟨j, rfl⟩
          exact ⟨j, e.lt_iff_lt.mp hklt, rfl⟩
        · rintro ⟨j, hjlt, rfl⟩
          have hjSc : e j ∈ Sc := Finset.orderEmbOfFin_mem Sc rfl j
          simp only [Sc, Finset.mem_filter, Finset.mem_univ, true_and] at hjSc
          exact ⟨hjSc, e.lt_iff_lt.mpr hjlt⟩
      rw [hset, Finset.card_image_of_injective _ e.injective]
      have hcard_lt : (Finset.univ.filter (fun j : Fin Sc.card => j < idx)).card = idx.val := by
        have hbi : (Finset.univ.filter (fun j : Fin Sc.card => j < idx)).card = (Finset.range idx.val).card := by
          apply Finset.card_bij (fun j _ => j.val)
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
            exact Finset.mem_range.mpr hj
          · intro j₁ _ j₂ _ h; exact Fin.ext h
          · intro n hn
            rw [Finset.mem_range] at hn
            exact ⟨⟨n, lt_trans hn idx.isLt⟩, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; exact hn, rfl⟩
        rw [hbi, Finset.card_range]
      exact hcard_lt
    have hbi2 : (Sc.filter (fun i => (Finset.univ.filter (fun k : Fin 6 => k ∉ S ∧ k < i)).card < x)).card =
        (Finset.univ.filter (fun idx : Fin Sc.card => idx.val < x)).card := by
      apply Finset.card_bij (fun i hi => by
        have hiSc : i ∈ Sc := (Finset.mem_filter.mp hi).1
        have hmem : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hiSc
        exact hmem.choose)
      · intro i hi
        have hiSc : i ∈ Sc := (Finset.mem_filter.mp hi).1
        have hmem : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hiSc
        have heq : e hmem.choose = i := hmem.choose_spec
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hrank_eq hmem.choose, heq]
        exact (Finset.mem_filter.mp hi).2
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 : i₁ ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hi₁).1
        have h2 : i₂ ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hi₂).1
        rw [← h1.choose_spec, ← h2.choose_spec, h]
      · intro idx hidx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
        refine ⟨e idx, Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem Sc rfl idx, ?_⟩, ?_⟩
        · rw [hrank_eq idx]; exact hidx
        · have hmem : e idx ∈ Set.range e := ⟨idx, rfl⟩
          exact e.injective hmem.choose_spec
    rw [hbi2]
    have hbi3 : (Finset.univ.filter (fun idx : Fin Sc.card => idx.val < x)).card = (Finset.range x).card := by
      apply Finset.card_bij (fun idx _ => idx.val)
      · intro idx hidx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hidx
        exact Finset.mem_range.mpr hidx
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro n hn
        rw [Finset.mem_range] at hn
        exact ⟨⟨n, by omega⟩, by simp [hn], rfl⟩
    rw [hbi3, Finset.card_range]
  calc ∑ i ∈ Sc, (blockWord6 S x i).val
      = ∑ i ∈ Sc, if (Finset.univ.filter (fun k : Fin 6 => k ∉ S ∧ k < i)).card < x then 2 else 0 := by
          apply Finset.sum_congr rfl
          intro i hi
          simp only [Sc, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          dsimp [blockWord6]
          rw [if_neg hi]
          split_ifs <;> rfl
    _ = 2 * (Sc.filter (fun i => (Finset.univ.filter (fun k : Fin 6 => k ∉ S ∧ k < i)).card < x)).card := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = 2 * x := by rw [hrank_bij]

/-- Weight-band length-6 User 1 block set: `{2u ∈ {0,2}^6 : wt(u) ∈ {2, 3, 4}}`. -/
def blockA6 : Finset (Fin 6 → Fin 3) :=
  Finset.univ.filter (fun a =>
    (∀ i : Fin 6, (a i).val = 0 ∨ (a i).val = 2) ∧
    2 ≤ (Finset.univ.filter (fun i : Fin 6 => (a i).val = 2)).card ∧
    (Finset.univ.filter (fun i : Fin 6 => (a i).val = 2)).card ≤ 4)

/-- Offset score `z(a) = wt(a/2) - 2 ∈ {0, 1, 2}` for `a ∈ blockA6`. -/
def blockQ6 (a : Fin 6 → Fin 3) : ℕ :=
  (Finset.univ.filter (fun i : Fin 6 => (a i).val = 2)).card - 2

lemma blockA6_counts :
    (blockA6.filter (fun a => blockQ6 a = 0)).card = 15 ∧
    (blockA6.filter (fun a => blockQ6 a = 1)).card = 20 ∧
    (blockA6.filter (fun a => blockQ6 a = 2)).card = 15 := by
  decide

lemma blockA6_q_lt : ∀ a ∈ blockA6, blockQ6 a < 3 := by
  intro a ha
  simp only [blockA6, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  unfold blockQ6; omega

lemma blockA6_scorePoly :
    ∑ r ∈ Finset.range 3, Polynomial.C (blockA6.filter (fun a => blockQ6 a = r)).card * Polynomial.X ^ r =
      Polynomial.C 15 + Polynomial.C 20 * Polynomial.X + Polynomial.C 15 * Polynomial.X ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := blockA6_counts
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, mul_one, h0, h1, h2]

/-- Single-group deterministic slack polynomial `P(X) = 59 + 21X + 15X^2` for non-branching masks
    (`j = 6 - |S| ≠ 5`). -/
noncomputable def detSlackPoly6 : Polynomial ℕ :=
  Polynomial.C 59 + Polynomial.C 21 * Polynomial.X + Polynomial.C 15 * Polynomial.X ^ 2

/-- Recursively enumerate valid leaf interval boxes across a list of branching coordinates. -/
noncomputable def branchBoxes {n : ℕ} (T : ℕ) :
    List (Fin n) → ℕ → (Fin n → ℕ × ℕ) → List (Fin n → ℕ × ℕ)
  | [], _, cur => [cur]
  | c :: rest, s_acc, cur =>
    let P1 := adaptiveDP T rest.length s_acc + adaptiveDP T rest.length (s_acc + 2)
    let P2 := Polynomial.C 2 * adaptiveDP T rest.length (s_acc + 1)
    if chooseBestPoly P1 P2 then
      branchBoxes T rest s_acc (Function.update cur c (0, 0)) ++
      branchBoxes T rest (s_acc + 2) (Function.update cur c (3, 5))
    else
      branchBoxes T rest (s_acc + 1) (Function.update cur c (0, 1)) ++
      branchBoxes T rest (s_acc + 1) (Function.update cur c (4, 5))

lemma branchBoxes_agree_outside {n : ℕ} (T : ℕ) :
    ∀ (L : List (Fin n)) (s_acc : ℕ) (cur box : Fin n → ℕ × ℕ),
      box ∈ branchBoxes T L s_acc cur → ∀ c : Fin n, c ∉ L → box c = cur c := by
  intro L
  induction L with
  | nil =>
    intro s_acc cur box hbox c _
    simp only [branchBoxes, List.mem_singleton] at hbox
    rw [hbox]
  | cons a rest ih =>
    intro s_acc cur box hbox c hc
    simp only [List.mem_cons, not_or] at hc
    unfold branchBoxes at hbox
    dsimp only at hbox
    split_ifs at hbox <;> rw [List.mem_append] at hbox <;> rcases hbox with h | h
    · rw [ih _ _ _ h c hc.2, Function.update_of_ne hc.1]
    · rw [ih _ _ _ h c hc.2, Function.update_of_ne hc.1]
    · rw [ih _ _ _ h c hc.2, Function.update_of_ne hc.1]
    · rw [ih _ _ _ h c hc.2, Function.update_of_ne hc.1]

lemma branchBoxes_valid {n : ℕ} (T : ℕ) :
    ∀ (L : List (Fin n)) (s_acc : ℕ) (cur box : Fin n → ℕ × ℕ),
      L.Nodup → box ∈ branchBoxes T L s_acc cur →
      ∀ c ∈ L, (box c).1 ≤ (box c).2 ∧ (box c).2 ≤ 5 := by
  intro L
  induction L with
  | nil => intro _ _ _ _ _ c hc; simp at hc
  | cons a rest ih =>
    intro s_acc cur box hnodup hbox c hc
    rw [List.nodup_cons] at hnodup
    unfold branchBoxes at hbox
    dsimp only at hbox
    rcases List.mem_cons.mp hc with rfl | hc'
    · split_ifs at hbox <;> rw [List.mem_append] at hbox <;> rcases hbox with h | h <;>
        rw [branchBoxes_agree_outside T rest _ _ _ h c hnodup.1, Function.update_self] <;>
        omega
    · split_ifs at hbox <;> rw [List.mem_append] at hbox <;> rcases hbox with h | h
      · exact ih _ _ _ hnodup.2 h c hc'
      · exact ih _ _ _ hnodup.2 h c hc'
      · exact ih _ _ _ hnodup.2 h c hc'
      · exact ih _ _ _ hnodup.2 h c hc'

lemma branchBoxes_nodup {n : ℕ} (T : ℕ) :
    ∀ (L : List (Fin n)) (s_acc : ℕ) (cur : Fin n → ℕ × ℕ),
      L.Nodup → (branchBoxes T L s_acc cur).Nodup := by
  intro L
  induction L with
  | nil => intro _ _ _; simp [branchBoxes]
  | cons a rest ih =>
    intro s_acc cur hnodup
    rw [List.nodup_cons] at hnodup
    unfold branchBoxes
    dsimp only
    split_ifs
    · rw [List.nodup_append]
      refine ⟨ih _ _ hnodup.2, ih _ _ hnodup.2, ?_⟩
      intro b₁ hb₁ b₂ hb₂ heq
      have h1 := branchBoxes_agree_outside T rest _ _ b₁ hb₁ a hnodup.1
      have h2 := branchBoxes_agree_outside T rest _ _ b₂ hb₂ a hnodup.1
      rw [Function.update_self] at h1 h2
      rw [heq] at h1
      have : (0, 0) = (3, 5) := h1.symm.trans h2
      cases this
    · rw [List.nodup_append]
      refine ⟨ih _ _ hnodup.2, ih _ _ hnodup.2, ?_⟩
      intro b₁ hb₁ b₂ hb₂ heq
      have h1 := branchBoxes_agree_outside T rest _ _ b₁ hb₁ a hnodup.1
      have h2 := branchBoxes_agree_outside T rest _ _ b₂ hb₂ a hnodup.1
      rw [Function.update_self] at h1 h2
      rw [heq] at h1
      have : (0, 1) = (4, 5) := h1.symm.trans h2
      cases this

lemma branchBoxes_gap3 {n : ℕ} (T : ℕ) :
    ∀ (L : List (Fin n)) (s_acc : ℕ) (cur box₁ box₂ : Fin n → ℕ × ℕ) (x₁ x₂ : Fin n → ℕ),
      L.Nodup →
      box₁ ∈ branchBoxes T L s_acc cur →
      box₂ ∈ branchBoxes T L s_acc cur →
      (∀ c ∈ L, (box₁ c).1 ≤ x₁ c ∧ x₁ c ≤ (box₁ c).2 ∧
                (box₂ c).1 ≤ x₂ c ∧ x₂ c ≤ (box₂ c).2 ∧
                (x₁ c : ℤ) - x₂ c < 3 ∧ (x₂ c : ℤ) - x₁ c < 3) →
      box₁ = box₂ := by
  intro L
  induction L with
  | nil =>
    intro s_acc cur box₁ box₂ _ _ _ h₁ h₂ _
    simp only [branchBoxes, List.mem_singleton] at h₁ h₂
    exact h₁.trans h₂.symm
  | cons a rest ih =>
    intro s_acc cur box₁ box₂ x₁ x₂ hnodup h₁ h₂ hgap
    rw [List.nodup_cons] at hnodup
    have hga := hgap a (List.mem_cons_self)
    have hgr : ∀ c ∈ rest, (box₁ c).1 ≤ x₁ c ∧ x₁ c ≤ (box₁ c).2 ∧
        (box₂ c).1 ≤ x₂ c ∧ x₂ c ≤ (box₂ c).2 ∧
        (x₁ c : ℤ) - x₂ c < 3 ∧ (x₂ c : ℤ) - x₁ c < 3 :=
      fun c hc => hgap c (List.mem_cons_of_mem a hc)
    unfold branchBoxes at h₁ h₂
    dsimp only at h₁ h₂
    split_ifs at h₁ h₂
    · rw [List.mem_append] at h₁ h₂
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · exact ih _ _ _ _ _ _ hnodup.2 h₁ h₂ hgr
      · have hb1 := branchBoxes_agree_outside T rest _ _ _ h₁ a hnodup.1
        have hb2 := branchBoxes_agree_outside T rest _ _ _ h₂ a hnodup.1
        rw [Function.update_self] at hb1 hb2; rw [hb1, hb2] at hga; omega
      · have hb1 := branchBoxes_agree_outside T rest _ _ _ h₁ a hnodup.1
        have hb2 := branchBoxes_agree_outside T rest _ _ _ h₂ a hnodup.1
        rw [Function.update_self] at hb1 hb2; rw [hb1, hb2] at hga; omega
      · exact ih _ _ _ _ _ _ hnodup.2 h₁ h₂ hgr
    · rw [List.mem_append] at h₁ h₂
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · exact ih _ _ _ _ _ _ hnodup.2 h₁ h₂ hgr
      · have hb1 := branchBoxes_agree_outside T rest _ _ _ h₁ a hnodup.1
        have hb2 := branchBoxes_agree_outside T rest _ _ _ h₂ a hnodup.1
        rw [Function.update_self] at hb1 hb2; rw [hb1, hb2] at hga; omega
      · have hb1 := branchBoxes_agree_outside T rest _ _ _ h₁ a hnodup.1
        have hb2 := branchBoxes_agree_outside T rest _ _ _ h₂ a hnodup.1
        rw [Function.update_self] at hb1 hb2; rw [hb1, hb2] at hga; omega
      · exact ih _ _ _ _ _ _ hnodup.2 h₁ h₂ hgr

lemma branchBoxes_poly {n : ℕ} (T : ℕ) :
    ∀ (L : List (Fin n)) (s_acc : ℕ) (cur : Fin n → ℕ × ℕ),
      L.Nodup →
      ((branchBoxes T L s_acc cur).map (fun box =>
        let tot := s_acc + ∑ c ∈ L.toFinset, ((box c).2 - (box c).1)
        Polynomial.C (tot / T) + Polynomial.X ^ (tot % T))).sum =
      adaptiveDP T L.length s_acc := by
  intro L
  induction L with
  | nil =>
    intro s_acc cur _
    simp [branchBoxes, adaptiveDP]
  | cons a rest ih =>
    intro s_acc cur hnodup
    rw [List.nodup_cons] at hnodup
    have hnotmem : a ∉ rest.toFinset := by simpa using hnodup.1
    have hsum_cons : ∀ (box : Fin n → ℕ × ℕ),
        ∑ c ∈ (a :: rest).toFinset, ((box c).2 - (box c).1) =
        ((box a).2 - (box a).1) + ∑ c ∈ rest.toFinset, ((box c).2 - (box c).1) := by
      intro box
      rw [List.toFinset_cons, Finset.sum_insert hnotmem]
    unfold branchBoxes
    simp only [List.length_cons, adaptiveDP]
    split_ifs with hch
    · rw [List.map_append, List.sum_append]
      have hL :
          ((branchBoxes T rest s_acc (Function.update cur a (0, 0))).map (fun box =>
            let tot := s_acc + ∑ c ∈ (a :: rest).toFinset, ((box c).2 - (box c).1)
            Polynomial.C (tot / T) + Polynomial.X ^ (tot % T))).sum =
          adaptiveDP T rest.length s_acc := by
        rw [← ih s_acc (Function.update cur a (0, 0)) hnodup.2]
        congr 1
        apply List.map_congr_left
        intro box hbox
        have hba := branchBoxes_agree_outside T rest _ _ box hbox a hnodup.1
        rw [Function.update_self] at hba
        simp only [hsum_cons, hba, Nat.sub_self, zero_add]
      have hR :
          ((branchBoxes T rest (s_acc + 2) (Function.update cur a (3, 5))).map (fun box =>
            let tot := s_acc + ∑ c ∈ (a :: rest).toFinset, ((box c).2 - (box c).1)
            Polynomial.C (tot / T) + Polynomial.X ^ (tot % T))).sum =
          adaptiveDP T rest.length (s_acc + 2) := by
        rw [← ih (s_acc + 2) (Function.update cur a (3, 5)) hnodup.2]
        congr 1
        apply List.map_congr_left
        intro box hbox
        have hba := branchBoxes_agree_outside T rest _ _ box hbox a hnodup.1
        rw [Function.update_self] at hba
        simp only [hsum_cons, hba]
        have : s_acc + (5 - 3 + ∑ c ∈ rest.toFinset, ((box c).2 - (box c).1)) =
            s_acc + 2 + ∑ c ∈ rest.toFinset, ((box c).2 - (box c).1) := by omega
        rw [this]
      rw [hL, hR]
    · rw [List.map_append, List.sum_append]
      have hL :
          ((branchBoxes T rest (s_acc + 1) (Function.update cur a (0, 1))).map (fun box =>
            let tot := s_acc + ∑ c ∈ (a :: rest).toFinset, ((box c).2 - (box c).1)
            Polynomial.C (tot / T) + Polynomial.X ^ (tot % T))).sum =
          adaptiveDP T rest.length (s_acc + 1) := by
        rw [← ih (s_acc + 1) (Function.update cur a (0, 1)) hnodup.2]
        congr 1
        apply List.map_congr_left
        intro box hbox
        have hba := branchBoxes_agree_outside T rest _ _ box hbox a hnodup.1
        rw [Function.update_self] at hba
        simp only [hsum_cons, hba]
        have : s_acc + (1 - 0 + ∑ c ∈ rest.toFinset, ((box c).2 - (box c).1)) =
            s_acc + 1 + ∑ c ∈ rest.toFinset, ((box c).2 - (box c).1) := by omega
        rw [this]
      have hR :
          ((branchBoxes T rest (s_acc + 1) (Function.update cur a (4, 5))).map (fun box =>
            let tot := s_acc + ∑ c ∈ (a :: rest).toFinset, ((box c).2 - (box c).1)
            Polynomial.C (tot / T) + Polynomial.X ^ (tot % T))).sum =
          adaptiveDP T rest.length (s_acc + 1) := by
        rw [← ih (s_acc + 1) (Function.update cur a (4, 5)) hnodup.2]
        congr 1
        apply List.map_congr_left
        intro box hbox
        have hba := branchBoxes_agree_outside T rest _ _ box hbox a hnodup.1
        rw [Function.update_self] at hba
        simp only [hsum_cons, hba]
        have : s_acc + (5 - 4 + ∑ c ∈ rest.toFinset, ((box c).2 - (box c).1)) =
            s_acc + 1 + ∑ c ∈ rest.toFinset, ((box c).2 - (box c).1) := by omega
        rw [this]
      rw [hL, hR]
      have h2 : Polynomial.C (2 : ℕ) = (1 : Polynomial ℕ) + 1 := by norm_num
      rw [h2, add_mul, one_mul]

/-- Exact counts of non-branching mask-interval pairs `(S, iv)` on `Fin 6` by slack `iv.2 - iv.1`. -/
def detPairs6 : Finset (Finset (Fin 6) × (ℕ × ℕ)) :=
  (Finset.univ.filter (fun S : Finset (Fin 6) => S.card ≠ 1)).biUnion (fun S =>
    (groupIntervals (6 - S.card) true).toFinset.image (fun iv => (S, iv)))

set_option maxRecDepth 100000 in
lemma detPairs6_counts :
    (detPairs6.filter (fun p => p.2.2 - p.2.1 = 0)).card = 59 ∧
    (detPairs6.filter (fun p => p.2.2 - p.2.1 = 1)).card = 21 ∧
    (detPairs6.filter (fun p => p.2.2 - p.2.1 = 2)).card = 15 := by
  decide +kernel

set_option maxRecDepth 100000 in
lemma detPairs6_slack_lt : ∀ p ∈ detPairs6, p.2.2 - p.2.1 < 3 := by
  decide +kernel

lemma detPairs6_poly :
    ∑ r ∈ Finset.range 3, Polynomial.C (detPairs6.filter (fun p => p.2.2 - p.2.1 = r)).card * Polynomial.X ^ r =
      detSlackPoly6 := by
  obtain ⟨h0, h1, h2⟩ := detPairs6_counts
  unfold detSlackPoly6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, pow_one, mul_one, h0, h1, h2]

lemma mem_detPairs6_iff (p : Finset (Fin 6) × (ℕ × ℕ)) :
    p ∈ detPairs6 ↔ p.1.card ≠ 1 ∧ p.2 ∈ groupIntervals (6 - p.1.card) true := by
  unfold detPairs6
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨S, hS, iv, hiv, heq⟩
    rw [← heq]; exact ⟨hS, hiv⟩
  · rintro ⟨hS, hiv⟩
    exact ⟨p.1, hS, p.2, hiv, rfl⟩

attribute [irreducible] detPairs6

lemma branchMasks6_card :
    (Finset.univ.filter (fun S : Finset (Fin 6) => S.card = 1)).card = 6 := by
  decide

/-- Theorem 3(a) (`thm:lower` part (a)): Two-level adaptive interval splitting at `(6, 3)`.
    For any `n, T ≥ 1`, there exists a `UnitStepCode (6 * n) T` with exact score polynomial
    `winPoly T ((15 + 20X + 15X^2)^n)` and exact allowance polynomial given by (9). -/
theorem adaptive_splitting_6_3 {n T : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T) :
    ∃ C : UnitStepCode (6 * n) T,
      C.scorePoly = winPoly T ((Polynomial.C 15 + Polynomial.C 20 * Polynomial.X + Polynomial.C 15 * Polynomial.X ^ 2) ^ n) ∧
      C.allowPoly =
        ∑ b ∈ Finset.range (n + 1),
          Polynomial.C (Nat.choose n b * 6 ^ b) *
          ∑ s ∈ Finset.range (2 * (n - b) + 1),
            Polynomial.C ((detSlackPoly6 ^ (n - b)).coeff s) * adaptiveDP T b s := by
  classical
  let e : Fin (6 * n) ≃ Fin n × Fin 6 :=
    (finCongr (Nat.mul_comm 6 n)).trans finProdFinEquiv.symm
  let pack : (Fin n → (Fin 6 → Fin 3)) → (Fin (6 * n) → Fin 3) :=
    fun f k => f (e k).1 (e k).2
  let unpack : (Fin (6 * n) → Fin 3) → (Fin n → (Fin 6 → Fin 3)) :=
    fun w c i => w (e.symm (c, i))
  have hpack_unpack : ∀ w, pack (unpack w) = w := by intro w; funext k; simp [pack, unpack]
  have hunpack_pack : ∀ f, unpack (pack f) = f := by intro f; funext c i; simp [pack, unpack]
  have hpack_inj : Function.Injective pack := Function.LeftInverse.injective hunpack_pack

  -- User 1 code `A_code`
  let Q1 : Polynomial ℕ := Polynomial.C 15 + Polynomial.C 20 * Polynomial.X + Polynomial.C 15 * Polynomial.X ^ 2
  let L2 := bestWindowStart T (Q1 ^ n)
  let A_tup := (Fintype.piFinset (fun _ : Fin n => blockA6)).filter
    (fun t => L2 ≤ ∑ c : Fin n, blockQ6 (t c) ∧ ∑ c : Fin n, blockQ6 (t c) < L2 + T)
  let A_code : Finset (Fin (6 * n) → Fin 3) := A_tup.image pack

  have hA_nonempty : A_code.Nonempty := by
    obtain ⟨a₀, ha₀⟩ : blockA6.Nonempty := ⟨fun i => if i.val < 2 then 2 else 0, by decide⟩
    let t₀ : Fin n → (Fin 6 → Fin 3) := fun _ => a₀
    let s₀ := ∑ c : Fin n, blockQ6 (t₀ c)
    have hcoeff_pos : 0 < (Q1 ^ n).coeff s₀ := by
      dsimp only [Q1]
      rw [← blockA6_scorePoly, poly_pow_coeff_eq_card blockA6 blockQ6 3 blockA6_q_lt n s₀]
      exact Finset.card_pos.mpr ⟨t₀, Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr (fun _ => ha₀), rfl⟩⟩
    have hs₀_le : s₀ ≤ (Q1 ^ n).natDegree := Polynomial.le_natDegree_of_ne_zero (Nat.ne_of_gt hcoeff_pos)
    have hwin_pos : 0 < windowSum T (Q1 ^ n) L2 := by
      have h1 : (Q1 ^ n).coeff s₀ ≤ windowSum T (Q1 ^ n) s₀ := by
        unfold windowSum
        exact Finset.single_le_sum (f := fun r => (Q1 ^ n).coeff (s₀ + r))
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hT)
      exact lt_of_lt_of_le (lt_of_lt_of_le hcoeff_pos h1) (bestWindowStart_ge T (Q1 ^ n) s₀ hs₀_le)
    obtain ⟨r, hr, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hwin_pos)
    rw [Finset.mem_range] at hr
    dsimp only [Q1] at hpos
    rw [← blockA6_scorePoly, poly_pow_coeff_eq_card blockA6 blockQ6 3 blockA6_q_lt n (L2 + r)] at hpos
    obtain ⟨t, ht⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)
    rw [Finset.mem_filter] at ht
    exact ⟨pack t, Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht.1, by omega, by omega⟩, rfl⟩⟩

  -- User 2: Leaf boxes `(S, box)` where `S : Fin n → Finset (Fin 6)` and `box : Fin n → ℕ × ℕ`
  let detCoords (S : Fin n → Finset (Fin 6)) : Finset (Fin n) :=
    Finset.univ.filter (fun c => (S c).card ≠ 1)
  let brCoords (S : Fin n → Finset (Fin 6)) : Finset (Fin n) :=
    Finset.univ.filter (fun c => (S c).card = 1)
  let brList (S : Fin n → Finset (Fin 6)) : List (Fin n) :=
    (brCoords S).sort (· ≤ ·)
  have hbrList_nodup : ∀ S, (brList S).Nodup := fun S => Finset.sort_nodup (brCoords S) (· ≤ ·)
  have hbrList_toFinset : ∀ S, (brList S).toFinset = brCoords S := by
    intro S; ext c; simp [brList]
  have hbrList_len : ∀ S, (brList S).length = (brCoords S).card :=
    fun S => Finset.length_sort (· ≤ ·)

  -- Valid deterministic base assignments `det` for mask vector `S`
  let validDet (S : Fin n → Finset (Fin 6)) : Finset (Fin n → ℕ × ℕ) :=
    Fintype.piFinset (fun c : Fin n =>
      if (S c).card = 1 then {(0, 0)} else (groupIntervals (6 - (S c).card) true).toFinset)

  let detSlack (S : Fin n → Finset (Fin 6)) (det : Fin n → ℕ × ℕ) : ℕ :=
    ∑ c ∈ detCoords S, ((det c).2 - (det c).1)

  -- Leaf boxes for a given `S`
  let leafBoxes (S : Fin n → Finset (Fin 6)) : Finset (Fin n → ℕ × ℕ) :=
    (validDet S).biUnion (fun det => (branchBoxes T (brList S) (detSlack S det) det).toFinset)

  -- Total slack of a leaf box
  let boxSlack (box : Fin n → ℕ × ℕ) : ℕ := ∑ c : Fin n, ((box c).2 - (box c).1)

  -- Path word for `(S, box)` at path index `ℓ`
  let boxPathWord (S : Fin n → Finset (Fin 6)) (box : Fin n → ℕ × ℕ) (ℓ : ℕ) : Fin (6 * n) → Fin 3 :=
    pack (fun c => blockWord6 (S c)
      ((box c).1 + canonPath (fun c => (box c).2 - (box c).1) ℓ c))

  -- Emitted index set `B_idx`: triples `((S, box), k)` with `box ∈ leafBoxes S` and `k ≤ boxSlack box / T`
  let allLeaves : Finset ((Fin n → Finset (Fin 6)) × (Fin n → ℕ × ℕ)) :=
    Finset.univ.sigma (fun S => leafBoxes S) |>.map
      ⟨fun p => (p.1, p.2), fun _ _ h => Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))⟩

  let B_idx : Finset (((Fin n → Finset (Fin 6)) × (Fin n → ℕ × ℕ)) × ℕ) :=
    allLeaves.sigma (fun sb => Finset.range (boxSlack sb.2 / T + 1)) |>.map
      ⟨fun p => (p.1, p.2), fun _ _ h => Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))⟩

  let emitWord (p : ((Fin n → Finset (Fin 6)) × (Fin n → ℕ × ℕ)) × ℕ) : Fin (6 * n) → Fin 3 :=
    boxPathWord p.1.1 p.1.2 (p.2 * T)
  let emitAl (p : ((Fin n → Finset (Fin 6)) × (Fin n → ℕ × ℕ)) × ℕ) : ℕ :=
    if p.2 < boxSlack p.1.2 / T then 0 else boxSlack p.1.2 % T

  -- Helper: any valid `(S, box)` has `(box c).1 ≤ (box c).2 ≤ 6 - (S c).card`
  have hleaf_valid : ∀ S box, box ∈ leafBoxes S →
      ∀ c : Fin n, (box c).1 ≤ (box c).2 ∧ (box c).2 ≤ 6 - (S c).card := by
    intro S box hbox c
    simp only [leafBoxes, Finset.mem_biUnion, List.mem_toFinset] at hbox
    rcases hbox with ⟨det, hdet, hbr⟩
    by_cases h1 : (S c).card = 1
    · have hc_in : c ∈ brList S := by
        rw [← List.mem_toFinset, hbrList_toFinset]; simp [brCoords, h1]
      have hv := branchBoxes_valid T (brList S) (detSlack S det) det box (hbrList_nodup S) hbr c hc_in
      omega
    · have hc_not : c ∉ brList S := by
        rw [← List.mem_toFinset, hbrList_toFinset]; simp [brCoords, h1]
      rw [branchBoxes_agree_outside T (brList S) (detSlack S det) det box hbr c hc_not]
      rw [Fintype.mem_piFinset] at hdet
      have hdet_c := hdet c
      rw [if_neg h1, List.mem_toFinset] at hdet_c
      have hcard6 : (S c).card ≤ 6 := by
        calc (S c).card ≤ Fintype.card (Fin 6) := Finset.card_le_univ _
          _ = 6 := by simp
      exact groupIntervals_valid (6 - (S c).card) (by omega) true (det c) hdet_c

  -- Core collision lemma for `boxPathWord`
  have hcoll :
      ∀ (a₁ a₂ : Fin n → (Fin 6 → Fin 3)),
        (∀ c, a₁ c ∈ blockA6) → (∀ c, a₂ c ∈ blockA6) →
      ∀ (S₁ S₂ : Fin n → Finset (Fin 6)) (box₁ box₂ : Fin n → ℕ × ℕ) (ℓ₁ ℓ₂ : ℕ),
        box₁ ∈ leafBoxes S₁ → box₂ ∈ leafBoxes S₂ →
        ℓ₁ ≤ boxSlack box₁ → ℓ₂ ≤ boxSlack box₂ →
        (∀ k : Fin (6 * n), (pack a₁ k).val + (boxPathWord S₁ box₁ ℓ₁ k).val =
                            (pack a₂ k).val + (boxPathWord S₂ box₂ ℓ₂ k).val) →
        S₁ = S₂ ∧ box₁ = box₂ ∧
        (∑ c : Fin n, (blockQ6 (a₁ c) : ℤ)) - (∑ c : Fin n, (blockQ6 (a₂ c) : ℤ)) =
          (ℓ₂ : ℤ) - (ℓ₁ : ℤ) ∧
        (ℓ₁ = ℓ₂ → a₁ = a₂) := by
    intro a₁ a₂ ha₁ ha₂ S₁ S₂ box₁ box₂ ℓ₁ ℓ₂ hbox₁ hbox₂ hℓ₁ hℓ₂ heq
    let x₁ (c : Fin n) := (box₁ c).1 + canonPath (fun c => (box₁ c).2 - (box₁ c).1) ℓ₁ c
    let x₂ (c : Fin n) := (box₂ c).1 + canonPath (fun c => (box₂ c).2 - (box₂ c).1) ℓ₂ c
    -- Step 1: Parity mod 2 gives S₁ = S₂
    have hS_eq : S₁ = S₂ := by
      funext c; ext i
      have hci := heq (e.symm (c, i))
      simp only [pack, boxPathWord, Equiv.apply_symm_apply] at hci
      have ha1_even := (Finset.mem_filter.mp (ha₁ c)).2.1 i
      have ha2_even := (Finset.mem_filter.mp (ha₂ c)).2.1 i
      have h1 := blockWord6_one_iff (S₁ c) (x₁ c) i
      have h2 := blockWord6_one_iff (S₂ c) (x₂ c) i
      have hb1 := (blockWord6 (S₁ c) (x₁ c) i).isLt
      have hb2 := (blockWord6 (S₂ c) (x₂ c) i).isLt
      change (a₁ c i).val + (blockWord6 (S₁ c) (x₁ c) i).val =
        (a₂ c i).val + (blockWord6 (S₂ c) (x₂ c) i).val at hci
      rw [← h1, ← h2]
      omega
    subst hS_eq
    -- Step 2: Within each group c, sum of coordinates gives blockQ6(a₁ c) - blockQ6(a₂ c) = x₂ c - x₁ c
    have hx_le₁ : ∀ c, x₁ c ≤ (box₁ c).2 ∧ (box₁ c).1 ≤ x₁ c := fun c => by
      have hv := hleaf_valid S₁ box₁ hbox₁ c
      have hc := canonPath_le (fun c => (box₁ c).2 - (box₁ c).1) ℓ₁ c
      dsimp [x₁]; omega
    have hx_le₂ : ∀ c, x₂ c ≤ (box₂ c).2 ∧ (box₂ c).1 ≤ x₂ c := fun c => by
      have hv := hleaf_valid S₁ box₂ hbox₂ c
      have hc := canonPath_le (fun c => (box₂ c).2 - (box₂ c).1) ℓ₂ c
      dsimp [x₂]; omega
    have hgroup_eq : ∀ c : Fin n,
        (blockQ6 (a₁ c) : ℤ) - (blockQ6 (a₂ c) : ℤ) = (x₂ c : ℤ) - (x₁ c : ℤ) := by
      intro c
      have hsum : ∑ i : Fin 6, ((a₁ c i).val + (blockWord6 (S₁ c) (x₁ c) i).val) =
          ∑ i : Fin 6, ((a₂ c i).val + (blockWord6 (S₁ c) (x₂ c) i).val) :=
        Finset.sum_congr rfl (fun i _ => by
          have := heq (e.symm (c, i))
          simpa [pack, boxPathWord, x₁, x₂, Equiv.apply_symm_apply] using this)
      have hsumA : ∀ a ∈ blockA6, ∑ i : Fin 6, (a i).val = 2 * (blockQ6 a + 2) := by
        intro a ha
        simp only [blockA6, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        have h1 : ∑ i : Fin 6, (a i).val =
            2 * (Finset.univ.filter (fun i : Fin 6 => (a i).val = 2)).card := by
          rw [Finset.card_filter, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rcases ha.1 i with h0 | h2
          · simp [h0]
          · simp [h2]
        rw [h1]; unfold blockQ6; omega
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        hsumA (a₁ c) (ha₁ c), hsumA (a₂ c) (ha₂ c),
        blockWord6_sum (S₁ c) ((hx_le₁ c).1.trans (hleaf_valid S₁ box₁ hbox₁ c).2),
        blockWord6_sum (S₁ c) ((hx_le₂ c).1.trans (hleaf_valid S₁ box₂ hbox₂ c).2)] at hsum
      omega
    -- Step 3: |x₁ c - x₂ c| < 3 for every c, forcing det₁ = det₂ and box₁ = box₂!
    have hgap : ∀ c : Fin n, (x₁ c : ℤ) - x₂ c < 3 ∧ (x₂ c : ℤ) - x₁ c < 3 := by
      intro c
      have h1 := blockA6_q_lt (a₁ c) (ha₁ c)
      have h2 := blockA6_q_lt (a₂ c) (ha₂ c)
      have hge := hgroup_eq c
      omega
    have hbox_eq : box₁ = box₂ := by
      simp only [leafBoxes, Finset.mem_biUnion, List.mem_toFinset] at hbox₁ hbox₂
      rcases hbox₁ with ⟨det₁, hdet₁, hbr₁⟩
      rcases hbox₂ with ⟨det₂, hdet₂, hbr₂⟩
      -- First prove det₁ = det₂
      have hdet_eq : det₁ = det₂ := by
        funext c
        rw [Fintype.mem_piFinset] at hdet₁ hdet₂
        have hd1 := hdet₁ c; have hd2 := hdet₂ c
        by_cases h1 : (S₁ c).card = 1
        · rw [if_pos h1, Finset.mem_singleton] at hd1 hd2
          exact hd1.trans hd2.symm
        · rw [if_neg h1, List.mem_toFinset] at hd1 hd2
          have hc_not : c ∉ brList S₁ := by
            rw [← List.mem_toFinset, hbrList_toFinset]; simp [brCoords, h1]
          have hb1c := branchBoxes_agree_outside T (brList S₁) (detSlack S₁ det₁) det₁ box₁ hbr₁ c hc_not
          have hb2c := branchBoxes_agree_outside T (brList S₁) (detSlack S₁ det₂) det₂ box₂ hbr₂ c hc_not
          exact groupIntervals_gap3 (6 - (S₁ c).card) true hd1 hd2
            ⟨by rw [← hb1c]; exact (hx_le₁ c).2, by rw [← hb1c]; exact (hx_le₁ c).1⟩
            ⟨by rw [← hb2c]; exact (hx_le₂ c).2, by rw [← hb2c]; exact (hx_le₂ c).1⟩
            (hgap c)
      subst hdet_eq
      exact branchBoxes_gap3 T (brList S₁) (detSlack S₁ det₁) det₁ box₁ box₂ x₁ x₂
        (hbrList_nodup S₁) hbr₁ hbr₂ (fun c _ =>
          ⟨(hx_le₁ c).2, (hx_le₁ c).1, (hx_le₂ c).2, (hx_le₂ c).1, (hgap c).1, (hgap c).2⟩)
    subst hbox_eq
    -- Step 4: Sum over c gives ∑ q(a₁) - ∑ q(a₂) = ℓ₂ - ℓ₁
    have hsum_diff :
        (∑ c : Fin n, (blockQ6 (a₁ c) : ℤ)) - (∑ c : Fin n, (blockQ6 (a₂ c) : ℤ)) =
        (ℓ₂ : ℤ) - (ℓ₁ : ℤ) := by
      have h1 : ∑ c : Fin n, ((blockQ6 (a₁ c) : ℤ) - (blockQ6 (a₂ c) : ℤ)) =
          ∑ c : Fin n, ((x₂ c : ℤ) - (x₁ c : ℤ)) :=
        Finset.sum_congr rfl (fun c _ => hgroup_eq c)
      simp only [Finset.sum_sub_distrib] at h1
      have hx1_sum : ∑ c : Fin n, (x₁ c : ℤ) = (∑ c : Fin n, ((box₁ c).1 : ℤ)) + (ℓ₁ : ℤ) := by
        have hs := sum_canonPath (fun c => (box₁ c).2 - (box₁ c).1) hℓ₁
        have hs' : ∑ c : Fin n, (canonPath (fun c => (box₁ c).2 - (box₁ c).1) ℓ₁ c : ℤ) = (ℓ₁ : ℤ) := by
          exact_mod_cast hs
        rw [← hs', ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro c _; simp [x₁]
      have hx2_sum : ∑ c : Fin n, (x₂ c : ℤ) = (∑ c : Fin n, ((box₁ c).1 : ℤ)) + (ℓ₂ : ℤ) := by
        have hs := sum_canonPath (fun c => (box₁ c).2 - (box₁ c).1) hℓ₂
        have hs' : ∑ c : Fin n, (canonPath (fun c => (box₁ c).2 - (box₁ c).1) ℓ₂ c : ℤ) = (ℓ₂ : ℤ) := by
          exact_mod_cast hs
        rw [← hs', ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro c _; simp [x₂]
      rw [hx1_sum, hx2_sum] at h1
      omega
    refine ⟨rfl, rfl, hsum_diff, ?_⟩
    intro hℓ_eq
    subst hℓ_eq
    funext c i
    ext
    have hci := heq (e.symm (c, i))
    simp only [pack, boxPathWord, Equiv.apply_symm_apply] at hci
    omega

  -- Distinctness of emitted base words on `B_idx`
  have hemit_inj : Set.InjOn emitWord (B_idx : Set _) := by
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨a₀, ha₀⟩ : blockA6.Nonempty := ⟨fun i => if i.val < 2 then 2 else 0, by decide⟩
    simp only [B_idx, allLeaves, Finset.mem_coe, Finset.mem_map, Finset.mem_sigma,
      Finset.mem_range, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hp₁ hp₂
    rcases hp₁ with ⟨⟨⟨S₁, box₁⟩, k₁⟩, ⟨⟨⟨S₁', box₁'⟩, hbox₁, hsb₁⟩, hk₁⟩, hp₁_eq⟩
    rcases hp₂ with ⟨⟨⟨S₂, box₂⟩, k₂⟩, ⟨⟨⟨S₂', box₂'⟩, hbox₂, hsb₂⟩, hk₂⟩, hp₂_eq⟩
    have hp₁e : ((S₁, box₁), k₁) = p₁ := hp₁_eq
    have hp₂e : ((S₂, box₂), k₂) = p₂ := hp₂_eq
    subst hp₁e; subst hp₂e
    have hsb₁e : (S₁, box₁) = (S₁', box₁') := hsb₁.symm
    have hsb₂e : (S₂, box₂) = (S₂', box₂') := hsb₂.symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsb₁e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsb₂e
    have hle₁ : k₁ * T ≤ boxSlack box₁ :=
      (Nat.mul_le_mul_right T (Nat.lt_succ_iff.mp hk₁)).trans (Nat.div_mul_le_self _ _)
    have hle₂ : k₂ * T ≤ boxSlack box₂ :=
      (Nat.mul_le_mul_right T (Nat.lt_succ_iff.mp hk₂)).trans (Nat.div_mul_le_self _ _)
    have hres := hcoll (fun _ => a₀) (fun _ => a₀) (fun _ => ha₀) (fun _ => ha₀)
      S₁ S₂ box₁ box₂ (k₁ * T) (k₂ * T) hbox₁ hbox₂ hle₁ hle₂
      (fun k => by change (pack (fun _ => a₀) k).val + (emitWord ((S₁, box₁), k₁) k).val =
                          (pack (fun _ => a₀) k).val + (emitWord ((S₂, box₂), k₂) k).val; rw [heq])
    rcases hres with ⟨rfl, rfl, hdiff, _⟩
    have hk_eq : k₁ = k₂ := by
      have hmul : k₁ * T = k₂ * T := by omega
      exact Nat.eq_of_mul_eq_mul_right hT hmul
    subst hk_eq; rfl

  let B_code : Finset (Fin (6 * n) → Fin 3) := B_idx.image emitWord
  have hB_nonempty : B_code.Nonempty := by
    let S₀ : Fin n → Finset (Fin 6) := fun _ => ∅
    let det₀ : Fin n → ℕ × ℕ := fun _ => (0, 0)
    have hdet₀ : det₀ ∈ validDet S₀ := by
      rw [Fintype.mem_piFinset]; intro c; simp [S₀, det₀, groupIntervals]
    have hbr₀ : brList S₀ = [] := by
      have : brCoords S₀ = ∅ := by ext c; simp [brCoords, S₀]
      simp [brList, this]
    have hbox₀ : det₀ ∈ leafBoxes S₀ := by
      simp only [leafBoxes, Finset.mem_biUnion, List.mem_toFinset]
      exact ⟨det₀, hdet₀, by simp [hbr₀, branchBoxes]⟩
    refine ⟨emitWord ((S₀, det₀), 0), Finset.mem_image.mpr ⟨((S₀, det₀), 0), ?_, rfl⟩⟩
    simp only [B_idx, allLeaves, Finset.mem_map, Finset.mem_sigma, Finset.mem_range,
      Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    exact ⟨⟨(S₀, det₀), 0⟩, ⟨⟨⟨S₀, det₀⟩, hbox₀, rfl⟩, Nat.zero_lt_succ _⟩, rfl⟩

  let decodeB (w : Fin (6 * n) → Fin 3) : ((Fin n → Finset (Fin 6)) × (Fin n → ℕ × ℕ)) × ℕ :=
    if h : ∃ p ∈ B_idx, emitWord p = w then h.choose else ((fun _ => ∅, fun _ => (0, 0)), 0)
  have hdecodeB_spec : ∀ p ∈ B_idx, decodeB (emitWord p) = p := by
    intro p hp
    have hex : ∃ p' ∈ B_idx, emitWord p' = emitWord p := ⟨p, hp, rfl⟩
    dsimp [decodeB]; rw [dif_pos hex]
    exact hemit_inj hex.choose_spec.1 hp hex.choose_spec.2

  -- Assemble the `UnitStepCode (6 * n) T`
  let C : UnitStepCode (6 * n) T :=
    { A := A_code
      B := B_code
      A_nonempty := hA_nonempty
      B_nonempty := hB_nonempty
      q := fun a => (∑ c : Fin n, blockQ6 (unpack a c)) - L2
      al := fun w => emitAl (decodeB w)
      path := fun w u => boxPathWord (decodeB w).1.1 (decodeB w).1.2 ((decodeB w).2 * T + u)
      q_lt := by
        intro a ha
        rcases Finset.mem_image.mp ha with ⟨t, ht, rfl⟩
        rw [hunpack_pack]; rw [Finset.mem_filter] at ht; omega
      al_lt := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨p, hp, rfl⟩
        rw [hdecodeB_spec p hp]; dsimp [emitAl]
        split_ifs; exact hT; exact Nat.mod_lt _ hT
      path_zero := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨p, hp, rfl⟩
        rw [hdecodeB_spec p hp, add_zero]
      inv := by
        intro a ha a' ha' w hw w' hw' u hu u' hu' heq
        rcases Finset.mem_image.mp ha with ⟨ta, hta, rfl⟩
        rcases Finset.mem_image.mp ha' with ⟨ta', hta', rfl⟩
        rcases Finset.mem_image.mp hw with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.mp hw' with ⟨p', hp', rfl⟩
        rw [hdecodeB_spec p hp] at hu heq
        rw [hdecodeB_spec p' hp'] at hu' heq
        rw [hunpack_pack, hunpack_pack]
        simp only [A_tup, Finset.mem_filter, Fintype.mem_piFinset] at hta hta'
        have hp_mem := hp; have hp'_mem := hp'
        simp only [B_idx, allLeaves, Finset.mem_map, Finset.mem_sigma, Finset.mem_range,
          Finset.mem_univ, true_and, Function.Embedding.coeFn_mk] at hp_mem hp'_mem
        rcases hp_mem with ⟨⟨⟨S₁, box₁⟩, k₁⟩, ⟨⟨⟨S₁', box₁'⟩, hbox₁, hsb₁⟩, hk₁⟩, hp_eq⟩
        rcases hp'_mem with ⟨⟨⟨S₂, box₂⟩, k₂⟩, ⟨⟨⟨S₂', box₂'⟩, hbox₂, hsb₂⟩, hk₂⟩, hp'_eq⟩
        have hpe : ((S₁, box₁), k₁) = p := hp_eq
        have hp'e : ((S₂, box₂), k₂) = p' := hp'_eq
        subst hpe; subst hp'e
        have hsb₁e : (S₁, box₁) = (S₁', box₁') := hsb₁.symm
        have hsb₂e : (S₂, box₂) = (S₂', box₂') := hsb₂.symm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsb₁e
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hsb₂e
        dsimp [emitAl] at hu hu'
        have hℓ₁ : k₁ * T + u ≤ boxSlack box₁ := by
          split_ifs at hu with hlt
          · have : u = 0 := Nat.le_zero.mp hu; subst this; rw [add_zero]
            exact (Nat.mul_le_mul_right T (Nat.le_of_lt hlt)).trans (Nat.div_mul_le_self _ _)
          · have hkeq : k₁ = boxSlack box₁ / T := by dsimp only at hk₁; omega
            rw [hkeq]; have hdiv := Nat.div_add_mod' (boxSlack box₁) T; omega
        have hℓ₂ : k₂ * T + u' ≤ boxSlack box₂ := by
          split_ifs at hu' with hlt
          · have : u' = 0 := Nat.le_zero.mp hu'; subst this; rw [add_zero]
            exact (Nat.mul_le_mul_right T (Nat.le_of_lt hlt)).trans (Nat.div_mul_le_self _ _)
          · have hkeq : k₂ = boxSlack box₂ / T := by dsimp only at hk₂; omega
            rw [hkeq]; have hdiv := Nat.div_add_mod' (boxSlack box₂) T; omega
        obtain ⟨rfl, rfl, hsum_diff, huniq⟩ := hcoll ta ta' hta.1 hta'.1 S₁ S₂ box₁ box₂
          (k₁ * T + u) (k₂ * T + u') hbox₁ hbox₂ hℓ₁ hℓ₂ heq
        have hq_range : (-(T : ℤ)) < ((k₂ * T + u' : ℕ) : ℤ) - ((k₁ * T + u : ℕ) : ℤ) ∧
            ((k₂ * T + u' : ℕ) : ℤ) - ((k₁ * T + u : ℕ) : ℤ) < (T : ℤ) := by
          have hsum_ta : (∑ c : Fin n, (blockQ6 (ta c) : ℤ)) = ((∑ c : Fin n, blockQ6 (ta c) : ℕ) : ℤ) := by
            push_cast; rfl
          have hsum_ta' : (∑ c : Fin n, (blockQ6 (ta' c) : ℤ)) = ((∑ c : Fin n, blockQ6 (ta' c) : ℕ) : ℤ) := by
            push_cast; rfl
          rw [hsum_ta, hsum_ta'] at hsum_diff
          have := hta.2.1; have := hta.2.2; have := hta'.2.1; have := hta'.2.2
          omega
        have hk_eq : k₁ = k₂ := by
          have hk₁_le : k₁ ≤ boxSlack box₁ / T := Nat.lt_succ_iff.mp hk₁
          have hk₂_le : k₂ ≤ boxSlack box₁ / T := Nat.lt_succ_iff.mp hk₂
          rcases lt_trichotomy k₁ k₂ with hlt | heqk | hgt
          · have hu0 : u = 0 := by
              have hlt' : k₁ < boxSlack box₁ / T := lt_of_lt_of_le hlt hk₂_le
              rw [if_pos hlt'] at hu; omega
            have hstep : (k₁ + 1) * T ≤ k₂ * T := Nat.mul_le_mul_right T hlt
            push_cast at hq_range; nlinarith
          · exact heqk
          · have hu'0 : u' = 0 := by
              have hlt' : k₂ < boxSlack box₁ / T := lt_of_lt_of_le hgt hk₁_le
              rw [if_pos hlt'] at hu'; omega
            have hstep : (k₂ + 1) * T ≤ k₁ * T := Nat.mul_le_mul_right T hgt
            push_cast at hq_range; nlinarith
        subst hk_eq
        refine ⟨rfl, ?_, ?_⟩
        · have hsum_ta : (∑ c : Fin n, (blockQ6 (ta c) : ℤ)) = ((∑ c : Fin n, blockQ6 (ta c) : ℕ) : ℤ) := by
            push_cast; rfl
          have hsum_ta' : (∑ c : Fin n, (blockQ6 (ta' c) : ℤ)) = ((∑ c : Fin n, blockQ6 (ta' c) : ℕ) : ℤ) := by
            push_cast; rfl
          rw [hsum_ta, hsum_ta'] at hsum_diff
          have := hta.2.1; have := hta'.2.1
          push_cast at hsum_diff ⊢; omega
        · intro hu_eq; subst hu_eq; exact congrArg pack (huniq rfl) }

  refine ⟨C, ?_, ?_⟩
  · -- Verify C.scorePoly = winPoly T (Q1 ^ n)
    ext r
    rw [UnitStepCode.scorePoly_coeff]
    unfold winPoly
    rw [poly_coeff_sum]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range]
    split_ifs with hr
    · set k := bestWindowStart T (Q1 ^ n) + r
      have hcoeff : (Q1 ^ n).coeff k =
          ((Fintype.piFinset (fun _ : Fin n => blockA6)).filter
            (fun t => ∑ c : Fin n, blockQ6 (t c) = k)).card := by
        dsimp only [Q1]
        rw [← blockA6_scorePoly]
        exact poly_pow_coeff_eq_card blockA6 blockQ6 3 blockA6_q_lt n k
      rw [hcoeff]
      apply Finset.card_bij (fun a _ => unpack a)
      · intro a ha
        simp only [C, A_code, A_tup, Finset.mem_filter, Finset.mem_image] at ha
        rcases ha with ⟨⟨t, ⟨ht, hlo, hhi⟩, rfl⟩, hq⟩
        rw [hunpack_pack] at hq ⊢
        exact Finset.mem_filter.mpr ⟨ht, by omega⟩
      · intro a₁ _ a₂ _ h; rw [← hpack_unpack a₁, ← hpack_unpack a₂, h]
      · intro t ht
        rw [Finset.mem_filter] at ht
        refine ⟨pack t, ?_, hunpack_pack t⟩
        simp only [C, A_code, A_tup, Finset.mem_filter, Finset.mem_image]
        refine ⟨⟨t, ⟨ht.1, by omega, by omega⟩, rfl⟩, ?_⟩
        rw [hunpack_pack]; omega
    · rfl
  · -- Verify C.allowPoly matches equation (9)
    -- Express C.allowPoly as ∑ p ∈ B_idx, X^(emitAl p)
    have hallow_sum : C.allowPoly = ∑ p ∈ B_idx, Polynomial.X ^ (emitAl p) := by
      have h1 : C.allowPoly = ∑ w ∈ C.B, Polynomial.X ^ (C.al w) := by
        ext r
        rw [UnitStepCode.allowPoly_coeff, poly_coeff_sum]
        simp only [Polynomial.coeff_X_pow]
        have hfilt : (∑ w ∈ C.B, if r = C.al w then (1 : ℕ) else 0) = (C.B.filter (fun w => C.al w = r)).card := by
          rw [Finset.card_filter]
          apply Finset.sum_congr rfl; intro w _; simp [eq_comm]
        rw [hfilt]
        split_ifs with hr
        · rfl
        · symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w hw hEq; have := C.al_lt w hw; omega
      rw [h1]
      change ∑ w ∈ B_idx.image emitWord, Polynomial.X ^ (emitAl (decodeB w)) = _
      rw [Finset.sum_image hemit_inj]
      apply Finset.sum_congr rfl
      intro p hp; rw [hdecodeB_spec p hp]
    rw [hallow_sum]
    -- Collapse the inner `k ∈ range (boxSlack / T + 1)` sum to `C (boxSlack / T) + X ^ (boxSlack % T)`
    have hstep1 : ∑ p ∈ B_idx, Polynomial.X ^ (emitAl p) =
        ∑ S : Fin n → Finset (Fin 6),
          ∑ det ∈ validDet S,
            adaptiveDP T (brCoords S).card (detSlack S det) := by
      -- First rewrite ∑ p ∈ B_idx as ∑ sb ∈ allLeaves, (C (boxSlack sb.2 / T) + X ^ (boxSlack sb.2 % T))
      have hB_eq : ∑ p ∈ B_idx, Polynomial.X ^ (emitAl p) =
          ∑ sb ∈ allLeaves, (Polynomial.C (boxSlack sb.2 / T) + Polynomial.X ^ (boxSlack sb.2 % T)) := by
        unfold B_idx
        rw [Finset.sum_map, Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro sb _
        have h1 : ∀ k : ℕ, (Polynomial.X : Polynomial ℕ) ^ emitAl (sb, k) =
            if k < boxSlack sb.2 / T then 1 else Polynomial.X ^ (boxSlack sb.2 % T) := by
          intro k; dsimp only [emitAl]; split_ifs <;> simp
        have hsum_eq : ∑ k ∈ Finset.range (boxSlack sb.2 / T + 1),
            (Polynomial.X : Polynomial ℕ) ^ emitAl (sb, k) =
            (∑ k ∈ Finset.range (boxSlack sb.2 / T), (1 : Polynomial ℕ)) +
            Polynomial.X ^ (boxSlack sb.2 % T) := by
          simp_rw [h1]
          rw [Finset.sum_range_succ, if_neg (lt_irrefl _)]
          congr 1
          exact Finset.sum_congr rfl (fun k hk => if_pos (Finset.mem_range.mp hk))
        change ∑ k ∈ Finset.range (boxSlack sb.2 / T + 1), (Polynomial.X : Polynomial ℕ) ^ emitAl (sb, k) = _
        rw [hsum_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ← Polynomial.C_eq_natCast]
        simp
      rw [hB_eq]
      unfold allLeaves
      rw [Finset.sum_map, Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro S _
      -- Disjointness of `branchBoxes` across distinct `det ∈ validDet S`
      have hdisj : ∀ det₁ ∈ validDet S, ∀ det₂ ∈ validDet S, det₁ ≠ det₂ →
          Disjoint (branchBoxes T (brList S) (detSlack S det₁) det₁).toFinset
                   (branchBoxes T (brList S) (detSlack S det₂) det₂).toFinset := by
        intro det₁ hdet₁ det₂ hdet₂ hne
        rw [Finset.disjoint_left]
        intro box hb₁ hb₂
        rw [List.mem_toFinset] at hb₁ hb₂
        apply hne; funext c
        by_cases h1 : (S c).card = 1
        · rw [Fintype.mem_piFinset] at hdet₁ hdet₂
          have hd1 := hdet₁ c; have hd2 := hdet₂ c
          rw [if_pos h1, Finset.mem_singleton] at hd1 hd2
          exact hd1.trans hd2.symm
        · have hc_not : c ∉ brList S := by
            rw [← List.mem_toFinset, hbrList_toFinset]; simp [brCoords, h1]
          have h1' := branchBoxes_agree_outside T (brList S) (detSlack S det₁) det₁ box hb₁ c hc_not
          have h2' := branchBoxes_agree_outside T (brList S) (detSlack S det₂) det₂ box hb₂ c hc_not
          exact h1'.symm.trans h2'
      rw [Finset.sum_biUnion hdisj]
      apply Finset.sum_congr rfl
      intro det hdet
      -- Connect Finset sum over `(branchBoxes ...).toFinset` to List sum via `branchBoxes_nodup`
      have hslack_eq : ∀ box ∈ (branchBoxes T (brList S) (detSlack S det) det).toFinset,
          boxSlack box = detSlack S det + ∑ c ∈ (brList S).toFinset, ((box c).2 - (box c).1) := by
        intro box hbox
        rw [List.mem_toFinset] at hbox
        rw [hbrList_toFinset]
        unfold boxSlack detSlack
        have hpart : Finset.univ = detCoords S ∪ brCoords S := by
          ext c; simp [detCoords, brCoords]; tauto
        have hd : Disjoint (detCoords S) (brCoords S) := by
          rw [Finset.disjoint_left]; intro c h1 h2; simp [detCoords, brCoords] at h1 h2; exact h1 h2
        rw [hpart, Finset.sum_union hd]
        congr 1
        apply Finset.sum_congr rfl
        intro c hc
        have hc_not : c ∉ brList S := by
          rw [← List.mem_toFinset, hbrList_toFinset]
          simp only [detCoords, brCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          exact hc
        rw [branchBoxes_agree_outside T (brList S) (detSlack S det) det box hbox c hc_not]
      calc ∑ box ∈ (branchBoxes T (brList S) (detSlack S det) det).toFinset,
            (Polynomial.C (boxSlack box / T) + Polynomial.X ^ (boxSlack box % T))
          = ∑ box ∈ (branchBoxes T (brList S) (detSlack S det) det).toFinset,
              (Polynomial.C ((detSlack S det + ∑ c ∈ (brList S).toFinset, ((box c).2 - (box c).1)) / T) +
               Polynomial.X ^ ((detSlack S det + ∑ c ∈ (brList S).toFinset, ((box c).2 - (box c).1)) % T)) :=
            Finset.sum_congr rfl (fun box hbox => by rw [hslack_eq box hbox])
        _ = ((branchBoxes T (brList S) (detSlack S det) det).map (fun box =>
              let tot := detSlack S det + ∑ c ∈ (brList S).toFinset, ((box c).2 - (box c).1)
              Polynomial.C (tot / T) + Polynomial.X ^ (tot % T))).sum :=
            list_map_sum_eq_toFinset_sum _ _ (branchBoxes_nodup T (brList S) (detSlack S det) det (hbrList_nodup S))
        _ = adaptiveDP T (brCoords S).card (detSlack S det) := by
            rw [← hbrList_len S]; exact branchBoxes_poly T (brList S) (detSlack S det) det (hbrList_nodup S)
    rw [hstep1]
    -- Group `S` by `B_set = brCoords S ⊆ Fin n`, then by `b = B_set.card ∈ Finset.range (n + 1)`
    -- For fixed `B_set` of size `b`, the sum over `(S, det)` with `brCoords S = B_set` splits as
    -- `(6^b)` choices for `S` on `B_set` times `∑_{s=0}^{2(n-b)} [X^s](detSlackPoly6^(n-b)) * adaptiveDP T b s`!
    have hgroup_Bset :
        ∑ S : Fin n → Finset (Fin 6), ∑ det ∈ validDet S, adaptiveDP T (brCoords S).card (detSlack S det) =
        ∑ B_set : Finset (Fin n),
          Polynomial.C (6 ^ B_set.card) *
          ∑ s ∈ Finset.range (2 * (n - B_set.card) + 1),
            Polynomial.C ((detSlackPoly6 ^ (n - B_set.card)).coeff s) * adaptiveDP T B_set.card s := by
      -- Partition `Fin n → Finset (Fin 6)` by `brCoords S = B_set`
      rw [← Finset.sum_fiberwise_of_maps_to (g := brCoords) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl
      intro B_set _
      -- Bijection between `{(S, det) : brCoords S = B_set, det ∈ validDet S}` and
      -- `(B_set → {S : |S| = 1}) × (B_setᶜ → detPairs6)`
      let brMasks := Finset.univ.filter (fun S : Finset (Fin 6) => S.card = 1)
      let fiber := (Finset.univ.filter (fun S : Fin n → Finset (Fin 6) => brCoords S = B_set)).sigma validDet
      have hfib_sum :
          ∑ S ∈ Finset.univ.filter (fun S : Fin n → Finset (Fin 6) => brCoords S = B_set),
            ∑ det ∈ validDet S, adaptiveDP T (brCoords S).card (detSlack S det) =
          ∑ p ∈ fiber, adaptiveDP T B_set.card (detSlack p.1 p.2) := by
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro S hS
        rw [Finset.mem_filter] at hS
        rw [hS.2]
      rw [hfib_sum]
      -- Equivalence `Fin (n - B_set.card) ≃ {c : Fin n // c ∉ B_set}`
      let eCompl : Fin (n - B_set.card) ≃ {c : Fin n // c ∉ B_set} :=
        (Fintype.equivFinOfCardEq (by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe])).symm
      -- Map `p ∈ fiber` to `(f_br, f_det)` where `f_br : {c // c ∈ B_set} → brMasks` and
      -- `f_det : Fin (n - B_set.card) → detPairs6`
      let domBr := Fintype.piFinset (fun _ : {c : Fin n // c ∈ B_set} => brMasks)
      let domDet := Fintype.piFinset (fun _ : Fin (n - B_set.card) => detPairs6)
      have hcard_br : domBr.card = 6 ^ B_set.card := by
        rw [Fintype.card_piFinset]
        simp [brMasks, branchMasks6_card]
      have hbij :
          ∑ p ∈ fiber, adaptiveDP T B_set.card (detSlack p.1 p.2) =
          ∑ q ∈ domBr ×ˢ domDet,
            adaptiveDP T B_set.card (∑ k : Fin (n - B_set.card), ((q.2 k).2.2 - (q.2 k).2.1)) := by
        apply Finset.sum_bij (fun p _ =>
          (fun c : {c : Fin n // c ∈ B_set} => p.1 c.1,
           fun k : Fin (n - B_set.card) => (p.1 (eCompl k).1, p.2 (eCompl k).1)))
        · intro p hp
          simp only [fiber, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
            Fintype.mem_piFinset] at hp
          rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
          refine ⟨fun c => ?_, fun k => ?_⟩
          · have hc : c.1 ∈ brCoords p.1 := by rw [hp.1]; exact c.2
            simp only [brMasks, brCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
            exact hc
          · have hk : (eCompl k).1 ∉ brCoords p.1 := by rw [hp.1]; exact (eCompl k).2
            simp only [brCoords, Finset.mem_filter, Finset.mem_univ, true_and] at hk
            have hdet_k := Fintype.mem_piFinset.mp hp.2 (eCompl k).1
            rw [if_neg hk, List.mem_toFinset] at hdet_k
            simp only [detPairs6, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_image, List.mem_toFinset]
            exact ⟨p.1 (eCompl k).1, hk, p.2 (eCompl k).1, hdet_k, rfl⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [fiber, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
            Fintype.mem_piFinset] at hp₁ hp₂
          have hfst := congrArg Prod.fst heq
          have hsnd := congrArg Prod.snd heq
          have hS : p₁.1 = p₂.1 := by
            funext c
            by_cases hc : c ∈ B_set
            · exact congr_fun hfst ⟨c, hc⟩
            · have := congr_fun hsnd (eCompl.symm ⟨c, hc⟩)
              have := congrArg Prod.fst this
              simpa using this
          have hdet : p₁.2 = p₂.2 := by
            funext c
            by_cases hc : c ∈ B_set
            · have hc1 : (p₁.1 c).card = 1 := by
                have : c ∈ brCoords p₁.1 := by rw [hp₁.1]; exact hc
                simpa [brCoords] using this
              have hc2 : (p₂.1 c).card = 1 := by rw [← hS]; exact hc1
              have hd1 := Fintype.mem_piFinset.mp hp₁.2 c; have hd2 := Fintype.mem_piFinset.mp hp₂.2 c
              rw [if_pos hc1, Finset.mem_singleton] at hd1
              rw [if_pos hc2, Finset.mem_singleton] at hd2
              exact hd1.trans hd2.symm
            · have := congr_fun hsnd (eCompl.symm ⟨c, hc⟩)
              have := congrArg Prod.snd this
              simpa using this
          exact Sigma.ext hS (heq_of_eq hdet)
        · intro q hq
          rw [Finset.mem_product] at hq
          have hq1 : ∀ c : {c : Fin n // c ∈ B_set}, q.1 c ∈ brMasks :=
            (Fintype.mem_piFinset (t := fun _ => brMasks)).mp hq.1
          have hq2 : ∀ k : Fin (n - B_set.card), q.2 k ∈ detPairs6 :=
            (Fintype.mem_piFinset (t := fun _ => detPairs6)).mp hq.2
          let S : Fin n → Finset (Fin 6) := fun c =>
            if hc : c ∈ B_set then q.1 ⟨c, hc⟩ else (q.2 (eCompl.symm ⟨c, hc⟩)).1
          let det : Fin n → ℕ × ℕ := fun c =>
            if hc : c ∈ B_set then (0, 0) else (q.2 (eCompl.symm ⟨c, hc⟩)).2
          have hbrS : brCoords S = B_set := by
            ext c; simp only [brCoords, Finset.mem_filter, Finset.mem_univ, true_and, S]
            split_ifs with hc
            · have := hq1 ⟨c, hc⟩; simp only [brMasks, Finset.mem_filter, Finset.mem_univ, true_and] at this
              exact ⟨fun _ => hc, fun _ => this⟩
            · have hmem := (mem_detPairs6_iff _).mp (hq2 (eCompl.symm ⟨c, hc⟩))
              exact ⟨fun h => (hmem.1 h).elim, fun h => (hc h).elim⟩
          refine ⟨⟨S, det⟩, ?_, ?_⟩
          · simp only [fiber, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨hbrS, Fintype.mem_piFinset.mpr (fun c => ?_)⟩
            by_cases hc : c ∈ B_set
            · have hcard1 : (S c).card = 1 := by
                have : c ∈ brCoords S := by rw [hbrS]; exact hc
                simpa [brCoords] using this
              rw [if_pos hcard1, Finset.mem_singleton]; simp [det, hc]
            · have hcard1 : (S c).card ≠ 1 := by
                have : c ∉ brCoords S := by rw [hbrS]; exact hc
                simpa [brCoords] using this
              rw [if_neg hcard1, List.mem_toFinset]
              have hmem := (mem_detPairs6_iff _).mp (hq2 (eCompl.symm ⟨c, hc⟩))
              simp only [S, det, dif_neg hc]
              exact hmem.2
          · apply Prod.ext
            · funext ⟨c, hc⟩; simp [S, hc]
            · funext k
              have hk : (eCompl k).1 ∉ B_set := (eCompl k).2
              apply Prod.ext <;> simp [S, det, hk]
        · intro p hp
          simp only [fiber, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          congr 1
          unfold detSlack
          have hdetC : detCoords p.1 = Finset.univ.filter (fun c => c ∉ B_set) := by
            ext c
            have := Finset.ext_iff.mp hp.1 c
            simp only [detCoords, brCoords, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢
            exact not_congr this
          rw [hdetC]
          symm
          apply Finset.sum_bij (fun k _ => (eCompl k).1)
          · intro k _; simp [(eCompl k).2]
          · intro k₁ _ k₂ _ h; exact eCompl.injective (Subtype.ext h)
          · intro c hc
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
            exact ⟨eCompl.symm ⟨c, hc⟩, Finset.mem_univ _, by simp⟩
          · intro _ _; rfl
      rw [hbij, Finset.sum_product]
      dsimp only
      rw [Finset.sum_const, nsmul_eq_mul, hcard_br, ← Polynomial.C_eq_natCast]
      congr 1
      -- Partition `domDet` by total slack `s ∈ Finset.range (2 * (n - B_set.card) + 1)`
      have hslack_lt : ∀ f ∈ domDet,
          (∑ k : Fin (n - B_set.card), ((f k).2.2 - (f k).2.1)) ∈ Finset.range (2 * (n - B_set.card) + 1) := by
        intro f hf
        have hf' := (Fintype.mem_piFinset (t := fun _ => detPairs6)).mp hf
        rw [Finset.mem_range]
        have hle : ∑ k : Fin (n - B_set.card), ((f k).2.2 - (f k).2.1) ≤
            ∑ _k : Fin (n - B_set.card), 2 :=
          Finset.sum_le_sum (fun k _ => Nat.le_of_lt_succ (detPairs6_slack_lt (f k) (hf' k)))
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
        omega
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun f => ∑ k : Fin (n - B_set.card), ((f k).2.2 - (f k).2.1))
        (t := Finset.range (2 * (n - B_set.card) + 1)) hslack_lt]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_congr rfl (fun f hf => by rw [(Finset.mem_filter.mp hf).2])]
      rw [Finset.sum_const, nsmul_eq_mul, ← Polynomial.C_eq_natCast]
      congr 2
      rw [← detPairs6_poly, poly_pow_coeff_eq_card detPairs6 (fun p => p.2.2 - p.2.1) 3 detPairs6_slack_lt]
      rfl
    rw [hgroup_Bset]
    -- Group `B_set : Finset (Fin n)` by `b = B_set.card ∈ Finset.range (n + 1)`
    have hcard_mem : ∀ B_set : Finset (Fin n), B_set.card ∈ Finset.range (n + 1) := by
      intro B_set
      rw [Finset.mem_range]
      have : B_set.card ≤ n := by simpa using Finset.card_le_univ B_set
      omega
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
      (fun B_set _ => hcard_mem B_set)]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.sum_congr rfl (fun B_set hB => by rw [(Finset.mem_filter.mp hB).2])]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcnt : (Finset.univ.filter (fun B_set : Finset (Fin n) => B_set.card = b)).card = Nat.choose n b := by
      have : Finset.univ.filter (fun B_set : Finset (Fin n) => B_set.card = b) =
          (Finset.univ : Finset (Fin n)).powersetCard b := by
        ext B_set; simp [Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcnt, ← mul_assoc]
    congr 1
    simp [Polynomial.C_mul]

end InfoTheory.PaperProofs.ZeroErrorTernaryAdderMac
