import InfoTheory.PaperProofs.MismatchMultiletterLMSupport.Capacity
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! The joint law of the codeword, the output and an LM competitor, and the symbolwise
Fano bound used in Step 5 of the converse. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.MismatchMultiletterLM

open InfoTheory.Bridge

section Laws

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

theorem probDist_ext {P Q : ProbDist A} (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P
  cases Q
  congr
  exact funext h

theorem map_pmf_eq (P : ProbDist A) (f : A → B) (b : B) [DecidableEq B] :
    (P.map f).pmf b = ∑ a, P.pmf a * (if f a = b then 1 else 0) := by
  simp only [ProbDist.map, mul_ite, mul_one, mul_zero]
  exact Finset.sum_congr rfl fun a _ => by congr

theorem sum_map_mul (P : ProbDist A) (f : A → B) (g : B → ℝ) :
    ∑ b, (P.map f).pmf b * g b = ∑ a, P.pmf a * g (f a) := by
  classical
  simp only [map_pmf_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

theorem snd_pmf_eq_sum (P : ProbDist (A × B)) (b : B) :
    P.snd.pmf b = ∑ a, P.pmf (a, b) := rfl

theorem pmf_eq_zero_of_snd (P : ProbDist (A × B)) {b : B} (h : P.snd.pmf b = 0) (a : A) :
    P.pmf (a, b) = 0 :=
  le_antisymm (h ▸ Known.pmf_le_snd P a b) (P.nonneg _)

private theorem competitor_sum_left (J Q : ProbDist (A × B)) (h : Q.snd = J.snd)
    (f : A → B → ℝ) :
    ∑ w : A × B × A, J.pmf (w.1, w.2.1) * Q.pmf (w.2.2, w.2.1) / Q.snd.pmf w.2.1 *
      f w.1 w.2.1 = ∑ ab, J.pmf ab * f ab.1 ab.2 := by
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_mul, ← Finset.sum_div, ← Finset.mul_sum, ← snd_pmf_eq_sum]
  by_cases hb : Q.snd.pmf b = 0
  · rw [pmf_eq_zero_of_snd J (h ▸ hb) a]
    simp
  · rw [mul_div_assoc, div_self hb, mul_one]

private theorem competitor_sum_right (J Q : ProbDist (A × B)) (h : Q.snd = J.snd)
    (f : A → B → ℝ) :
    ∑ w : A × B × A, J.pmf (w.1, w.2.1) * Q.pmf (w.2.2, w.2.1) / Q.snd.pmf w.2.1 *
      f w.2.2 w.2.1 = ∑ ab, Q.pmf ab * f ab.1 ab.2 := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun a b => Q.pmf (a, b) * f a b)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  simp_rw [mul_div_assoc]
  rw [← Finset.sum_mul, ← snd_pmf_eq_sum, ← h]
  by_cases hb : Q.snd.pmf b = 0
  · rw [pmf_eq_zero_of_snd Q hb a]
    simp
  · field_simp

/-- The law of `(X, Y, Z)`: `(X, Y)` has law `J`, `(Z, Y)` has law `Q`, and `Z` is
conditionally independent of `X` given `Y`. -/
noncomputable def competitorLaw (J Q : ProbDist (A × B)) (h : Q.snd = J.snd) :
    ProbDist (A × B × A) where
  pmf w := J.pmf (w.1, w.2.1) * Q.pmf (w.2.2, w.2.1) / Q.snd.pmf w.2.1
  nonneg w := div_nonneg (mul_nonneg (J.nonneg _) (Q.nonneg _)) (Q.snd.nonneg _)
  sum_one := by
    simpa [J.sum_one] using competitor_sum_left J Q h (fun _ _ => 1)

theorem competitorLaw_left (J Q : ProbDist (A × B)) (h : Q.snd = J.snd) (f : A → B → ℝ) :
    ∑ w, (competitorLaw J Q h).pmf w * f w.1 w.2.1 = ∑ ab, J.pmf ab * f ab.1 ab.2 :=
  competitor_sum_left J Q h f

theorem competitorLaw_right (J Q : ProbDist (A × B)) (h : Q.snd = J.snd) (f : A → B → ℝ) :
    ∑ w, (competitorLaw J Q h).pmf w * f w.2.2 w.2.1 = ∑ ab, Q.pmf ab * f ab.1 ab.2 :=
  competitor_sum_right J Q h f

theorem fst_sum_mul (P : ProbDist (A × B)) (f : A → ℝ) :
    ∑ ab, P.pmf ab * f ab.1 = ∑ a, P.fst.pmf a * f a := by
  simp only [Fintype.sum_prod_type, ProbDist.fst, Finset.sum_mul]

theorem competitorLaw_map_fst (J Q : ProbDist (A × B)) (h : Q.snd = J.snd) :
    (competitorLaw J Q h).map (fun w => w.1) = J.fst := by
  classical
  refine probDist_ext fun a => ?_
  rw [map_pmf_eq, competitorLaw_left J Q h (fun x _ => if x = a then 1 else 0),
    fst_sum_mul J (fun x => if x = a then 1 else 0)]
  simp

theorem competitorLaw_map_competitor (J Q : ProbDist (A × B)) (h : Q.snd = J.snd) :
    (competitorLaw J Q h).map (fun w => w.2.2) = Q.fst := by
  classical
  refine probDist_ext fun a => ?_
  rw [map_pmf_eq, competitorLaw_right J Q h (fun x _ => if x = a then 1 else 0),
    fst_sum_mul Q (fun x => if x = a then 1 else 0)]
  simp

theorem competitorLaw_mapPair (J Q : ProbDist (A × B)) (h : Q.snd = J.snd) :
    (competitorLaw J Q h).mapPair (fun w => w.1) (fun w => w.2.1) = J := by
  classical
  refine probDist_ext fun ab => ?_
  unfold ProbDist.mapPair
  rw [map_pmf_eq, competitorLaw_left J Q h (fun x y => if (x, y) = ab then 1 else 0)]
  simp

end Laws

section Fano

variable {X B : Type*} [Fintype X] [Fintype B] {n : ℕ}

theorem log_two_mul_log2 (x : ℝ) : Real.log 2 * log2 x = Real.log x := by
  unfold log2
  have h : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp

theorem condEntropy_le_of_leftInverse {A A' : Type*} [Fintype A] [Fintype A']
    (Q : ProbDist (A × B)) (r : A → A') (g : A' → A)
    (hg : ∀ ab, Q.pmf ab ≠ 0 → g (r ab.1) = ab.1) :
    condEntropy Q ≤ condEntropy (Q.map (fun ab => (r ab.1, ab.2))) := by
  classical
  set Q' := Q.map (fun ab => (r ab.1, ab.2)) with hQ'
  have hback : Q'.map (fun ab => (g ab.1, ab.2)) = Q := by
    refine probDist_ext fun ab => ?_
    rw [map_pmf_eq, hQ', sum_map_mul Q (fun ab => (r ab.1, ab.2))
      (fun cd => if (g cd.1, cd.2) = ab then 1 else 0)]
    have hterm (cd : A × B) : Q.pmf cd * (if (g (r cd.1), cd.2) = ab then (1 : ℝ) else 0) =
        Q.pmf cd * (if cd = ab then 1 else 0) := by
      by_cases h : Q.pmf cd = 0
      · simp [h]
      · rw [hg cd h]
    simp_rw [hterm]
    simp
  have hsnd : Q'.snd = Q.snd := by
    refine probDist_ext fun b => ?_
    have h1 (P : ProbDist (A' × B)) : P.snd.pmf b = ∑ cd, P.pmf cd * (if cd.2 = b then 1 else 0) := by
      simp [ProbDist.snd, Fintype.sum_prod_type]
    have h2 (P : ProbDist (A × B)) : P.snd.pmf b = ∑ cd, P.pmf cd * (if cd.2 = b then 1 else 0) := by
      simp [ProbDist.snd, Fintype.sum_prod_type]
    rw [h1, h2, hQ', sum_map_mul Q (fun ab => (r ab.1, ab.2)) (fun cd => if cd.2 = b then 1 else 0)]
  have h := shannonEntropy_map_le (fun ab : A' × B => (g ab.1, ab.2)) Q'
  rw [hback] at h
  unfold condEntropy
  rw [hsnd]
  linarith

/-- The binary entropy bound for one symbol with an estimator, in nats. -/
theorem fano_nats {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (P : ProbDist (A × B)) (g : B → A) :
    Real.log 2 * condEntropy P ≤
      Real.binEntropy (∑ ab, P.pmf ab * (if g ab.2 ≠ ab.1 then 1 else 0)) +
        (∑ ab, P.pmf ab * (if g ab.2 ≠ ab.1 then 1 else 0)) * Real.log (Fintype.card A) := by
  have he : estErrorProb P g = ∑ ab, P.pmf ab * (if g ab.2 ≠ ab.1 then 1 else 0) := by
    unfold estErrorProb
    refine Finset.sum_congr rfl fun ab _ => ?_
    rw [mul_ite, mul_one, mul_zero]
    congr
  have h := mul_le_mul_of_nonneg_left (fano_inequality_card P g) (Real.log_pos one_lt_two).le
  rw [mul_add, mul_left_comm, log_two_mul_log2,
    Known.binaryEntropy_eq_binEntropy (estErrorProb_nonneg P g) (estErrorProb_le_one P g), he] at h
  refine h.trans_eq ?_
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp

/-- Averaging the binary entropy over the symbols. -/
theorem sum_fano_le (hn : 0 < n) (e : Fin n → ℝ) (he0 : ∀ i, 0 ≤ e i) (he1 : ∀ i, e i ≤ 1)
    {δ L : ℝ} (hL : 0 ≤ L) (hsum : ∑ i, e i ≤ n * δ) (hδ' : δ ≤ 1 / 2) :
    ∑ i, (Real.binEntropy (e i) + e i * L) ≤ n * (Real.binEntropy δ + δ * L) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hw : ∑ _i : Fin n, (1 : ℝ) / n = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hn'.ne'
  have hJ := Real.strictConcave_binEntropy.concaveOn.le_map_sum (t := Finset.univ)
    (w := fun _ : Fin n => (1 : ℝ) / n) (p := e) (fun _ _ => by positivity)
    hw (fun i _ => ⟨he0 i, he1 i⟩)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hJ
  have hmδ : 1 / (n : ℝ) * ∑ i, e i ≤ δ := by
    rw [one_div, inv_mul_le_iff₀ hn']
    exact hsum
  have hm0 : 0 ≤ 1 / (n : ℝ) * ∑ i, e i :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => he0 i)
  have hmono : Real.binEntropy (1 / (n : ℝ) * ∑ i, e i) ≤ Real.binEntropy δ := by
    refine Real.binEntropy_strictMonoOn.monotoneOn ⟨hm0, ?_⟩ ⟨hm0.trans hmδ, ?_⟩ hmδ
    · linarith
    · linarith
  have hs : ∑ i, Real.binEntropy (e i) ≤ n * Real.binEntropy δ := by
    have h := hJ.trans hmono
    rw [one_div, inv_mul_le_iff₀ hn'] at h
    exact h
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have h2 := mul_le_mul_of_nonneg_right hsum hL
  linarith

/-- Fano's inequality for the class of one symbol. -/
theorem coordinate_fano [Nonempty X] [DecidableEq X] (Q : ProbDist ((Fin n → X) × B))
    (r : X → X) (φ : B → Fin n → X) (i : Fin n) :
    Real.log 2 * condEntropy ((Q.map (fun ab => ((fun j => r (ab.1 j) : Fin n → X), ab.2))).map
        (fun xy => (xy.1 i, xy.2))) ≤
      Real.binEntropy (∑ ab, Q.pmf ab * (if r (φ ab.2 i) ≠ r (ab.1 i) then (1 : ℝ) else 0)) +
        (∑ ab, Q.pmf ab * (if r (φ ab.2 i) ≠ r (ab.1 i) then (1 : ℝ) else 0)) *
          Real.log (Fintype.card X) := by
  have h := fano_nats ((Q.map (fun ab => ((fun j => r (ab.1 j) : Fin n → X), ab.2))).map
    (fun xy => (xy.1 i, xy.2))) (fun b => r (φ b i))
  rw [sum_map_mul (Q.map (fun ab => ((fun j => r (ab.1 j) : Fin n → X), ab.2)))
    (fun xy => (xy.1 i, xy.2)) (fun cd => if r (φ cd.2 i) ≠ cd.1 then (1 : ℝ) else 0),
    sum_map_mul Q (fun ab => ((fun j => r (ab.1 j) : Fin n → X), ab.2))
      (fun cd => if r (φ cd.2 i) ≠ cd.1 i then (1 : ℝ) else 0)] at h
  exact h

/-- The word with its letters replaced by class representatives. -/
def classWord (r : X → X) (x : Fin n → X) : Fin n → X := fun j => r (x j)

/-- The joint law of the class word and the output. -/
noncomputable def classLaw (Q : ProbDist ((Fin n → X) × B)) (r : X → X) :
    ProbDist ((Fin n → X) × B) := Q.map (fun ab => (classWord r ab.1, ab.2))

theorem condEntropy_le_classLaw [Nonempty X] (Q : ProbDist ((Fin n → X) × B)) (r : X → X)
    (C : Set (Fin n → X)) (hC : ∀ ab, Q.pmf ab ≠ 0 → ab.1 ∈ C)
    (hinj : Set.InjOn (classWord r : (Fin n → X) → Fin n → X) C) :
    condEntropy Q ≤ condEntropy (classLaw Q r) :=
  condEntropy_le_of_leftInverse Q (classWord r) (Function.invFunOn (classWord r) C)
    fun ab h => hinj.leftInvOn_invFunOn (hC ab h)

theorem condEntropy_classLaw_le (Q : ProbDist ((Fin n → X) × B)) (r : X → X) :
    condEntropy (classLaw Q r) ≤
      ∑ i : Fin n, condEntropy ((classLaw Q r).map (fun xy => (xy.1 i, xy.2))) :=
  condEntropy_pi_le_sum n (classLaw Q r)

/-- The probability that the estimated class of symbol `i` is wrong. -/
noncomputable def symbolError [DecidableEq X] (Q : ProbDist ((Fin n → X) × B)) (r : X → X)
    (φ : B → Fin n → X) (i : Fin n) : ℝ :=
  ∑ ab, Q.pmf ab * (if r (φ ab.2 i) ≠ r (ab.1 i) then (1 : ℝ) else 0)

theorem symbolError_nonneg [DecidableEq X] (Q : ProbDist ((Fin n → X) × B)) (r : X → X)
    (φ : B → Fin n → X) (i : Fin n) : 0 ≤ symbolError Q r φ i := by
  refine Finset.sum_nonneg fun ab _ => mul_nonneg (Q.nonneg ab) ?_
  split_ifs
  · exact zero_le_one
  · exact le_rfl

theorem symbolError_le_one [DecidableEq X] (Q : ProbDist ((Fin n → X) × B)) (r : X → X)
    (φ : B → Fin n → X) (i : Fin n) : symbolError Q r φ i ≤ 1 := by
  refine le_trans (Finset.sum_le_sum (g := Q.pmf) fun ab _ => ?_) Q.sum_one.le
  refine mul_le_of_le_one_right (Q.nonneg ab) ?_
  split_ifs
  · exact le_rfl
  · exact zero_le_one

theorem classLaw_fano [Nonempty X] [DecidableEq X] (Q : ProbDist ((Fin n → X) × B))
    (r : X → X) (φ : B → Fin n → X) (i : Fin n) :
    Real.log 2 * condEntropy ((classLaw Q r).map (fun xy => (xy.1 i, xy.2))) ≤
      Real.binEntropy (symbolError Q r φ i) +
        symbolError Q r φ i * Real.log (Fintype.card X) :=
  coordinate_fano Q r φ i

theorem sum_symbolError [DecidableEq X] (Q : ProbDist ((Fin n → X) × B)) (r : X → X)
    (φ : B → Fin n → X) : ∑ i, symbolError Q r φ i =
      ∑ ab, Q.pmf ab * ∑ i, (if r (φ ab.2 i) ≠ r (ab.1 i) then (1 : ℝ) else 0) := by
  unfold symbolError
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

/-- Step 5: if the class word of `Z` is determined up to an average symbol error `δ ≤ 1/2`
by the output, and the classes separate the code, then `H(Z | Y)` is at most
`n (h(δ) + δ log |X|)` nats. -/
theorem symbolFano [Nonempty X] [DecidableEq X] (hn : 0 < n) (Q : ProbDist ((Fin n → X) × B))
    (r : X → X) (C : Set (Fin n → X)) (hC : ∀ ab, Q.pmf ab ≠ 0 → ab.1 ∈ C)
    (hinj : Set.InjOn (fun (x : Fin n → X) i => r (x i)) C) (φ : B → Fin n → X) {δ : ℝ}
    (hδ : (∑ ab, Q.pmf ab * ∑ i, (if r (φ ab.2 i) ≠ r (ab.1 i) then (1 : ℝ) else 0)) ≤ n * δ)
    (hδ' : δ ≤ 1 / 2) :
    Real.log 2 * condEntropy Q ≤ n * (Real.binEntropy δ + δ * Real.log (Fintype.card X)) := by
  have h1 : condEntropy Q ≤
      ∑ i : Fin n, condEntropy ((classLaw Q r).map (fun xy => (xy.1 i, xy.2))) :=
    (condEntropy_le_classLaw Q r C hC hinj).trans (condEntropy_classLaw_le Q r)
  have h2 : Real.log 2 * condEntropy Q ≤ ∑ i : Fin n,
      Real.log 2 * condEntropy ((classLaw Q r).map (fun xy => (xy.1 i, xy.2))) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h1 (Real.log_pos one_lt_two).le
  have h3 : ∑ i : Fin n,
      Real.log 2 * condEntropy ((classLaw Q r).map (fun xy => (xy.1 i, xy.2))) ≤
      ∑ i, (Real.binEntropy (symbolError Q r φ i) +
        symbolError Q r φ i * Real.log (Fintype.card X)) :=
    Finset.sum_le_sum fun i _ => classLaw_fano Q r φ i
  exact (h2.trans h3).trans (sum_fano_le hn (symbolError Q r φ) (symbolError_nonneg Q r φ)
    (symbolError_le_one Q r φ) (Real.log_natCast_nonneg _)
    ((sum_symbolError Q r φ).trans_le hδ) hδ')

end Fano

end InfoTheory.PaperProofs.MismatchMultiletterLM
