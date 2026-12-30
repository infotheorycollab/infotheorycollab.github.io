import InfoTheory.PaperProofs.TwoWayLossyComputabilityRoundsSupport.RationalEntropyEvaluation

/-! # Finite rational Bayes-loss evaluation and operation counts -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds

/-- Separate traces for rational arithmetic and exact comparisons. -/
structure RationalBayesEvaluation where
  value : ℚ
  arithmetic : List AtanhArithmeticStep
  comparisons : List (ℚ × ℚ)

private def rationalDot : List (ℚ × ℚ) → ℚ × List AtanhArithmeticStep
  | [] => (0, [])
  | (a, b) :: rest =>
    let tail := rationalDot rest
    let mul : AtanhArithmeticStep := ⟨.mul, a, b⟩
    let add : AtanhArithmeticStep := ⟨.add, mul.value, tail.1⟩
    (add.value, mul :: add :: tail.2)

private theorem rationalDot_spec (terms : List (ℚ × ℚ)) :
    (rationalDot terms).1 = (terms.map fun p => p.1 * p.2).sum ∧
      (rationalDot terms).2.length = 2 * terms.length := by
  induction terms with
  | nil => simp [rationalDot]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [rationalDot, AtanhArithmeticStep.value, AtanhOperation.eval, List.map_cons,
      List.sum_cons, List.length_cons, ih.1, ih.2]
    exact ⟨trivial, by omega⟩

private def rationalMin (initial : ℚ) : List ℚ → ℚ × List (ℚ × ℚ)
  | [] => (initial, [])
  | q :: rest =>
    let tail := rationalMin initial rest
    (min q tail.1, (q, tail.1) :: tail.2)

private theorem rationalMin_below (initial : ℚ) (qs : List ℚ) :
    (rationalMin initial qs).1 ≤ initial ∧ ∀ q ∈ qs, (rationalMin initial qs).1 ≤ q := by
  induction qs with
  | nil => simp [rationalMin]
  | cons q qs ih =>
    constructor
    · exact (min_le_right _ _).trans ih.1
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih.2 b hb)

private theorem le_rationalMin {c initial : ℚ} (h : c ≤ initial) {qs : List ℚ}
    (hq : ∀ q ∈ qs, c ≤ q) : c ≤ (rationalMin initial qs).1 := by
  induction qs with
  | nil => exact h
  | cons q qs ih =>
    exact le_min (hq q (by simp)) (ih fun z hz => hq z (List.mem_cons_of_mem _ hz))

private theorem rationalMin_length (initial : ℚ) (qs : List ℚ) :
    (rationalMin initial qs).2.length = qs.length := by
  induction qs with
  | nil => rfl
  | cons _ _ ih => simp [rationalMin, ih]

private theorem rationalMin_ofFn {n : ℕ} (first : Fin n) (f : Fin n → ℚ) :
    (rationalMin (f first) (List.ofFn f)).1 =
      Finset.univ.inf' ⟨first, Finset.mem_univ _⟩ f := by
  apply le_antisymm
  · apply Finset.le_inf'
    intro i _
    exact (rationalMin_below (f first) (List.ofFn f)).2 (f i)
      (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · apply le_rationalMin (Finset.inf'_le _ (Finset.mem_univ first))
    intro q hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hq
    exact Finset.inf'_le _ (Finset.mem_univ i)

private def evaluateColumn {n m : ℕ} (first : Fin n) (score : Fin n → Fin m → ℚ × ℚ) :
    RationalBayesEvaluation :=
  let initial := rationalDot (List.ofFn (score first))
  let candidates := List.ofFn (fun i => rationalDot (List.ofFn (score i)))
  let smallest := rationalMin initial.1 (candidates.map Prod.fst)
  ⟨smallest.1, initial.2 ++ candidates.flatMap Prod.snd, smallest.2⟩

private theorem evaluateColumn_value {n m : ℕ} (first : Fin n) (score : Fin n → Fin m → ℚ × ℚ) :
    (evaluateColumn first score).value =
      Finset.univ.inf' ⟨first, Finset.mem_univ _⟩
        (fun i => ∑ j, (score i j).1 * (score i j).2) := by
  simp only [evaluateColumn, List.map_ofFn, Function.comp_def, (rationalDot_spec _).1, List.sum_ofFn]
  exact rationalMin_ofFn first (fun i : Fin n => ∑ j : Fin m, (score i j).1 * (score i j).2)

private theorem flatMap_length_of_uniform {α β : Type*} {xs : List α} {f : α → List β} {d : ℕ}
    (hf : ∀ a ∈ xs, (f a).length = d) :
    (xs.flatMap f).length = xs.length * d := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.flatMap_cons, List.length_append, hf a (by simp),
      ih (fun b hb => hf b (List.mem_cons_of_mem _ hb)), List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem evaluateColumn_counts {n m : ℕ} (first : Fin n) (score : Fin n → Fin m → ℚ × ℚ) :
    (evaluateColumn first score).arithmetic.length = (n + 1) * (2 * m) ∧
    (evaluateColumn first score).comparisons.length = n := by
  have hd (i : Fin n) : (rationalDot (List.ofFn (score i))).2.length = 2 * m := by
    simpa only [List.length_ofFn] using (rationalDot_spec (List.ofFn (score i))).2
  let rows := List.ofFn (fun i => rationalDot (List.ofFn (score i)))
  have hrows (p : ℚ × List AtanhArithmeticStep) (hp : p ∈ rows) : p.2.length = 2 * m := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    exact hd i
  have hm : (rows.flatMap Prod.snd).length = n * (2 * m) := by
    simpa only [rows, List.length_ofFn] using flatMap_length_of_uniform hrows
  dsimp [rows] at hm
  simp only [evaluateColumn, List.length_append, hd, hm, rationalMin_length, List.length_map,
    List.length_ofFn, Nat.add_mul, Nat.one_mul, Nat.add_comm, and_self]

private def sumBayesColumns : List RationalBayesEvaluation → RationalBayesEvaluation
  | [] => ⟨0, [], []⟩
  | r :: rest =>
    let tail := sumBayesColumns rest
    let add : AtanhArithmeticStep := ⟨.add, r.value, tail.value⟩
    ⟨add.value, add :: r.arithmetic ++ tail.arithmetic, r.comparisons ++ tail.comparisons⟩

private theorem sumBayesColumns_spec (rs : List RationalBayesEvaluation) :
    (sumBayesColumns rs).value = (rs.map RationalBayesEvaluation.value).sum ∧
    (sumBayesColumns rs).arithmetic.length =
      rs.length + (rs.map fun r => r.arithmetic.length).sum ∧
    (sumBayesColumns rs).comparisons.length = (rs.map fun r => r.comparisons.length).sum := by
  induction rs with
  | nil => simp [sumBayesColumns]
  | cons r rs ih =>
    simp only [sumBayesColumns, AtanhArithmeticStep.value, AtanhOperation.eval, List.map_cons,
      List.sum_cons, List.length_cons, List.length_append, ih.1, ih.2.1, ih.2.2]
    exact ⟨trivial, by omega, trivial⟩

private def evaluateBayes {n m s : ℕ} (first : Fin n)
    (table : Fin s → Fin n → Fin m → ℚ × ℚ) : RationalBayesEvaluation :=
  sumBayesColumns (List.ofFn fun y => evaluateColumn first (table y))

private theorem evaluateBayes_value {n m s : ℕ} (first : Fin n)
    (table : Fin s → Fin n → Fin m → ℚ × ℚ) :
    (evaluateBayes first table).value =
      ∑ y, Finset.univ.inf' ⟨first, Finset.mem_univ _⟩ (fun i => ∑ j, (table y i j).1 * (table y i j).2) := by
  simp only [evaluateBayes, (sumBayesColumns_spec _).1, List.map_ofFn, List.sum_ofFn, Function.comp_apply, evaluateColumn_value]

private theorem evaluateBayes_counts {n m s : ℕ} (first : Fin n)
    (table : Fin s → Fin n → Fin m → ℚ × ℚ) :
    (evaluateBayes first table).arithmetic.length = s * ((n + 1) * (2 * m) + 1) ∧
    (evaluateBayes first table).comparisons.length = s * n := by
  have ha (y : Fin s) := (evaluateColumn_counts first (table y)).1
  have hc (y : Fin s) := (evaluateColumn_counts first (table y)).2
  simp only [evaluateBayes, (sumBayesColumns_spec _).2.1, (sumBayesColumns_spec _).2.2,
    List.length_ofFn, List.map_ofFn, List.sum_ofFn, Function.comp_apply, ha, hc, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.mul_add, Nat.mul_one, Nat.add_comm]
  exact ⟨rfl, rfl⟩

/-- The first decoder compares all reconstruction choices for each column. -/
def rationalBayesLoss1Evaluation {k l : ℕ} (hk : 0 < k) (w : Fin k → Fin l → ℚ)
    (d : Fin k → Fin k → ℚ) : RationalBayesEvaluation :=
  evaluateBayes ⟨0, hk⟩ (fun y xhat x => (w x y, d x xhat))

/-- The second decoder compares all reconstruction choices for each row. -/
def rationalBayesLoss2Evaluation {k l : ℕ} (hl : 0 < l) (w : Fin k → Fin l → ℚ)
    (d : Fin l → Fin l → ℚ) : RationalBayesEvaluation :=
  evaluateBayes ⟨0, hl⟩ (fun x yhat y => (w x y, d y yhat))

theorem rationalBayesLoss1Evaluation_spec {k l : ℕ} [Nonempty (Fin k)] (hk : 0 < k)
    (w : Fin k → Fin l → ℚ) (d : Fin k → Fin k → ℚ) :
    (rationalBayesLoss1Evaluation hk w d).value = rationalBayesLoss1 w d ∧
    (rationalBayesLoss1Evaluation hk w d).arithmetic.length = l * ((k + 1) * (2 * k) + 1) ∧
    (rationalBayesLoss1Evaluation hk w d).comparisons.length = l * k :=
  ⟨evaluateBayes_value _ _, evaluateBayes_counts _ _⟩

theorem rationalBayesLoss2Evaluation_spec {k l : ℕ} [Nonempty (Fin l)] (hl : 0 < l)
    (w : Fin k → Fin l → ℚ) (d : Fin l → Fin l → ℚ) :
    (rationalBayesLoss2Evaluation hl w d).value = rationalBayesLoss2 w d ∧
    (rationalBayesLoss2Evaluation hl w d).arithmetic.length = k * ((l + 1) * (2 * l) + 1) ∧
    (rationalBayesLoss2Evaluation hl w d).comparisons.length = k * l :=
  ⟨evaluateBayes_value _ _, evaluateBayes_counts _ _⟩

private theorem rationalDot_height {B : ℕ} {terms : List (ℚ × ℚ)}
    (h : ∀ p ∈ terms, BernsteinRatHeight p.1 B ∧ BernsteinRatHeight p.2 B) :
    BernsteinRatHeight (rationalDot terms).1 (terms.length * (2 * B + 1)) ∧
      ∀ s ∈ (rationalDot terms).2, s.InputsFit (terms.length * (2 * B + 1) + B) := by
  induction terms with
  | nil =>
    refine ⟨?_, by simp [rationalDot]⟩
    simpa only [rationalDot, List.length_nil, Nat.zero_mul] using BernsteinRatHeight.zero
  | cons p terms ih =>
    obtain ⟨ha, hb⟩ := h p (by simp)
    obtain ⟨htail, htrace⟩ := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    have hprod := ha.mul hb
    have hbound : terms.length * (2 * B + 1) + (2 * B + 1) =
        (p :: terms).length * (2 * B + 1) := by rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    refine ⟨?_, ?_⟩
    · change BernsteinRatHeight (p.1 * p.2 + (rationalDot terms).1) _
      exact (hprod.add htail).mono (by rw [← hbound]; omega)
    · intro s hs
      simp only [rationalDot, List.mem_cons] at hs
      rw [← hbound]
      rcases hs with rfl | rfl | hs
      · exact ⟨ha.mono (by omega), hb.mono (by omega)⟩
      · exact ⟨hprod.mono (by omega), htail.mono (by omega)⟩
      · exact (htrace s hs).mono (by omega)

private theorem rationalMin_height {B : ℕ} {initial : ℚ} (hi : BernsteinRatHeight initial B)
    {qs : List ℚ} (hq : ∀ q ∈ qs, BernsteinRatHeight q B) :
    BernsteinRatHeight (rationalMin initial qs).1 B ∧
      ∀ p ∈ (rationalMin initial qs).2, BernsteinRatHeight p.1 B ∧ BernsteinRatHeight p.2 B := by
  induction qs with
  | nil => exact ⟨hi, by simp [rationalMin]⟩
  | cons q qs ih =>
    obtain ⟨ht, htrace⟩ := ih (fun r hr => hq r (List.mem_cons_of_mem _ hr))
    have hq₁ := hq q (by simp)
    constructor
    · change BernsteinRatHeight (min q (rationalMin initial qs).1) B
      by_cases h : q ≤ (rationalMin initial qs).1
      · simpa only [min_eq_left h] using hq₁
      · simpa only [min_eq_right (le_of_not_ge h)] using ht
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hq₁, ht⟩
      · exact htrace p hp

private def RationalBayesEvaluation.InputsFit (B : ℕ) (r : RationalBayesEvaluation) : Prop :=
  (∀ s ∈ r.arithmetic, s.InputsFit B) ∧
  (∀ p ∈ r.comparisons, BernsteinRatHeight p.1 B ∧ BernsteinRatHeight p.2 B)

private theorem RationalBayesEvaluation.InputsFit.mono {B C : ℕ} {r : RationalBayesEvaluation}
    (h : r.InputsFit B) (hBC : B ≤ C) : r.InputsFit C :=
  ⟨fun s hs => (h.1 s hs).mono hBC, fun p hp => ⟨(h.2 p hp).1.mono hBC, (h.2 p hp).2.mono hBC⟩⟩

private theorem evaluateColumn_height {n m B : ℕ} (first : Fin n) (score : Fin n → Fin m → ℚ × ℚ)
    (hscore : ∀ i j, BernsteinRatHeight (score i j).1 B ∧ BernsteinRatHeight (score i j).2 B) :
    BernsteinRatHeight (evaluateColumn first score).value (m * (2 * B + 1)) ∧
      (evaluateColumn first score).InputsFit (m * (2 * B + 1) + B) := by
  let C := m * (2 * B + 1)
  have hdot (i : Fin n) :
      BernsteinRatHeight (rationalDot (List.ofFn (score i))).1 C ∧
        ∀ s ∈ (rationalDot (List.ofFn (score i))).2, s.InputsFit (C + B) := by
    simpa only [C, List.length_ofFn] using rationalDot_height (B := B)
      (terms := List.ofFn (score i)) (fun p hp => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
        exact hscore i j)
  let rows := List.ofFn (fun i => rationalDot (List.ofFn (score i)))
  have hmin := rationalMin_height (hdot first).1 (qs := rows.map Prod.fst) (fun q hq => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact (hdot i).1)
  refine ⟨hmin.1, ?_, ?_⟩
  · intro s hs
    change s ∈ (rationalDot (List.ofFn (score first))).2 ++ rows.flatMap Prod.snd at hs
    rcases List.mem_append.mp hs with hs | hs
    · exact (hdot first).2 s hs
    · obtain ⟨r, hr, hs⟩ := List.mem_flatMap.mp hs
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
      exact (hdot i).2 s hs
  · intro p hp
    exact ⟨(hmin.2 p hp).1.mono (Nat.le_add_right _ _), (hmin.2 p hp).2.mono (Nat.le_add_right _ _)⟩

private theorem sumBayesColumns_height {C E : ℕ} {rs : List RationalBayesEvaluation}
    (hrs : ∀ r ∈ rs, BernsteinRatHeight r.value C ∧ r.InputsFit E) :
    BernsteinRatHeight (sumBayesColumns rs).value (rs.length * (C + 1)) ∧
      (sumBayesColumns rs).InputsFit (E + rs.length * (C + 1)) := by
  induction rs with
  | nil =>
    refine ⟨?_, by simp [sumBayesColumns, RationalBayesEvaluation.InputsFit]⟩
    simpa only [sumBayesColumns, List.length_nil, Nat.zero_mul] using BernsteinRatHeight.zero
  | cons r rs ih =>
    obtain ⟨hr, hi⟩ := hrs r (by simp)
    obtain ⟨ht, htrace⟩ := ih (fun r hr => hrs r (List.mem_cons_of_mem _ hr))
    have hbound : rs.length * (C + 1) + (C + 1) = (r :: rs).length * (C + 1) := by
      rw [List.length_cons, Nat.succ_mul]
    have htrace' := htrace.mono (show E + rs.length * (C + 1) ≤ E + (r :: rs).length * (C + 1) by
      rw [← hbound]; omega)
    have hi' := hi.mono (Nat.le_add_right E ((r :: rs).length * (C + 1)))
    refine ⟨?_, ?_, ?_⟩
    · change BernsteinRatHeight (r.value + (sumBayesColumns rs).value) _
      exact (hr.add ht).mono (by rw [← hbound]; omega)
    · intro s hs
      simp only [sumBayesColumns, List.mem_cons, List.mem_append, or_assoc] at hs
      rcases hs with rfl | hs | hs
      · exact ⟨hr.mono (by rw [← hbound]; omega), ht.mono (by rw [← hbound]; omega)⟩
      · exact hi'.1 s hs
      · exact htrace'.1 s hs
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hi'.2 p hp
      · exact htrace'.2 p hp

private theorem evaluateBayes_height {n m s B : ℕ} (first : Fin n)
    (table : Fin s → Fin n → Fin m → ℚ × ℚ)
    (h : ∀ y i j, BernsteinRatHeight (table y i j).1 B ∧ BernsteinRatHeight (table y i j).2 B) :
    let C := m * (2 * B + 1)
    BernsteinRatHeight (evaluateBayes first table).value (s * (C + 1)) ∧
      (evaluateBayes first table).InputsFit (C + B + s * (C + 1)) := by
  simpa only [evaluateBayes, List.length_ofFn] using sumBayesColumns_height
    (rs := List.ofFn fun y => evaluateColumn first (table y)) (fun r hr => by
      obtain ⟨y, rfl⟩ := List.mem_ofFn.mp hr
      exact evaluateColumn_height first (table y) (h y))

theorem rationalBayesLoss1Evaluation_height {k l B : ℕ} (hk : 0 < k)
    (w : Fin k → Fin l → ℚ) (d : Fin k → Fin k → ℚ)
    (hw : ∀ x y, BernsteinRatHeight (w x y) B) (hd : ∀ x x', BernsteinRatHeight (d x x') B) :
    let r := rationalBayesLoss1Evaluation hk w d
    let C := k * (2 * B + 1)
    let H := C + B + l * (C + 1)
    BernsteinRatHeight r.value (l * (C + 1)) ∧
      (∀ s ∈ r.arithmetic, s.InputsFit H) ∧
      (∀ p ∈ r.comparisons, BernsteinRatHeight p.1 H ∧ BernsteinRatHeight p.2 H) :=
  evaluateBayes_height ⟨0, hk⟩ (fun y xhat x => (w x y, d x xhat)) (fun y i j => ⟨hw j y, hd j i⟩)

theorem rationalBayesLoss2Evaluation_height {k l B : ℕ} (hl : 0 < l)
    (w : Fin k → Fin l → ℚ) (d : Fin l → Fin l → ℚ)
    (hw : ∀ x y, BernsteinRatHeight (w x y) B) (hd : ∀ y y', BernsteinRatHeight (d y y') B) :
    let r := rationalBayesLoss2Evaluation hl w d
    let C := l * (2 * B + 1)
    let H := C + B + k * (C + 1)
    BernsteinRatHeight r.value (k * (C + 1)) ∧
      (∀ s ∈ r.arithmetic, s.InputsFit H) ∧
      (∀ p ∈ r.comparisons, BernsteinRatHeight p.1 H ∧ BernsteinRatHeight p.2 H) :=
  evaluateBayes_height ⟨0, hl⟩ (fun x yhat y => (w x y, d y yhat)) (fun x i j => ⟨hw x j, hd j i⟩)

end InfoTheory.PaperProofs.TwoWayLossyComputabilityRounds
