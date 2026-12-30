import InfoTheory.Core.Entropy

/-!
# Upper Concave Envelope on Finite Probability Simplices and Multi-Hop Subadditivity

Formalizes the upper concave envelope operator `concaveEnv` on `ProbDist ι`, its core
properties (monotonicity, positive homogeneity, subadditivity, sublinearity, concavity,
commutation with affine bijections, and supporting-majorant upper bounds), and
**Corollary 1 (`cor:multihop`)** — the multi-hop auxiliary-chain subadditivity obstruction.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory

/-- Upper concave envelope `C[f](p)` of a function `f : ProbDist ι → ℝ` on the probability
simplex `ProbDist ι`: the supremum of `∑ j, w j * f (q j)` over all finite convex combinations
with mean `p`. -/
noncomputable def concaveEnv {ι : Type*} [Fintype ι]
    (f : ProbDist ι → ℝ) (p : ProbDist ι) : ℝ :=
  sSup { v : ℝ | ∃ (r : ℕ) (w : Fin r → ℝ) (q : Fin r → ProbDist ι),
    (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
    (∀ x, ∑ j, w j * (q j).pmf x = p.pmf x) ∧
    v = ∑ j, w j * f (q j) }

/-- Convex combination of two probability distributions `(1 - α) p₁ + α p₂` (or `α p₁ + (1 - α) p₂`). -/
def ProbDist.mix {ι : Type*} [Fintype ι] (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (p₁ p₂ : ProbDist ι) : ProbDist ι where
  pmf x := α * p₁.pmf x + (1 - α) * p₂.pmf x
  nonneg x := add_nonneg (mul_nonneg h0 (p₁.nonneg x)) (mul_nonneg (by linarith) (p₂.nonneg x))
  sum_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, p₁.sum_one, p₂.sum_one]
    ring

/-- Extensionality for `ProbDist`: two distributions with equal `pmf` are equal. -/
lemma probDist_eq_of_pmf_eq {ι : Type*} [Fintype ι] {P Q : ProbDist ι}
    (h : ∀ x, P.pmf x = Q.pmf x) : P = Q := by
  cases P; cases Q; congr; funext x; exact h x

/-- The feasible set in `concaveEnv f p` is always nonempty (witnessed by the trivial 1-point
combination `w = (1)`, `q = (p)`). -/
lemma concaveEnv_set_nonempty {ι : Type*} [Fintype ι]
    (f : ProbDist ι → ℝ) (p : ProbDist ι) :
    { v : ℝ | ∃ (r : ℕ) (w : Fin r → ℝ) (q : Fin r → ProbDist ι),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
      (∀ x, ∑ j, w j * (q j).pmf x = p.pmf x) ∧
      v = ∑ j, w j * f (q j) }.Nonempty := by
  refine ⟨f p, 1, fun _ => 1, fun _ => p, fun _ => zero_le_one, by simp, fun x => by simp, by simp⟩

/-- If `f` is bounded above by `M`, then the feasible set of `concaveEnv f p` is bounded above
by `M`. -/
lemma concaveEnv_set_bddAbove {ι : Type*} [Fintype ι]
    {f : ProbDist ι → ℝ} (hf : BddAbove (Set.range f)) (p : ProbDist ι) :
    BddAbove { v : ℝ | ∃ (r : ℕ) (w : Fin r → ℝ) (q : Fin r → ProbDist ι),
      (∀ j, 0 ≤ w j) ∧ (∑ j, w j = 1) ∧
      (∀ x, ∑ j, w j * (q j).pmf x = p.pmf x) ∧
      v = ∑ j, w j * f (q j) } := by
  obtain ⟨M, hM⟩ := hf
  refine ⟨M, ?_⟩
  rintro v ⟨r, w, q, hw0, hw1, -, rfl⟩
  calc ∑ j, w j * f (q j)
      ≤ ∑ j, w j * M := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (hM ⟨q j, rfl⟩) (hw0 j))
    _ = (∑ j, w j) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [hw1, one_mul]

/-- `f p ≤ concaveEnv f p` for any bounded-above `f`. -/
theorem le_concaveEnv {ι : Type*} [Fintype ι]
    {f : ProbDist ι → ℝ} (hf : BddAbove (Set.range f)) (p : ProbDist ι) :
    f p ≤ concaveEnv f p := by
  refine le_csSup (concaveEnv_set_bddAbove hf p) ?_
  exact ⟨1, fun _ => 1, fun _ => p, fun _ => zero_le_one, by simp, fun x => by simp, by simp⟩

/-- Any valid convex combination with mean `p` lower-bounds `concaveEnv f p`. -/
theorem convexComb_le_concaveEnv {ι : Type*} [Fintype ι]
    {f : ProbDist ι → ℝ} (hf : BddAbove (Set.range f)) (p : ProbDist ι)
    {r : ℕ} (w : Fin r → ℝ) (q : Fin r → ProbDist ι)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∑ j, w j = 1)
    (hmean : ∀ x, ∑ j, w j * (q j).pmf x = p.pmf x) :
    ∑ j, w j * f (q j) ≤ concaveEnv f p :=
  le_csSup (concaveEnv_set_bddAbove hf p) ⟨r, w, q, hw0, hw1, hmean, rfl⟩

/-- If `∀ q, f q ≤ M`, then `concaveEnv f p ≤ M`. -/
theorem concaveEnv_le_const {ι : Type*} [Fintype ι]
    {f : ProbDist ι → ℝ} {M : ℝ} (hM : ∀ q, f q ≤ M) (p : ProbDist ι) :
    concaveEnv f p ≤ M := by
  refine csSup_le (concaveEnv_set_nonempty f p) ?_
  rintro v ⟨r, w, q, hw0, hw1, -, rfl⟩
  calc ∑ j, w j * f (q j)
      ≤ ∑ j, w j * M := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (hM (q j)) (hw0 j))
    _ = (∑ j, w j) * M := (Finset.sum_mul _ _ _).symm
    _ = M := by rw [hw1, one_mul]

/-- `concaveEnv f` is bounded above whenever `f` is bounded above. -/
theorem concaveEnv_bddAbove {ι : Type*} [Fintype ι]
    {f : ProbDist ι → ℝ} (hf : BddAbove (Set.range f)) :
    BddAbove (Set.range (concaveEnv f)) := by
  obtain ⟨M, hM⟩ := hf
  exact ⟨M, by rintro _ ⟨p, rfl⟩; exact concaveEnv_le_const (fun q => hM ⟨q, rfl⟩) p⟩

/-- Pointwise monotonicity of `concaveEnv`: `f ≤ g → C[f] ≤ C[g]`. -/
theorem concaveEnv_mono {ι : Type*} [Fintype ι]
    {f g : ProbDist ι → ℝ} (hg : BddAbove (Set.range g))
    (hfg : ∀ q, f q ≤ g q) (p : ProbDist ι) :
    concaveEnv f p ≤ concaveEnv g p := by
  refine csSup_le (concaveEnv_set_nonempty f p) ?_
  rintro v ⟨r, w, q, hw0, hw1, hmean, rfl⟩
  calc ∑ j, w j * f (q j)
      ≤ ∑ j, w j * g (q j) := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (hfg (q j)) (hw0 j))
    _ ≤ concaveEnv g p := convexComb_le_concaveEnv hg p w q hw0 hw1 hmean

/-- Subadditivity of `concaveEnv`: `C[f + g](p) ≤ C[f](p) + C[g](p)`. -/
theorem concaveEnv_add_le {ι : Type*} [Fintype ι]
    {f g : ProbDist ι → ℝ} (hf : BddAbove (Set.range f)) (hg : BddAbove (Set.range g))
    (p : ProbDist ι) :
    concaveEnv (fun q => f q + g q) p ≤ concaveEnv f p + concaveEnv g p := by
  refine csSup_le (concaveEnv_set_nonempty (fun q => f q + g q) p) ?_
  rintro v ⟨r, w, q, hw0, hw1, hmean, rfl⟩
  simp_rw [mul_add, Finset.sum_add_distrib]
  exact add_le_add (convexComb_le_concaveEnv hf p w q hw0 hw1 hmean)
    (convexComb_le_concaveEnv hg p w q hw0 hw1 hmean)

/-- Positive homogeneity of `concaveEnv`: for `c ≥ 0`, `C[c • f](p) = c * C[f](p)`. -/
theorem concaveEnv_const_mul {ι : Type*} [Fintype ι]
    {f : ProbDist ι → ℝ} (hf : BddAbove (Set.range f)) {c : ℝ} (hc : 0 ≤ c)
    (p : ProbDist ι) :
    concaveEnv (fun q => c * f q) p = c * concaveEnv f p := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · simp only [zero_mul]
    apply le_antisymm
    · exact concaveEnv_le_const (fun _ => le_rfl) p
    · exact le_concaveEnv ⟨0, by rintro _ ⟨_, rfl⟩; exact le_rfl⟩ p
  · apply le_antisymm
    · refine csSup_le (concaveEnv_set_nonempty (fun q => c * f q) p) ?_
      rintro v ⟨r, w, q, hw0, hw1, hmean, rfl⟩
      have hrew : ∑ j, w j * (c * f (q j)) = c * ∑ j, w j * f (q j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (convexComb_le_concaveEnv hf p w q hw0 hw1 hmean) hc
    · rw [← le_div_iff₀' hcpos]
      refine csSup_le (concaveEnv_set_nonempty f p) ?_
      rintro v ⟨r, w, q, hw0, hw1, hmean, rfl⟩
      rw [le_div_iff₀' hcpos]
      have hrew : c * ∑ j, w j * f (q j) = ∑ j, w j * (c * f (q j)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrew]
      have hcf : BddAbove (Set.range (fun q => c * f q)) := by
        obtain ⟨M, hM⟩ := hf
        exact ⟨c * M, by rintro _ ⟨q, rfl⟩; exact mul_le_mul_of_nonneg_left (hM ⟨q, rfl⟩) hc⟩
      exact convexComb_le_concaveEnv hcf p w q hw0 hw1 hmean

/-- Sublinearity of `concaveEnv`:
`C[α f + (1 - α) g](p) ≤ α C[f](p) + (1 - α) C[g](p)` for `α ∈ [0, 1]`. -/
theorem concaveEnv_convex_comb_le {ι : Type*} [Fintype ι]
    {f g : ProbDist ι → ℝ} (hf : BddAbove (Set.range f)) (hg : BddAbove (Set.range g))
    {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (p : ProbDist ι) :
    concaveEnv (fun q => α * f q + (1 - α) * g q) p ≤
      α * concaveEnv f p + (1 - α) * concaveEnv g p := by
  have hαf : BddAbove (Set.range (fun q => α * f q)) := by
    obtain ⟨M, hM⟩ := hf
    exact ⟨α * M, by rintro _ ⟨q, rfl⟩; exact mul_le_mul_of_nonneg_left (hM ⟨q, rfl⟩) h0⟩
  have hβg : BddAbove (Set.range (fun q => (1 - α) * g q)) := by
    obtain ⟨M, hM⟩ := hg
    exact ⟨(1 - α) * M, by rintro _ ⟨q, rfl⟩; exact mul_le_mul_of_nonneg_left (hM ⟨q, rfl⟩) (by linarith)⟩
  calc concaveEnv (fun q => α * f q + (1 - α) * g q) p
      ≤ concaveEnv (fun q => α * f q) p + concaveEnv (fun q => (1 - α) * g q) p :=
        concaveEnv_add_le hαf hβg p
    _ = α * concaveEnv f p + (1 - α) * concaveEnv g p := by
        rw [concaveEnv_const_mul hf h0, concaveEnv_const_mul hg (by linarith)]

/-- Concavity of `concaveEnv f`: for `α ∈ [0, 1]`,
`α C[f](p₁) + (1 - α) C[f](p₂) ≤ C[f](α p₁ + (1 - α) p₂)`. -/
theorem concaveEnv_concave {ι : Type*} [Fintype ι]
    {f : ProbDist ι → ℝ} (hf : BddAbove (Set.range f))
    {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (p₁ p₂ : ProbDist ι) :
    α * concaveEnv f p₁ + (1 - α) * concaveEnv f p₂ ≤
      concaveEnv f (ProbDist.mix α h0 h1 p₁ p₂) := by
  rcases eq_or_lt_of_le h0 with rfl | h0pos
  · simp only [zero_mul, sub_zero, one_mul, zero_add]
    have hm : ProbDist.mix 0 le_rfl h1 p₁ p₂ = p₂ := by
      cases p₂; simp [ProbDist.mix]
    rw [hm]
  rcases eq_or_lt_of_le h1 with rfl | h1lt
  · simp only [one_mul, sub_self, zero_mul, add_zero]
    have hm : ProbDist.mix 1 h0 le_rfl p₁ p₂ = p₁ := by
      cases p₁; simp [ProbDist.mix]
    rw [hm]
  have hβpos : 0 < 1 - α := by linarith
  -- For any ε > 0, pick witnesses for p₁ and p₂ and concatenate them
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1' : concaveEnv f p₁ - ε / 2 < concaveEnv f p₁ := by linarith
  have h2' : concaveEnv f p₂ - ε / 2 < concaveEnv f p₂ := by linarith
  obtain ⟨v₁, ⟨r₁, w₁, q₁, hw₁0, hw₁1, hm₁, rfl⟩, hv₁⟩ :=
    exists_lt_of_lt_csSup (concaveEnv_set_nonempty f p₁) h1'
  obtain ⟨v₂, ⟨r₂, w₂, q₂, hw₂0, hw₂1, hm₂, rfl⟩, hv₂⟩ :=
    exists_lt_of_lt_csSup (concaveEnv_set_nonempty f p₂) h2'
  let w : Fin (r₁ + r₂) → ℝ := Fin.addCases (fun j => α * w₁ j) (fun j => (1 - α) * w₂ j)
  let q : Fin (r₁ + r₂) → ProbDist ι := Fin.addCases q₁ q₂
  have hw0 : ∀ j, 0 ≤ w j := by
    intro j
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · simp only [w, Fin.addCases_left]; exact mul_nonneg h0 (hw₁0 j₁)
    · simp only [w, Fin.addCases_right]; exact mul_nonneg hβpos.le (hw₂0 j₂)
  have hw1 : ∑ j, w j = 1 := by
    rw [Fin.sum_univ_add]
    simp only [w, Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum, hw₁1, hw₂1]
    ring
  have hmean : ∀ x, ∑ j, w j * (q j).pmf x = (ProbDist.mix α h0 h1 p₁ p₂).pmf x := by
    intro x
    rw [Fin.sum_univ_add]
    simp only [w, q, Fin.addCases_left, Fin.addCases_right, mul_assoc, ← Finset.mul_sum,
      hm₁ x, hm₂ x, ProbDist.mix]
  have hcomb := convexComb_le_concaveEnv hf (ProbDist.mix α h0 h1 p₁ p₂) w q hw0 hw1 hmean
  rw [Fin.sum_univ_add] at hcomb
  simp only [w, q, Fin.addCases_left, Fin.addCases_right, mul_assoc, ← Finset.mul_sum] at hcomb
  nlinarith

/-- If `g` is concave on `ProbDist ι` and dominates `f`, then `concaveEnv f p ≤ g p`. -/
theorem concaveEnv_le_of_concave {ι : Type*} [Fintype ι]
    {f g : ProbDist ι → ℝ}
    (hg_conc : ∀ (r : ℕ) (w : Fin r → ℝ) (q : Fin r → ProbDist ι) (p : ProbDist ι),
      (∀ j, 0 ≤ w j) → (∑ j, w j = 1) →
      (∀ x, ∑ j, w j * (q j).pmf x = p.pmf x) →
      ∑ j, w j * g (q j) ≤ g p)
    (hfg : ∀ q, f q ≤ g q) (p : ProbDist ι) :
    concaveEnv f p ≤ g p := by
  refine csSup_le (concaveEnv_set_nonempty f p) ?_
  rintro v ⟨r, w, q, hw0, hw1, hmean, rfl⟩
  calc ∑ j, w j * f (q j)
      ≤ ∑ j, w j * g (q j) := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left (hfg (q j)) (hw0 j))
    _ ≤ g p := hg_conc r w q p hw0 hw1 hmean

/-- Commutation of `concaveEnv` with any bijection `e : ι ≃ ι'`. -/
theorem concaveEnv_map_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (e : ι ≃ ι') (f : ProbDist ι' → ℝ) (p : ProbDist ι) :
    concaveEnv (fun q => f (q.map e)) p = concaveEnv f (p.map e) := by
  classical
  have hpmf : ∀ (q : ProbDist ι) (y : ι'), (q.map e).pmf y = q.pmf (e.symm y) := by
    intro q y
    simp only [ProbDist.map]
    rw [Finset.sum_eq_single (e.symm y)]
    · simp
    · intro a _ ha
      rw [if_neg]; intro h; exact ha (e.injective (by simpa using h))
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpmf_symm : ∀ (q : ProbDist ι') (x : ι), (q.map e.symm).pmf x = q.pmf (e x) := by
    intro q x
    simp only [ProbDist.map]
    rw [Finset.sum_eq_single (e x)]
    · simp
    · intro a _ ha
      rw [if_neg]; intro h; exact ha (e.symm.injective (by simpa using h))
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmap_inv : ∀ (q : ProbDist ι'), (q.map e.symm).map e = q := fun q =>
    probDist_eq_of_pmf_eq fun y => by rw [hpmf, hpmf_symm, e.apply_symm_apply]
  unfold concaveEnv
  congr 1
  ext v
  constructor
  · rintro ⟨r, w, q, hw0, hw1, hmean, rfl⟩
    refine ⟨r, w, fun j => (q j).map e, hw0, hw1, fun y => ?_, rfl⟩
    simp_rw [hpmf]
    exact hmean (e.symm y)
  · rintro ⟨r, w, q, hw0, hw1, hmean, rfl⟩
    refine ⟨r, w, fun j => (q j).map e.symm, hw0, hw1, fun x => ?_, ?_⟩
    · simp_rw [hpmf_symm]
      have := hmean (e x)
      rw [hpmf, e.symm_apply_apply] at this
      exact this
    · simp_rw [hmap_inv]

/-- Boundedness of a difference of bounded functions. -/
lemma bddAbove_sub_of_bdd {α : Type*} {f g : α → ℝ}
    (hf : BddAbove (Set.range f)) (hg : BddBelow (Set.range g)) :
    BddAbove (Set.range (fun x => f x - g x)) := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨m, hm⟩ := hg
  exact ⟨M - m, by rintro _ ⟨x, rfl⟩; linarith [hM ⟨x, rfl⟩, hm ⟨x, rfl⟩]⟩

/-- **Corollary 1 (`cor:multihop`): Multi-Hop Auxiliary-Chain Subadditivity Obstruction.**
For any `m ≥ 1` and any chain of bounded mutual-information functionals `I_0, I_1, ..., I_m`
on `ProbDist ι` (with `I_0 = I_G` and `I_m = I_K`),
`C[(I_K - I_G)/2](p) + C[(I_G - I_K)/2](p) ≤ ∑_{j=0}^{m-1} (C[(I_{j+1} - I_j)/2](p) + C[(I_j - I_{j+1})/2](p))`
pointwise on `ProbDist ι`. -/
theorem multihop_subadditivity_obstruction {ι : Type*} [Fintype ι]
    (m : ℕ) (I : Fin (m + 1) → ProbDist ι → ℝ)
    (hbdd_above : ∀ j, BddAbove (Set.range (I j)))
    (hbdd_below : ∀ j, BddBelow (Set.range (I j)))
    (p : ProbDist ι) :
    concaveEnv (fun q => (1 / 2 : ℝ) * (I (Fin.last m) q - I 0 q)) p +
      concaveEnv (fun q => (1 / 2 : ℝ) * (I 0 q - I (Fin.last m) q)) p ≤
      ∑ j : Fin m,
        (concaveEnv (fun q => (1 / 2 : ℝ) * (I j.succ q - I j.castSucc q)) p +
         concaveEnv (fun q => (1 / 2 : ℝ) * (I j.castSucc q - I j.succ q)) p) := by
  have hchain : ∀ (n : ℕ) (J : Fin (n + 1) → ProbDist ι → ℝ),
      (∀ j, BddAbove (Set.range (J j))) → (∀ j, BddBelow (Set.range (J j))) →
      concaveEnv (fun q => (1 / 2 : ℝ) * (J (Fin.last n) q - J 0 q)) p ≤
        ∑ j : Fin n, concaveEnv (fun q => (1 / 2 : ℝ) * (J j.succ q - J j.castSucc q)) p := by
    intro n
    induction n with
    | zero =>
      intro J _ _
      simp only [Fin.last_zero, sub_self, mul_zero, Finset.univ_eq_empty, Finset.sum_empty]
      exact concaveEnv_le_const (fun _ => le_rfl) p
    | succ n ih =>
      intro J hA hB
      rw [Fin.sum_univ_castSucc]
      let J' : Fin (n + 1) → ProbDist ι → ℝ := fun j => J j.castSucc
      have hA' : ∀ j, BddAbove (Set.range (J' j)) := fun j => hA j.castSucc
      have hB' : ∀ j, BddBelow (Set.range (J' j)) := fun j => hB j.castSucc
      have hsplit : (fun q => (1 / 2 : ℝ) * (J (Fin.last (n + 1)) q - J 0 q)) =
          (fun q => (1 / 2 : ℝ) * (J' (Fin.last n) q - J' 0 q) +
                    (1 / 2 : ℝ) * (J (Fin.last n).succ q - J (Fin.last n).castSucc q)) := by
        funext q
        simp only [J', Fin.castSucc_zero, Fin.succ_last]
        ring
      rw [hsplit]
      have hbdd1 : BddAbove (Set.range (fun q => (1 / 2 : ℝ) * (J' (Fin.last n) q - J' 0 q))) := by
        obtain ⟨M, hM⟩ := bddAbove_sub_of_bdd (hA' (Fin.last n)) (hB' 0)
        exact ⟨(1 / 2 : ℝ) * M, by rintro _ ⟨q, rfl⟩; linarith [hM ⟨q, rfl⟩]⟩
      have hbdd2 : BddAbove (Set.range (fun q => (1 / 2 : ℝ) * (J (Fin.last n).succ q - J (Fin.last n).castSucc q))) := by
        obtain ⟨M, hM⟩ := bddAbove_sub_of_bdd (hA (Fin.last n).succ) (hB (Fin.last n).castSucc)
        exact ⟨(1 / 2 : ℝ) * M, by rintro _ ⟨q, rfl⟩; linarith [hM ⟨q, rfl⟩]⟩
      calc concaveEnv (fun q => (1 / 2 : ℝ) * (J' (Fin.last n) q - J' 0 q) +
              (1 / 2 : ℝ) * (J (Fin.last n).succ q - J (Fin.last n).castSucc q)) p
          ≤ concaveEnv (fun q => (1 / 2 : ℝ) * (J' (Fin.last n) q - J' 0 q)) p +
            concaveEnv (fun q => (1 / 2 : ℝ) * (J (Fin.last n).succ q - J (Fin.last n).castSucc q)) p :=
            concaveEnv_add_le hbdd1 hbdd2 p
        _ ≤ (∑ j : Fin n, concaveEnv (fun q => (1 / 2 : ℝ) * (J' j.succ q - J' j.castSucc q)) p) +
            concaveEnv (fun q => (1 / 2 : ℝ) * (J (Fin.last n).succ q - J (Fin.last n).castSucc q)) p := by
            gcongr; exact ih J' hA' hB'
        _ = (∑ j : Fin n, concaveEnv (fun q => (1 / 2 : ℝ) * (J j.castSucc.succ q - J j.castSucc.castSucc q)) p) +
            concaveEnv (fun q => (1 / 2 : ℝ) * (J (Fin.last n).succ q - J (Fin.last n).castSucc q)) p := by
            rfl
  have h1 := hchain m I hbdd_above hbdd_below
  have h2 := hchain m (fun j q => -I j q)
    (fun j => by obtain ⟨m', hm'⟩ := hbdd_below j; exact ⟨-m', by rintro _ ⟨q, rfl⟩; linarith [hm' ⟨q, rfl⟩]⟩)
    (fun j => by obtain ⟨M', hM'⟩ := hbdd_above j; exact ⟨-M', by rintro _ ⟨q, rfl⟩; linarith [hM' ⟨q, rfl⟩]⟩)
  have h2' : concaveEnv (fun q => (1 / 2 : ℝ) * (I 0 q - I (Fin.last m) q)) p ≤
      ∑ j : Fin m, concaveEnv (fun q => (1 / 2 : ℝ) * (I j.castSucc q - I j.succ q)) p := by
    have hl : (fun q => (1 / 2 : ℝ) * (I 0 q - I (Fin.last m) q)) =
        (fun q => (1 / 2 : ℝ) * (-I (Fin.last m) q - -I 0 q)) := by funext q; ring
    have hr : (∑ j : Fin m, concaveEnv (fun q => (1 / 2 : ℝ) * (I j.castSucc q - I j.succ q)) p) =
        ∑ j : Fin m, concaveEnv (fun q => (1 / 2 : ℝ) * (-I j.succ q - -I j.castSucc q)) p := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1; funext q; ring
    rw [hl, hr]
    exact h2
  rw [Finset.sum_add_distrib]
  exact add_le_add h1 h2'

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate
