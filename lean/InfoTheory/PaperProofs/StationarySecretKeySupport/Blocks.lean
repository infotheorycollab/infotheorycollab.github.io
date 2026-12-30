import InfoTheory.PaperProofs.StationarySecretKeySupport.Cycle

/-!
# From per-terminal agreement to a block entropy advantage

The target key need not be an output. Three applications of Fano's inequality
suffice, even if the logarithm of the key alphabet is not known to grow linearly.
-/

open InfoTheory InfoTheory.Bridge
noncomputable section
namespace InfoTheory.PaperProofs.StationarySecretKey

variable {Ω A B : Type} [Fintype Ω] [Fintype A] [Fintype B]

def err (p : ProbDist Ω) (x y : Ω → A) := estErrorProb (p.map (x ⊙ y)) id

theorem err_swap (p : ProbDist Ω) (x y : Ω → A) : err p x y = err p y x := by
  classical
  suffices 1 - err p x y = 1 - err p y x by linarith
  unfold err
  rw [one_sub_estErrorProb, one_sub_estErrorProb]
  apply Finset.sum_congr rfl
  intro a _
  simp only [ProbDist.map, id_eq, pair, Prod.mk.injEq]
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : x i = a <;> by_cases f : y i = a <;> simp [e, f]

theorem HC_dist (p : ProbDist Ω) (x : Ω → A) (y : Ω → B) :
    HC p x y = condEntropy (p.map (x ⊙ y)) := by
  classical
  have e : (p.map (x ⊙ y)).snd = p.map y := by
    apply pd_ext
    intro b
    simp only [ProbDist.snd, ProbDist.map, pair, Prod.mk.injEq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    by_cases t : y i = b <;> simp [t]
  rw [condEntropy, e]
  rfl

theorem fano [Nonempty A] (p : ProbDist Ω) (x y : Ω → A) {δ : ℝ} (h : err p x y ≤ δ) :
    HC p x y ≤ 1 + δ * log2 (Fintype.card A : ℝ) := by
  rw [HC_dist]
  refine (fano_inequality_card _ id).trans (add_le_add ?_ ?_)
  · exact InfoTheory.Known.binaryEntropy_le_one (estErrorProb_nonneg _ _) (estErrorProb_le_one _ _)
  · apply mul_le_mul_of_nonneg_right h
    apply div_nonneg _ (Real.log_nonneg (by norm_num))
    exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := A))

theorem HC_triangle (p : ProbDist Ω) (x y : Ω → A) (z : Ω → B) :
    HC p x z ≤ HC p x y + HC p y z := by
  have t := HC_cost p x y z
  have e : Knows (y ⊙ z) y := fun _ _ h => congrArg Prod.fst h
  linarith only [t, HC_mono p x e]

/-- Raw is the reference terminal's output. The ideal target need not be
a function of any single terminal's view. -/
theorem advantage [Nonempty A] (p : ProbDist Ω) (target raw dec : Ω → A)
    (view : Ω → B) {δ : ℝ} (ha : err p target raw ≤ δ) (hi : err p target dec ≤ δ)
    (hs : log2 (Fintype.card A : ℝ) - HC p target view ≤ δ) :
    (1 - 3 * δ) * log2 (Fintype.card A : ℝ) - δ - 3 ≤ HC p raw view - HC p raw dec := by
  have har : err p raw target ≤ δ := (err_swap p raw target).le.trans ha
  linarith only [hs, HC_triangle p target raw view, HC_triangle p raw target dec,
    fano p _ _ ha, fano p _ _ hi, fano p _ _ har]

def copies (b : ℕ) (x : Ω → A) (w : Fin b → Ω) : Fin b → A := fun j => x (w j)

/-- Coordinate pushforward. Compare the private lemma `ra_iidDist_map_comp`
in `InfoTheory.Bridge.RelayAchievability`. -/
theorem copies_map (p : ProbDist Ω) (b : ℕ) (x : Ω → A) :
    (iidDist p b).map (copies b x) = iidDist (p.map x) b := by
  classical
  apply pd_ext
  intro u
  simp only [ProbDist.map, iidDist]
  trans ∑ w : Fin b → Ω, ∏ j, if x (w j) = u j then p.pmf (w j) else 0
  · apply Finset.sum_congr rfl
    intro w _
    by_cases h : copies b x w = u
    · subst u
      simp [copies]
    · obtain ⟨j,hj⟩ := Function.ne_iff.mp h
      simp only [h, ↓reduceIte]
      exact (Finset.prod_eq_zero (Finset.mem_univ j)
        (ite_eq_right_iff.mpr (fun e => (hj e).elim))).symm
  · refine (Fintype.prod_sum (fun j a => if x a = u j then p.pmf a else 0)).symm.trans ?_
    rfl

theorem copies_H (p : ProbDist Ω) (b : ℕ) (x : Ω → A) :
    H (iidDist p b) (copies b x) = (b : ℝ) * H p x := by
  rw [H, copies_map]
  change shannonEntropy (piProdDist (fun _ : Fin b => p.map x)) = _
  rw [shannonEntropy_piProdDist]
  simp [H]

theorem copies_HC (p : ProbDist Ω) (b : ℕ) (x : Ω → A) (y : Ω → B) :
    HC (iidDist p b) (copies b x) (copies b y) = (b : ℝ) * HC p x y := by
  have t : H (iidDist p b) (copies b x ⊙ copies b y) =
      H (iidDist p b) (copies b (x ⊙ y)) := by
    apply H_eq
    intro i j
    simp only [copies, pair, Prod.mk.injEq, funext_iff, forall_and]
  rw [HC, t, copies_H, copies_H, HC, mul_sub]

run_cmd do
  for result in #[``err_swap,
      ``HC_dist,
      ``fano,
      ``HC_triangle,
      ``advantage,
      ``copies_map,
      ``copies_H,
      ``copies_HC] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.StationarySecretKey
