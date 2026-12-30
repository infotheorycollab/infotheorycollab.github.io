import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.PerturbationEnvelope

/-! # The supporting binary tilt obtained at an actual maximizing prior -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Bridge

private lemma bool_pmf_true_mem (p : ProbDist Bool) : p.pmf true ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨p.nonneg true, pmf_le_one p true⟩

private lemma probDist_bool_ext {p q : ProbDist Bool} (h : p.pmf true = q.pmf true) : p = q := by
  have hp := p.sum_one
  have hq := q.sum_one
  rw [Fintype.sum_bool] at hp hq
  apply probDist_eq_of_pmf_eq
  intro b
  cases b
  · linarith
  · exact h

/-- A Bernoulli law as a function on the real line, with clipping outside the unit interval. -/
noncomputable def bernoulliClipped (p : ℝ) : ProbDist Bool :=
  ProbDist.bernoulli (max 0 (min 1 p)) (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))

private lemma bernoulliClipped_coordinate {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (bernoulliClipped q).pmf true = q := by
  simp [bernoulliClipped, ProbDist.bernoulli, min_eq_right hq.2, max_eq_right hq.1]

private lemma concaveOn_binary_concaveEnv {f : ProbDist Bool → ℝ} (hBdd : BddAbove (Set.range f)) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun q => concaveEnv f (bernoulliClipped q)) := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hmix : a * x + b * y ∈ Set.Icc (0 : ℝ) 1 :=
    (convex_Icc (0 : ℝ) 1) hx hy ha hb hab
  have hLaw : bernoulliClipped (a * x + b * y) =
      BinarySkewSymmetricBcSumrate.ProbDist.mix a ha (by linarith) (bernoulliClipped x)
        (bernoulliClipped y) := by
    apply probDist_bool_ext
    rw [bernoulliClipped_coordinate hmix]
    change a * x + b * y = a * (bernoulliClipped x).pmf true +
      (1 - a) * (bernoulliClipped y).pmf true
    rw [bernoulliClipped_coordinate hx, bernoulliClipped_coordinate hy]
    rw [show 1 - a = b by linarith]
  simp only [smul_eq_mul]
  rw [hLaw]
  have h := concaveEnv_concave hBdd ha (by linarith : a ≤ 1) (bernoulliClipped x) (bernoulliClipped y)
  calc
    _ = a * concaveEnv f (bernoulliClipped x) + (1 - a) * concaveEnv f (bernoulliClipped y) := by
      rw [show 1 - a = b by linarith]
    _ ≤ _ := h

/-- The derivative of the output-entropy term at a maximizing prior yields
the supporting tilt, with the inequality stated on every binary prior. -/
theorem martonPhi_binary_supporting_tilt {Y Z : Type*} [Fintype Y] [Fintype Z]
    [Nonempty Y] [Nonempty Z] (T : BroadcastChannel Bool Y Z) (hAGN : AGNPriorEnvelope T)
    {α a' : ℝ} (hα : α ∈ Set.Icc 0 1) (p : ProbDist Bool) (A : ℝ → ℝ)
    (hA : ∀ q : ProbDist Bool, broadcastOutputEntropy T α q = A (q.pmf true))
    (hAc : ConcaveOn ℝ (Set.Icc 0 1) A) (hDer : HasDerivAt A a' (p.pmf true))
    (hMax : broadcastOutputEntropy T α p + concaveEnv (dualFuncAtPrior T α) p = martonPhi T α) :
    ∀ q : ProbDist Bool, broadcastOutputEntropy T α q + dualFuncB T α (fun x => if x then a' else 0) ≤
      martonPhi T α + ∑ x : Bool, q.pmf x * (if x then a' else 0) := by
  let C (x : ℝ) := concaveEnv (dualFuncAtPrior T α) (bernoulliClipped x)
  have hBdd : BddAbove (Set.range (dualFuncAtPrior T α)) := by
    refine ⟨dualFuncB T α (fun _ => 0), ?_⟩
    rintro _ ⟨q, rfl⟩
    exact dualFuncAtPrior_le_dualFuncB T hα.1 hα.2 q
  have hC : ConcaveOn ℝ (Set.Icc 0 1) C := concaveOn_binary_concaveEnv hBdd
  have hEq (q : ProbDist Bool) : bernoulliClipped (q.pmf true) = q :=
    probDist_bool_ext (bernoulliClipped_coordinate (bool_pmf_true_mem q))
  have hSup (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) : A q + C q ≤ A (p.pmf true) + C (p.pmf true) := by
    have h := (hAGN.prior_maximum hα).2 (Set.mem_range_self (bernoulliClipped q))
    rw [hA, bernoulliClipped_coordinate hq, ← hMax, hA] at h
    simpa only [C, hEq] using h
  have hSlopes := concave_tilt_slopes_at_max (bool_pmf_true_mem p) hAc hC hDer hSup
  have hTilt := dualFuncB_binary_tilt_of_support T hα.1 hα.2 a' p (fun q => by
    have h := (hSlopes (q.pmf true) (bool_pmf_true_mem q)).2
    simp only [C, hEq] at h
    linarith only [h])
  intro q
  have h := (hSlopes (q.pmf true) (bool_pmf_true_mem q)).1
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, ite_true, ite_false, mul_zero, add_zero]
  rw [hTilt, hA q, ← hMax, hA p]
  linarith only [h]

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open Lean in
run_cmd do
  let declaration := ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.martonPhi_binary_supporting_tilt
  let axioms ← collectAxioms declaration
  let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "{declaration} depends on disallowed axioms: {extra}"
