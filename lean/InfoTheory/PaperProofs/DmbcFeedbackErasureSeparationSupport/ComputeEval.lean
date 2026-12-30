import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.ComputeLog

/-! Evaluating all entropy coordinates using rational arithmetic. -/
namespace InfoTheory.PaperProofs.Dmbc
open Finset

variable {Z X U W I : Type} [Fintype Z] [Fintype X] [Fintype U] [Fintype W]
    {n : ℕ}

def ratRow [DecidableEq W] (n : ℕ) (f : X → W) (p : X → ℚ) : ℚ :=
  (∑ w, approxTerm n (∑ x, if f x = w then p x else 0)) - approxTerm n (∑ x, p x)

def ratBase [DecidableEq W] (n : ℕ) (p : Z × X → ℚ) (f : X → W) : ℚ :=
  ∑ z, ratRow n f (fun x => p (z,x))

def ratGain [DecidableEq W] (n : ℕ) (p : Z × X → ℚ) (f : X → W)
    (K : Z → X → U → ℚ) : ℚ :=
  ratBase n p f - ∑ z, ∑ u, ratRow n f (fun x => p (z,x) * K z x u)

def ratCommon (n : ℕ) (p : Z × X → ℚ) : ℚ :=
  approxLog n (Fintype.card Z) - ∑ z, approxTerm n (∑ x, p (z,x))

def ratPrivate [DecidableEq W] (n : ℕ) (p : Z × X → ℚ) (f : X → W) : ℚ :=
  approxLog n (Fintype.card W) - ratBase n p f

theorem sum_error {J : Type} [Fintype J] {x y : J → ℝ} {t : ℝ}
    (h : ∀ i, |x i - y i| ≤ t) :
    |(∑ i, x i) - ∑ i, y i| ≤ (Fintype.card J : ℝ) * t := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

theorem dif_error {a b c d t s : ℝ} (ha : |a-b| ≤ t) (hc : |c-d| ≤ s) :
    |(a-c)-(b-d)| ≤ t+s := by
  rw [show a-c-(b-d) = a-b + -(c-d) by ring]
  exact (abs_add_le _ _).trans (add_le_add ha (by rwa [abs_neg]))

private lemma approx_close (hn : 0 < n) {x : ℚ} {y : ℝ}
    (hx : (x : ℝ) ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (h : |(x:ℝ)-y| ≤ (1/(n:ℝ)) * (1/n)) :
    |(approxTerm n x : ℝ) - negPLogP y| ≤ 5 * (1/(n:ℝ)) := by
  have h1 := approxTerm_error (show 0 ≤ x by exact_mod_cast hx.1)
    (show x ≤ 1 by exact_mod_cast hx.2) hn
  have h2 := entropy_modulus hx hy (by positivity) h
  linarith [abs_sub_le (approxTerm n x : ℝ) (negPLogP x) (negPLogP y)]

private lemma eval_sum (hn : 0 < n) (p : X → ℝ) (q : X → ℚ) (r : X → ℝ)
    (hp : ∑ x, p x ≤ 1)
    (hq : ∀ x, (q x : ℝ) ∈ Set.Icc (0:ℝ) (p x))
    (hr : ∀ x, r x ∈ Set.Icc (0:ℝ) (p x))
    (hd : ∀ x, |(q x:ℝ)-r x| ≤ p x * ((1/(n:ℝ)) * (1/n))) :
    |(approxTerm n (∑ x, q x) : ℝ) - negPLogP (∑ x, r x)| ≤ 5 * (1/(n:ℝ)) := by
  apply approx_close hn
  · rw [Rat.cast_sum]
    exact ⟨sum_nonneg fun x _ => (hq x).1,(sum_le_sum fun x _ => (hq x).2).trans hp⟩
  · exact ⟨sum_nonneg fun x _ => (hr x).1,(sum_le_sum fun x _ => (hr x).2).trans hp⟩
  rw [Rat.cast_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => hd x).trans ?_)
  rw [← sum_mul]
  exact mul_le_of_le_one_left (by positivity) hp

private theorem row_error [DecidableEq W] (hn : 0 < n) (f : X → W)
    (p : X → ℝ) (q : X → ℚ) (r : X → ℝ) (hp : ∑ x, p x ≤ 1)
    (hq : ∀ x, (q x : ℝ) ∈ Set.Icc (0:ℝ) (p x))
    (hr : ∀ x, r x ∈ Set.Icc (0:ℝ) (p x))
    (hd : ∀ x, |(q x:ℝ)-r x| ≤ p x * ((1/(n:ℝ)) * (1/n))) :
    |(ratRow n f q : ℝ) - rowEnt (pushRow f r)| ≤
    (Fintype.card W : ℝ) * (5 * (1/(n:ℝ))) + 5 * (1/(n:ℝ)) := by
  have eq : ∑ w, pushRow f r w = ∑ x, r x := by
    unfold pushRow
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single (f x)]
    · rw [if_pos rfl]
    · intro w _ hw; exact if_neg hw.symm
    · simp
  rw [ratRow, Rat.cast_sub, Rat.cast_sum, rowEnt, eq]
  refine dif_error (sum_error fun w => ?_) (eval_sum hn p q r hp hq hr hd)
  have e : pushRow f r w = ∑ x, if f x = w then r x else 0 := by
    unfold pushRow
    exact sum_congr rfl fun x _ => by split_ifs <;> rfl
  rw [e]
  apply eval_sum hn p _ _ hp
  · intro x; split
    · exact hq x
    simp [(hr x).1.trans (hr x).2]
  · intro x; split
    · exact hr x
    exact ⟨le_rfl,(hr x).1.trans (hr x).2⟩
  intro x; split
  · exact hd x
  simp only [Rat.cast_zero, sub_zero, abs_zero]
  exact mul_nonneg ((hr x).1.trans (hr x).2) (by positivity)
noncomputable def trueBase (μ : ProbDist (Z × X)) (f : X → W) : ℝ :=
  ∑ z, rowEnt (pushRow f (fun x => μ.pmf (z,x)))

noncomputable def trueGain (μ : ProbDist (Z × X)) (f : X → W) (K : Z → X → U → ℝ) : ℝ :=
  trueBase μ f - ∑ z, ∑ u, rowEnt (pushRow f (fun x => μ.pmf (z,x) * K z x u))

noncomputable def trueCommon (μ : ProbDist (Z × X)) : ℝ :=
  log2 (Fintype.card Z) - ∑ z, negPLogP (∑ x, μ.pmf (z,x))

noncomputable def truePrivate (μ : ProbDist (Z × X)) (f : X → W) : ℝ :=
  log2 (Fintype.card W) - trueBase μ f

def weight (z u d : ℕ) := 1 + z + z * (d+1) * 5 * (1+u)

private lemma mass_le (μ : ProbDist (Z × X)) (z : Z) : ∑ x, μ.pmf (z,x) ≤ 1 := by
  have h := μ.sum_one
  rw [Fintype.sum_prod_type] at h
  exact (single_le_sum (f := fun z => ∑ x, μ.pmf (z,x))
    (fun z _ => sum_nonneg fun x _ => μ.nonneg (z,x)) (mem_univ z)).trans_eq h

private lemma card_log (hn : 0 < n) (j : ℕ) (hj : 0 < j) :
    |(approxLog n j : ℝ) - log2 j| ≤ 1 / (n : ℝ) := by
  simpa using approxLog_error (show 1 ≤ (j:ℚ) by exact_mod_cast hj) hn

variable {p : Z × X → ℚ} {μ : ProbDist (Z × X)}
    (hp : ∀ a, (p a : ℝ) = μ.pmf a)

include hp in
private lemma base_error [DecidableEq W] (hn : 0 < n) (f : X → W) :
    |(ratBase n p f : ℝ) - trueBase μ f| ≤ (Fintype.card Z : ℝ) *
      ((Fintype.card W : ℝ) * (5 * (1/(n:ℝ))) + 5 * (1/(n:ℝ))) := by
  rw [ratBase,Rat.cast_sum,trueBase]
  apply sum_error
  intro z
  apply row_error hn f _ _ _ (mass_le μ z)
  · intro x; rw [hp]; exact ⟨μ.nonneg _,le_rfl⟩
  · intro x; exact ⟨μ.nonneg _,le_rfl⟩
  intro x; rw [hp,sub_self,abs_zero]
  exact mul_nonneg (μ.nonneg _) (by positivity)

include hp in
theorem common_error [Nonempty Z] (hn : 0 < n) (u d : ℕ) :
    |(ratCommon n p : ℝ) - trueCommon μ| ≤
      (weight (Fintype.card Z) u d : ℝ) * (1/n) := by
  rw [ratCommon,Rat.cast_sub,Rat.cast_sum,trueCommon]
  have h (z : Z) : |(approxTerm n (∑ x, p (z,x)) : ℝ) - negPLogP (∑ x, μ.pmf (z,x))|
      ≤ 1/(n:ℝ) := by
    have e : (↑(∑ x, p (z,x)) : ℝ) = ∑ x, μ.pmf (z,x) := by simp [hp]
    have h1 : (0:ℝ) ≤ ↑(∑ x, p (z,x)) := by rw [e]; exact sum_nonneg fun _ _ => μ.nonneg _
    have h2 : (↑(∑ x, p (z,x)) : ℝ) ≤ 1 := by rw [e]; exact mass_le μ z
    rw [← e]
    exact approxTerm_error (by exact_mod_cast h1) (by exact_mod_cast h2) hn
  refine (dif_error (card_log hn _ Fintype.card_pos) (sum_error h)).trans ?_
  rw [weight]
  push_cast
  rw [add_mul,add_mul,one_mul]
  exact le_add_of_nonneg_right (by positivity)

include hp in
theorem private_error [Nonempty W] [DecidableEq W] (hn : 0 < n) (f : X → W)
    (u d : ℕ) (hd : Fintype.card W ≤ d) :
    |(ratPrivate n p f : ℝ) - truePrivate μ f| ≤
      (weight (Fintype.card Z) u d : ℝ) * (1/n) := by
  rw [ratPrivate,Rat.cast_sub,truePrivate]
  refine (dif_error (card_log hn _ Fintype.card_pos) (base_error hp hn f)).trans ?_
  rw [weight]
  push_cast
  calc
    _ = (1 + (Fintype.card Z : ℝ) * (Fintype.card W + 1) * 5) * (1/n) := by ring
    _ ≤ _ := by
      have : (Fintype.card W : ℝ) ≤ d := by exact_mod_cast hd
      have hu : (1:ℝ) ≤ 1 + u := by simp
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine add_le_add (by simp) ?_
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hu)
      gcongr

private lemma kernel_bound (K : Z → X → U → ℝ) (hK : Valid K) (z : Z) (x : X) (u : U) :
    K z x u ∈ Set.Icc (0:ℝ) 1 := by
  exact ⟨(hK z x).1 u,(single_le_sum (f := K z x)
    (fun i _ => (hK z x).1 i) (mem_univ u)).trans_eq (hK z x).2⟩

include hp in
theorem gain_error [DecidableEq W] (hn : 0 < n) (f : X → W)
    (d : ℕ) (hd : Fintype.card W ≤ d)
    (L : Z → X → U → ℚ) (K : Z → X → U → ℝ)
    (hL : Valid (liftKernel L)) (hK : Valid K)
    (h : ∀ z x u, |liftKernel L z x u - K z x u| ≤ (1/(n:ℝ)) * (1/n)) :
    |(ratGain n p f L : ℝ) - trueGain μ f K| ≤
      (weight (Fintype.card Z) (Fintype.card U) d : ℝ) * (1/n) := by
  simp only [ratGain,Rat.cast_sub,Rat.cast_sum,trueGain]
  refine (dif_error (base_error hp hn f) (sum_error (t :=
    (Fintype.card U : ℝ) * ((Fintype.card W : ℝ) * (5 * (1/(n:ℝ))) + 5 * (1/(n:ℝ))))
    fun z => sum_error fun u => ?_)).trans ?_
  · apply row_error hn f _ _ _ (mass_le μ z)
    · intro x; rw [Rat.cast_mul,hp]
      have hv := kernel_bound _ hL z x u
      exact ⟨mul_nonneg (μ.nonneg _) hv.1,mul_le_of_le_one_right (μ.nonneg _) hv.2⟩
    · intro x
      have hv := kernel_bound _ hK z x u
      exact ⟨mul_nonneg (μ.nonneg _) hv.1,mul_le_of_le_one_right (μ.nonneg _) hv.2⟩
    intro x
    rw [Rat.cast_mul,hp,← mul_sub,abs_mul,abs_of_nonneg (μ.nonneg _)]
    exact mul_le_mul_of_nonneg_left (h z x u) (μ.nonneg _)
  rw [weight]
  push_cast
  calc
    _ = (Fintype.card Z : ℝ) * (Fintype.card W + 1) * 5 * (1 + Fintype.card U) *
          (1/n) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      gcongr

run_cmd do
  for result in #[``gain_error, ``common_error, ``private_error] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.Dmbc

