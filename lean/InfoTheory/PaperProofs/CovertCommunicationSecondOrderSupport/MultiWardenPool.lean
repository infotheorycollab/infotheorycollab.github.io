import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiWardenTightness

/-! Theorem 1, Case A. Pooling the centered characteristic estimate over
the actual ensemble of messages, without a subsequence extraction. -/

open InfoTheory InfoTheory.Bridge Finset Real Filter
open scoped InnerProductSpace Topology

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {Z I A : Type*} [Fintype Z] [Fintype I] [Fintype A] [Nonempty A]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- Uncentered characteristic function of the law of the statistic. -/
def multiWardenCF (P : ProbDist Z) (G : Z → E) (t : E) : ℂ :=
  ∑ z, (P.pmf z : ℂ) * Complex.exp ((⟪t,G z⟫_ℝ : ℂ) * Complex.I)

theorem multiWardenCF_factor (P : ProbDist Z) (G : Z → E) (t : E) :
    multiWardenCF P G t = multiWardenChar P G t *
      Complex.exp ((⟪t,∑ z, P.pmf z • G z⟫_ℝ : ℂ) * Complex.I) := by
  unfold multiWardenCF
  simp only [multiWardenChar,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_assoc,← Complex.exp_add,← add_mul,← Complex.ofReal_add,← inner_add_right,sub_add_cancel]

theorem multiWardenCF_norm (P : ProbDist Z) (G : Z → E) (t : E) :
    ‖multiWardenCF P G t‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ?_
  have hp (z) := abs_of_nonneg (P.nonneg z)
  simp only [norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_eq_abs,
    hp,mul_one,P.sum_one,le_refl]

theorem multiWardenCF_mixture (P : Option I → ProbDist Z) (X : A → Fin n → Option I)
    (G : (Fin n → Z) → E) (t : E) :
    multiWardenCF (multiWardenMixture P X) G t =
      ∑ j, ((ProbDist.uniform (α := A)).pmf j : ℂ) *
        multiWardenCF (trueWordLaw (P ∘ X j)) G t := by
  simp only [multiWardenCF,multiWardenMixture,uniformWardenMixture,ProbDist.uniform,
    card_univ,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_one,div_mul_eq_mul_div,
    one_mul,sum_mul,← sum_div]
  rw [sum_comm]

private theorem wardenPool_bound (P : ProbDist Z) (a b : Z → ℂ) (w : Z → ℝ)
    {C ε K : ℝ} (hK : 0 < K) (he : 0 < ε) (hc : 4*C ≤ K*ε)
    (hw : finiteMean P w ≤ C) (hw' : ∀ z, 0 ≤ w z)
    (hab : ∀ z, ‖a z - b z‖ ≤ 2)
    (h : ∀ z, w z ≤ K → ‖a z - b z‖ ≤ ε/2) :
    ‖(∑ z, (P.pmf z : ℂ) * a z) - ∑ z, (P.pmf z : ℂ) * b z‖ ≤ ε := by
  have ha (z) : ‖a z - b z‖ ≤ ε/2 + (2/K)*w z := by
    by_cases hz : w z ≤ K
    · exact (h z hz).trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (hw' z)))
    refine (hab z).trans (le_trans (b := (2/K)*w z) ?_ (le_add_of_nonneg_left (by positivity)))
    rw [div_mul_eq_mul_div,le_div_iff₀ hK]
    linarith
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ z, P.pmf z * (ε/2 + (2/K)*w z) := by
      refine sum_le_sum fun z _ => ?_
      rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (P.nonneg z)]
      exact mul_le_mul_of_nonneg_left (ha z) (P.nonneg z)
    _ = ε/2 + (2/K)*finiteMean P w := by
      simp only [finiteMean,mul_add,sum_add_distrib,← sum_mul,P.sum_one,one_mul,
        mul_left_comm _ (2/K),← mul_sum]
    _ ≤ ε := by
      have h' : (2/K)*C ≤ ε/2 := by
        rw [div_mul_eq_mul_div,div_le_iff₀ hK]
        linarith
      linarith only [(mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2/K)).trans h']

variable [DecidableEq Z] [DecidableEq I]

/-- For a fixed frequency, the characteristic function of the warden
score factors asymptotically into the Gaussian factor and the shift law.
The estimate holds uniformly over all finite codebooks under the KL cap. -/
theorem multiWarden_pool [Nonempty I] (P : Option I → ProbDist Z)
    (hQ : ∀ z, 0 < (P none).pmf z)
    (H : Submodule ℝ (EuclideanSpace ℝ Z)) (u : I → H)
    (hu : ∀ i, multiWardenU (P none) (P (some i)) = (u i : EuclideanSpace ℝ Z))
    (hI : ∀ g : H, multiWardenCov (P none) (multiWardenEval (P none)) g g = ‖g‖^2)
    (d : I → ℝ) (hgeom : ProjectionGeometry u d) {s : ℝ} (hs : 0 < s)
    (t : H) {ε : ℝ} (he : 0 < ε) :
    let G := multiWardenEval (P none)
    let γ := Complex.exp ((-(‖t‖^2/2) : ℝ) : ℂ)
    ∀ᶠ n : ℕ in atTop, ∀ (A : Type*) [Fintype A] [Nonempty A] (X : A → Fin n → Option I),
      klNats (multiWardenMixture P X) (iidDist (P none) n) ≤ s^2/2 →
      ‖multiWardenCF (multiWardenMixture P X) (multiWardenScore G) (t : EuclideanSpace ℝ Z) -
        γ * multiWardenCF ProbDist.uniform (fun j => multiWardenShift u (X j)) t‖ ≤ ε := by
  intro G γ
  obtain ⟨C,hC,hb⟩ := multiWarden_kl_tight P hQ H u hu hI d hgeom hs
  let K := 1 + 4*C/ε
  have hk : 0 < K := by unfold K; positivity
  have hc : 4*C ≤ K*ε := by
    unfold K
    rw [add_mul,div_mul_cancel₀ _ he.ne']
    linarith
  have hg : ‖γ‖ ≤ 1 := by
    unfold γ
    rw [Complex.norm_exp,Complex.ofReal_re,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℕ),hb,
    multiWarden_char_uniform P (t : EuclideanSpace ℝ Z) K (half_pos he)] with n hn hb' hchar
  intro A _ _ X hkl
  let W : ProbDist A := ProbDist.uniform
  let S : (Fin n → Z) → EuclideanSpace ℝ Z := multiWardenScore G
  let R := fun j => trueWordLaw (P ∘ X j)
  let w := fun j => multiWardenWeight (X j) + ‖multiWardenShift u (X j)‖
  let z := fun j => Complex.exp ((⟪t,multiWardenShift u (X j)⟫_ℝ : ℂ) * Complex.I)
  let a := fun j => multiWardenCF (R j) S (t : EuclideanSpace ℝ Z)
  have hw (j) : 0 ≤ w j := by unfold w multiWardenWeight; positivity
  have hsum : γ * multiWardenCF W (fun j => multiWardenShift u (X j)) t =
      ∑ j, (W.pmf j : ℂ) * (γ * z j) := by
    unfold multiWardenCF
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [multiWardenCF_mixture,hsum]
  refine wardenPool_bound W a (fun j => γ * z j) w hk he hc (hb' A X hkl) hw ?_ ?_
  · intro j
    refine (norm_sub_le _ _).trans ?_
    have hz : ‖γ * z j‖ ≤ 1 := by
      unfold z
      rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
      exact hg
    exact (add_le_add (multiWardenCF_norm _ _ _) hz).trans_eq (by norm_num)
  intro j hj
  have hweight : multiWardenWeight (X j) ≤ K :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans hj
  have h := hchar (X j) ((div_le_iff₀ (Real.sqrt_pos.mpr
    (show 0 < (n:ℝ) by exact_mod_cast hn))).mp hweight)
  rw [hI t] at h
  have heq : a j = multiWardenChar (R j) S (t : EuclideanSpace ℝ Z) * z j := by
    unfold a
    rw [multiWardenCF_factor]
    unfold R S G
    rw [multiWardenShift_mean P H u hu hn] <;> rfl
  rw [heq,← sub_mul,norm_mul]
  unfold z
  rw [Complex.norm_exp_ofReal_mul_I,mul_one]
  exact h.le

end

open Lean in
run_cmd do
  for decl in [``multiWardenCF_factor, ``multiWardenCF_norm, ``multiWardenCF_mixture,
      ``wardenPool_bound, ``multiWarden_pool] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
